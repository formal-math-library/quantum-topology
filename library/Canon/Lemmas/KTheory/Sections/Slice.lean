/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.InducedAction
import Canon.Lemmas.KTheory.Sections.ChangeGroup
import Canon.Lemmas.KTheory.Sections.Surjective

/-!
# Sections over a space induced from a slice

Let `φ : K → G` be a homomorphism of compact groups and `s : Y → X` a `K`-equivariant closed
embedding such that each point of `X` is a translate of one of `s Y` and only the translations
by the image of `K` meet `s Y` with its image: `X` is `G ×_K Y`.  For a twisting on `X` a matrix
of sections fixed by `G` is then determined by its restriction to `Y`, and every matrix of
sections on `Y` fixed by `K` is the restriction of one: the restriction is an induced map, so
that it gives `K_G(X) ≅ K_K(Y)` when every representation of `K` is a summand of a restricted
one.

## Main results

* `KTheory.CompactOperatorBundle.sliceMap`: restriction to the slice.
* `KTheory.CompactOperatorBundle.isInducedMap_sliceMap`: it is an induced map.
* `KTheory.CompactOperatorBundle.k0Map_sliceMap_bijective`: the isomorphism of `K_0`.
-/

open Matrix Topology

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {G X H P : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G X H P}

/-- The values of a finite sum of sections. -/
theorem Sections.sum_apply {ι : Type*} (t : Finset ι) (f : ι → τ.Sections) (p : P) :
    (∑ i ∈ t, f i) p = ∑ i ∈ t, f i p :=
  map_sum ({ toFun := fun s : τ.Sections => s p
             map_zero' := rfl
             map_add' := fun _ _ => rfl } : τ.Sections →+ (H →L[ℂ] H)) f t

variable [IsTopologicalGroup G] [CompactSpace G] {m n : ℕ}
  (π' : G →* Matrix (Fin m) (Fin m) ℂ) (π : G →* Matrix (Fin n) (Fin n) ℂ)

/-- The values of the transform of a matrix of sections. -/
theorem twist_sectionsAction_apply (g : G) (b : Matrix (Fin m) (Fin n) τ.Sections) (i : Fin m)
    (j : Fin n) (q : P) :
    τ.sectionsAction.twist π' π g b i j q =
      ∑ k, ∑ l, (π' g i k * π g⁻¹ l j) • b k l (g⁻¹ • q) := by
  simp [AlgAction.twist_apply, Sections.sum_apply, sectionsAction]

variable {X' P' K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MulAction K X] [ContinuousSMul K X] [MulAction K P]
  [TopologicalSpace X'] [MulAction K X'] [ContinuousSMul K X']
  [TopologicalSpace P'] [MulAction K P'] {τ' : CompactOperatorBundle K X' H P'}
  {φ : K →* G} {hφ : Continuous φ} {hX : ∀ (k : K) (x : X), k • x = φ k • x}
  {hP : ∀ (k : K) (p : P), k • p = φ k • p} {s : X' → X} {F : P' → P}

/-- The restriction of sections to a slice. -/
def sliceMap (hb : IsBundleMap τ' (τ.comapGroup φ hφ hX hP) s F) (hs : IsProperMap s) :
    τ.Sections →ₙₐ[ℂ] τ'.Sections :=
  (hb.pullback hs).comp (τ.restrictGroup φ hφ hX hP)

variable (hb : IsBundleMap τ' (τ.comapGroup φ hφ hX hP) s F)

omit [IsTopologicalGroup G] [CompactSpace G] [IsTopologicalGroup K] [CompactSpace K] in
/-- The values of a restriction to a slice. -/
@[simp]
theorem sliceMap_apply (hs : IsProperMap s) (f : τ.Sections) (p : P') :
    sliceMap hb hs f p = f (F p) := rfl

/-- The restriction to a slice is equivariant along the homomorphism. -/
theorem isEquivariant_sliceMap (hs : IsProperMap s) :
    (τ.sectionsAction.comap φ hφ).IsEquivariant τ'.sectionsAction (sliceMap hb hs) :=
  AlgAction.IsEquivariant.comp (hb.isEquivariant_pullback hs)
    (τ.isEquivariant_restrictGroup φ hφ hX hP)

omit [IsTopologicalGroup K] [CompactSpace K] in
include hb in
/-- Transforms by an element that moves a frame into the slice depend on the restriction to the
slice alone. -/
theorem twist_apply_eq_of_map_sliceMap_eq (hs : IsProperMap s)
    {b b' : Matrix (Fin m) (Fin n) τ.Sections}
    (h : b.map (sliceMap hb hs) = b'.map (sliceMap hb hs)) {g : G} {q : P}
    (hg : g⁻¹ • τ.proj q ∈ Set.range s) (i : Fin m) (j : Fin n) :
    τ.sectionsAction.twist π' π g b i j q = τ.sectionsAction.twist π' π g b' i j q := by
  obtain ⟨p, hp⟩ : g⁻¹ • q ∈ Set.range F := by
    rw [hb.range_eq]
    show τ.proj (g⁻¹ • q) ∈ Set.range s
    rwa [τ.proj_smul]
  rw [twist_sectionsAction_apply, twist_sectionsAction_apply]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [← hp, ← sliceMap_apply hb hs (b k l), ← sliceMap_apply hb hs (b' k l)]
  exact congrArg (fun x : τ'.Sections => (_ : ℂ) • x p) (congrFun (congrFun h k) l)

include hb in
/-- For a matrix with restriction to the slice fixed by `K`, the transform at a frame does not
depend on the element that moves the frame into the slice. -/
theorem twist_apply_eq_twist_apply (hs : IsProperMap s)
    (hfib : ∀ (g : G) (y y' : X'), g • s y = s y' → g ∈ Set.range φ)
    {b : Matrix (Fin m) (Fin n) τ.Sections}
    (hb' : ∀ k, τ'.sectionsAction.twist (π'.comp φ) (π.comp φ) k (b.map (sliceMap hb hs)) =
      b.map (sliceMap hb hs))
    {g g' : G} {q : P} (hg : g⁻¹ • τ.proj q ∈ Set.range s)
    (hg' : g'⁻¹ • τ.proj q ∈ Set.range s) (i : Fin m) (j : Fin n) :
    τ.sectionsAction.twist π' π g b i j q = τ.sectionsAction.twist π' π g' b i j q := by
  obtain ⟨y, hy⟩ := hg
  obtain ⟨y', hy'⟩ := hg'
  obtain ⟨k, hk⟩ := hfib (g⁻¹ * g') y' y (by rw [mul_smul, hy', smul_inv_smul, hy])
  obtain rfl : g' = g * φ k := by rw [hk, mul_inv_cancel_left]
  rw [← AlgAction.twist_twist]
  refine twist_apply_eq_of_map_sliceMap_eq π' π hb hs ?_ ⟨y, hy⟩ i j
  refine Eq.trans (hb' k).symm ?_
  rw [← (isEquivariant_sliceMap hb hs).map_twist k b]
  congr 1
  ext i' j' : 2
  simp [AlgAction.twist_apply, AlgAction.comap, map_inv]

omit hb in
/-- A function that is given near each frame by a transform of a matrix of sections, by an element
that moves the frame into a closed set, is a section. -/
theorem isSection_of_eq_twist (hπ' : Continuous π') (hπ : Continuous π)
    (b : Matrix (Fin m) (Fin n) τ.Sections) {S : Set X} (hS : IsClosed S) (i : Fin m) (j : Fin n)
    (v : P → H →L[ℂ] H) (hex : ∀ q, ∃ g : G, g⁻¹ • τ.proj q ∈ S)
    (hv : ∀ (g : G) (q : P), g⁻¹ • τ.proj q ∈ S →
      v q = τ.sectionsAction.twist π' π g b i j q) :
    τ.IsSection v := by
  choose γ hγ using hex
  refine ⟨?_, fun q => ?_, fun q u => ?_, fun ε hε => ?_⟩
  · let T : Set (P × G) := {z | z.2⁻¹ • τ.proj z.1 ∈ S}
    have hT : IsClosed T :=
      hS.preimage (continuous_snd.inv.smul (τ.continuous_proj.comp continuous_fst))
    let pr : T → P := fun z => z.1.1
    have hpr : IsQuotientMap pr :=
      (isClosedMap_fst_of_compactSpace.comp
        hT.isClosedEmbedding_subtypeVal.isClosedMap).isQuotientMap
          (continuous_fst.comp continuous_subtype_val) fun q => ⟨⟨(q, γ q), hγ q⟩, rfl⟩
    have hjoint : Continuous fun z : P × G => τ.sectionsAction.twist π' π z.2 b i j z.1 := by
      simp only [twist_sectionsAction_apply]
      exact continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun l _ =>
        (((hπ'.comp continuous_snd).matrix_elem i k).mul
          ((hπ.comp continuous_snd.inv).matrix_elem l j)).smul
          ((b k l).isSection.1.comp (τ.continuous_smul.comp
            (continuous_snd.inv.prodMk continuous_fst)))
    exact hpr.continuous_iff.2 ((hjoint.comp continuous_subtype_val).congr fun z =>
      (hv z.1.2 z.1.1 z.2).symm)
  · rw [hv (γ q) q (hγ q)]
    exact Sections.isSection _ |>.2.1 q
  · rw [hv (γ q) (τ.act q u) (by rw [τ.proj_act]; exact hγ q), hv (γ q) q (hγ q)]
    exact Sections.isSection _ |>.2.2.1 q u
  · obtain ⟨C, hC⟩ := isCompact_univ.bddAbove_image (f := fun g : G =>
      ∑ k, ∑ l, ‖π' g i k * π g⁻¹ l j‖) (continuous_finsetSum _ fun k _ =>
        continuous_finsetSum _ fun l _ => ((hπ'.matrix_elem i k).mul
          ((hπ.comp continuous_inv).matrix_elem l j)).norm).continuousOn
    have hC1 : 0 < max C 0 + 1 := by positivity
    choose L hL hout using fun (k : Fin m) (l : Fin n) =>
      (b k l).isSection.2.2.2 (ε / (max C 0 + 1)) (div_pos hε hC1)
    let L' : Set X := ⋃ kl : Fin m × Fin n, L kl.1 kl.2
    have hL' : IsCompact ((Set.univ : Set G) ×ˢ L') :=
      isCompact_univ.prod (isCompact_iUnion fun kl : Fin m × Fin n => hL kl.1 kl.2)
    refine ⟨(fun z : G × X => z.1 • z.2) '' (Set.univ ×ˢ L'),
      hL'.image (ContinuousSMul.continuous_smul (M := G) (X := X)), fun q hq => ?_⟩
    have hsmall : ∀ k l, ‖b k l ((γ q)⁻¹ • q)‖ ≤ ε / (max C 0 + 1) := fun k l =>
      (hout k l _ fun h => hq ⟨(γ q, τ.proj ((γ q)⁻¹ • q)),
        ⟨Set.mem_univ _, Set.mem_iUnion.2 ⟨(k, l), h⟩⟩, by
          simp only [τ.proj_smul, smul_inv_smul]⟩).le
    rw [hv (γ q) q (hγ q), twist_sectionsAction_apply]
    refine (norm_sum_le _ _).trans_lt
      ((Finset.sum_le_sum fun k _ => norm_sum_le _ _).trans_lt ?_)
    refine lt_of_le_of_lt (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ =>
      (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (hsmall k l) (norm_nonneg _))) ?_
    simp only [← Finset.sum_mul]
    have hb1 : (∑ k, ∑ l, ‖π' (γ q) i k * π (γ q)⁻¹ l j‖) ≤ max C 0 :=
      (hC ⟨γ q, Set.mem_univ _, rfl⟩).trans (le_max_left _ _)
    refine (mul_le_mul_of_nonneg_right hb1 (div_pos hε hC1).le).trans_lt ?_
    rw [mul_div_assoc', div_lt_iff₀ hC1]
    linarith

variable [T2Space X] [LocallyCompactSpace X]

include hb in
/-- A matrix of sections on a slice fixed by `K` is the restriction of exactly one matrix of
sections fixed by `G`. -/
theorem existsUnique_map_sliceMap_eq (hs : IsClosedEmbedding s)
    (hsurj : ∀ x, ∃ (g : G) (y : X'), g • s y = x)
    (hfib : ∀ (g : G) (y y' : X'), g • s y = s y' → g ∈ Set.range φ)
    (hπ' : Continuous π') (hπ : Continuous π) (u : Matrix (Fin m) (Fin n) τ'.Sections)
    (hu : ∀ k, τ'.sectionsAction.twist (π'.comp φ) (π.comp φ) k u = u) :
    ∃! a : Matrix (Fin m) (Fin n) τ.Sections,
      (∀ g, τ.sectionsAction.twist π' π g a = a) ∧ a.map (sliceMap hb hs.isProperMap) = u := by
  have hfs : Function.Surjective (sliceMap hb hs.isProperMap) :=
    (hb.surjective_pullback hs).comp (τ.bijective_restrictGroup φ hφ hX hP).2
  choose w hw using fun (i : Fin m) (j : Fin n) => hfs (u i j)
  have hwu : (Matrix.of w).map (sliceMap hb hs.isProperMap) = u := Matrix.ext hw
  have hex : ∀ q : P, ∃ g : G, g⁻¹ • τ.proj q ∈ Set.range s := fun q => by
    obtain ⟨g, y, hy⟩ := hsurj (τ.proj q)
    exact ⟨g, y, by rw [← hy, inv_smul_smul]⟩
  choose γ hγ using hex
  let v : Fin m → Fin n → P → H →L[ℂ] H := fun i j q =>
    τ.sectionsAction.twist π' π (γ q) (Matrix.of w) i j q
  have hv : ∀ i j (g : G) (q : P), g⁻¹ • τ.proj q ∈ Set.range s →
      v i j q = τ.sectionsAction.twist π' π g (Matrix.of w) i j q := fun i j g q hg =>
    twist_apply_eq_twist_apply π' π hb hs.isProperMap hfib (by rw [hwu]; exact hu) (hγ q) hg i j
  have hsec : ∀ i j, τ.IsSection (v i j) := fun i j =>
    isSection_of_eq_twist π' π hπ' hπ _ hs.isClosed_range i j _ (fun q => ⟨γ q, hγ q⟩) (hv i j)
  refine ⟨Matrix.of fun i j => Sections.mk (v i j) (hsec i j), ⟨fun g₀ => ?_, ?_⟩, ?_⟩
  · refine Matrix.ext fun i j => Sections.ext fun q => ?_
    show τ.sectionsAction.twist π' π g₀ _ i j q = v i j q
    have hg : (g₀ * γ (g₀⁻¹ • q))⁻¹ • τ.proj q ∈ Set.range s := by
      rw [_root_.mul_inv_rev, mul_smul, ← τ.proj_smul]
      exact hγ _
    rw [hv i j _ q hg, ← AlgAction.twist_twist, twist_sectionsAction_apply,
      twist_sectionsAction_apply]
    rfl
  · refine Matrix.ext fun i j => Sections.ext fun p => ?_
    show v i j (F p) = u i j p
    rw [hv i j 1 (F p) (by rw [inv_one, one_smul]; exact ⟨_, (hb.proj_map p).symm⟩), ← hw i j,
      sliceMap_apply, twist_sectionsAction_apply]
    simp [Matrix.one_apply]
  · rintro a ⟨ha, haf⟩
    refine Matrix.ext fun i j => Sections.ext fun q => ?_
    show a i j q = v i j q
    calc a i j q = τ.sectionsAction.twist π' π (γ q) a i j q := by rw [ha]
      _ = v i j q := twist_apply_eq_of_map_sliceMap_eq π' π hb hs.isProperMap
        (by rw [haf, hwu]) (hγ q) i j

omit m n π' π in
include hb in
/-- **The restriction to a slice is an induced map.** -/
theorem isInducedMap_sliceMap (hs : IsClosedEmbedding s)
    (hsurj : ∀ x, ∃ (g : G) (y : X'), g • s y = x)
    (hfib : ∀ (g : G) (y y' : X'), g • s y = s y' → g ∈ Set.range φ) :
    IsInducedMap τ.sectionsAction.unitAction τ'.sectionsAction.unitAction φ
      (AlgAction.unitMap (sliceMap hb hs.isProperMap))
      (Unitization.fstHom ℂ τ.Sections) (Unitization.fstHom ℂ τ'.Sections) :=
  AlgAction.isInducedMap_of_twist (fun k f => isEquivariant_sliceMap hb hs.isProperMap k f)
    fun _ _ π' π hπ' hπ u hu =>
      existsUnique_map_sliceMap_eq π' π hb hs hsurj hfib hπ' hπ u hu

omit m n π' π in
/-- **The equivariant `K_0` of the sections over an induced space is that over the slice.** -/
theorem k0Map_sliceMap_bijective (hs : IsClosedEmbedding s)
    (hsurj : ∀ x, ∃ (g : G) (y : X'), g • s y = x)
    (hfib : ∀ (g : G) (y y' : X'), g • s y = s y' → g ∈ Set.range φ)
    (hsum : HasRestrictedSummands φ) :
    Function.Bijective fun x => AlgAction.k0Map (sliceMap hb hs.isProperMap)
      (isEquivariant_sliceMap hb hs.isProperMap) (τ.sectionsAction.k0Restrict φ hφ x) :=
  AlgAction.k0Map_k0Restrict_bijective hφ _ (isInducedMap_sliceMap hb hs hsurj hfib) hsum

end KTheory.CompactOperatorBundle
