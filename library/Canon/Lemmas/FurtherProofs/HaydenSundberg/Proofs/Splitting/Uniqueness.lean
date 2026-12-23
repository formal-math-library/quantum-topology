/-
Any two spheres which separate two connected sets of the three-sphere are isotopic off these sets.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertIsotopy.Large.SmoothEnds
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.Splitting.Replacement

/-!
# Uniqueness of splitting spheres

Two bicollared spheres of the three-sphere which separate the same two closed connected sets are
isotopic relative to a neighbourhood of these sets: both are smoothed off the sets, then a chain
of disjoint separating spheres leads from one to the other.

## Main results

* `FurtherProofs.HaydenSundberg.exists_isotopy_of_separates`
-/

open Set Metric Filter Function Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.HaydenSundberg

open HandleCalculus (core IsSphereChart)

private abbrev S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

private instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
private instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩

/-- A homeomorphism which fixes two points keeps separating sets separating. -/
private theorem Separates.image {X : Type*} [TopologicalSpace X] {S : Set X} {x y : X}
    (hs : Separates S x y) (f : X ≃ₜ X) (hx : f x = x) (hy : f y = y) : Separates (f '' S) x y :=
  fun W hW hxW hyW =>
    let ⟨z, hz, hzS⟩ := hs (f ⁻¹' W) (f.isPreconnected_preimage.2 hW) (by rwa [mem_preimage, hx])
      (by rwa [mem_preimage, hy])
    ⟨f z, hz, z, hzS, rfl⟩

/-- A relative isotopy fixes the points of the set. -/
private theorem apply_eq_of_isIsotopicToIdRel {X : Type*} [TopologicalSpace X] {A : Set X}
    {f : X ≃ₜ X} (hf : Canon.IsIsotopicToIdRel A f) {x : X} (hx : x ∈ A) : f x = x :=
  let ⟨_, _, _, hF1, hFA⟩ := hf
  congrArg Prod.snd ((hF1 x).symm.trans (hFA 1 x hx))

/-- A bicollared sphere off a closed set becomes smooth by an isotopy relative to a neighbourhood
of the set. -/
private theorem exists_smooth {c : S2 × ℝ → S3} (hc : IsOpenEmbedding c) {N : Opens S3}
    (hd : core c ⊆ N) :
    ∃ (T : S3 ≃ₜ S3) (V : Set S3) (c' : S2 × ℝ → N), IsOpen V ∧ (N : Set S3)ᶜ ⊆ V ∧
      Canon.IsIsotopicToIdRel V T ∧ IsSphereChart c' ∧ Subtype.val '' core c' = T '' core c := by
  obtain ⟨u, w, -, hw, hu1, hw0, huw⟩ := generalized_tube_lemma (isCompact_univ (X := S2))
    (isCompact_singleton (x := (0 : ℝ))) (N.isOpen.preimage hc.continuous) (by
      rintro ⟨v, t⟩ ⟨-, rfl : t = 0⟩
      exact hd ⟨v, rfl⟩)
  obtain ⟨δ, hδ, hδw⟩ := nhds_basis_closedBall.mem_iff.1 (hw.mem_nhds (hw0 rfl))
  rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hδw
  have hcN : ∀ v, ∀ t ∈ Icc (-δ) δ, c (v, t) ∈ N := fun v t ht => huw ⟨hu1 trivial, hδw ht⟩
  obtain ⟨T, hT, hreg⟩ := Manifold3.SeifertIsotopy.exists_isIsotopicToIdRel_regular_embedding
    (I := (𝓡 2).prod 𝓘(ℝ, ℝ)) (by simp) hc (C := univ ×ˢ Icc (-(δ / 2)) (δ / 2)) (K := ∅)
    (U := univ ×ˢ Ioo (-δ) δ) (D := univ ×ˢ Icc (-δ) δ) (isCompact_univ.prod isCompact_Icc)
    isClosed_empty (fun _ h => h.elim) (isOpen_univ.prod isOpen_Ioo)
    (prod_mono Subset.rfl fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (isCompact_univ.prod isCompact_Icc) (prod_mono Subset.rfl Ioo_subset_Icc_self)
  rw [image_empty, union_empty] at hT
  set D : Set (S2 × ℝ) := univ ×ˢ Icc (-δ) δ
  have hDN : (N : Set S3)ᶜ ⊆ (c '' D)ᶜ := compl_subset_compl.2 <| image_subset_iff.2 fun p hp =>
    hcN p.1 p.2 hp.2
  have hTN : ∀ v, ∀ t ∈ Icc (-δ) δ, T (c (v, t)) ∈ N := fun v t ht => by
    by_contra h
    exact h (by rw [T.injective (apply_eq_of_isIsotopicToIdRel hT (hDN h))]; exact hcN v t ht)
  -- the squeezed collar
  let φ : ℝ → ℝ := fun t => δ / Real.pi * Real.arctan t
  have hφi : Injective φ := fun s t h =>
    Real.arctan_injective (mul_left_cancel₀ (by positivity) h)
  have hφs : ∀ t, φ t ∈ Icc (-(δ / 2)) (δ / 2) := fun t => by
    have h1 := Real.neg_pi_div_two_lt_arctan t
    have h2 := Real.arctan_lt_pi_div_two t
    have h3 : δ / Real.pi * (Real.pi / 2) = δ / 2 := by field_simp
    have h4 : 0 < δ / Real.pi := by positivity
    constructor <;> simp only [φ] <;> nlinarith
  have hφd : IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ φ :=
    Manifold3.SeifertIsotopy.isLocalDiffeomorph_of_deriv_ne_zero
      (contDiff_const.mul Real.contDiff_arctan) fun t => by
        rw [((Real.hasDerivAt_arctan t).const_mul (δ / Real.pi)).deriv]
        positivity
  have hφN : ∀ p : S2 × ℝ, T (c (p.1, φ p.2)) ∈ N := fun p =>
    hTN _ _ ⟨by linarith [(hφs p.2).1], by linarith [(hφs p.2).2]⟩
  let c' : S2 × ℝ → N := fun p => ⟨T (c (p.1, φ p.2)), hφN p⟩
  have hc' : Continuous c' := (T.continuous.comp (hc.continuous.comp
    (continuous_fst.prodMk (hφd.contMDiff.continuous.comp continuous_snd)))).subtype_mk _
  refine ⟨T, (c '' D)ᶜ, c', ((isCompact_univ.prod isCompact_Icc).image
    hc.continuous).isClosed.isOpen_compl, hDN, hT, ⟨fun p => ?_, fun p q h => ?_⟩, ?_⟩
  · refine (N.isLocalDiffeomorph_val (c' p)).of_comp hc'.continuousAt ?_
    exact IsLocalDiffeomorphAt.comp _ _
      (((Diffeomorph.refl (𝓡 2) S2 ∞).isLocalDiffeomorph.prodMap hφd) p)
      (hreg (p.1, φ p.2) (.inl ⟨trivial, hφs _⟩))
  · obtain ⟨h1, h2⟩ := Prod.mk.inj (hc.injective (T.injective (congrArg Subtype.val h)))
    exact Prod.ext h1 (hφi h2)
  · rw [core, core, ← range_comp, ← range_comp]
    refine congrArg range (funext fun v => ?_)
    simp [c', φ]

/-- **Uniqueness of splitting spheres.** Two bicollared spheres of the three-sphere, each of which
separates the same two closed connected sets, are isotopic relative to a neighbourhood of these
sets. -/
theorem exists_isotopy_of_separates {c c' : S2 × ℝ → S3} (hc : IsOpenEmbedding c)
    (hc' : IsOpenEmbedding c') {K K' : Set S3} (hK : IsClosed K) (hK' : IsClosed K')
    (hKc : IsPreconnected K) (hKc' : IsPreconnected K') {x y : S3} (hx : x ∈ K) (hy : y ∈ K')
    (h₁ : Disjoint (K ∪ K') (core c)) (h₂ : Disjoint (K ∪ K') (core c'))
    (hs : Separates (core c) x y) (hs' : Separates (core c') x y) :
    ∃ (θ : S3 ≃ₜ S3) (V : Set S3), IsOpen V ∧ K ∪ K' ⊆ V ∧ Canon.IsIsotopicToIdRel V θ ∧
      θ '' core c = core c' := by
  let N : Opens S3 := ⟨(K ∪ K')ᶜ, (hK.union hK').isOpen_compl⟩
  have hN : (N : Set S3)ᶜ = K ∪ K' := compl_compl _
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  have hval : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (Subtype.val : N → S3) := N.isLocalDiffeomorph_val
  have hr : range (Subtype.val : N → S3) = (K ∪ K')ᶜ := Subtype.range_coe
  have hxι : x ∉ range (Subtype.val : N → S3) := hr ▸ fun h => h (.inl hx)
  have hyι : y ∉ range (Subtype.val : N → S3) := hr ▸ fun h => h (.inr hy)
  obtain ⟨T, V, cY, hV, hNV, hT, hcY, hTY⟩ := exists_smooth hc (N := N) fun z hz h =>
    disjoint_left.1 h₁ h hz
  obtain ⟨T', V', cX, hV', hNV', hT', hcX, hTX⟩ := exists_smooth hc' (N := N) fun z hz h =>
    disjoint_left.1 h₂ h hz
  rw [hN] at hNV hNV'
  have key := image_core_mem ((Canon.ManifoldOrientation.sphere 3).comap (Subtype.val : N → S3)
    (hval.contMDiff.of_le (by simp)) fun z => Canon.bijective_differential (hval z) (by simp))
    N.isOpenEmbedding' hxι hyι
    (𝒪 := {S | ∃ (θ : S3 ≃ₜ S3) (V : Set S3), IsOpen V ∧ K ∪ K' ⊆ V ∧
      Canon.IsIsotopicToIdRel V θ ∧ θ '' core c = S})
    (fun c₁ c₂ h1 h2 ⟨θ, W, hW, hKW, hθ, hθc⟩ hs1 hs2 hd => ?_) hcY ?_
    ⟨T, V, hV, hNV, hT, hTY.symm⟩ hcX ?_
  · obtain ⟨θ, W, hW, hKW, hθ, hθc⟩ := key
    refine ⟨θ.trans T'.symm, W ∩ V', hW.inter hV', subset_inter hKW hNV',
      (hθ.mono inter_subset_left).trans (hT'.symm.mono inter_subset_right), ?_⟩
    rw [show ⇑(θ.trans T'.symm) = T'.symm ∘ θ from rfl, image_comp, hθc, hTX, ← image_comp,
      Homeomorph.symm_comp_self, image_id]
  · have hoff : ∀ c : S2 × ℝ → N, Disjoint (K ∪ K') (core (Subtype.val ∘ c)) := fun c =>
      disjoint_left.2 <| by
        rintro _ hz ⟨v, rfl⟩
        exact (c (v, 0)).2 hz
    have hcore : ∀ c : S2 × ℝ → N, core (Subtype.val ∘ c) = Subtype.val '' core c := fun c =>
      range_comp Subtype.val fun v => c (v, 0)
    obtain ⟨θ', W', hW', hKW', hθ', hθc'⟩ := exists_isotopy_of_disjoint
      (N.isOpenEmbedding'.comp h1.isOpenEmbedding) (N.isOpenEmbedding'.comp h2.isOpenEmbedding)
      (by rw [hcore, hcore]; exact (disjoint_image_iff Subtype.val_injective).2 hd) hK hK' hKc hKc'
      hx hy (hoff c₁) (hoff c₂) (hcore c₁ ▸ hs1) (hcore c₂ ▸ hs2)
    rw [hcore, hcore] at hθc'
    refine ⟨θ.trans θ', W ∩ W', hW.inter hW', subset_inter hKW hKW',
      (hθ.mono inter_subset_left).trans (hθ'.mono inter_subset_right), ?_⟩
    rw [show ⇑(θ.trans θ') = θ' ∘ θ from rfl, image_comp, hθc, hθc']
  · rw [hTY]
    exact hs.image T (apply_eq_of_isIsotopicToIdRel hT (hNV (.inl hx)))
      (apply_eq_of_isIsotopicToIdRel hT (hNV (.inr hy)))
  · rw [hTX]
    exact hs'.image T' (apply_eq_of_isIsotopicToIdRel hT' (hNV' (.inl hx)))
      (apply_eq_of_isIsotopicToIdRel hT' (hNV' (.inr hy)))

end FurtherProofs.HaydenSundberg
