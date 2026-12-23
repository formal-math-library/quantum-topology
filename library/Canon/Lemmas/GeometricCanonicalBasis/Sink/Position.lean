import Canon.Lemmas.GeometricCanonicalBasis.AffineBundle
import Canon.Lemmas.GeometricCanonicalBasis.FlagSmooth
import Canon.Lemmas.GeometricCanonicalBasis.Sink.PositionStratum

/-!
# The scheme of flags at a sink

Let `i` be a sink of a graph. The part of the scheme of flags of type `w` over the representations
whose image at `i` has codimension `n` is the disjoint union of locally closed pieces, and each of
them is a bundle of affine spaces over an open part of the scheme of flags that begin with `n i`.

## Main results

* `exists_sink_pieces`: these pieces.
-/

universe u

open CategoryTheory AlgebraicGeometry Module Limits

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {I Ω : Type u} [Finite I] {out inn : Ω → I} {k : Type u} [Field k] {m : ℕ} {d : I → ℕ}
  {w : Fin m → I → ℕ} {i : I} {a : Fin m → ℕ} {T : Scheme.{u}}

/-- A submodule of a step of a flag is the whole step if their fibres have the same dimension. -/
theorem BundleFlag.step_le_of_fibreRank_le {n : ℕ} {μ : Fin m → ℕ} (V : BundleFlag n μ T) (t : T)
    {r : ℕ} {M : Submodule (T.presheaf.stalk t) (Fin n → T.presheaf.stalk t)} (hM : M ≤ V.step t r)
    (h : fibreRank (V.step t r) ≤ fibreRank M) : V.step t r ≤ M := by
  let φ := (T.residue t).hom
  have hφ : Function.Surjective φ := T.residue_surjective t
  have e := Submodule.eq_of_le_of_finrank_le (Submodule.span_mono (Set.image_mono hM)) h
  obtain ⟨b, hb⟩ := V.exists_basis_stalk t
  rw [V.step_eq_flagStep hb] at hM e ⊢
  refine le_of_forall_comp_eq φ b _ (fun v hv => ?_) hM
  suffices key : ∀ x ∈ Submodule.span (T.residueField t) ((T.residue t ∘ ·) ''
      (M : Set (Fin n → T.presheaf.stalk t))), ∃ u ∈ M, φ ∘ u = x from
    key _ (e.ge (Submodule.subset_span ⟨v, hv, rfl⟩))
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x h => exact h
  | zero => exact ⟨0, zero_mem _, funext fun _ => map_zero φ⟩
  | add x y _ _ hx hy =>
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨u', hu', rfl⟩ := hy
    exact ⟨u + u', add_mem hu hu', funext fun _ => map_add φ _ _⟩
  | smul c x _ hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨c, rfl⟩ := hφ c
    exact ⟨c • u, Submodule.smul_mem _ c hu, funext fun _ => map_mul φ _ _⟩

/-- Where the codimension of the image is as small as possible, the middle step of a stable flag
that begins with the sink is the image. -/
theorem isSinkFlag_of_notMem [Finite Ω] (hi : ∀ h, out h ≠ i)
    (g : T ⟶ flagScheme out inn k d (sinkType i a w))
    (hg : ∀ t, (g ≫ flagMap out inn k d (sinkType i a w)) t ∉
      sinkLocus out inn k d i (∑ r, a r + 1)) : IsSinkFlag i g := by
  have hM {j : I} (hj : j ≠ i) (t : T) : (flagPoint g j).step t m = ⊤ :=
    BundleFlag.step_eq_top _ t fun s hs => sinkType_castAdd_of_ne ⟨s.1, hs⟩ hj
  intro j t
  rcases eq_or_ne j i with rfl | hj
  · have h₁ := columnSpan_sinkMatrix_le (M := fun j => (flagPoint g j).step t m) (fun h v =>
      isStableFlag_flagPoint g t _ h v ((hM (hi h) t).ge trivial)) (fun j hj => hM hj t) j
    refine ((flagPoint g j).step_le_of_fibreRank_le t h₁ ?_).antisymm h₁
    have h₂ := (flagPoint g j).fibreRank_step t (min m m)
    have h₃ := hg t
    rw [sum_ite_castAdd, sum_ite_of_le _ le_rfl, min_self] at h₂
    simp only [sinkType_castAdd_self] at h₂
    rw [mem_sinkLocus_iff hi] at h₃
    omega
  · rw [hM hj, columnSpan_sinkMatrix_of_ne hj]

/-- The flags with given sums and intersections are in a fixed position. -/
theorem IsPositionPair.mem_positionSet (ha : ∀ r, a r ≤ w r i) {f : T ⟶ flagScheme out inn k d w}
    {g : T ⟶ flagScheme out inn k d (sinkType i a w)} (h : IsPositionPair i f g) (t : T) :
    f t ∈ positionSet i a := by
  intro r
  have := (h.inPosition i).joinRank_add (fun r => sinkType_add ha r i)
    (X := sinkMatrix i (f ≫ flagMap out inn k d w) i) (t := t)
    (by rw [h.isSinkFlag, h.comp_flagMap]) r
  simp only [sinkType_castAdd_self] at this
  rw [flagRank_apply]
  exact this

/-- The sums and intersections of the flags in a fixed position are flags. -/
theorem exists_isPositionPair_of_mem [Finite Ω] [IsReduced T] (ha : ∀ r, a r ≤ w r i)
    (f : T ⟶ flagScheme out inn k d w) (hf : ∀ t, f t ∈ positionSet i a) :
    ∃ g : T ⟶ flagScheme out inn k d (sinkType i a w), IsPositionPair i f g := by
  refine exists_isPositionPair (sinkType_add ha) f fun j t r => ?_
  rcases eq_or_ne j i with rfl | hj
  · simp only [sinkType_castAdd_self]
    rw [← flagRank_apply]
    exact hf t r
  · have h := (flagPoint f j).fibreRank_step t 0
    rw [BundleFlag.step_eq_top _ t fun s hs => absurd hs s.1.not_lt_zero] at h
    simp only [Nat.not_lt_zero, if_false, Finset.sum_const_zero, add_zero] at h
    simp only [sinkType_castAdd_of_ne _ hj, ite_self, Finset.sum_const_zero, add_zero]
    rw [BundleFlag.joinRank, columnSpan_sinkMatrix_of_ne hj, sup_top_eq, h]

variable (out inn k d w) in
/-- The scheme of flags is reduced. -/
theorem isReduced_flagScheme : IsReduced (flagScheme out inn k d w) := by
  choose f hf ht _ using exists_affineSpace_flagScheme out inn k d w
  let 𝒰 : (flagScheme out inn k d w).OpenCover := .mkOfCovers (flagScheme out inn k d w)
    (fun _ => 𝔸(ChartIndex out inn w; Spec (.of k))) f (fun t => ⟨t, ht t⟩) hf
  have (t : 𝒰.I₀) : IsReduced (𝒰.X t) :=
    inferInstanceAs (IsReduced 𝔸(ChartIndex out inn w; Spec (.of k)))
  exact IsReduced.of_openCover _ 𝒰

/-- The flags in a fixed position to the image of the representation at a sink form a bundle of
affine spaces over an open part of the scheme of flags that begin with the sink. -/
theorem exists_isAffineBundle_position [Finite Ω] (hi : ∀ h, out h ≠ i) (ha : ∀ r, a r ≤ w r i)
    {n : ℕ} (hn : ∑ r, a r = n) :
    ∃ (C : Scheme.{u}) (u : C ⟶ flagScheme out inn k d w)
      (g : C ⟶ (flagMap out inn k d (sinkType i a w) ⁻¹ᵁ
        (sinkLocus out inn k d i (n + 1)).compl).toScheme),
      IsReduced C ∧ IsImmersion u ∧ Set.range u = positionSet i a ∧ (∃ e, IsAffineBundle g e) ∧
        g ≫ (flagMap out inn k d (sinkType i a w) ⁻¹ᵁ (sinkLocus out inn k d i (n + 1)).compl).ι ≫
          flagMap out inn k d (sinkType i a w) = u ≫ flagMap out inn k d w := by
  subst hn
  obtain ⟨C, u, hC, hu, hr, lift⟩ := exists_isImmersion_range_eq
    (isLocallyClosed_positionSet (out := out) (inn := inn) (k := k) (d := d) (w := w) (i := i)
      (a := a))
  have hmem (c : C) : u c ∈ positionSet i a := hr ▸ ⟨c, rfl⟩
  obtain ⟨g₀, hg₀⟩ := exists_isPositionPair_of_mem ha u hmem
  let v := sinkType i a w
  let Y := flagMap out inn k d v ⁻¹ᵁ (sinkLocus out inn k d i (∑ r, a r + 1)).compl
  have hY : Set.range g₀ ⊆ Set.range Y.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨c, rfl⟩
    change (g₀ ≫ flagMap out inn k d v) c ∉ sinkLocus out inn k d i (∑ r, a r + 1)
    rw [← hg₀.comp_flagMap]
    exact fun h => absurd ((flagMap_mem_sinkLocus_iff hi (hmem c)).1 h) (Nat.not_succ_le_self _)
  let g := IsOpenImmersion.lift Y.ι g₀ hY
  have hg : g ≫ Y.ι = g₀ := IsOpenImmersion.lift_fac Y.ι g₀ hY
  refine ⟨C, u, g, hC, hu, hr, ⟨Nat.card (PositionCoord v), fun y => ?_⟩, ?_⟩
  · have hYs : IsSinkFlag i Y.ι := isSinkFlag_of_notMem hi Y.ι fun y => y.2
    obtain ⟨U, hy, f, hf, huniv⟩ := exists_affineSpace_isPositionPair (sinkType_add ha) hi hYs y
    have := isReduced_flagScheme out inn k d v
    have : IsReduced 𝔸(PositionCoord v; U) := inferInstance
    obtain ⟨f', hf'⟩ := lift f (hf.mem_positionSet ha)
    have sq : f' ≫ g = (𝔸(PositionCoord v; U) ↘ U) ≫ U.ι := by
      rw [← cancel_mono Y.ι, Category.assoc, Category.assoc, hg]
      exact IsPositionPair.eq (sinkType_add ha) (hg₀.comp f') (hf' ▸ hf)
    refine ⟨U, hy, PositionCoord v, inferInstance, f', rfl, ⟨sq⟩, ⟨PullbackCone.isLimitAux' _
      fun s => Classical.choice ?_⟩⟩
    have hs : s.fst ≫ g₀ = s.snd ≫ U.ι ≫ Y.ι := by
      rw [← hg, ← Category.assoc, s.condition, Category.assoc]
    obtain ⟨t, ⟨h₁, h₂⟩, h₃⟩ := huniv (s.fst ≫ u) s.snd (hs ▸ hg₀.comp s.fst)
    rw [← hf', ← Category.assoc, cancel_mono] at h₁
    exact ⟨t, h₁, h₂, fun {t'} h h' => h₃ t' ⟨(congrArg (t' ≫ ·) hf'.symm).trans
      ((Category.assoc t' f' u).symm.trans (congrArg (· ≫ u) h)), h'⟩⟩
  · rw [← Category.assoc, hg, hg₀.comp_flagMap]

variable (w) in
/-- Let `i` be a sink. The part of the scheme of flags of type `w` over the representations whose
image at `i` has codimension `n` is the disjoint union of finitely many reduced locally closed
subschemes `C j`. Each of them is a bundle of affine spaces over the scheme of flags of a type that
begins with `n i`, and the subschemes can be numbered such that the first ones form a closed
subset, together with the part where the codimension is larger. -/
theorem exists_sink_pieces [Finite Ω] (hi : ∀ h, out h ≠ i) (n : ℕ) :
    let U := (sinkLocus out inn k d i (n + 1)).compl
    ∃ (N : ℕ) (C : Fin N → Scheme.{u}) (u : ∀ j, C j ⟶ flagScheme out inn k d w)
      (a : Fin N → Fin m → ℕ)
      (g : ∀ j, C j ⟶ (flagMap out inn k d (sinkType i (a j) w) ⁻¹ᵁ U).toScheme),
      (∀ j, IsReduced (C j)) ∧ (∀ j, IsImmersion (u j)) ∧ (∀ j, ∃ e, IsAffineBundle (g j) e) ∧
      (∀ j, g j ≫ (flagMap out inn k d (sinkType i (a j) w) ⁻¹ᵁ U).ι ≫ flagMap out inn k d _ =
        u j ≫ flagMap out inn k d w) ∧
      (∀ j, ∑ r, a j r = n) ∧ (∀ j r, a j r ≤ w r i) ∧
      (Pairwise fun j j' => Disjoint (Set.range (u j)) (Set.range (u j'))) ∧
      ⋃ j, Set.range (u j) = flagMap out inn k d w ⁻¹'
        (sinkLocus out inn k d i n \ sinkLocus out inn k d i (n + 1)) ∧
      ∀ n' : ℕ, IsClosed (flagMap out inn k d w ⁻¹' sinkLocus out inn k d i (n + 1) ∪
        {z | ∃ j : Fin N, j < n' ∧ z ∈ Set.range (u j)}) := by
  intro U
  obtain ⟨N, e, he⟩ := exists_positionSet_enumeration (inn := inn) (k := k) (d := d) (w := w) hi n
  choose C u g hC hu hr hg hgu using fun j => exists_isAffineBundle_position (inn := inn) (k := k)
    (d := d) hi (e j).2.1 (e j).2.2
  refine ⟨N, C, u, fun j => (e j).1, g, hC, hu, hg, hgu, fun j => (e j).2.2, fun j => (e j).2.1,
    fun j j' h => ?_, Set.ext fun y => ?_, fun n' => ?_⟩
  · simp only [hr]
    exact Set.disjoint_left.2 fun y hy hy' =>
      h (e.injective (Subtype.ext (eq_of_mem_positionSet hy hy')))
  · simp only [hr, Set.mem_iUnion]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨(flagMap_mem_sinkLocus_iff hi hj).2 (e j).2.2.ge, fun h =>
        ((flagMap_mem_sinkLocus_iff hi hj).1 h).not_gt (Nat.lt_succ_of_le (e j).2.2.le)⟩
    · rintro ⟨h, h'⟩
      obtain ⟨a, ha, hy⟩ := exists_mem_positionSet (i := i) y
      have h₁ := (flagMap_mem_sinkLocus_iff hi hy).1 h
      have h₂ := mt (flagMap_mem_sinkLocus_iff hi hy).2 h'
      exact ⟨e.symm ⟨a, ha, by omega⟩, by rwa [e.apply_symm_apply]⟩
  · simp only [hr]
    exact he n'

end ComparisonTheorems.GeometricCanonicalBasis
