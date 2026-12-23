/-
Tubes from curves in the middle of a slab.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.TubesExist

/-!
# Tubes from curves in the middle of a slab

A chart shows space over a plane.  Columns to a circle over the plane also are columns for the chart
of a thin slab around the plane.

## Main result

* `FurtherProofs.SingularCube.LinkGroups.HasTubes.exists_planeTubes_of_slab`
-/

open Set Filter Function Manifold Metric
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.SingularCube

/-- A column in a part of another manifold. -/
theorem IsColumn.image {Y Y' : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [TopologicalSpace Y']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] {U K : Set Y} {κ l : ℂ × ℝ → Y} {V S : Set ℂ}
    (h : IsColumn U K κ V S l) {Ψ : Y → Y'}
    (hΨ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ Ψ) (hi : Injective Ψ) :
    IsColumn (Ψ '' U) (Ψ '' K) (Ψ ∘ κ) V S (Ψ ∘ l) where
  isLocalDiffeomorph p := (h.isLocalDiffeomorph p).comp _ _ (hΨ _)
  injective := hi.comp h.injective
  disjoint := range_comp Ψ l ▸ (disjoint_image_iff hi).2 h.disjoint
  mem_iff p := hi.mem_set_image.trans (h.mem_iff p)
  exists_eq := h.exists_eq.imp fun _ he => ⟨he.1, he.2.1, fun z => congrArg Ψ (he.2.2 z)⟩
  eq_zero hp := h.eq_zero (hi hp)

/-- The space over a plane does not touch the space under it. -/
theorem disjoint_closure_image {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {κ : ℂ × ℝ → Y}
    (hκ : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ κ) (hκi : Injective κ) :
    Disjoint (κ '' {p | 0 < p.2}) (closure (κ '' {p | p.2 ≤ 0})) :=
  ((disjoint_image_iff hκi).2 (disjoint_left.2 fun _ h h' => not_le_of_gt h h')).closure_right
    (hκ.isOpenMap _ (isOpen_lt continuous_const continuous_snd))

/-- **Columns over the middle of a slab give tubes**, if tubes to the circle `c` act. -/
theorem LinkGroups.HasTubes.exists_planeTubes_of_slab {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [T2Space Y] {U L₀ K c A : Set Y}
    {T : LinkGroups U L₀} {part : ∀ L, ZMod 4 → AddSubgroup (T.Group L)} (hT : T.HasTubes part c)
    {κ κ' : ℂ × ℝ → Y} (hκ : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ κ) (hκi : Injective κ)
    (hcκ : Disjoint c (closure (κ '' {p | p.2 ≤ 0}))) {ε : ℝ} (hε : 0 < ε) (hκ' : IsChartOff U κ')
    (hκκ' : ∀ p, κ' p = κ (p.1, ε * Real.arctan p.2)) (hK : IsLink U L₀ K)
    (hKκ : Disjoint K (range κ')) (hcK : c ⊆ K) (hKA : K ⊆ c ∪ A) (hUA : U ⊆ A) {X : Type*}
    {V S : X → Set ℂ} {l : X → ℂ × ℝ → Y} (hl : ∀ x, IsColumn A c κ (V x) (S x) (l x))
    (hd : Pairwise fun x y => Disjoint (range (l x)) (range (l y)))
    (hlκ : ∀ x p, ∃ v u, l x p = κ (v, u) ∧ (0 < u ↔ 0 < p.2) ∧
      (p.2 ≤ 0 → -(ε * (Real.pi / 4)) < u ∧ l x (p.1, 0) = κ (v, 0)))
    {o : ℂ → ℝ} (ho : ∀ᶠ z in cocompact ℂ, o z ≠ 0)
    (hS : ∀ x, ∃ f, IsPicture o f ∧ f ⁻¹' {0} ∩ V x = S x)
    (hN : ∀ {o f : ℂ → ℝ}, (∀ᶠ z in cocompact ℂ, o z ≠ 0) → IsPicture o f →
      Nonempty (T.Group (planeLink κ' K (f ⁻¹' {0})) ≃+
        (({C // IsCircleOf (f ⁻¹' {0}) C} → Bool) → ℤ))) :
    ∃ 𝒯 : PlaneTubes T part K κ' V S, 𝒯.column = l := by
  have hκ0 (z : ℂ) : κ' (z, 0) = κ (z, 0) := by rw [hκκ', Real.arctan_zero, mul_zero]
  have hlK (x) (p) : l x p ∈ K ↔ l x p ∈ c :=
    ⟨fun h => (hKA h).resolve_right fun h => (hl x).disjoint.le_bot ⟨mem_range_self p, h⟩,
      fun h => hcK h⟩
  have h0 := disjoint_closure_image hκ hκi
  refine hT.exists_planeTubes hκ' hK hKκ hcK (W := (closure (κ '' {p | p.2 ≤ 0}))ᶜ) (fun x =>
    { isLocalDiffeomorph := (hl x).isLocalDiffeomorph
      injective := (hl x).injective
      disjoint := (hl x).disjoint.mono_right hUA
      mem_iff := fun p => (hlK x p).trans ((hl x).mem_iff p)
      exists_eq := ?_
      eq_zero := fun h => (hl x).eq_zero (h.trans (hκ0 _)) }) (fun x p => (hlK x p).1) hd
    isClosed_closure.isOpen_compl (subset_compl_iff_disjoint_right.2 hcκ)
    (fun p h => not_le.1 fun h' => h (subset_closure ⟨_, ?_, (hκκ' p).symm⟩)) (fun x p h => ?_)
    (fun x p h => ?_) ho hS hN
  · obtain ⟨e, h1, h2, h3⟩ := (hl x).exists_eq
    exact ⟨e, h1, h2, fun z => (h3 z).trans (hκ0 _).symm⟩
  · exact mul_nonpos_of_nonneg_of_nonpos hε.le (Real.arctan_le_zero.2 h')
  · obtain ⟨v, u, h1, h2, -⟩ := hlκ x p
    exact h1 ▸ fun h' => h0.le_bot ⟨mem_image_of_mem κ (h2.2 h), h'⟩
  · obtain ⟨v, u, h1, h2, h3⟩ := hlκ x p
    obtain ⟨h3, h4⟩ := h3 h
    have h5 : -(Real.pi / 4) < u / ε := by
      rw [lt_div_iff₀ hε]
      linarith
    have h6 : u / ε ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (not_lt.1 fun h' => h.not_gt (h2.1 h')) hε.le
    have h7 : Real.arctan (Real.tan (u / ε)) = u / ε :=
      Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    refine ⟨v, Real.tan (u / ε), ?_, ?_, h4.trans (hκ0 v).symm⟩
    · rwa [gt_iff_lt, ← Real.arctan_strictMono.lt_iff_lt, h7, Real.arctan_neg, Real.arctan_one]
    · rw [h1, hκκ', h7, mul_div_cancel₀ _ hε.ne']

end FurtherProofs.SingularCube
