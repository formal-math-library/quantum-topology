/-
Operators with a formal adjoint on reducing subspaces, and the Fredholm property.
-/
import Canon.Lemmas.Analysis.LongNeck.EndFredholm

/-!
# Operators with a formal adjoint on reducing subspaces

An elliptic operator from `L²_1` to `L²` and its formal adjoint are given by bounded operators
`T : X → G` and `T' : Y → F` and by embeddings `j : X → F` and `j' : Y → G` in Hilbert spaces.
They are an adjoint pair if `⟪T x, j' y⟫ = ⟪j x, T' y⟫` and every weak solution is a solution.
Closed subspaces `S` and `S'` reduce `T` if it commutes with the orthogonal projections onto them,
as for the twisted functions of a symmetric manifold.  Then they reduce `T'`, and if both operators
satisfy elliptic estimates there up to compact operators, the restriction of `T` is Fredholm and its
cokernel is the kernel of the restriction of `T'`.

## Main definitions

* `FurtherProofs.PropertyP.IsAdjointPair`: adjoint pairs.
* `FurtherProofs.PropertyP.IsReducing`: reducing subspaces.

## Main results

* `FurtherProofs.PropertyP.IsAdjointPair.isReducing`: they reduce the formal adjoint.
* `FurtherProofs.PropertyP.IsAdjointPair.isFredholm`: the Fredholm property and the index.
-/

open scoped RealInnerProductSpace
open ContinuousLinearMap (IsFredholm)
open Module

noncomputable section

namespace FurtherProofs.PropertyP

variable {X Y F G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  {j : X →L[ℝ] F} {T : X →L[ℝ] G} {j' : Y →L[ℝ] G} {T' : Y →L[ℝ] F}

/-- The operators `T` and `T'` between Hilbert spaces, with domains embedded by `j` and `j'`, are
adjoint to each other, and every weak solution is a solution. -/
structure IsAdjointPair (j : X →L[ℝ] F) (T : X →L[ℝ] G) (j' : Y →L[ℝ] G) (T' : Y →L[ℝ] F) :
    Prop where
  injective : Function.Injective j
  injective' : Function.Injective j'
  inner_eq (x : X) (y : Y) : ⟪T x, j' y⟫ = ⟪j x, T' y⟫
  exists_eq (h : G) (k : F) : (∀ x, ⟪h, T x⟫ = ⟪k, j x⟫) → ∃ y, j' y = h ∧ T' y = k

/-- The subspaces `S` and `S'` reduce the operator `T`: the orthogonal projections onto them
preserve the domain and commute with `T`. -/
def IsReducing (j : X →L[ℝ] F) (T : X →L[ℝ] G) (S : Submodule ℝ F) (S' : Submodule ℝ G) : Prop :=
  ∀ x, ∃ x', j x' ∈ S ∧ j x - j x' ∈ Sᗮ ∧ T x' ∈ S' ∧ T x - T x' ∈ S'ᗮ

variable {S : Submodule ℝ F} {S' : Submodule ℝ G}

/-- The operator maps the one subspace to the other. -/
theorem IsReducing.map_mem (h : IsReducing j T S S') (hj : Function.Injective j) {x : X}
    (hx : j x ∈ S) : T x ∈ S' := by
  obtain ⟨x', h1, h2, h3, -⟩ := h x
  have h0 : j x - j x' = 0 :=
    inner_self_eq_zero.1 ((Submodule.mem_orthogonal S _).1 h2 _ (S.sub_mem hx h1))
  rwa [hj (sub_eq_zero.1 h0)]

namespace IsAdjointPair

variable (hT : IsAdjointPair j T j' T') (h : IsReducing j T S S')
include hT h

/-- **The subspaces reduce the formal adjoint.** -/
theorem isReducing [CompleteSpace S] [CompleteSpace S'] : IsReducing j' T' S' S := by
  intro y
  obtain ⟨y', h1, h2⟩ := hT.exists_eq (S'.starProjection (j' y)) (S.starProjection (T' y))
    fun x => by
      obtain ⟨x', a1, a2, a3, a4⟩ := h x
      calc ⟪S'.starProjection (j' y), T x⟫ = ⟪S'.starProjection (j' y), T x'⟫ := by
            rw [← sub_eq_zero, ← inner_sub_right]
            exact (Submodule.mem_orthogonal S' _).1 a4 _ (S'.starProjection_apply_mem _)
        _ = ⟪j' y, T x'⟫ := by
            rw [← sub_eq_zero, ← inner_sub_left, ← neg_eq_zero, ← inner_neg_left, neg_sub]
            exact (Submodule.mem_orthogonal' S' _).1 (S'.sub_starProjection_mem_orthogonal _) _ a3
        _ = ⟪T' y, j x'⟫ := by rw [real_inner_comm, hT.inner_eq, real_inner_comm]
        _ = ⟪S.starProjection (T' y), j x'⟫ := by
            rw [← sub_eq_zero, ← inner_sub_left]
            exact (Submodule.mem_orthogonal' S _).1 (S.sub_starProjection_mem_orthogonal _) _ a1
        _ = ⟪S.starProjection (T' y), j x⟫ := by
            rw [← sub_eq_zero, ← inner_sub_right, ← neg_eq_zero, ← inner_neg_right, neg_sub]
            exact (Submodule.mem_orthogonal S _).1 a2 _ (S.starProjection_apply_mem _)
  refine ⟨y', ?_, ?_, ?_, ?_⟩
  · rw [h1]
    exact S'.starProjection_apply_mem _
  · rw [h1]
    exact S'.sub_starProjection_mem_orthogonal _
  · rw [h2]
    exact S.starProjection_apply_mem _
  · rw [h2]
    exact S.sub_starProjection_mem_orthogonal _

variable [CompleteSpace X] [CompleteSpace Y]
  {𝒥 : Submodule ℝ X} (h𝒥 : ∀ x, x ∈ 𝒥 ↔ j x ∈ S) {𝒦 : Submodule ℝ Y}
  (h𝒦 : ∀ y, y ∈ 𝒦 ↔ j' y ∈ S')
  {D : ↥𝒥 →L[ℝ] ↥S'} (hD : ∀ x, (D x : G) = T x) {D' : ↥𝒦 →L[ℝ] ↥S} (hD' : ∀ y, (D' y : F) = T' y)
include h𝒥 h𝒦 hD hD'

omit [CompleteSpace X] [CompleteSpace Y] in
/-- The orthogonal complement of the range of the restriction is the kernel of the restricted
formal adjoint. -/
theorem mem_orthogonal_range (w : ↥S') :
    w ∈ (D.range : Submodule ℝ ↥S')ᗮ ↔ ∃ y ∈ D'.ker, j' y = w := by
  rw [Submodule.mem_orthogonal]
  constructor
  · intro hw
    obtain ⟨y, h1, h2⟩ := hT.exists_eq w 0 fun x => by
      obtain ⟨x', a1, -, a3, a4⟩ := h x
      have h3 : ⟪(w : G), T x - T x'⟫ = 0 := (Submodule.mem_orthogonal S' _).1 a4 _ w.2
      have h4 : ⟪((D ⟨x', (h𝒥 x').2 a1⟩ : ↥S') : G), w⟫ = 0 := hw _ ⟨_, rfl⟩
      rw [hD, real_inner_comm] at h4
      rw [inner_zero_left, ← sub_add_cancel (T x) (T x'), inner_add_right, h3, h4, add_zero]
    exact ⟨⟨y, (h𝒦 y).2 (h1 ▸ w.2)⟩, Subtype.ext ((hD' _).trans h2), h1⟩
  · rintro ⟨y, hy, hyw⟩ _ ⟨x, rfl⟩
    show ⟪((D x : ↥S') : G), w⟫ = 0
    rw [hD, ← hyw, hT.inner_eq, ← hD', show D' y = 0 from hy]
    exact inner_zero_right _

/-- **The restriction to reducing subspaces is Fredholm** if the operator and its formal adjoint
satisfy elliptic estimates there up to compact operators.  The index is the difference of the
dimensions of the two kernels. -/
theorem isFredholm [CompleteSpace F] [CompleteSpace G] (hS : IsClosed (S : Set F))
    (hS' : IsClosed (S' : Set G)) {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {κ : X →L[ℝ] Z} (hκ : IsCompactOperator κ) {C : ℝ} (hC : ∀ x ∈ 𝒥, ‖x‖ ≤ C * (‖T x‖ + ‖κ x‖))
    {Z' : Type*} [NormedAddCommGroup Z'] [NormedSpace ℝ Z'] {κ' : Y →L[ℝ] Z'}
    (hκ' : IsCompactOperator κ') {C' : ℝ} (hC' : ∀ y ∈ 𝒦, ‖y‖ ≤ C' * (‖T' y‖ + ‖κ' y‖)) :
    IsFredholm D ∧ D.toLinearMap.index = (finrank ℝ D.ker : ℤ) - finrank ℝ D'.ker := by
  have hcl : IsClosed (𝒥 : Set X) := by
    rw [show (𝒥 : Set X) = j ⁻¹' S from Set.ext h𝒥]
    exact hS.preimage j.continuous
  have hcl' : IsClosed (𝒦 : Set Y) := by
    rw [show (𝒦 : Set Y) = j' ⁻¹' S' from Set.ext h𝒦]
    exact hS'.preimage j'.continuous
  have : CompleteSpace ↥𝒥 := hcl.completeSpace_coe
  have : CompleteSpace ↥𝒦 := hcl'.completeSpace_coe
  have : CompleteSpace ↥S := hS.completeSpace_coe
  have : CompleteSpace ↥S' := hS'.completeSpace_coe
  obtain ⟨hker, hrange⟩ := FloerAnalysis.semiFredholm_of_norm_le D (κ ∘L 𝒥.subtypeL)
    (hκ.comp_clm 𝒥.subtypeL) (C := C) fun x => by
      have h1 := hC x x.2
      rw [← hD x] at h1
      exact h1
  obtain ⟨hker', -⟩ := FloerAnalysis.semiFredholm_of_norm_le D' (κ' ∘L 𝒦.subtypeL)
    (hκ'.comp_clm 𝒦.subtypeL) (C := C') fun y => by
      have h1 := hC' y y.2
      rw [← hD' y] at h1
      exact h1
  set i : ↥𝒦 →L[ℝ] ↥S' := (j' ∘L 𝒦.subtypeL).codRestrict S' fun y => (h𝒦 y).1 y.2
  have hi : Function.Injective i := fun y z hyz =>
    Subtype.ext (hT.injective' (congrArg Subtype.val hyz))
  refine LongNeck.isFredholm_of_orthogonal_range D D' i hi hker hrange hker' ?_
  ext w
  rw [hT.mem_orthogonal_range h h𝒥 h𝒦 hD hD', Submodule.mem_map]
  exact exists_congr fun y => and_congr_right fun _ =>
    ⟨fun h1 => Subtype.ext h1, fun h1 => congrArg Subtype.val h1⟩

end IsAdjointPair

end FurtherProofs.PropertyP
