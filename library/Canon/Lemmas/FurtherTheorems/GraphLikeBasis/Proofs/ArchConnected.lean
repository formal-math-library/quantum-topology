/-
The parts of the cylinder beyond a banded point are connected.
-/
import Canon.Lemmas.Bordism.GluingConnected
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.Arch

/-!
# The growth of a planar handlebody is connected

## Main results

* `FurtherTheorems.GraphLikeBasis.Arch.connectedSpace`: the boundary of the larger handlebody and both
  parts of the cylinder are connected.
-/

open scoped Manifold ContDiff
open BordismB Set Function

noncomputable section

namespace FurtherTheorems.GraphLikeBasis.Arch

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {S E : ExtendedSurface} {o : Manifold.Orientation (𝓡 2) F}
  {P : WRT.BandedPoints S} {i : Fin P.count} {ρ : F → ℝ} {H : ExtendedBordismB E S}
  {κ : H.toBordismB.carrier → F × ℝ} (A : Arch o P i ρ κ)

/-- The denominator is not negative. -/
theorem den_nonneg (x : F) : 0 ≤ A.den x := by
  rcases eq_or_ne x (A.plane (3, 0)) with rfl | h
  · exact A.den_centre.ge
  · exact (A.den_pos x h).le

/-- The denominator is positive on the larger surface. -/
theorem den_pos_of_nonneg {x : F} (hx : 0 ≤ A.num x) : 0 < A.den x :=
  A.den_pos x fun h => not_lt.2 hx (h ▸ A.num_centre)

/-- The boundary of the larger handlebody is connected if the handlebody is. -/
theorem isConnected_sq_mul_eq [ConnectedSpace F]
    (hX : IsConnected {q : F × ℝ | q.2 ^ 2 * A.den q.1 ≤ A.num q.1}) :
    IsConnected {q : F × ℝ | q.2 ^ 2 * A.den q.1 = A.num q.1} := by
  have h₁ : IsConnected {x | 0 ≤ A.num x} := by
    have h := hX.image Prod.fst continuous_fst.continuousOn
    have h' : Prod.fst '' {q : F × ℝ | q.2 ^ 2 * A.den q.1 ≤ A.num q.1} = {x | 0 ≤ A.num x} := by
      ext x
      refine ⟨?_, fun hx => ⟨(x, 0), by simpa using hx, rfl⟩⟩
      rintro ⟨q, hq, rfl⟩
      exact (mul_nonneg (sq_nonneg _) (A.den_nonneg _)).trans hq
    rwa [h'] at h
  have h₂ : ContinuousOn (fun x => √(A.num x / A.den x)) {x | 0 ≤ A.num x} :=
    (A.contMDiff_num.continuous.continuousOn.div A.contMDiff_den.continuous.continuousOn
      fun x hx => (A.den_pos_of_nonneg hx).ne').sqrt
  obtain ⟨x, hx⟩ : ∃ x, A.num x = 0 :=
    mem_range_of_exists_le_of_exists_ge A.contMDiff_num.continuous ⟨_, A.num_centre.le⟩
      ⟨A.plane (3, 4), (A.num_pos (A.isRimChart.eq_zero 3).ge).le⟩
  have h₃ (ε : ℝ) : IsConnected ((fun x => (x, ε * √(A.num x / A.den x))) '' {x | 0 ≤ A.num x}) :=
    h₁.image _ (continuousOn_id.prodMk (continuousOn_const.mul h₂))
  have h₄ : {q : F × ℝ | q.2 ^ 2 * A.den q.1 = A.num q.1} =
      (fun x => (x, 1 * √(A.num x / A.den x))) '' {x | 0 ≤ A.num x} ∪
        (fun x => (x, -1 * √(A.num x / A.den x))) '' {x | 0 ≤ A.num x} := by
    refine subset_antisymm (fun q hq => ?_) ?_
    · have hq' : q.2 ^ 2 * A.den q.1 = A.num q.1 := hq
      have h₅ : 0 ≤ A.num q.1 := hq' ▸ mul_nonneg (sq_nonneg _) (A.den_nonneg _)
      have h₆ : √(A.num q.1 / A.den q.1) = |q.2| := by
        rw [← hq', mul_div_cancel_right₀ _ (A.den_pos_of_nonneg h₅).ne', Real.sqrt_sq_eq_abs]
      rcases abs_choice q.2 with h | h
      · exact Or.inl ⟨q.1, h₅, Prod.ext rfl (by simp [h₆, h])⟩
      · exact Or.inr ⟨q.1, h₅, Prod.ext rfl (by simp [h₆, h])⟩
    · have h₅ (ε : ℝ) (hε : ε ^ 2 = 1) : (fun x => (x, ε * √(A.num x / A.den x))) ''
          {x | 0 ≤ A.num x} ⊆ {q : F × ℝ | q.2 ^ 2 * A.den q.1 = A.num q.1} := by
        rintro _ ⟨x, hx, rfl⟩
        have h₆ := A.den_pos_of_nonneg hx
        show (ε * √(A.num x / A.den x)) ^ 2 * A.den x = A.num x
        rw [mul_pow, hε, one_mul, Real.sq_sqrt (div_nonneg hx h₆.le), div_mul_cancel₀ _ h₆.ne']
      exact union_subset (h₅ 1 (by norm_num)) (h₅ (-1) (by norm_num))
  rw [h₄]
  exact (h₃ 1).union ⟨(x, 0), ⟨x, hx.ge, by simp [hx]⟩, ⟨x, hx.ge, by simp [hx]⟩⟩ (h₃ (-1))

/-- The boundary of the larger handlebody in the thickened surface. -/
theorem range_outside_left (hr : range κ = {q | q.2 ^ 2 ≤ ρ q.1}) :
    range (fun y => A.outside (A.left (A.inner.toBordismB.outEnd y))) =
      {q | q.2 ^ 2 * A.den q.1 = A.num q.1} := by
  obtain ⟨-, -, ⟨-, h⟩, -⟩ := A.isGluing.1
  refine subset_antisymm ?_ fun q hq => ?_
  · rintro _ ⟨y, rfl⟩
    have h₁ := (h (A.inner.toBordismB.outEnd y) (A.outer.toBordismB.inEnd y)).2 ⟨y, rfl, rfl⟩
    exact le_antisymm (A.range_left.subset (mem_range_self _))
      (A.range_right.subset ⟨_, h₁.symm⟩)
  · have hq' : q.2 ^ 2 * A.den q.1 = A.num q.1 := hq
    rcases A.range_union.subset hq'.le with hk | ⟨_, ⟨w, rfl⟩, rfl⟩
    · exact ((A.sq_mul_lt q (hr.subset hk)).ne hq').elim
    · obtain ⟨w', hw'⟩ := A.range_right.symm.subset hq'.ge
      obtain ⟨y, rfl, -⟩ := (h w w').1 hw'.symm
      exact ⟨y, rfl⟩

/-- **The growth of a planar handlebody is connected.** The boundary of the larger handlebody and
both parts of the cylinder are connected if the larger handlebody is. -/
theorem connectedSpace [T2Space F] [ConnectedSpace F] [ConnectedSpace S.surface.carrier]
    (hr : range κ = {q | q.2 ^ 2 ≤ ρ q.1})
    (hX : IsConnected {q : F × ℝ | q.2 ^ 2 * A.den q.1 ≤ A.num q.1}) :
    ConnectedSpace A.surface.surface.carrier ∧ ConnectedSpace A.inner.toBordismB.carrier ∧
      ConnectedSpace A.outer.toBordismB.carrier := by
  have h₁ : Continuous fun y => A.outside (A.left (A.inner.toBordismB.outEnd y)) :=
    A.isOuterCylinder.contMDiff.continuous.comp
      (A.contMDiff_left.continuous.comp A.inner.toBordismB.outEnd.continuous)
  have h₂ : Injective fun y => A.outside (A.left (A.inner.toBordismB.outEnd y)) := fun _ _ h =>
    congrArg Prod.snd (A.inner.toBordismB.injective_outCollar
      (A.isGluing.1.2.1.1 (A.isOuterCylinder.injective h)))
  have h₃ : ConnectedSpace A.surface.surface.carrier := by
    have h := A.isConnected_sq_mul_eq hX
    rw [← A.range_outside_left hr, ← image_univ] at h
    have : PreconnectedSpace A.surface.surface.carrier :=
      ⟨(h₁.isClosedEmbedding h₂).isInducing.isPreconnected_image.1 h.2⟩
    exact ⟨h.1.of_image.to_type⟩
  have h₄ : ConnectedSpace (cylinder S.surface).carrier :=
    (cylinderDiffeomorph S.surface).toHomeomorph.symm.surjective.connectedSpace
      (cylinderDiffeomorph S.surface).toHomeomorph.symm.continuous
  have h₅ : IsGluing A.inner.toBordismB A.outer.toBordismB (cylinder S.surface) A.left A.right :=
    A.isGluing.1
  exact ⟨h₃, h₅.connectedSpace_left, h₅.connectedSpace_right⟩

end FurtherTheorems.GraphLikeBasis.Arch
