import Canon.Lemmas.Gauge.CylinderDecay.Fibre

/-!
# Linear maps and the triple product of the fibre

* `Gauge.CylinderDecay.tripleProduct`: the triple product of the images of the standard basis.
* `Gauge.CylinderDecay.inner_br_map`: a linear map multiplies the triple product by
  that of the images of the standard basis.
* `Gauge.CylinderDecay.isRot_of_isometry`: an isometry of the fibre with positive triple product
  is a rotation.
* `Gauge.CylinderDecay.IsRot.mul`: the product of rotations is a rotation.
-/

open scoped RealInnerProductSpace Topology
open Filter Set ContinuousLinearMap Metric

noncomputable section

namespace Gauge.CylinderDecay

/-- The triple product of the images of the standard basis. -/
def tripleProduct (L : Fib →L[ℝ] Fib) : ℝ :=
  ⟪br (L (EuclideanSpace.single 0 1)) (L (EuclideanSpace.single 1 1)),
    L (EuclideanSpace.single 2 1)⟫

/-- A linear map multiplies the triple product by that of the images of the standard basis. -/
theorem inner_br_map (L : Fib →L[ℝ] Fib) (u v w : Fib) :
    ⟪br (L u) (L v), L w⟫ = tripleProduct L * ⟪br u v, w⟫ := by
  have hx : ∀ z : Fib, L z = z 0 • L (EuclideanSpace.single 0 1) +
      z 1 • L (EuclideanSpace.single 1 1) + z 2 • L (EuclideanSpace.single 2 1) := by
    intro z
    rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
    congr 1
    ext k
    fin_cases k <;> simp
  rw [hx u, hx v, hx w, tripleProduct]
  generalize L (EuclideanSpace.single 0 1) = p
  generalize L (EuclideanSpace.single 1 1) = q
  generalize L (EuclideanSpace.single 2 1) = r
  simp [PiLp.inner_apply, br_apply_apply, Fin.sum_univ_three]
  ring

/-- An isometry of the fibre with positive triple product is a rotation. -/
theorem isRot_of_isometry {L : Fib →L[ℝ] Fib} (h : ∀ v w, ⟪L v, L w⟫ = ⟪v, w⟫)
    (hpos : 0 < tripleProduct L) : IsRot L := by
  have hinj : Function.Injective L := fun v w hvw => by
    have h0 : ⟪v - w, v - w⟫ = 0 := by rw [← h, map_sub, hvw, sub_self, inner_zero_left]
    exact sub_eq_zero.1 (inner_self_eq_zero.1 h0)
  have hsurj : Function.Surjective L :=
    LinearMap.surjective_of_injective (f := L.toLinearMap) hinj
  have hone : tripleProduct L = 1 := by
    obtain ⟨z, hz⟩ :=
      hsurj (br (L (EuclideanSpace.single 0 1)) (L (EuclideanSpace.single 1 1)))
    have hcomp : ∀ i : Fin 3, z i = ⟪br (L (EuclideanSpace.single 0 1))
        (L (EuclideanSpace.single 1 1)), L (EuclideanSpace.single i 1)⟫ := fun i => by
      rw [← hz, h]
      simp [EuclideanSpace.inner_single_right]
    have h0 : z 0 = 0 := by
      rw [hcomp, inner_br_map]
      simp [PiLp.inner_apply, br_apply_apply]
    have h1 : z 1 = 0 := by
      rw [hcomp, inner_br_map]
      simp [PiLp.inner_apply, br_apply_apply]
    have h2 : z 2 = tripleProduct L := hcomp 2
    have hsq : ⟪z, z⟫ = 1 := by
      have hgram : ∀ p q : Fib, ⟪br p q, br p q⟫ = ⟪p, p⟫ * ⟪q, q⟫ - ⟪p, q⟫ * ⟪p, q⟫ := by
        intro p q
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, br_apply_apply,
          Fin.sum_univ_three, zero_add, show (1 : Fin 3) + 1 = 2 from rfl,
          show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
          show (2 : Fin 3) + 2 = 1 from rfl]
        ring
      rw [← h, hz, hgram, h, h, h]
      simp [PiLp.inner_apply]
    have hsq' : tripleProduct L * tripleProduct L = 1 := by
      rw [← hsq, ← h2]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three, h0, h1]
      ring
    nlinarith
  refine ⟨h, fun v w => ext_inner_right ℝ fun u => ?_⟩
  obtain ⟨u, rfl⟩ := hsurj u
  rw [h, inner_br_map, hone, one_mul]

/-- The product of rotations is a rotation. -/
theorem IsRot.mul {R R' : Fib →L[ℝ] Fib} (h : IsRot R) (h' : IsRot R') : IsRot (R * R') :=
  h.comp h'

end Gauge.CylinderDecay

end
