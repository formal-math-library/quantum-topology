/-
Surgery on the great circle of the 3-sphere with a positive framing gives a lens space.
-/
import Canon.Kirby.Surgery
import Canon.Lemmas.Kirby.TraceManifold
import Canon.Lemmas.Kirby.TraceUnique
import Canon.Lemmas.Knot.SphereLinkingNumber
import Canon.Lemmas.Surgery.UnknotTwistedTube

/-!
# Surgery on the unknot gives the lens spaces `L(p, 1)`

Let `p ≥ 1`.  The boundary of the trace along the `p` times twisted tube of the great circle of
the 3-sphere is the result of the Dehn surgery on the great circle with coefficient `0/1` measured
in that tube, which is the filling of the solid torus `D² × S¹` along the curve `u ↦ (u, uᵖ)`,
the lens space `L(p, 1)`.  Since the boundary of the trace does not depend on the tube, every
manifold obtained by surgery on the great circle with framing `p` is homeomorphic to `L(p, 1)`.

* `Kirby.Trace.nonempty_homeomorph_lensSpace_surgeredSphere_tube`: the boundary of the trace along
  the `p` times twisted tube of the great circle is homeomorphic to `L(p, 1)`.
* `Kirby.IsSurgery.nonempty_homeomorph_lensSpace`: a result of surgery on the great circle with
  framing `p ≥ 1` is homeomorphic to `L(p, 1)`.
* `Kirby.IsSurgery.nonempty_homeomorph_lensSpace_natAbs`: a result of surgery on the great circle
  with a framing `f ≠ 0` of either sign is homeomorphic to `L(|f|, 1)`; for `f < 0` the filling
  curve is `u ↦ (u, u⁻ᵖ)`, `p = -f`, which gives `L(p, -1)`, and the conjugation of one coordinate
  of `ℂ²` identifies `L(p, -1)` with `L(p, 1)`.
-/

open scoped Manifold
open Metric Knot.SphereTube

namespace Kirby

/-- For `p ≥ 1`, the boundary of the trace along the `p` times twisted tube of the great circle
of the 3-sphere is homeomorphic to the lens space `L(p, 1)`. -/
theorem Trace.nonempty_homeomorph_lensSpace_surgeredSphere_tube (p : ℕ) (hp : 0 < p) :
    Nonempty (Manifold3.LensSpace p 1 ≃ₜ Trace.surgeredSphere (attachingMap (tube (p : ℤ)))) := by
  have h1 := (Surgery.Unknot.isDehnSurgery_tube_iff_isDehnFilling (p : ℤ) 0 1).1
    (Trace.isDehnSurgery_boundary_attachingMap (tube (p : ℤ)))
  rw [zero_add, mul_one] at h1
  exact (Surgery.Unknot.isDehnFilling_solidTorus_lensSpace_iff p hp 1 isCoprime_one_right).1 h1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M}

/-- **Surgery on the unknot with framing `p ≥ 1` gives the lens space `L(p, 1)`.**  Every manifold
obtained by surgery on the great circle of the 3-sphere with framing `p` is homeomorphic to the
lens space `L(p, 1)`, whatever the tube used for the surgery is. -/
theorem IsSurgery.nonempty_homeomorph_lensSpace {p : ℕ} (hp : 0 < p)
    (h : IsSurgery (⟨greatCircle, fun _ => (p : ℤ)⟩ :
      Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) M o) :
    Nonempty (Manifold3.LensSpace p 1 ≃ₜ M) := by
  obtain ⟨-, T, hT, e, -⟩ := h
  obtain ⟨e₁⟩ := Trace.nonempty_homeomorph_boundary_of_sphereLinkingNumber_eq T (tube (p : ℤ))
    fun i => by
      rw [hT i, Fin.fin_one_eq_zero i, sphereLinkingNumber_corePair_tube]
  obtain ⟨e₂⟩ := Trace.nonempty_homeomorph_lensSpace_surgeredSphere_tube p hp
  exact ⟨e₂.trans (e₁.symm.trans e.symm)⟩

/-- A filling of the solid torus `D² × S¹` along the curve `u ↦ (u, uᶠ)` of its boundary torus,
for an integer `f ≠ 0` of either sign, is homeomorphic to the lens space `L(|f|, 1)`. -/
theorem nonempty_homeomorph_lensSpace_of_isDehnFilling_solidTorus {W : Type*} [TopologicalSpace W]
    {f : ℤ} (hf : f ≠ 0)
    (h : Manifold3.IsDehnFilling (closedBall (0 : ℂ) 1 × Circle)
      (fun _ : Fin 1 => {x | ‖(x.1 : ℂ)‖ = 1})
      (fun _ u => (⟨((u ^ (1 : ℤ) : Circle) : ℂ),
        mem_closedBall_zero_iff.2 (u ^ (1 : ℤ)).norm_coe.le⟩, u ^ f)) W) :
    Nonempty (Manifold3.LensSpace f.natAbs 1 ≃ₜ W) := by
  obtain ⟨p, rfl | rfl⟩ := Int.eq_nat_or_neg f
  · have hp : 0 < p := Nat.pos_of_ne_zero fun h0 => hf (by rw [h0, Nat.cast_zero])
    rw [Int.natAbs_natCast]
    exact (Surgery.Unknot.isDehnFilling_solidTorus_lensSpace_iff p hp 1 isCoprime_one_right).1 h
  · have hp : 0 < p := Nat.pos_of_ne_zero fun h0 => hf (by rw [h0, Nat.cast_zero, neg_zero])
    rw [Int.natAbs_neg, Int.natAbs_natCast]
    have h2 := Surgery.Unknot.isDehnFilling_solidTorus_neg h
    rw [neg_neg] at h2
    obtain ⟨e₁⟩ := (Surgery.Unknot.isDehnFilling_solidTorus_lensSpace_iff p hp (-1)
      isCoprime_one_right.neg_right).1 h2
    obtain ⟨e₂, -⟩ := Manifold3.ComplexSphere.exists_homeomorph_of_modEq_neg
      (f := Manifold3.LensSpace.mk p 1) (g := Manifold3.LensSpace.mk p (-1))
      isQuotientMap_quotient_mk' isQuotientMap_quotient_mk' (Circle.exp_two_pi_div_pow_self p)
      (fun _ _ => Quotient.eq (r := Manifold3.lensSetoid p 1))
      (fun _ _ => Quotient.eq (r := Manifold3.lensSetoid p (-1))) (Int.ModEq.refl _)
    exact ⟨e₂.trans e₁⟩

/-- For an integer `f ≠ 0`, the boundary of the trace along the `f` times twisted tube of the
great circle of the 3-sphere is homeomorphic to the lens space `L(|f|, 1)`. -/
theorem Trace.nonempty_homeomorph_lensSpace_surgeredSphere_tube_of_ne_zero (f : ℤ) (hf : f ≠ 0) :
    Nonempty (Manifold3.LensSpace f.natAbs 1 ≃ₜ Trace.surgeredSphere (attachingMap (tube f))) := by
  have h1 := (Surgery.Unknot.isDehnSurgery_tube_iff_isDehnFilling f 0 1).1
    (Trace.isDehnSurgery_boundary_attachingMap (tube f))
  rw [zero_add, mul_one] at h1
  exact nonempty_homeomorph_lensSpace_of_isDehnFilling_solidTorus hf h1

/-- **Surgery on the unknot with a framing `f ≠ 0` gives the lens space `L(|f|, 1)`.**  Every
manifold obtained by surgery on the great circle of the 3-sphere with framing `f ≠ 0`, positive
or negative, is homeomorphic to the lens space `L(|f|, 1)`; the homeomorphism need not respect
orientations. -/
theorem IsSurgery.nonempty_homeomorph_lensSpace_natAbs {f : ℤ} (hf : f ≠ 0)
    (h : IsSurgery (⟨greatCircle, fun _ => f⟩ :
      Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) M o) :
    Nonempty (Manifold3.LensSpace f.natAbs 1 ≃ₜ M) := by
  obtain ⟨-, T, hT, e, -⟩ := h
  obtain ⟨e₁⟩ := Trace.nonempty_homeomorph_boundary_of_sphereLinkingNumber_eq T (tube f)
    fun i => by
      rw [hT i, Fin.fin_one_eq_zero i, sphereLinkingNumber_corePair_tube]
  obtain ⟨e₂⟩ := Trace.nonempty_homeomorph_lensSpace_surgeredSphere_tube_of_ne_zero f hf
  exact ⟨e₂.trans (e₁.symm.trans e.symm)⟩

end Kirby
