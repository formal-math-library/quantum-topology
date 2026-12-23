/-
The lines of the standard bundles on the projective plane.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.Latitude
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Tautological

/-!
# The lines of the standard bundles

The tautological line bundle of a space of complex lines in `ℂ^m` is the bundle of the projections
onto the lines.  So the standard bundles on the projective plane are those of the tautological line.

## Main results

* `FurtherProofs.InstantonKnot.ProjectiveCover.isOfLine_line`: any space of lines.
* `FurtherProofs.InstantonKnot.isOfLine_planeCover`,
  `FurtherProofs.InstantonKnot.isOfLine_latitudeBundle`: the projective plane.
-/

open scoped Manifold ContDiff ComplexConjugate
open Set Manifold Kirby

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **The tautological line bundle** is that of the projections onto the lines. -/
theorem ProjectiveCover.isOfLine_line {m n : ℕ} {B : ProjectiveBasis ℂ (EuclideanSpace ℂ (Fin m)) n}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (C : ProjectiveCover B I M) (hE : Module.finrank ℝ E = n)
    {P : M → Matrix (Fin m) (Fin m) ℂ} (hP : ∀ x, ∃ k, x ∈ C.source k ∧
      ∀ a b, P x a b = C.lift k x B.point a * conj (C.lift k x B.point b)) :
    (C.line hE).toQuaternionBundle.IsOfLine P := by
  have h0 (x : M) := (C.toFrameCover hE).mem_source_first x
  refine ⟨fun _ => .refl ℝ _, fun x => C.lift ((C.toFrameCover hE).first x) x B.point,
    fun _ _ _ => rfl, fun x => ⟨?_, fun a b => ?_⟩, fun k => ?_, fun a k => ?_⟩
  · have h := (C.lift ((C.toFrameCover hE).first x) x).inner_map_map B.point B.point
    rw [B.inner_point_point, PiLp.inner_apply] at h
    exact h
  · obtain ⟨k, hk, h⟩ := hP x
    rw [h, lift_point_eq_change (h0 x) hk]
    simp only [PiLp.smul_apply, smul_eq_mul, map_mul]
    linear_combination C.lift ((C.toFrameCover hE).first x) x B.point a *
      conj (C.lift ((C.toFrameCover hE).first x) x B.point b) *
        conj_mul_circle (C.change ((C.toFrameCover hE).first x) k x)
  · refine (contMDiffOn_const (c := ofPair Complex.I 0)).congr fun x _ => ?_
    exact (lineTurn_ofPair _ _ _).trans (by rw [mul_zero])
  · have h1 (x : M) (hx : x ∈ C.source k) : (C.phase hE k x : ℂ) *
        conj (C.lift ((C.toFrameCover hE).first x) x B.point a) = conj (C.lift k x B.point a) := by
      rw [phase_of_mem hx, lift_point_eq_change hx (h0 x)]
      simp only [PiLp.smul_apply, smul_eq_mul, map_mul]
      linear_combination conj (C.lift k x B.point a) *
        conj_mul_circle (C.change k ((C.toFrameCover hE).first x) x)
    have h2 : ContDiff ℝ ∞ fun v : EuclideanSpace ℂ (Fin m) => ofPair 0 (conj (v a)) :=
      contDiff_ofPair.comp (contDiff_const.prodMk (Complex.conjCLE.contDiff.comp
        ((EuclideanSpace.proj a : _ →L[ℂ] ℂ).restrictScalars ℝ).contDiff))
    exact (h2.contMDiff.comp_contMDiffOn (C.contMDiffOn_lift k B.point)).congr fun x hx =>
      (lineTurn_ofPair _ _ _).trans (congrArg (ofPair 0) (h1 x hx))

/-- The lifts of the points of the plane give the projections onto the lines. -/
private theorem tautological_eq (x : ProjectivePlane) : ∃ i, x ∈ planeCover.source i ∧ ∀ a b,
    Circuit.tautological x a b = planeCover.lift i x planeBasis.point a *
      conj (planeCover.lift i x planeBasis.point b) := by
  obtain ⟨i, hi⟩ := ProjectivePlane.exists_mem_affine x
  obtain ⟨v, hv, rfl, h1, r, hr, h2⟩ := exists_norm_eq_one hi
  refine ⟨i, hi, fun a b => ?_⟩
  rw [lift_planeCover_point hv h1 hr h2]
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h1
  exact Circuit.pairing_mk hv h1 a b

/-- **The odd bundle** on the projective plane. -/
theorem isOfLine_planeCover :
    (planeCover.line (by simp)).toQuaternionBundle.IsOfLine Circuit.tautological :=
  planeCover.isOfLine_line _ tautological_eq

/-- It is also the bundle over the frames with the rotations of a line. -/
theorem isOfLine_latitudeBundle : latitudeBundle.IsOfLine Circuit.tautological :=
  latitudeCover.isOfLine_line _ fun x =>
    let ⟨i, hi, h⟩ := tautological_eq x
    ⟨some i, hi, h⟩

end FurtherProofs.InstantonKnot
