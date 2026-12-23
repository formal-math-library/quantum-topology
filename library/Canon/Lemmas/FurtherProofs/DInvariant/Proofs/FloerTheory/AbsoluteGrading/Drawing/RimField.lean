import Canon.Lemmas.FloerTheory.AbsoluteGrading.Drawing.RoundRim
import Canon.Lemmas.FloerAnalysis.Stab.CrossFunction
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Drawing.CutDrawing
import Mathlib.Algebra.Order.Star.Real

/-!
# Fields in the drawing of a side

The drawing of a side of a circle goes round its rim in the direction of its turns and keeps
orientations.  So a field that points to the left of the circle is carried to one that points out of
the disc of the left side and into that of the right side.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.hasDerivAt_comp_circle`: the velocity of a
  drawn circle.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.CutDrawing.exists_side_radial`: the radial
  component on either side.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.CutDrawing.exists_rim_speed`: it is
  clockwise on the rim.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.CutDrawing.exists_radial`: the radial
  component. -/

noncomputable section

open Set Filter Complex FloerAnalysis HeegaardFloer HeegaardFloer.CurveFamily

open scoped Manifold ContDiff Topology ComplexConjugate

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {n : ℕ} {z : S}
  {D : Set S} {a : Fin n → Circle → S} {σ : S → ℂ} {stem : Fin n → ℝ → S} {β : Fin n → ℝ}

/-- **The velocity of a drawn circle** is the derivative of the drawing on its velocity. -/
theorem hasDerivAt_comp_circle {c : Circle → S} (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun x : ℝ =>
    c (Circle.exp x)) {g : S → ℂ} (x : ℝ)
    (hg : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 g (c (Circle.exp x))) :
    HasDerivAt (fun y => g (c (Circle.exp y)))
      ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (c (Circle.exp x)) : ℂ →L[ℝ] ℂ) (velocity c (Circle.exp x)))
      x := by
  set χ := chartAt ℂ (c (Circle.exp x))
  have hh : DifferentiableAt ℝ (g ∘ χ.symm) (χ (c (Circle.exp x))) := by
    obtain ⟨-, e⟩ := contMDiffAt_iff.1 hg
    have e' : ContDiffAt ℝ 1 (g ∘ χ.symm) (χ (c (Circle.exp x))) := by
      simpa [χ, Function.comp_def, contDiffWithinAt_univ, chartAt_self_eq] using e
    exact e'.differentiableAt one_ne_zero
  have eD : fderiv ℝ (g ∘ χ.symm) (χ (c (Circle.exp x))) =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (c (Circle.exp x)) : ℂ →L[ℝ] ℂ) := by
    rw [(hg.mdifferentiableAt (by simp)).mfderiv]
    simp [χ, writtenInExtChartAt, Function.comp_def, chartAt_self_eq]
  refine ((hh.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_velocity hc x)).congr_of_eventuallyEq
    ?_).congr_deriv (congrArg (fun M : ℂ →L[ℝ] ℂ => M (velocity c (Circle.exp x))) eD)
  filter_upwards [hc.continuous.continuousAt.eventually_mem
    ((chartAt ℂ (c (Circle.exp x))).open_source.mem_nhds (mem_chart_source ℂ _))] with y hy
  simp [χ, (chartAt ℂ (c (Circle.exp x))).left_inv hy]

namespace CutDrawing

/-- A circle on the rim of a side moves in the direction of its turns. -/
theorem exists_side_speed (C : CutDrawing z D a σ stem β) (ha : IsCurveFamily a) {i : Fin n}
    {q : Fin (n * 2)} (hmem : ∀ u, a i u ∈ C.sideSet q)
    (hr : ∀ u, ‖C.sideMap q (a i u) - C.centre q‖ = C.radius q) {k : ℤ}
    (hk : loopTurns (fun u => C.sideMap q (a i u) - C.centre q) = k) (θ : ℝ) :
    ∃ ρ : ℝ, 0 < (k : ℝ) * ρ ∧
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (C.sideMap q) (a i (Circle.exp θ)) : ℂ →L[ℝ] ℂ)
          (velocity (a i) (Circle.exp θ)) =
        (ρ : ℂ) * I * (C.sideMap q (a i (Circle.exp θ)) - C.centre q) := by
  set ψ := C.sideMap q
  set P := C.centre q
  have hat : ∀ u, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 ψ (a i u) := fun u =>
    (C.sideMap_smooth _).contMDiffAt ((C.isOpen_sideSet _).mem_nhds (hmem u))
  have hderiv := fun x => (hasDerivAt_comp_circle (ha.contMDiff i) x (hat _)).deriv
  have hF : ContDiff ℝ 1 fun y => ψ (a i (Circle.exp y)) := by
    rw [← contMDiff_iff_contDiff]
    exact fun y => (hat (Circle.exp y)).comp y (ha.contMDiff i y)
  have hreg : ∀ x, deriv (fun y => ψ (a i (Circle.exp y))) x ≠ 0 := fun x e => by
    rw [hderiv x] at e
    have h := im_conj_map_mul_map
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ (a i (Circle.exp x)) : ℂ →L[ℝ] ℂ)
      (velocity (a i) (Circle.exp x)) (velocity (a i) (Circle.exp x) * I)
    erw [e] at h
    rw [map_zero, zero_mul, zero_im, ← mul_assoc, mul_comm (conj _), mul_conj,
      im_ofReal_mul, I_im, mul_one] at h
    exact (mul_ne_zero (C.sideMap_preserves _ _ (hmem _)).ne'
      (fun h0 => ha.velocity_ne_zero i (Circle.exp x) (normSq_eq_zero.1 h0))) h.symm
  have hpos := mul_im_pos_of_loopTurns (k := k) hF hr (C.radius_pos _) hreg hk θ
  have hre := re_deriv_div_eq_zero hF (fun x => hr _) θ
  set e := ψ (a i (Circle.exp θ)) - P
  have he : e ≠ 0 := fun h => by
    have := hr (Circle.exp θ)
    rw [show ψ (a i (Circle.exp θ)) - P = 0 from h, norm_zero] at this
    exact (C.radius_pos q).not_ge this.ge
  set X := deriv (fun y => ψ (a i (Circle.exp y))) θ with hX
  refine ⟨(X / e).im, hpos, ?_⟩
  rw [← hderiv θ, ← hX, show ((X / e).im : ℂ) * I = X / e from
    Complex.ext (by simpa using hre.symm) (by simp), div_mul_cancel₀ _ he]

/-- A field to one side of a circle that turns in the direction of `k` round a rim is drawn to the
corresponding side of it. -/
theorem exists_side_radial (C : CutDrawing z D a σ stem β) (ha : IsCurveFamily a) {i : Fin n}
    {q : Fin (n * 2)} (hmem : ∀ u, a i u ∈ C.sideSet q)
    (hr : ∀ u, ‖C.sideMap q (a i u) - C.centre q‖ = C.radius q) {k : ℤ}
    (hk : loopTurns (fun u => C.sideMap q (a i u) - C.centre q) = k) (t : Circle) {V : S → ℂ}
    {ς : ℝ} (hV : 0 < ς * (conj (velocity (a i) t) * V (a i t)).im) :
    ∃ w : ℂ, w = (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (C.sideMap q) (a i t) : ℂ →L[ℝ] ℂ) (V (a i t)) ∧
      (k : ℝ) * (ς * (conj (C.sideMap q (a i t) - C.centre q) * w).re) < 0 := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective t
  obtain ⟨ρ, hρ, hLv⟩ := C.exists_side_speed ha hmem hr hk θ
  set p := a i (Circle.exp θ)
  set L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (C.sideMap q) p
  set v := velocity (a i) (Circle.exp θ)
  set e := C.sideMap q p - C.centre q
  have hdet : 0 < L.det := C.sideMap_preserves _ p (hmem _)
  refine ⟨_, rfl, ?_⟩
  have h := im_conj_map_mul_map L v (V p)
  rw [show L v = (ρ : ℂ) * I * e from hLv, map_mul, map_mul, conj_ofReal, conj_I, mul_assoc,
    mul_assoc, im_ofReal_mul, neg_mul, neg_im, mul_neg, I_mul_im] at h
  have hς := mul_pos hdet hV
  rw [show L.det * (ς * (conj v * V p).im) = ς * (L.det * (conj v * V p).im) from mul_left_comm _ _
      _, ← h,
    show ς * -(ρ * (conj e * L (V p)).re) = -ρ * (ς * (conj e * L (V p)).re) by ring] at hς
  rcases mul_pos_iff.1 hρ with ⟨hk0, hρ0⟩ | ⟨hk0, hρ0⟩
  · exact mul_neg_of_pos_of_neg hk0 (neg_of_mul_pos_right hς (neg_neg_iff_pos.2 hρ0).le)
  · exact mul_neg_of_neg_of_pos hk0 (pos_of_mul_pos_right hς (neg_pos.2 hρ0).le)

/-- **The circle is drawn clockwise on the rim of its left side.** -/
theorem exists_rim_speed (C : CutDrawing z D a σ stem β) (ha : IsCurveFamily a) (i : Fin n)
    (θ : ℝ) :
    ∃ ρ : ℝ, ρ < 0 ∧
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (C.sideMap (sideA i)) (a i (Circle.exp θ)) : ℂ →L[ℝ] ℂ)
          (velocity (a i) (Circle.exp θ)) =
        (ρ : ℂ) * I * (C.sideMap (sideA i) (a i (Circle.exp θ)) - C.centre (sideA i)) := by
  obtain ⟨ρ, hρ, h⟩ := C.exists_side_speed ha
    (fun u => (C.range_subset i (mem_range_self u)).1)
    (fun u => (C.sideA_rim i _ (C.range_subset i (mem_range_self u)).1).2 (mem_range_self u))
    (C.turns_sideA i) θ
  exact ⟨ρ, by push_cast at hρ; linarith, h⟩

/-- **A field to one side of the circle** is drawn to the corresponding side of the rim. -/
theorem exists_radial (C : CutDrawing z D a σ stem β) (ha : IsCurveFamily a) (i : Fin n)
    (t : Circle) {V : S → ℂ} {ς : ℝ}
    (hV : 0 < ς * (conj (velocity (a i) t) * V (a i t)).im) :
    ∃ w : ℂ, w = (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (C.sideMap (sideA i)) (a i t) : ℂ →L[ℝ] ℂ) (V (a i t)) ∧
      0 < ς * (conj (C.sideMap (sideA i) (a i t) - C.centre (sideA i)) * w).re := by
  obtain ⟨w, hw, h⟩ := C.exists_side_radial ha
    (fun u => (C.range_subset i (mem_range_self u)).1)
    (fun u => (C.sideA_rim i _ (C.range_subset i (mem_range_self u)).1).2 (mem_range_self u))
    (C.turns_sideA i) t hV
  exact ⟨w, hw, by push_cast at h; linarith⟩

end CutDrawing

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

end
