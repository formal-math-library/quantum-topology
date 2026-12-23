/-
The holonomies along the loops of a strip of tori.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.SegmentCurvature
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.CoordinateMatrix
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.PathHolonomy
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.Square
import Canon.Lemmas.FurtherProofs.PropertyP.Strip.Basic

/-!
# Holonomies in a strip of tori

## Main results

* `FurtherProofs.PropertyP.TorusStrip.norm_anticommutator_le`: the holonomies along two loops.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Metric Manifold MeasureTheory FurtherProofs.PropertyP.Local

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]
  {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ} {A : Fin 4 → M → ℍ[ℝ]} {t r : ℝ}

namespace PathFamily

variable (γ : PathFamily e G)

/-- A form along the paths is its pull-back to the coordinates. -/
theorem along_eq_formPullback (he : IsLocalFrameOn I E ∞ e univ) {p : Fin 4 → ℝ} {s : ℝ}
    (hp : p + γ.path s ∈ γ.domain) : γ.along A (s, p) =
      formPullback he γ.coord A (p + γ.path s) (deriv γ.path s) :=
  ((formPullback_apply _).trans (Finset.sum_congr rfl fun j _ =>
    congrArg (· • A j _) (coeff_apply_eq_sum he (γ.mfderiv_coord hp) _ j))).symm

end PathFamily

namespace TorusStrip

variable (Φ : TorusStrip e G)

variable (he A) in
/-- A one-form in the coordinates of the strip. -/
def form : (Fin 4 → ℝ) → (Fin 4 → ℝ) →L[ℝ] ℍ[ℝ] :=
  formPullback he (extendTime Φ.coord) A

theorem isConnectionOn_form [BoundarylessManifold I M] (hA : IsConnection I q A) :
    IsConnectionOn (Φ.form he A) univ :=
  ⟨contDiffOn_formPullback isOpen_univ (contMDiff_extendTime Φ.contMDiffOn_coord).contMDiffOn
    fun i => (hA i).1, fun _ v _ => re_formPullback (fun i x => (hA i).2.1 x) v⟩

/-- A form along the loops. -/
theorem along_loops (m : Fin 3) (x : ℝ) (h2 : 2 ≤ t) (hr : r ≤ 1 / 8) {p : Fin 4 → ℝ}
    (hp : 1 < p 0) (s : ℝ) : (Φ.loops m x h2 hr).along A (s, p) =
      Φ.form he A (p + s • direction m) (direction m) := by
  have h : HasDerivAt (fun s : ℝ => s • direction m) ((1 : ℝ) • direction m) s :=
    (hasDerivAt_id s).smul_const _
  rw [one_smul] at h
  have h1 : (p + s • direction m) ∈ (Φ.loops m x h2 hr).domain := by
    show 1 < p 0 + s * direction m 0
    rwa [direction_apply_zero, mul_zero, add_zero]
  refine ((Φ.loops m x h2 hr).along_eq_formPullback he h1).trans ?_
  exact congrArg (Φ.form he A (p + s • direction m)) h.deriv

variable [BoundarylessManifold I M]

/-- **The holonomies along two loops** anticommute up to the integral of the curvature over a torus,
if the quaternions of the twist do. -/
theorem norm_anticommutator_le (ht : IsTwist e q) (hA : IsConnection I q A) {m m' : Fin 3}
    (hm : q (Φ.element m) * q (Φ.element m') = -(q (Φ.element m') * q (Φ.element m))) (x : ℝ)
    (h2 : 2 ≤ t) (hr : r ≤ 1 / 8) {p : Fin 4 → ℝ} (hp : 1 < p 0) :
    ‖(Φ.loops m x h2 hr).holonomy q A p * (Φ.loops m' x h2 hr).holonomy q A p +
        (Φ.loops m' x h2 hr).holonomy q A p * (Φ.loops m x h2 hr).holonomy q A p‖ ≤
      ∫ s in (0 : ℝ)..1, ∫ s' in (0 : ℝ)..1, ‖formCurvature (Φ.form he A)
        (p + s • direction m + s' • direction m') (direction m) (direction m')‖ := by
  set φ : ℝ × ℝ → Fin 4 → ℝ := fun z => p + z.1 • direction m + z.2 • direction m' with hφ
  have hφc : ContDiff ℝ ∞ φ := by fun_prop
  have hφd : ∀ z v, fderiv ℝ φ z v = v.1 • direction m + v.2 • direction m' := fun z v => by
    have h1 : HasFDerivAt φ ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (direction m) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (direction m')) z :=
      ((hasFDerivAt_fst.smul_const _).const_add p).add (hasFDerivAt_snd.smul_const _)
    exact DFunLike.congr_fun h1.fderiv v
  have hφ0 : ∀ z, 1 < φ z 0 := fun z => by simpa [hφ, direction_apply_zero] using hp
  have hF := contMDiff_extendTime Φ.contMDiffOn_coord
  have hform : ∀ z, formPullback he (extendTime Φ.coord ∘ φ) A z =
      (Φ.form he A (φ z)).comp (fderiv ℝ φ z) := fun z =>
    formPullback_comp (hF.mdifferentiableAt (by simp)) (hφc.differentiable (by simp) z)
  have hcoord : ∀ (m : Fin 3) (y : Fin 4 → ℝ), 1 < y 0 →
      extendTime Φ.coord (y + direction m) = Φ.element m • extendTime Φ.coord y := fun m y hy => by
    have h1 : (y + direction m) 0 = y 0 := by simp [direction_apply_zero]
    rw [extendTime_of_one_le hy.le, extendTime_of_one_le (hy.le.trans_eq h1.symm),
      Φ.coord_add_direction (one_pos.trans hy)]
  have h := norm_holonomy_mul_sub_le he ht ht.norm_eq_one hA (σ := extendTime Φ.coord ∘ φ)
    (hF.comp hφc.contMDiff) (g := Φ.element m) (h := Φ.element m') (fun s => ?_) (fun s => ?_)
    (ε := -1) (by rw [hm, neg_smul, one_smul])
  · have hstar : ∀ g, (q g)⁻¹ = star (q g) := fun g => (star_eq_inv_of_norm (ht.norm_eq_one g)).symm
    have e1 : ∀ s, formPullback he (extendTime Φ.coord ∘ φ) A (s, 0) (1, 0) =
        (Φ.loops m x h2 hr).along A (s, p) := fun s => by
      rw [hform, ContinuousLinearMap.comp_apply, hφd, Φ.along_loops (he := he) m x h2 hr hp]
      simp [hφ]
    have e2 : ∀ s, formPullback he (extendTime Φ.coord ∘ φ) A (0, s) (0, 1) =
        (Φ.loops m' x h2 hr).along A (s, p) := fun s => by
      rw [hform, ContinuousLinearMap.comp_apply, hφd, Φ.along_loops (he := he) m' x h2 hr hp]
      simp [hφ]
    have e3 : ∀ z, formCurvature (formPullback he (extendTime Φ.coord ∘ φ) A) z (1, 0) (0, 1) =
        formCurvature (Φ.form he A) (φ z) (direction m) (direction m') := fun z => by
      have h1 : ContDiff ℝ ∞ (Φ.form he A) :=
        contDiffOn_univ.1 (Φ.isConnectionOn_form hA).contDiffOn
      rw [formCurvature_comp (h1.differentiable (by simp) (φ z)) (hφc.contDiffAt.of_le (by decide))
        (Filter.Eventually.of_forall hform), hφd, hφd]
      simp
    simp only [e1, e2, e3, hstar, neg_smul, one_smul, sub_neg_eq_add] at h
    exact h
  · rw [Function.comp_apply, Function.comp_apply, ← hcoord m _ (hφ0 _)]
    congr 1
    simp only [hφ, one_smul, zero_smul, add_zero]
    exact add_right_comm _ _ _
  · rw [Function.comp_apply, Function.comp_apply, ← hcoord m' _ (hφ0 _)]
    congr 1
    simp only [hφ, one_smul, zero_smul, add_zero]

end TorusStrip

end FurtherProofs.PropertyP
