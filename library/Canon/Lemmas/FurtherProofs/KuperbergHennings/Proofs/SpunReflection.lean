/-
The symmetry of a spun planar domain which exchanges its two handlebodies.
-/
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.BookFrame
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.FanReflection
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.PoleChart
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.SpunCircles
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.TurnedFan

/-!
# The symmetry of a spun planar domain

Let a planar domain be symmetric about the first axis.  Then the reflection of both planes of
`ℝ² × ℝ²` in the first axis is a diffeomorphism of the spun domain which exchanges its two
handlebodies and preserves the orientation.  It carries the frame field to its half turn, and so the
fans of the upper handlebody to fans of the lower one.

## Main definitions

* `FurtherProofs.KuperbergHennings.spunConj h hf`: the diffeomorphism.

## Main results

* `FurtherProofs.KuperbergHennings.exists_lower_fan`: the fans of the lower handlebody.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold.SpunDomain Kuperberg Kuperberg.IsPresentedFraming

noncomputable section

namespace FurtherProofs.KuperbergHennings

/-- The reflection of the plane in the first axis. -/
def planeConj : Plane ≃ₗᵢ[ℝ] Plane :=
  LinearIsometryEquiv.piLpCongrRight 2 ![.refl ℝ ℝ, .neg ℝ]

@[simp] theorem planeConj_apply_zero (p : Plane) : planeConj p 0 = p 0 := rfl

@[simp] theorem planeConj_apply_one (p : Plane) : planeConj p 1 = -p 1 := rfl

@[simp] theorem planeConj_planeConj (p : Plane) : planeConj (planeConj p) = p := by
  ext i
  fin_cases i <;> simp

/-- The reflection of both planes of `ℝ² × ℝ²`. -/
def ambientConj : Ambient →L[ℝ] Ambient :=
  (planeConj.toContinuousLinearEquiv : Plane →L[ℝ] Plane).prodMap
    (planeConj.toContinuousLinearEquiv : Plane →L[ℝ] Plane)

theorem ambientConj_apply (q : Ambient) : ambientConj q = (planeConj q.1, planeConj q.2) := rfl

variable {f : Plane → ℝ} (h : IsDefining f) (hf : ∀ p, f (planeConj p) = f p)

include hf in
theorem spinFun_ambientConj (q : Ambient) : spinFun f (ambientConj q) = spinFun f q := by
  rw [ambientConj_apply, spinFun, spinFun, hf, planeConj.norm_map]

/-- The symmetry of the spun domain. -/
def spunConj : h.Carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ h.Carrier :=
  have hsm : ContMDiff (𝓡 3) (𝓡 3) ∞ fun x : h.Carrier =>
      h.point (ambientConj (h.val x)) ((spinFun_ambientConj hf _).trans (h.spinFun_val x)) :=
    h.contMDiff_of_comp_val (ambientConj.contMDiff.comp h.contMDiff_val)
  have hinv : Function.Involutive fun x : h.Carrier =>
      h.point (ambientConj (h.val x)) ((spinFun_ambientConj hf _).trans (h.spinFun_val x)) :=
    fun x => h.val_injective (by simp [ambientConj_apply])
  { toEquiv := hinv.toPerm
    contMDiff_toFun := hsm
    contMDiff_invFun := hsm }

theorem val_spunConj (x : h.Carrier) : h.val (spunConj h hf x) = ambientConj (h.val x) := rfl

theorem spunConj_spunConj (x : h.Carrier) : spunConj h hf (spunConj h hf x) = x :=
  h.val_injective (by simp [val_spunConj, ambientConj_apply])

/-- The symmetry reverses the last coordinate. -/
theorem height_spunConj (x : h.Carrier) : height h (spunConj h hf x) = -height h x := rfl

/-- The differential of the symmetry. -/
theorem valDeriv_mfderiv_spunConj (x : h.Carrier) (w : TangentSpace (𝓡 3) x) :
    valDeriv h (spunConj h hf x) (mfderiv (𝓡 3) (𝓡 3) (spunConj h hf) x w) =
      ambientConj (valDeriv h x w) := by
  have h1 := mfderiv_comp (f := spunConj h hf) x (h.contMDiff_val.mdifferentiableAt (by simp))
    ((spunConj h hf).contMDiff.mdifferentiableAt (by simp))
  have h2 := mfderiv_comp x (ambientConj.mdifferentiableAt (x := h.val x))
    (h.contMDiff_val.mdifferentiableAt (by simp))
  rw [ambientConj.mfderiv_eq] at h2
  exact congrArg (fun T : TangentSpace (𝓡 3) x →L[ℝ] Ambient => T w) (h1.symm.trans h2)

include hf in
theorem halfGrad_planeConj (p : Plane) : halfGrad f (planeConj p) 0 = halfGrad f p 0 ∧
    halfGrad f (planeConj p) 1 = -halfGrad f p 1 := by
  have h1 : ∀ v, fderiv ℝ f (planeConj p) (planeConj v) = fderiv ℝ f p v := fun v => by
    have h2 := planeConj.toContinuousLinearEquiv.comp_right_fderiv (f := f) (x := p)
    have h3 : f ∘ planeConj.toContinuousLinearEquiv = f := funext hf
    rw [h3] at h2
    exact congrArg (fun L : Plane →L[ℝ] ℝ => L v) h2.symm
  have e0 : planeConj (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 (1 : ℝ) := by
    ext i
    fin_cases i <;> simp
  have e1 : planeConj (EuclideanSpace.single 1 1) = -EuclideanSpace.single 1 (1 : ℝ) := by
    ext i
    fin_cases i <;> simp
  have h2 := h1 (EuclideanSpace.single 0 1)
  have h3 := h1 (EuclideanSpace.single 1 1)
  rw [e0] at h2
  rw [e1, map_neg] at h3
  exact ⟨by rw [halfGrad, h2, halfGrad], by rw [halfGrad, halfGrad, ← h3]; ring⟩

/-- The symmetry carries the frame field to its half turn. -/
theorem spunFrame_spunConj (x : h.Carrier) (a : Space) : spunFrame h (spunConj h hf x) a =
    mfderiv (𝓡 3) (𝓡 3) (spunConj h hf) x (spunFrame h x (halfTurn a)) := by
  refine injective_valDeriv h _ ?_
  rw [valDeriv_spunFrame, valDeriv_mfderiv_spunConj, valDeriv_spunFrame, val_spunConj]
  obtain ⟨h1, h2⟩ := halfGrad_planeConj hf (h.val x).1
  refine Prod.ext (PiLp.ext fun i => ?_) (PiLp.ext fun i => ?_) <;> fin_cases i <;>
    simp [spunVec, ambientConj_apply, h1, h2] <;> ring

/-- The symmetry carries the turned frame field to its half turn. -/
theorem gradTurn_spunConj {s : h.Carrier → ℝ} (hs : ∀ x, s (spunConj h hf x) = -s x)
    (x : h.Carrier) (a : Space) : gradTurn (spunFrame h) (height h) s (spunConj h hf x) a =
      mfderiv (𝓡 3) (𝓡 3) (spunConj h hf) x
        (gradTurn (spunFrame h) (height h) s x (halfTurn a)) := by
  obtain ⟨h1, h2⟩ := halfGrad_planeConj hf (h.val x).1
  refine (spunFrame_spunConj h hf x _).trans (congrArg (fun v => mfderiv (𝓡 3) (𝓡 3)
    (spunConj h hf) x (spunFrame h x v)) ?_)
  ext i
  have h3 := frameGradient_spunFrame h (spunConj h hf x)
  rw [val_spunConj, ambientConj_apply] at h3
  simp only [h1, h2, planeConj_apply_zero] at h3
  fin_cases i <;>
    simp [quatTurn_apply, quatTurnMatrix, Fin.sum_univ_three, frameGradient_spunFrame, h3, hs] <;>
    ring

/-- The symmetry in the chart of the round part. -/
theorem IsPoleChart.spunConj_apply {F : (x : h.Carrier) → Space ≃ₗ[ℝ] TangentSpace (𝓡 3) x}
    {χ : Space → h.Carrier} (H : IsPoleChart F χ) {v : Space} (hv : ‖v‖ ≤ 101 / 100) :
    spunConj h hf (χ v) = χ (halfTurn v) := by
  refine h.val_injective ?_
  rw [val_spunConj, H.val_eq v hv, H.val_eq _ (by rwa [halfTurn.norm_map])]
  refine Prod.ext (PiLp.ext fun i => ?_) (PiLp.ext fun i => ?_) <;> fin_cases i <;>
    simp [ambientConj_apply, ofQuat_apply, equatorChartMap_apply_zero, equatorChartMap_apply_one,
      equatorChartMap_apply_two, equatorChartMap_apply_three, neg_div]

/-- **The fans of the lower handlebody** are the images of the fans of the upper one. -/
theorem exists_lower_fan {s : h.Carrier → ℝ} (hs : ∀ x, s (spunConj h hf x) = -s x)
    {χ : Space → h.Carrier} (H : IsPoleChart (gradTurn (spunFrame h) (height h) s) χ) {n : ℕ}
    {lower upper : Fin n → Circle → h.Carrier}
    (hc : ∀ j z, spunConj h hf (upper j z⁻¹) = lower j z)
    (hΘ : ∃ Θ, IsFan (gradTurn (spunFrame h) (height h) s) {y | 0 ≤ height h y}
      {y | height h y ≤ 0} upper 1 (fun q => χ (!₂[0, 1 / 2, 0] + q)) Θ) :
    ∃ Θ, IsFan (gradTurn (spunFrame h) (height h) s) {y | height h y ≤ 0} {y | 0 ≤ height h y}
      lower (-1) (fun q => χ (!₂[0, -(1 / 2), 0] + q)) Θ := by
  obtain ⟨Θ, hΘ⟩ := hΘ
  have h1 := hΘ.map_halfTurn (spunConj h hf) (gradTurn_spunConj h hf hs)
    (H' := {y | height h y ≤ 0}) (S' := {y | 0 ≤ height h y}) ?_ ?_ hc fun v => rfl
  · refine ⟨_, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, fun v hv hv2 => ?_,
      h1.2.2.2.2.2.2⟩
    refine (h1.2.2.2.2.2.1 v hv hv2).trans ((H.spunConj_apply h hf ?_).trans (congrArg χ ?_))
    · have h2 : ‖(!₂[0, 1 / 2, 0] : Space)‖ = 1 / 2 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
        simp
      have h3 : ‖fanInversion v‖ ≤ 1 / 2 := by
        rw [TrivialBookDiagram.norm_fanInversion_eq, one_div]
        exact inv_anti₀ two_pos hv2
      have h4 := norm_add_le (!₂[0, 1 / 2, 0] : Space) (halfTurn (fanInversion v))
      rw [halfTurn.norm_map] at h4
      linarith
    · rw [map_add, halfTurn_halfTurn]
      congr 1
      ext i
      fin_cases i <;> simp
  all_goals
    ext x
    refine ⟨?_, fun hx => ⟨spunConj h hf x, ?_, spunConj_spunConj h hf x⟩⟩
    · rintro ⟨y, hy, rfl⟩
      simpa [height_spunConj] using hy
    · simpa [height_spunConj] using hx

/-! ### The disc with a cluster of holes -/

variable {n : ℕ}

theorem toPlane_symm_planeConj (p : Plane) :
    toPlane.symm (planeConj p) = starRingEnd ℂ (toPlane.symm p) := by
  obtain ⟨q, rfl⟩ := toPlane.surjective p
  rw [LinearIsometryEquiv.symm_apply_eq, toPlane.symm_apply_apply]
  ext i
  fin_cases i <;> simp

/-- The function by which the framing is turned is odd. -/
theorem turnFun_star (p : ℂ) : turnFun n (starRingEnd ℂ p) = -turnFun n p := by
  have h (k : Fin n) : ‖expand n (starRingEnd ℂ p) - k.val‖ = ‖expand n p - k.val‖ := by
    rw [← Complex.norm_conj]
    simp [expand, map_ofNat]
  simp only [turnFun, h, Complex.conj_im]
  ring

/-- **The fans of the lower handlebody** of the diagram of the open book with trivial monodromy. -/
theorem exists_lower_fan_bookFrame {χ : Space → (isDefining_discFun n).Carrier}
    (H : IsPoleChart (bookFrame n) χ)
    (hΘ : ∃ Θ, IsFan (bookFrame n) {y | 0 ≤ height (isDefining_discFun n) y}
      {y | height (isDefining_discFun n) y ≤ 0} (slitCircle (-1)) 1
      (fun q => χ (!₂[0, 1 / 2, 0] + q)) Θ) :
    ∃ Θ, IsFan (bookFrame n) {y | height (isDefining_discFun n) y ≤ 0}
      {y | 0 ≤ height (isDefining_discFun n) y} (slitCircle 1) (-1)
      (fun q => χ (!₂[0, -(1 / 2), 0] + q)) Θ :=
  exists_lower_fan (isDefining_discFun n)
    (fun p => by rw [toPlane_symm_planeConj, discFun_star])
    (fun x => by rw [val_spunConj, ambientConj_apply, toPlane_symm_planeConj, turnFun_star]) H
    (fun j z => (isDefining_discFun n).val_injective (by
      rw [val_spunConj, val_slitCircle, val_slitCircle]
      refine Prod.ext (PiLp.ext fun i => ?_) (PiLp.ext fun i => ?_) <;> fin_cases i <;>
        simp [ambientConj_apply])) hΘ

end FurtherProofs.KuperbergHennings

end
