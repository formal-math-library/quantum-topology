/-
The flow of a turning field of an open book.
-/
import Canon.Lemmas.FloerApplications.Contact.PageTurn

/-!
# The flow of a turning field

A smooth field that is the rotation in the tubes about the binding of an open book and along which
the angle of the pages grows at unit speed has a flow that turns the pages.

## Main results

* `FurtherProofs.ContactClass.exists_turningFlow`
-/

open scoped Manifold ContDiff Topology
open Set Function
open FarFloer.Contact (turningCurve turningVelocity)

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {T : Knot.Tube L} {R : (x : M) → TangentSpace (𝓡 3) x}

/-- The circles of the rotation in the tubes are integral curves. -/
theorem isMIntegralCurve_turningCurve (hRT : ∀ i q, ‖q.2‖ ≤ 1 → R (T i q) = turningVelocity T i q)
    {i : Fin n} {q : ℝ × ℂ} (hq : ‖q.2‖ ≤ 1) : IsMIntegralCurve (turningCurve T i q) R := by
  intro r
  set q' : ℝ × ℂ := (q.1, Circle.exp r * q.2) with hq'
  have h1 : turningCurve T i q = turningCurve T i q' ∘ fun s => s - r := by
    funext s
    simp only [turningCurve, comp_apply, hq', ← mul_assoc, ← Circle.coe_mul, ← Circle.exp_add,
      sub_add_cancel]
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (turningCurve T i q') (r - r) :=
    ((T.contMDiff i).mdifferentiableAt (by simp)).comp (r - r) (mdifferentiableAt_const.prodMk
      ((Complex.ofRealCLM.differentiableAt.mul_const Complex.I).cexp.mul_const
        q'.2).mdifferentiableAt)
  have h3 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s => s - r) r (ContinuousLinearMap.id ℝ ℝ) :=
    ((hasFDerivAt_id r).sub_const r).hasMFDerivAt
  have h4 : R (turningCurve T i q' (r - r)) =
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (turningCurve T i q') (r - r) (1 : ℝ) := by
    have h5 : turningCurve T i q' 0 = T i q' := by simp [turningCurve]
    rw [sub_self, h5]
    exact hRT i q' (by simpa [hq'] using hq)
  rw [h1]
  refine (HasMFDerivAt.comp (f := fun s => s - r) r h2.hasMFDerivAt h3).congr_mfderiv
    (ContinuousLinearMap.ext_ring ?_)
  exact (h4.symm.trans (one_smul ℝ _).symm)

/-- The angle of the pages grows at unit speed on the integral curves off the binding. -/
theorem angle_eq_of_isMIntegralCurve (hπ : ∀ x ∉ L.carrier, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) π x)
    (hRπ : ∀ x ∉ L.carrier,
      (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x (R x)) = Complex.I * π x)
    {x : ℝ → M} (hx : IsMIntegralCurve x R) (hxL : ∀ t, x t ∉ L.carrier) (t : ℝ) :
    π (x t) = Circle.exp t * π (x 0) := by
  have h1 : ∀ u, HasDerivAt (fun u => π (x u)) (Complex.I * π (x u)) u := by
    intro u
    have h := HasFDerivAt.hasDerivAt (𝕜 := ℝ) (F := ℂ)
      (hasMFDerivAt_iff_hasFDerivAt.1 ((hπ _ (hxL u)).hasMFDerivAt.comp u (hx u)))
    refine h.congr_deriv ((congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π (x u)) ?_).trans (hRπ _ (hxL u)))
    exact one_smul ℝ _
  have h2 : ∀ u, HasDerivAt (fun u : ℝ => Complex.exp (-(u * Complex.I)) * π (x u)) 0 u := by
    intro u
    have h := ((Complex.ofRealCLM.hasDerivAt (x := u)).mul_const Complex.I).neg.cexp.mul (h1 u)
    refine h.congr_deriv ?_
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_one]
    ring
  have h3 := is_const_of_deriv_eq_zero (fun u => (h2 u).differentiableAt)
    (fun u => (h2 u).deriv) t 0
  simp only [Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul] at h3
  rw [← h3, Circle.coe_exp, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
    one_mul]

/-- **The flow of a turning field.**  The flow of a smooth field that is the rotation in the tubes
about the binding, and along which the angle of the pages grows at unit speed, turns the pages. -/
theorem exists_turningFlow [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
    (hR : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, R x⟩ : TangentBundle (𝓡 3) M)))
    (hRT : ∀ i q, ‖q.2‖ ≤ 1 → R (T i q) = turningVelocity T i q)
    (hπ : ∀ x ∉ L.carrier, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) π x)
    (hRπ : ∀ x ∉ L.carrier,
      (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x (R x)) = Complex.I * π x) :
    ∃ H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × M => H p.1 p.2) ∧
      (∀ s t x, H (s + t) x = H s (H t x)) ∧
      HeegaardFloer.IsContactDiagram.IsPageTurn L π (fun t => (H t).toHomeomorph) ∧
      (∀ i (q : ℝ × ℂ), ‖q.2‖ ≤ 1 → ∀ t : ℝ, H t (T i q) = T i (q.1, Circle.exp t * q.2)) ∧
      ∀ x, IsMIntegralCurve (fun t => H t x) R := by
  obtain ⟨Θ, hΘ, hΘ0, hΘR, hΘadd, -, -, hΘu⟩ := Manifold.exists_contMDiff_flow hR isCompact_univ
    (fun _ _ => BoundarylessManifold.isInteriorPoint) fun x hx => absurd (mem_univ x) hx
  have hinv : ∀ t x, Θ (-t) (Θ t x) = x := fun t x => by rw [← hΘadd, neg_add_cancel, hΘ0]
  have hΘt : ∀ t, ContMDiff (𝓡 3) (𝓡 3) ∞ (Θ t) := fun t =>
    hΘ.comp (contMDiff_const.prodMk contMDiff_id)
  have htube : ∀ i (q : ℝ × ℂ), ‖q.2‖ ≤ 1 → ∀ t : ℝ,
      Θ t (T i q) = T i (q.1, Circle.exp t * q.2) := by
    intro i q hq t
    have h := hΘu (turningCurve T i q) (-(|t| + 1)) (|t| + 1)
      ⟨by linarith [abs_nonneg t], by linarith [abs_nonneg t]⟩
      ((isMIntegralCurve_turningCurve hRT hq).isMIntegralCurveOn _) t
      ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
    simpa [turningCurve] using h.symm
  have hfix : ∀ t, ∀ q ∈ L.carrier, Θ t q = q := by
    intro t q hq
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hq
    simpa [T.core] using htube i (s, 0) (by simp) t
  have hoff : ∀ q ∉ L.carrier, ∀ t, Θ t q ∉ L.carrier := by
    intro q hq t h
    have h1 := hinv t q
    rw [hfix _ _ h] at h1
    exact hq (h1 ▸ h)
  refine ⟨fun t =>
    { toFun := Θ t
      invFun := Θ (-t)
      left_inv := hinv t
      right_inv := fun x => by simpa using hinv (-t) x
      contMDiff_toFun := hΘt t
      contMDiff_invFun := hΘt (-t) }, hΘ, hΘadd, ⟨hΘ.continuous, hΘ0, hfix, fun t q hq => ?_⟩,
    htube, hΘR⟩
  have h := angle_eq_of_isMIntegralCurve hπ hRπ (hΘR q) (hoff q hq) t
  rwa [hΘ0] at h

end FurtherProofs.ContactClass
