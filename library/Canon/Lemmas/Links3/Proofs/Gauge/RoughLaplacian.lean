/-
The sum of the second covariant derivatives along a frame, and the rough Laplacian.
-/
import Canon.Lemmas.Links3.LinearAlgebra.MetricTrace
import Canon.Lemmas.Links3.Proofs.Gauge.FrameDerivative
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.Grade
import Canon.Published3.Gauge.RoughLaplacian

/-!
# The rough Laplacian in a frame

The proofs on the Nahm pole boundary condition use the sum of the second covariant derivatives
`∑ₐ D_a D_a f` along the vectors `E_a` of an orthonormal frame.  It is the official rough Laplacian
up to a derivative of first order, along the sum of the vectors `∇_{E_a} E_a`.

## Main results

* `Published3.Links.FrameLaplacian.roughLaplace_eq`: the difference of the two operators.
* `Published3.Links.FrameLaplacian.roughLaplace_turningFrame`: an example in which it is not zero.
-/

open Set KapustinWitten KapustinWitten.StatementNotions Module

noncomputable section

namespace Published3.Links.FrameLaplacian

section VectorFields

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸} {V : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Set V} (B : Gauge.DomainConnection G U)

/-- The covariant derivatives of a function at a point, as a linear function of the vector. -/
def covariantDifferential (f : V → 𝔸) (x : V) : V →L[ℝ] 𝔸 :=
  fderiv ℝ f x + ((ContinuousLinearMap.mul ℝ 𝔸).flip (f x) - ContinuousLinearMap.mul ℝ 𝔸 (f x)) ∘L
    B.form x

/-- The covariant derivative along a vector field is linear in its value. -/
theorem covariantDerivative_eq (hU : IsOpen U) {x : V} (hx : x ∈ U) (v : V → V) (f : V → 𝔸) :
    Gauge.covariantDerivative B v f x = covariantDifferential B f x (v x) := by
  rw [Gauge.covariantDerivative, fderivWithin_of_isOpen hU hx]
  rfl

/-- The covariant derivatives of a function depend differentiably on the point. -/
theorem differentiableAt_covariantDifferential (hU : IsOpen U) {x : V} (hx : x ∈ U) {f : V → 𝔸}
    (hf : ContDiffOn ℝ 2 f U) : DifferentiableAt ℝ (covariantDifferential B f) x := by
  have hf' := hf.contDiffAt (hU.mem_nhds hx)
  have h₁ : DifferentiableAt ℝ f x := hf'.differentiableAt two_ne_zero
  have h₂ : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf'.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have h₃ : DifferentiableAt ℝ B.form x :=
    (B.smoothOn.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  exact h₂.add (DifferentiableAt.clm_comp (by fun_prop) h₃)

/-- Two covariant derivatives along vector fields, of which the second is differentiated, too. -/
theorem covariantDerivative_covariantDerivative (hU : IsOpen U) {x : V} (hx : x ∈ U)
    {f : V → 𝔸} (hf : ContDiffOn ℝ 2 f U) (u : V → V) {v : V → V} (hv : DifferentiableAt ℝ v x) :
    Gauge.covariantDerivative B u (Gauge.covariantDerivative B v f) x =
      fderiv ℝ (covariantDifferential B f) x (u x) (v x) +
        ⁅B.form x (u x), covariantDifferential B f x (v x)⁆ +
          covariantDifferential B f x (fderiv ℝ v x (u x)) := by
  have he : Gauge.covariantDerivative B v f =ᶠ[nhds x] fun y => covariantDifferential B f y (v y) :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hx) fun y hy => covariantDerivative_eq B hU hy v f
  rw [Gauge.covariantDerivative, fderivWithin_of_isOpen hU hx, he.fderiv_eq, he.eq_of_nhds,
    fderiv_clm_apply (differentiableAt_covariantDifferential B hU hx hf) hv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  abel

/-- The Christoffel symbols of a metric at a point are bilinear. -/
theorem exists_christoffel_eq (g : V → V →L[ℝ] V →L[ℝ] ℝ) (x : V) :
    ∃ L : V →ₗ[ℝ] V →ₗ[ℝ] V, ∀ u v, Riemannian.christoffel g x u v = L u v := by
  refine ⟨LinearMap.mk₂ ℝ (Riemannian.christoffel g x) ?_ ?_ ?_ ?_, fun _ _ => rfl⟩ <;> intros <;>
    simp only [Riemannian.christoffel, ← map_add, ← map_smul] <;> congr 1 <;> ext w <;>
    simp [Riemannian.christoffelLower] <;> ring

/-- The second covariant derivative at a point is bilinear. -/
theorem exists_secondCovariantDerivative_eq (g : V → V →L[ℝ] V →L[ℝ] ℝ) (hU : IsOpen U) {x : V}
    (hx : x ∈ U) {f : V → 𝔸} (hf : ContDiffOn ℝ 2 f U) :
    ∃ L : V →ₗ[ℝ] V →ₗ[ℝ] 𝔸, ∀ u v, Gauge.secondCovariantDerivative g B f x u v = L u v := by
  obtain ⟨Γ, hΓ⟩ := exists_christoffel_eq g x
  have h (u v) : Gauge.secondCovariantDerivative g B f x u v =
      fderiv ℝ (covariantDifferential B f) x u v +
        ⁅B.form x u, covariantDifferential B f x v⁆ - covariantDifferential B f x (Γ u v) := by
    rw [Gauge.secondCovariantDerivative, covariantDerivative_covariantDerivative B hU hx hf _
      (differentiableAt_const v), covariantDerivative_eq B hU hx, hΓ]
    simp
  refine ⟨LinearMap.mk₂ ℝ (Gauge.secondCovariantDerivative g B f x) ?_ ?_ ?_ ?_, fun _ _ => rfl⟩ <;>
    intros <;> simp only [h, map_add, map_smul, add_apply, smul_apply, LinearMap.add_apply,
      LinearMap.smul_apply, Ring.lie_def, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      smul_add, smul_sub] <;> abel

end VectorFields

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸} {U : Set Coord}
  (B : Gauge.DomainConnection G U) {E : Coord → Matrix (Fin 4) (Fin 4) ℝ} {A : Coord → Fin 4 → 𝔸}

/-- **The rough Laplacian in a frame.**  The sum of the second covariant derivatives along the
vectors `E_a` of an orthonormal frame is the rough Laplacian and the covariant derivative along the
vector `∑ₐ ∇_{E_a} E_a`. -/
theorem roughLaplace_eq (g : Coord → Coord →L[ℝ] Coord →L[ℝ] ℝ) (hU : IsOpen U)
    (hA : ∀ z ∈ U, ∀ a, A z a = B.form z (frameVec E a z)) {f : Coord → 𝔸}
    (hf : ContDiffOn ℝ 2 f U) {z : Coord} (hz : z ∈ U)
    (hE : ∀ a, DifferentiableAt ℝ (frameVec E a) z)
    (hg : ∀ a b, g z (frameVec E a z) (frameVec E b z) = if a = b then 1 else 0) :
    roughLaplace E A f z = Gauge.roughLaplacian g B f z +
      Gauge.covariantDerivative B (fun y => ∑ a, (fderiv ℝ (frameVec E a) y (frameVec E a y) +
        Riemannian.christoffel g y (frameVec E a y) (frameVec E a y))) f z := by
  obtain ⟨L, hL⟩ := exists_secondCovariantDerivative_eq B g hU hz hf
  have hli : LinearIndependent ℝ fun a => frameVec E a z :=
    Fintype.linearIndependent_iff.2 fun c hc b => by
      simpa [hg] using congrArg (g z (frameVec E b z)) hc
  let e : Basis (Fin 4) ℝ Coord := basisOfLinearIndependentOfCardEqFinrank hli (by simp [Coord])
  have he (a) : e a = frameVec E a z := by simp [e]
  have hl : Gauge.roughLaplacian g B f z = ∑ a, L (e a) (e a) := by
    simp only [Gauge.roughLaplacian, hL]
    exact sum_inv_gram_smul_orthonormal (finBasis ℝ Coord) e
      ((ContinuousLinearMap.coeLM ℝ).comp (g z).toLinearMap) L fun a b => by simpa [he] using hg a b
  rw [hl, covariantDerivative_eq B hU hz, map_sum, ← Finset.sum_add_distrib, roughLaplace]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← hL, he, Gauge.secondCovariantDerivative,
    covariantDerivative_covariantDerivative B hU hz hf _ (differentiableAt_const _),
    covariantDerivative_eq B hU hz, map_add]
  refine (covIter_eq_iteratedCovariantDerivative B hU hA [a, a] f hz).trans ?_
  refine (covariantDerivative_covariantDerivative B hU hz hf _ (hE a)).trans ?_
  simp

/-- An orthonormal frame of the flat space that turns along a line. -/
def turningFrame (z : Coord) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![Real.cos (z 0), -Real.sin (z 0), 0, 0; Real.sin (z 0), Real.cos (z 0), 0, 0; 0, 0, 1, 0;
    0, 0, 0, 1]

/-- The flat metric of the coordinate space. -/
def flatMetric (_ : Coord) : Coord →L[ℝ] Coord →L[ℝ] ℝ :=
  ∑ μ, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ).smulRight
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ)

/-- The turning frame is orthonormal. -/
theorem flatMetric_turningFrame (z : Coord) (a b : Fin 4) :
    flatMetric z (frameVec turningFrame a z) (frameVec turningFrame b z) =
      if a = b then 1 else 0 := by
  have h : flatMetric z (frameVec turningFrame a z) (frameVec turningFrame b z) =
      ∑ μ, turningFrame z μ a * turningFrame z μ b := by
    simp [flatMetric, frameVec]
  rw [h, Fin.sum_univ_four]
  have := Real.sin_sq_add_cos_sq (z 0)
  fin_cases a <;> fin_cases b <;> simp [turningFrame] <;> linarith

/-- The Christoffel symbols of the flat metric vanish. -/
theorem christoffel_flatMetric (z u v : Coord) : Riemannian.christoffel flatMetric z u v = 0 := by
  have h : fderiv ℝ flatMetric z = 0 := (hasFDerivAt_const _ z).fderiv
  simp [Riemannian.christoffel, Riemannian.christoffelLower, h]

/-- **The two operators are different.**  In the turning frame the sum of the second derivatives of
a coordinate function is larger by `1` at the origin than its rough Laplacian. -/
theorem roughLaplace_turningFrame {G : Submonoid ℝ}
    (B : Gauge.DomainConnection G (univ : Set Coord)) :
    roughLaplace turningFrame (fun z a => B.form z (frameVec turningFrame a z)) (fun z => z 1) 0 =
      Gauge.roughLaplacian flatMetric B (fun z => z 1) 0 + 1 := by
  have hE (a) : DifferentiableAt ℝ (frameVec turningFrame a) 0 := by
    refine differentiableAt_pi.2 fun μ => ?_
    fin_cases μ <;> fin_cases a <;> simp [frameVec, turningFrame] <;> fun_prop
  rw [roughLaplace_eq B flatMetric isOpen_univ (fun _ _ _ => rfl) (by fun_prop) (mem_univ 0) hE
    (flatMetric_turningFrame 0)]
  congr 1
  rw [Gauge.covariantDerivative, Ring.lie_def, mul_comm, sub_self, add_zero, fderivWithin_univ]
  have h₁ (i : Fin 4) : fderiv ℝ (fun z : Coord => z i) 0 = ContinuousLinearMap.proj i :=
    (hasFDerivAt_apply i (0 : Coord)).fderiv
  have h₂ (a : Fin 4) (v : Coord) : fderiv ℝ (frameVec turningFrame a) 0 v 1 =
      fderiv ℝ (fun z => turningFrame z 1 a) 0 v :=
    congrArg (fun L : Coord →L[ℝ] ℝ => L v) (fderiv_apply (hE a) 1).symm
  have h₃ : DifferentiableAt ℝ (fun z : Coord => z 0) 0 := by fun_prop
  have h₄ : frameVec turningFrame 0 0 0 = 1 := by simp [frameVec, turningFrame]
  rw [h₁]
  simp [christoffel_flatMetric, h₂, Fin.sum_univ_four, turningFrame, h₁, h₄, fderiv_sin h₃,
    fderiv_cos h₃]

end Published3.Links.FrameLaplacian

end
