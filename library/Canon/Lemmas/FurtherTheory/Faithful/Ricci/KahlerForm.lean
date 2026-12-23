/-
Kähler forms on a manifold in holomorphic coordinates.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.AntiInvariant
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Parametrisation
import Mathlib.Analysis.Matrix.PosDef

/-!
# Kähler forms in holomorphic coordinates

A closed two-form `Ω` on a manifold that is compatible with an almost complex structure and positive
on its complex lines has in holomorphic coordinates a positive definite matrix.  The logarithm of
the density `exp Φ Ω ^ m / m!` in such coordinates depends on them, but the equation that its Levi
form is a multiple of the metric does not.

## Main definitions and results

* `FurtherTheory.Faithful.IsKahlerForm`, `FurtherTheory.Faithful.logDensity`
* `FurtherTheory.Faithful.IsKahlerForm.posDef`
* `FurtherTheory.Faithful.IsKahlerForm.levi_logDensity_congr`
-/

open Manifold Filter Matrix
open scoped Manifold ContDiff ComplexConjugate ComplexOrder Topology

noncomputable section

namespace FurtherTheory.Faithful

section Levi

variable {m : ℕ} {φ ψ : (Fin m → ℂ) → ℝ} {z : Fin m → ℂ}

/-- The Levi form of a real function is Hermitian. -/
theorem conj_levi (hφ : ContDiffAt ℝ ∞ φ z) (a c : Fin m) :
    conj (levi φ z a c) = levi φ z c a := by
  have hφ' : ContDiffAt ℝ ∞ (fun y => (φ y : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z hφ
  have h1 : ∀ y, conj (dHol (Pi.single a 1) (fun y => (φ y : ℂ)) y) =
      dBar (Pi.single a 1) (fun y => (φ y : ℂ)) y := fun y => by
    have h := wirtinger_conj Complex.I (Pi.single a 1) (fun y => (φ y : ℂ)) y
    rw [Complex.conj_I] at h
    simp only [Complex.conj_ofReal] at h
    exact h.symm
  have h2 := wirtinger_conj (-Complex.I) (Pi.single c 1)
    (dHol (Pi.single a 1) (fun y => (φ y : ℂ))) z
  rw [map_neg, Complex.conj_I, neg_neg] at h2
  simp only [levi, Matrix.of_apply]
  rw [← h2]
  exact (congrArg (fun f => dHol (Pi.single c 1) f z) (funext h1)).trans
    (wirtinger_comm hφ' _ _ _ _)

/-- The Levi form is additive. -/
theorem levi_add (hφ : ContDiffAt ℝ ∞ φ z) (hψ : ContDiffAt ℝ ∞ ψ z) :
    levi (fun y => φ y + ψ y) z = levi φ z + levi ψ z := by
  have h {f : (Fin m → ℂ) → ℝ} (hf : ContDiffAt ℝ ∞ f z) :
      ContDiffAt ℝ ∞ (fun y => (f y : ℂ)) z ∧
        ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ (fun y => (f y : ℂ)) y := by
    have h1 : ContDiffAt ℝ ∞ (fun y => (f y : ℂ)) z :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp z hf
    exact ⟨h1, ((h1.of_le (m := 1) (by simp)).eventually (by simp)).mono fun y hy =>
      hy.differentiableAt (by simp)⟩
  obtain ⟨h1, h2⟩ := h hφ
  obtain ⟨h3, h4⟩ := h hψ
  ext a c
  have hev : dHol (Pi.single a 1) (fun y => ((φ y + ψ y : ℝ) : ℂ)) =ᶠ[𝓝 z] fun y =>
      dHol (Pi.single a 1) (fun y => (φ y : ℂ)) y +
        dHol (Pi.single a 1) (fun y => (ψ y : ℂ)) y := by
    filter_upwards [h2, h4] with y hy hy'
    simp only [Complex.ofReal_add]
    exact wirtinger_add hy hy'
  rw [Matrix.add_apply]
  simp only [levi, Matrix.of_apply]
  rw [dBar, wirtinger_congr hev]
  exact wirtinger_add ((contDiffAt_wirtinger h1 _ _).differentiableAt (by simp))
    ((contDiffAt_wirtinger h3 _ _).differentiableAt (by simp))

end Levi

section Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {m : ℕ}
  {J : M → E → E} {τ : (Fin m → ℂ) → M} {z : Fin m → ℂ} {Ω : M → E → E → ℝ}

/-- The matrix of the metric of a form that is positive on complex lines is positive definite. -/
theorem posDef_kahlerMatrix {B : E →L[ℝ] E →L[ℝ] ℝ} (hΩ : ∀ u v, Ω (τ z) u v = B u v)
    (hB : ∀ u v, B u v = -B v u) (hJ : ∀ u v, B (J (τ z) u) (J (τ z) v) = B u v)
    (hpos : ∀ v, v ≠ 0 → 0 < B v (J (τ z) v))
    (hτ : Function.Injective (mfderiv 𝓘(ℝ, Fin m → ℂ) I τ z))
    (hτJ : ∀ v : Fin m → ℂ, mfderiv 𝓘(ℝ, Fin m → ℂ) I τ z (Complex.I • v) =
      J (τ z) (mfderiv 𝓘(ℝ, Fin m → ℂ) I τ z v)) :
    (kahlerMatrix I Ω τ z).PosDef := by
  let D : (Fin m → ℂ) →L[ℝ] E := mfderiv 𝓘(ℝ, Fin m → ℂ) I τ z
  let B' : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ) →L[ℝ] ℝ := B.bilinearComp D D
  have hB' (u v : Fin m → ℂ) : B' (Complex.I • u) (Complex.I • v) = B' u v :=
    (congrArg₂ (fun a b => B a b) (hτJ u) (hτJ v)).trans (hJ _ _)
  have e1 (u v : Fin m → ℂ) : Ω (τ z) (mfderiv 𝓘(ℝ, Fin m → ℂ) I τ z u)
      (mfderiv 𝓘(ℝ, Fin m → ℂ) I τ z v) = B' u v := hΩ _ _
  have e2 (u v : Fin m → ℂ) : B' u v = -B' v u := hB _ _
  have hK : kahlerMatrix I Ω τ z = Matrix.of fun a c => (Real.pi : ℂ) *
      (B' (Pi.single a 1) (Complex.I • Pi.single c 1) -
        Complex.I * B' (Pi.single a 1) (Pi.single c 1)) := by
    ext a c
    simp only [kahlerMatrix, Matrix.of_apply, e1]
  rw [hK]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · ext a c
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
    have h1 : B' (Pi.single c 1) (Complex.I • Pi.single a 1) =
        B' (Pi.single a 1) (Complex.I • Pi.single c 1) := by
      rw [← hB', smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, e2, neg_neg]
    rw [h1, e2 (Pi.single c 1)]
    simp [sub_eq_add_neg]
  · have key := bilin_smul_I_sub_eq_sum hB' (star x) (star x)
    have h0 : B' (star x) (star x) = 0 := by linarith [e2 (star x) (star x)]
    have hx' : star x ≠ 0 := star_ne_zero.2 hx
    have hD : D (star x) ≠ 0 := fun h => hx' (hτ (h.trans (map_zero D).symm))
    have h2 : 0 < B' (star x) (Complex.I • star x) :=
      (hpos _ hD).trans_eq (congrArg (B (D (star x))) (hτJ (star x))).symm
    have h3 : star x ⬝ᵥ (Matrix.of fun a c => (Real.pi : ℂ) *
        (B' (Pi.single a 1) (Complex.I • Pi.single c 1) -
          Complex.I * B' (Pi.single a 1) (Pi.single c 1))) *ᵥ x =
        ((Real.pi * B' (star x) (Complex.I • star x) : ℝ) : ℂ) := by
      rw [h0, Complex.ofReal_zero, mul_zero, sub_zero] at key
      rw [Complex.ofReal_mul, key]
      simp only [dotProduct, mulVec, Finset.mul_sum, Matrix.of_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun b _ => ?_
      simp
      ring
    rw [h3]
    exact_mod_cast mul_pos Real.pi_pos h2

/-- The matrix of the metric of a smooth two-form is smooth. -/
theorem contDiffAt_kahlerMatrix [IsManifold I ∞ M]
    {σ : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} (hσ : IsSmoothForm I σ)
    (hΩ : ∀ x u v, Ω x u v = σ x ![u, v])
    (hτ : ∀ᶠ y in 𝓝 z, ContMDiffAt 𝓘(ℝ, Fin m → ℂ) I ∞ τ y) (a c : Fin m) :
    ContDiffAt ℝ ∞ (fun y => kahlerMatrix I Ω τ y a c) z := by
  have h := contDiffAt_pullback hσ hτ
  have h1 (u v : Fin m → ℂ) : ContDiffAt ℝ ∞ (fun y => (Ω (τ y) (mfderiv 𝓘(ℝ, Fin m → ℂ) I τ y u)
      (mfderiv 𝓘(ℝ, Fin m → ℂ) I τ y v) : ℂ)) z := by
    refine Complex.ofRealCLM.contDiff.contDiffAt.comp z
      (((ContinuousAlternatingMap.apply ℝ (Fin m → ℂ) ℝ ![u, v]).contDiff.contDiffAt.comp z
        h).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_))
    refine (hΩ _ _ _).trans ?_
    refine Eq.trans ?_ (pullback_apply τ σ y ![u, v]).symm
    congr 1
    funext i
    fin_cases i <;> rfl
  simp only [kahlerMatrix, Matrix.of_apply]
  exact contDiffAt_const.mul ((h1 _ _).sub (contDiffAt_const.mul (h1 _ _)))

end Metric

section KahlerForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {m : ℕ}

/-- The logarithm of the density `exp Φ Ω ^ m / m!` in the complex coordinates `τ`. -/
def logDensity (Ω : M → E → E → ℝ) (Φ : M → ℝ) (τ : (Fin m → ℂ) → M) (z : Fin m → ℂ) : ℝ :=
  Real.log (kahlerMatrix I Ω τ z).det.re + Φ (τ z)

variable [IsManifold I ∞ M]

/-- The two-form `Ω` on a manifold, a function of two tangent vectors, is closed and compatible with
the almost complex structure `J`, and positive on its complex lines. -/
structure IsKahlerForm (J : M → E →L[ℝ] E) (Ω : M → E → E → ℝ) : Prop where
  exists_form : ∃ σ : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ, IsSmoothForm I σ ∧
    Manifold.extDeriv I σ = 0 ∧ ∀ x u v, Ω x u v = σ x ![u, v]
  sq : ∀ x v, J x (J x v) = -v
  map_J : ∀ x u v, Ω x (J x u) (J x v) = Ω x u v
  pos : ∀ x v, v ≠ 0 → 0 < Ω x v (J x v)

variable {I} {J : M → E →L[ℝ] E} {Ω : M → E → E → ℝ} (h : IsKahlerForm I J Ω)
  {τ τ' : (Fin m → ℂ) → M} {z z' : Fin m → ℂ}

include h

/-- The values of the form at a point are bilinear and alternating. -/
theorem IsKahlerForm.exists_bilin (x : M) :
    ∃ B : E →L[ℝ] E →L[ℝ] ℝ, (∀ u v, Ω x u v = B u v) ∧ ∀ u v, B u v = -B v u := by
  obtain ⟨σ, -, -, hσ⟩ := h.exists_form
  let s : E [⋀^Fin 2]→L[ℝ] ℝ := σ x
  refine ⟨(ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ)
    (0 : Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L s.curryLeft,
    fun u v => (hσ x u v).trans (congrArg s ?_), fun u v => ?_⟩
  · ext i
    fin_cases i <;> rfl
  · have h1 := s.toAlternatingMap.map_swap ![v, u] (show (0 : Fin 2) ≠ 1 by simp)
    refine Eq.trans (congrArg s ?_) (h1.trans (congrArg (fun w => -s w) ?_)) <;>
    · ext i
      fin_cases i <;> rfl

omit h in
/-- A parametrisation near a point is one near the points around it. -/
theorem IsHolomorphicParam.eventually [CompleteSpace E] {J : M → E → E}
    (hτ : IsHolomorphicParam I J τ z) : ∀ᶠ w in 𝓝 z, IsHolomorphicParam I J τ w := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have h1 : ContMDiffAt 𝓘(ℝ, Fin m → ℂ) I 1 τ z := hτ.contMDiffAt.self_of_nhds.of_le (by simp)
  filter_upwards [hτ.contMDiffAt.eventually_nhds, hτ.map_smul_I.eventually_nhds,
    Manifold.eventually_bijective_mfderiv h1 hτ.bijective] with w h2 h3 h4 using ⟨h2, h4, h3⟩

/-- The matrix of the metric in holomorphic coordinates is positive definite. -/
theorem IsKahlerForm.posDef (hτ : IsHolomorphicParam I (fun x => J x) τ z) :
    (kahlerMatrix I Ω τ z).PosDef := by
  obtain ⟨B, hB, hB'⟩ := h.exists_bilin (τ z)
  exact posDef_kahlerMatrix (J := fun x => J x) hB hB'
    (fun u v => by rw [← hB, ← hB, h.map_J]) (fun v hv => by rw [← hB]; exact h.pos _ v hv)
    hτ.bijective.1 hτ.map_smul_I.self_of_nhds

/-- The logarithm of the density is smooth. -/
theorem IsKahlerForm.contDiffAt_log_det (hτ : IsHolomorphicParam I (fun x => J x) τ z) :
    ContDiffAt ℝ ∞ (fun w => Real.log (kahlerMatrix I Ω τ w).det.re) z := by
  obtain ⟨σ, hσ, -, hΩ⟩ := h.exists_form
  have h1 := contDiffAt_det fun a c => contDiffAt_kahlerMatrix hσ hΩ hτ.contMDiffAt a c
  exact (Complex.reCLM.contDiff.contDiffAt.comp z h1).log
    (Complex.pos_iff.1 (h.posDef hτ).det_pos).1.ne'

/-- The logarithm of the density is smooth. -/
theorem IsKahlerForm.contDiffAt_logDensity {Φ : M → ℝ} (hΦ : ContMDiff I 𝓘(ℝ) ∞ Φ)
    (hτ : IsHolomorphicParam I (fun x => J x) τ z) : ContDiffAt ℝ ∞ (logDensity I Ω Φ τ) z :=
  (h.contDiffAt_log_det hτ).add
    ((hΦ.contMDiffAt.comp z hτ.contMDiffAt.self_of_nhds).contDiffAt)

/-- **The equation of a density does not depend on the coordinates.** -/
theorem IsKahlerForm.levi_logDensity_congr [CompleteSpace E] {Φ : M → ℝ}
    (hΦ : ContMDiff I 𝓘(ℝ) ∞ Φ) (hτ : IsHolomorphicParam I (fun x => J x) τ z)
    (hτ' : IsHolomorphicParam I (fun x => J x) τ' z') (hz : τ z = τ' z') {c : ℂ}
    (hc : levi (logDensity I Ω Φ τ') z' = c • kahlerMatrix I Ω τ' z') :
    levi (logDensity I Ω Φ τ) z = c • kahlerMatrix I Ω τ z := by
  obtain ⟨φ, hφz, hφ⟩ := hτ.exists_transition hτ' hz
  let V : Set (Fin m → ℂ) := {y | IsHolomorphicParam I (fun x => J x) τ' y}
  have hV : IsOpen V := isOpen_iff_eventually.2 fun y hy => IsHolomorphicParam.eventually hy
  have hc' : ContinuousAt φ z := hφ.self_of_nhds.1.continuousAt
  obtain ⟨U, hU', hU, hzU⟩ := eventually_nhds_iff.1 (hφ.and ((hc'.eventually
    (hV.mem_nhds (hφz ▸ hτ'))).and hτ.eventually))
  have hK : ∀ w ∈ U, kahlerMatrix I Ω τ w = (jacobian φ w).transpose *
      kahlerMatrix I Ω τ' (φ w) * (jacobian φ w).map conj := fun w hw => by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hU' w hw
    obtain ⟨B, hB, -⟩ := h.exists_bilin (τ' (φ w))
    exact kahlerMatrix_comp (J := fun x => J x) hB (fun u v => by rw [← hB, ← hB, h.map_J])
      (h3.contMDiffAt.self_of_nhds.mdifferentiableAt (by simp)) h3.map_smul_I.self_of_nhds h1
      (eventually_of_mem (hU.mem_nhds hw) fun y hy => (hU' y hy).1.2)
  have hdet : ∀ w ∈ U, (kahlerMatrix I Ω τ w).det.re =
      ‖(jacobian φ w).det‖ ^ 2 * (kahlerMatrix I Ω τ' (φ w)).det.re := fun w hw => by
    have h1 : ((jacobian φ w).map conj).det = conj (jacobian φ w).det :=
      (RingHom.map_det (starRingEnd ℂ) (jacobian φ w)).symm
    rw [hK w hw, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h1, mul_right_comm,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.re_ofReal_mul]
  have h0 : ∀ w ∈ U, (jacobian φ w).det ≠ 0 := fun w hw h0 => by
    have h1 := (Complex.pos_iff.1 (h.posDef (hU' w hw).2.2).det_pos).1
    rw [hdet w hw, h0, norm_zero] at h1
    simp at h1
  have hφU : DifferentiableOn ℂ φ U := fun w hw => (hU' w hw).1.1.differentiableWithinAt
  have hG : DifferentiableOn ℂ (fun w => (jacobian φ w).det) U := by
    have h1 := StableMappingClass.Moduli.differentiableOn_fderiv hU hφU
    have h2 (a b : Fin m) : DifferentiableOn ℂ (fun w => jacobian φ w a b) U :=
      differentiableOn_pi.1 (h1.clm_apply
        (differentiableOn_const (Pi.single b (1 : ℂ) : Fin m → ℂ))) a
    simp only [Matrix.det_apply']
    exact DifferentiableOn.fun_sum fun σ _ => (differentiableOn_const _).mul fun w hw =>
      (HasFDerivAt.finsetProd fun i _ => ((h2 (σ i) i).differentiableAt
        (hU.mem_nhds hw)).hasFDerivAt).differentiableAt.differentiableWithinAt
  have key := levi_comp_add hU hzU hφU hV (φ := logDensity I Ω Φ τ') (ψ := logDensity I Ω Φ τ)
    (fun y hy => (h.contDiffAt_logDensity hΦ hy).contDiffWithinAt) (fun w hw => (hU' w hw).2.1)
    hG h0 fun w hw => by
      have h1 := (Complex.pos_iff.1 (h.posDef (hU' w hw).2.1).det_pos).1
      rw [logDensity, logDensity, hdet w hw, Real.log_mul (by simp [h0 w hw]) h1.ne',
        (hU' w hw).1.2]
      ring
  rw [key, hφz, hc, hK z hzU, hφz, Matrix.mul_smul, Matrix.smul_mul]

end KahlerForm

end FurtherTheory.Faithful
