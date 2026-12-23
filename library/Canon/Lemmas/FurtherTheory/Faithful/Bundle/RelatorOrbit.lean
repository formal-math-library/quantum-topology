/-
The one-form of the representations along the orbits of the conjugations.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.Equivariance
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.LoopOrbit
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.RelatorTrace
import Canon.Lemmas.FurtherTheory.Faithful.Locus.SmoothLog

/-!
# The one-form and the conjugations

The one-form of the representations with central holonomy is invariant under the conjugations.
Along the orbits of the conjugations it is the negative of the trace of the conjugating matrix on
the image of the idempotent.

## Main results

* `FurtherTheory.Faithful.relatorForm_conjEntries`: the one-form is invariant.
* `FurtherTheory.Faithful.relatorForm_bracketEntries`: the orbits are horizontal.
-/

open FlatConnection QuantumRep.SUn Matrix
open scoped ContDiff Topology Real Kronecker Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

open Wiener

variable {g n : ℕ} {d : ZMod n} (m : ℕ) (ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d))

/-- The trace is invariant under the conjugations. -/
theorem reTrace_conjAut {ν : Type*} [Fintype ν] [DecidableEq ν] (u : unitary (Matrix ν ν ℂ))
    (x : Matrix ν ν ℂ) : reTrace ν (conjAut ℝ u x) = reTrace ν x := by
  change ((u : Matrix ν ν ℂ) * x * star (u : Matrix ν ν ℂ)).trace.re = x.trace.re
  rw [trace_mul_comm, ← mul_assoc, Unitary.coe_star_mul_self, one_mul]

/-- The one-form is invariant under the conjugations. -/
theorem relatorForm_conjEntries (k : specialUnitaryGroup (Fin n) ℂ)
    (e : Fin g × Fin 2 → Fin n → Fin n → ℂ) :
    relatorForm d m (conjEntries k.1 (entries ρ)) (conjEntries k.1 e) =
      relatorForm d m (entries ρ) e := by
  let L : (Fin g × Fin 2 → Fin n → Fin n → ℂ) →L[ℝ] Fin g × Fin 2 → Fin n → Fin n → ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := conjEntries k.1
        map_add' := fun a b => funext fun x => by
          change k.1 * (Matrix.of (a x) + Matrix.of (b x)) * star k.1 = _
          rw [mul_add, add_mul]
          rfl
        map_smul' := fun r a => funext fun x => by
          change k.1 * (r • Matrix.of (a x)) * star k.1 = _
          rw [mul_smul_comm, smul_mul_assoc]
          rfl }
  have h1 := loopPrimitive_comp (τ := reTrace (Fin n × Fin 2)) (ρ := pathRep (g := g))
    (G := relatorFamily d m) (f := conjEntries k.1) (x := entries ρ) L.differentiableAt
    (fun s _ t _ => (contDiffAt_relatorFamily m (ConjAct.toConjAct k • ρ) s t).differentiableAt
      (by simp))
    (fun t _ w => (contDiffAt_pathRep (ConjAct.toConjAct k • ρ) t w).differentiableAt (by simp)) e
  have h2 := loopPrimitive_map (τ := reTrace (Fin n × Fin 2)) (ρ := pathRep (g := g))
    (G := relatorFamily d m) (conjAut ℝ (blockUnitary k)) (reTrace_conjAut _)
    (fun z => relatorFamily_conjEntries k d m z.1.1 z.1.2 z.2)
    (fun z w => pathRep_conjEntries k z.1 z.2 w) (entries ρ) e
  have h3 : fderiv ℝ (conjEntries k.1) (entries ρ) e = conjEntries k.1 e :=
    congrArg (fun M => M e) (L.hasFDerivAt (x := entries ρ)).fderiv
  rw [relatorForm, relatorForm, ← h2, h1, h3]

/-- The derivative of an equivariant family of matrices along the orbits of the conjugations. -/
theorem fderiv_bracketEntries
    {F : (Fin g × Fin 2 → Fin n → Fin n → ℂ) → Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ}
    {x : Fin g × Fin 2 → Fin n → Fin n → ℂ} (hF : DifferentiableAt ℝ F x)
    (h : ∀ k : specialUnitaryGroup (Fin n) ℂ,
      F (conjEntries k.1 x) = conjAut ℝ (blockUnitary k) (F x)) (X : suAlgebra n) :
    fderiv ℝ F x (bracketEntries X.1 x) = (X.1 ⊗ₖ 1) * F x - F x * (X.1 ⊗ₖ 1) := by
  let k : ℝ → specialUnitaryGroup (Fin n) ℂ := fun r => suExp (r • X)
  have hk0 : (k 0).1 = 1 := by simp [k]
  have hk : HasDerivAt (fun r => (k r).1) X.1 0 := by
    have h1 : HasDerivAt (fun r : ℝ => r • X) X 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const X
    exact HasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => r • X) 0
      (by simpa using hasFDerivAt_suExp) h1
  have h1 : HasDerivAt (fun r => conjEntries (k r).1 x) (bracketEntries X.1 x) 0 := by
    refine hasDerivAt_pi.2 fun y => ((hk.mul_const (Matrix.of (x y))).mul hk.star).congr_deriv ?_
    rw [hk0, X.2.1, star_one, mul_one, one_mul, mul_neg, ← sub_eq_add_neg]
    rfl
  have h2 : HasDerivAt (fun r => F (conjEntries (k r).1 x))
      (fderiv ℝ F x (bracketEntries X.1 x)) 0 := by
    have h0 : conjEntries (k 0).1 x = x := by
      funext y
      rw [conjEntries, hk0, star_one, mul_one, one_mul]
      rfl
    exact HasFDerivAt.comp_hasDerivAt (f := fun r => conjEntries (k r).1 x) 0
      (by rw [h0]; exact hF.hasFDerivAt) h1
  have h3 : HasDerivAt (fun r => conjAut ℝ (blockUnitary (k r)) (F x))
      ((X.1 ⊗ₖ 1) * F x - F x * (X.1 ⊗ₖ 1)) 0 := by
    let E : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ :=
      LinearMap.toContinuousLinearMap
        ((diagHom (Fin n) (Fin 2)).toAlgHom.toLinearMap.restrictScalars ℝ)
    have h4 : HasDerivAt (fun r => (k r).1 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) (X.1 ⊗ₖ 1) 0 :=
      E.hasFDerivAt.comp_hasDerivAt 0 hk
    refine ((h4.mul_const (F x)).mul h4.star).congr_deriv ?_
    rw [hk0, one_kronecker_one, star_one, mul_one, one_mul, star_eq_conjTranspose,
      conjTranspose_kronecker, conjTranspose_one, ← star_eq_conjTranspose, X.2.1, sub_eq_add_neg,
      ← mul_neg]
    exact congrArg (_ + F x * ·) (map_neg (diagHom (Fin n) (Fin 2)) X.1)
  rw [funext fun r => h (k r)] at h2
  exact h2.unique h3

/-- The logarithmic derivatives of a product `C * H⁻¹`. -/
theorem logPair_aux {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {τ : 𝔸 →L[ℝ] ℝ}
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) {T C C' ci H H' K : 𝔸} (hC : ci * C = 1) (hK : K * H = 1)
    (hH : H * K = 1) (hT : Commute T C) (h1 : τ (T * (C' * ci)) = 0)
    (h2 : τ (T * (H * (ci * C') * K)) = 0) :
    τ (T * ((C' * K + C * -(K * H' * K)) * (H * ci))) +
        τ (T * (H * ci * (C' * K + C * -(K * H' * K)))) =
      -(τ (T * (H' * K)) + τ (T * (K * (H' * K) * H))) := by
  have e1 : (C' * K + C * -(K * H' * K)) * (H * ci) = C' * ci - C * (K * H') * ci := by
    linear_combination (norm := noncomm_ring) C' * hK * ci - C * K * H' * hK * ci
  have e2 : H * ci * (C' * K + C * -(K * H' * K)) = H * (ci * C') * K - H' * K := by
    linear_combination (norm := noncomm_ring) - H * hC * K * H' * K - hH * H' * K
  have e3 : K * (H' * K) * H = K * H' := by
    linear_combination (norm := noncomm_ring) K * H' * hK
  have e4 : τ (T * (C * (K * H') * ci)) = τ (T * (K * H')) := by
    have h : T * (C * (K * H') * ci) = C * (T * (K * H')) * ci := by
      simp only [← mul_assoc, hT.eq]
    rw [h, hτ, ← mul_assoc, hC, one_mul]
  rw [e1, e2, e3, mul_sub, mul_sub, map_sub, map_sub, h1, h2, e4]
  ring

/-- The trace of a product does not depend on the order. -/
theorem reTrace_mul_comm {ν : Type*} [Fintype ν] [DecidableEq ν] (x y : Matrix ν ν ℂ) :
    reTrace ν (x * y) = reTrace ν (y * x) :=
  congrArg Complex.re (trace_mul_comm x y)

/-- The trace of a product of a traceless block matrix with a scalar block matrix. -/
theorem reTrace_mul_one_kronecker (X : suAlgebra n) (q : Matrix (Fin 2) (Fin 2) ℂ) :
    reTrace (Fin n × Fin 2) ((X.1 ⊗ₖ 1) * (1 ⊗ₖ q)) = 0 := by
  change ((X.1 ⊗ₖ 1) * (1 ⊗ₖ q)).trace.re = 0
  rw [← mul_kronecker_mul, trace_kronecker, mul_one, X.2.2, zero_mul, Complex.zero_re]

/-- The block matrix of a scalar as a product. -/
theorem blockEmbed_smul_one_eq (p : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ) :
    blockEmbed (n := n) p (c • 1) = 1 ⊗ₖ (c • p + (1 - p)) := by
  rw [blockEmbed_smul_one, kronecker_add, kronecker_smul]

/-- The logarithmic derivatives of the loop of a representation. -/
theorem reTrace_relatorFamily_zero (X : suAlgebra n) (t : ℝ) :
    reTrace (Fin n × Fin 2) ((X.1 ⊗ₖ 1) * (fderiv ℝ (relatorFamily d m) ((entries ρ, 0), t) (0, 1) *
        Ring.inverse (relatorFamily d m ((entries ρ, 0), t)))) +
      reTrace (Fin n × Fin 2) ((X.1 ⊗ₖ 1) *
        logForm (relatorFamily d m) ((entries ρ, 0), t) (0, 1)) =
      -logPair (reTrace (Fin n × Fin 2)) pathRep (X.1 ⊗ₖ 1) (entries ρ, t) (0, 1)
        (FreeGroup.mk (surfaceWord g)) := by
  have e0 : ∀ t, relatorFamily d m ((entries ρ, 0), t) = relatorLoop d (entries ρ, t) := fun t => by
    rw [relatorFamily, sub_zero, one_smul, zero_smul, add_zero]
  have e1 := deriv_snd ((contDiffAt_relatorFamily m ρ 0 t).differentiableAt (by simp))
  rw [funext e0] at e1
  set r := FreeGroup.mk (surfaceWord g)
  let P := lineProj 0
  let C' : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ := 1 ⊗ₖ (deriv (phase d) t • P)
  let ci : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ := blockEmbed P ((phase d t)⁻¹ • 1)
  let H' := fderiv ℝ (fun z => pathRep z r) (entries ρ, t) (0, 1)
  have hC : HasDerivAt (fun t => blockEmbed (n := n) P (phase d t • 1)) C' t := by
    have h := ((contDiff_phase (d := d)).differentiable (by simp) t).hasDerivAt.smul_const
      ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ P)
    simp only [blockEmbed_smul_one]
    exact (h.add_const _).congr_deriv (kronecker_smul _ _ _).symm
  have hKH : pathRep (entries ρ, t) r⁻¹ * pathRep (entries ρ, t) r = 1 := map_inv_mul_map _ _
  have hHK : pathRep (entries ρ, t) r * pathRep (entries ρ, t) r⁻¹ = 1 := map_mul_map_inv _ _
  have hK : HasDerivAt (fun t => pathRep (entries ρ, t) r⁻¹)
      (-(pathRep (entries ρ, t) r⁻¹ * H' * pathRep (entries ρ, t) r⁻¹)) t := by
    have hd := fun w => (contDiffAt_pathRep ρ t w).differentiableAt (by simp)
    have h := variation_inv (0, 1) (hd r) (hd r⁻¹)
    rw [variation, variation, inv_inv, ← deriv_snd (hd r⁻¹)] at h
    have h' := ((hd r⁻¹).comp (f := fun t => (entries ρ, t)) t (by fun_prop)).hasDerivAt
    refine h'.congr_deriv ?_
    have h2 := congrArg (· * pathRep (entries ρ, t) r⁻¹) h
    simp only [mul_assoc, hHK, neg_mul, mul_one] at h2
    rw [mul_assoc]
    exact h2
  have hci : ci * blockEmbed P (phase d t • 1) = 1 := by
    refine (map_mul (blockHom (n := n) (lineProj_mul_self 0)) _ _).symm.trans ?_
    rw [smul_mul_smul_comm, inv_mul_cancel₀ (show phase d t ≠ 0 from Complex.exp_ne_zero _),
      one_smul, one_mul]
    exact map_one _
  have hinv : Ring.inverse (relatorLoop d (entries ρ, t)) = pathRep (entries ρ, t) r * ci := by
    refine (left_inv_eq_right_inv (a := relatorLoop d (entries ρ, t)) ?_
      (Ring.mul_inverse_cancel _ (isUnit_relatorLoop _))).symm
    rw [relatorLoop, mul_assoc, ← mul_assoc ci, hci, one_mul, hHK]
  have hd := (hC.mul hK).deriv
  have hT : Commute (X.1 ⊗ₖ 1) (blockEmbed (n := n) P (phase d t • 1)) := by
    rw [blockEmbed_smul_one_eq, commute_iff_eq, ← mul_kronecker_mul, ← mul_kronecker_mul, mul_one,
      one_mul, mul_one, one_mul]
  have eC : C' = 1 ⊗ₖ (deriv (phase d) t • P) := rfl
  have ei : ci = 1 ⊗ₖ ((phase d t)⁻¹ • P + (1 - P)) := blockEmbed_smul_one_eq _ _
  have h1 : reTrace (Fin n × Fin 2) ((X.1 ⊗ₖ 1) * (C' * ci)) = 0 := by
    rw [eC, ei, ← mul_kronecker_mul, one_mul, reTrace_mul_one_kronecker]
  have h2 : reTrace (Fin n × Fin 2) ((X.1 ⊗ₖ 1) * (pathRep (entries ρ, t) r * (ci * C') *
      pathRep (entries ρ, t) r⁻¹)) = 0 := by
    rcases le_total t (1 / 2) with ht | ht
    · have h : phase d =ᶠ[𝓝 t] fun _ => Complex.exp ((2 * π * d.val / n : ℝ) * Complex.I) := by
        filter_upwards [Iio_mem_nhds (show t < 3 / 5 by linarith)] with t ht
        exact phase_of_le ht.le
      have h' : C' = 0 := by
        rw [eC, h.deriv_eq, deriv_const, zero_smul, kronecker_zero]
      rw [h', mul_zero, mul_zero, zero_mul, mul_zero, map_zero]
    · have h := pathRep_relator ρ (t := t) (by linarith)
      have h' : pathRep (entries ρ, t) r⁻¹ = 1 := by rwa [h, mul_one] at hKH
      rw [h, h', one_mul, mul_one, eC, ei, ← mul_kronecker_mul, one_mul, reTrace_mul_one_kronecker]
  have h := logPair_aux (H' := H') reTrace_mul_comm hci hKH hHK hT h1 h2
  rw [logForm, e0, ← e1, hinv]
  exact Eq.trans (by rw [← hd]; rfl) h

variable {m} {ρ} (hm : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
  IsUnit (relatorFamily d m ((entries ρ, s), t)))

include hm

/-- The orbits of the conjugations are horizontal. -/
theorem relatorForm_bracketEntries (X : suAlgebra n) :
    (diagHom _ (Fin (2 * m)) (diagHom _ (Fin 2) X.1) * relatorIdem d m (entries ρ)).trace.im +
      relatorForm d m (entries ρ) (bracketEntries X.1 (entries ρ)) = 0 := by
  have hd1 : ∀ s t, DifferentiableAt ℝ (relatorFamily d m) ((entries ρ, s), t) := fun s t =>
    (contDiffAt_relatorFamily m ρ s t).differentiableAt (by simp)
  have hd2 : ∀ t w, DifferentiableAt ℝ (fun z => pathRep z w) (entries ρ, t) := fun t w =>
    (contDiffAt_pathRep ρ t w).differentiableAt (by simp)
  have h1 := loopPrimitive_of_coboundary (τ := reTrace (Fin n × Fin 2)) reTrace_mul_comm
    (T := X.1 ⊗ₖ 1) (v := bracketEntries X.1 (entries ρ))
    (fun s hs t ht => ⟨contDiffAt_relatorFamily m ρ s t, hm s hs t ht⟩) (relatorFamily_one m ρ)
    (fun t _ w => contDiffAt_pathRep ρ t w)
    (fun s _ t _ => by
      rw [fderiv_left (hd1 s t), fderiv_left (f := fun q => relatorFamily d m (q, t))
        ((hd1 s t).comp (f := fun q => (q, t)) (entries ρ, s) (by fun_prop))]
      exact fderiv_bracketEntries (F := fun x => relatorFamily d m ((x, s), t))
        ((hd1 s t).comp (f := fun x => ((x, s), t)) (entries ρ) (by fun_prop))
          (fun k => relatorFamily_conjEntries k d m _ s t) X)
    (fun t _ w => by
      rw [fderiv_left (hd2 t w)]
      exact fderiv_bracketEntries (F := fun x => pathRep (x, t) w)
        ((hd2 t w).comp (f := fun x => (x, t)) (entries ρ) (by fun_prop))
          (fun k => pathRep_conjEntries k _ t w) X)
    (fun t _ => reTrace_relatorFamily_zero m ρ X t)
  let p := poly (2 * m) (relatorPoly d m (entries ρ))
  have hp : IsSmoothLoop p := isSmoothLoop_poly _ _
  have hu : ∀ t, IsUnit (p t) := isUnit_poly_relatorPoly hm
  have h2 : ∀ t, reTrace (Fin n × Fin 2) ((X.1 ⊗ₖ 1) * (fderiv ℝ (relatorFamily d m)
      ((entries ρ, 1), t) (0, 1) * Ring.inverse (relatorFamily d m ((entries ρ, 1), t)))) =
      (logTrace (matrixTraceCLM (Fin n × Fin 2)) (X.1 ⊗ₖ 1) p t).re := fun t => by
    have e0 : ∀ t, relatorFamily d m ((entries ρ, 1), t) = char (-m) t • p t := fun t => by
      rw [relatorFamily, sub_self, zero_smul, one_smul, zero_add]
      rfl
    have e1 := (hasDerivAt_char (-m) t).smul (hp.contDiff.differentiable (by simp) t).hasDerivAt
    have hc : char (-m) t ≠ 0 := fun h => by simpa [h] using norm_char (-m) t
    have e2 : Ring.inverse (char (-m) t • p t) = (char (-m) t)⁻¹ • Ring.inverse (p t) := by
      refine (left_inv_eq_right_inv (a := char (-m) t • p t) ?_ (Ring.mul_inverse_cancel _
        ((isUnit_smul_iff (Units.mk0 _ hc) _).2 (hu t)))).symm
      rw [smul_mul_smul_comm, inv_mul_cancel₀ hc, one_smul, Ring.inverse_mul_cancel _ (hu t)]
    have e3 : deriv (fun t => char (-m) t • p t) t * ((char (-m) t)⁻¹ • Ring.inverse (p t)) =
        deriv p t * Ring.inverse (p t) + 1 ⊗ₖ ((2 * π * (-m : ℤ) * Complex.I : ℂ) • 1) := by
      rw [kronecker_smul, one_kronecker_one]
      refine (congrArg (· * _) e1.deriv).trans ?_
      rw [add_mul, smul_mul_smul_comm, smul_mul_smul_comm, mul_inv_cancel₀ hc, one_smul,
        mul_assoc _ (char (-m) t), mul_inv_cancel₀ hc, mul_one, Ring.mul_inverse_cancel _ (hu t)]
    rw [← deriv_snd (hd1 1 t), funext e0, e0, e2, e3, mul_add, map_add, reTrace_mul_one_kronecker,
      add_zero]
    rfl
  have h3 : ∫ t in (0 : ℝ)..1, (logTrace (matrixTraceCLM (Fin n × Fin 2)) (X.1 ⊗ₖ 1) p t).re =
      (winding (matrixTraceCLM (Fin n × Fin 2)) (X.1 ⊗ₖ 1) p).re := by
    have hc : Continuous (logTrace (matrixTraceCLM (Fin n × Fin 2)) (X.1 ⊗ₖ 1) p) :=
      (matrixTraceCLM (Fin n × Fin 2)).continuous.comp
        (continuous_const.mul (hp.deriv.mul (hp.inverse hu)).contDiff.continuous)
    exact Complex.reCLM.intervalIntegral_comp_comm (hc.intervalIntegrable 0 1)
  have h4 := sum_trace_mul_toeplitz (τ := matrixTraceCLM (Fin n × Fin 2)) (X := X.1 ⊗ₖ 1)
    (isPolynomial_trunc m _) (isUnit_poly_relatorPoly hm)
  rw [intervalIntegral.integral_congr fun t _ => h2 t, h3] at h1
  have h5 := trace_diagHom_mul (d := d) (m := m) (entries ρ) (X.1 ⊗ₖ 1)
  rw [relatorForm, h1]
  refine (congrArg (fun z : ℂ => z.im + _) (h5.trans h4)).trans ?_
  have h6 : ∀ W : ℂ, ((2 * π * Complex.I : ℂ)⁻¹ * W).im + -(4 * π)⁻¹ * (-2 * W.re) = 0 := by
    intro W
    have h : (2 * π * Complex.I : ℂ)⁻¹ = ((-(2 * π)⁻¹ : ℝ) : ℂ) * Complex.I := by
      push_cast
      rw [mul_inv, Complex.inv_I]
      ring
    rw [h, mul_assoc, Complex.im_ofReal_mul, Complex.I_mul_im]
    field_simp
    ring
  exact h6 _

end FurtherTheory.Faithful
