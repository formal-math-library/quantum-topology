/-
The curvature of the idempotents of the representations.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.PathEnds
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.RelatorTrace

/-!
# The curvature of the idempotents of the representations

The trace of the commutator of two derivatives of the idempotents, together with the exterior
derivative of the one-form, is a multiple of the pairing of Atiyah and Bott.

## Main result

* `FurtherTheory.Faithful.curvature_relatorIdem`
-/

open Filter FlatConnection MeasureTheory QuantumRep.SUn Matrix Set
open scoped ContDiff Topology Real Kronecker Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

open Wiener

section LogForm

variable {𝔸 E S : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The logarithmic derivative of the inverses of the values of a family of homomorphisms. -/
theorem logForm_map_inv {ρ : E → FreeGroup S →* 𝔸} {x : E} {w : FreeGroup S}
    (hw : DifferentiableAt ℝ (fun z => ρ z w) x) (hw' : DifferentiableAt ℝ (fun z => ρ z w⁻¹) x)
    (v : E) : logForm (fun z => ρ z w⁻¹) x v = -variation ρ x v w := by
  have h := variation_inv v hw' (by simpa using hw)
  have e : Ring.inverse (ρ x w⁻¹) = ρ x w := left_inv_eq_right_inv
    (Ring.inverse_mul_cancel _ ((Group.isUnit w⁻¹).map (ρ x))) (map_inv_mul_map (ρ x) w)
  rw [inv_inv] at h
  rw [logForm, e, h, neg_neg, variation, inv_inv, mul_assoc, mul_assoc, map_mul_map_inv, mul_one]

/-- The logarithmic derivative depends only on the values near the point. -/
theorem logForm_congr {G G' : E → 𝔸} {x : E} (h : G =ᶠ[𝓝 x] G') (v : E) :
    logForm G x v = logForm G' x v := by
  rw [logForm, logForm, h.fderiv_eq, h.eq_of_nhds]

/-- A constant factor drops out of the logarithmic derivative. -/
theorem logForm_const_mul {G : E → 𝔸} {x : E} {a : 𝔸} (ha : IsUnit a) (hu : IsUnit (G x))
    (hG : DifferentiableAt ℝ G x) (v : E) : logForm (fun z => a * G z) x v = logForm G x v := by
  have e : Ring.inverse (a * G x) = Ring.inverse (G x) * Ring.inverse a := by
    refine left_inv_eq_right_inv (Ring.inverse_mul_cancel _ (ha.mul hu)) ?_
    rw [mul_assoc, ← mul_assoc (G x), Ring.mul_inverse_cancel _ hu, one_mul,
      Ring.mul_inverse_cancel _ ha]
  rw [logForm, e, fderiv_const_mul hG, _root_.smul_apply, smul_eq_mul, mul_assoc, ← mul_assoc _ a,
    Ring.inverse_mul_cancel _ ha, one_mul, logForm]

end LogForm

variable {g n : ℕ} {d : ZMod n} {m : ℕ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {F : P → IrreducibleRep g n d} {p : P}

/-- The cubic form of the loops of a family of representations is that of the relator. -/
theorem logCubic_relatorLoop (hF : ContDiffAt ℝ ∞ (fun q => entries (F q).1) p)
    {τ : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ →L[ℝ] ℝ} (v w : P) (t : ℝ) :
    logCubic τ (fun z : P × ℝ => relatorLoop d (entries (F z.1).1, z.2)) (p, t) (v, 0) (w, 0)
        (0, 1) =
      -variationCubic τ (fun z : P × ℝ => pathRep (entries (F z.1).1, z.2))
        (FreeGroup.mk (surfaceWord g)) (p, t) (v, 0) (w, 0) (0, 1) := by
  obtain ⟨R, hR⟩ : ∃ R, R = FreeGroup.mk (surfaceWord g) := ⟨_, rfl⟩
  have hf : ContDiffAt ℝ ∞ (fun z : P × ℝ => (entries (F z.1).1, z.2)) (p, t) :=
    (hF.comp (p, t) contDiffAt_fst).prodMk contDiffAt_snd
  have hρ : ∀ x, DifferentiableAt ℝ (fun z : P × ℝ => pathRep (entries (F z.1).1, z.2) x) (p, t) :=
    fun x => (ContDiffAt.comp (g := fun z => pathRep z x) (p, t)
      (contDiffAt_pathRep (F p).1 t x) hf).differentiableAt (by simp)
  rcases lt_or_ge t (1 / 2) with ht | ht
  · have ha : IsUnit (blockEmbed (n := n) (lineProj 0) (phase d 0 • 1)) :=
      ((isUnit_smul_iff (Units.mk0 (phase d 0) (Complex.exp_ne_zero _)) _).2 isUnit_one).map
        (blockHom (lineProj_mul_self 0))
    have he : (fun z : P × ℝ => relatorLoop d (entries (F z.1).1, z.2)) =ᶠ[𝓝 (p, t)] fun z =>
        blockEmbed (lineProj 0) (phase d 0 • 1) * pathRep (entries (F z.1).1, z.2) R⁻¹ := by
      filter_upwards [continuousAt_snd.eventually (gt_mem_nhds ht)] with z hz
      rw [relatorLoop, phase_of_le (by linarith), phase_of_le (by norm_num), hR]
    have h : ∀ a, logForm (fun z : P × ℝ => relatorLoop d (entries (F z.1).1, z.2)) (p, t) a =
        -variation (fun z : P × ℝ => pathRep (entries (F z.1).1, z.2)) (p, t) a R := fun a => by
      have hu : ∀ z : P × ℝ, IsUnit (pathRep (entries (F z.1).1, z.2) R⁻¹) := fun z =>
        (Group.isUnit R⁻¹).map (pathRep (entries (F z.1).1, z.2))
      have h1 := logForm_const_mul
        (G := fun z : P × ℝ => pathRep (entries (F z.1).1, z.2) R⁻¹) ha (hu (p, t)) (hρ R⁻¹) a
      have h2 := logForm_congr he a
      have h3 := logForm_map_inv (hρ R) (hρ R⁻¹) a
      rw [h2, h1, h3]
    rw [logCubic, h, h, h, cubicForm_neg, hR]
    rfl
  · have h1 : ∀ q, pathRep (entries (F q).1, t) R = 1 := fun q =>
      hR ▸ pathRep_relator _ (by linarith)
    have h2 : logForm (fun z : P × ℝ => relatorLoop d (entries (F z.1).1, z.2)) (p, t)
        (v, 0) = 0 := by
      have h : ∀ q, relatorLoop d (entries (F q).1, t) =
          blockEmbed (lineProj 0) (phase d t • 1) := fun q => by
        have h' := map_inv_mul_map (pathRep (entries (F q).1, t)) R
        rw [h1, mul_one] at h'
        rw [relatorLoop, ← hR, h', mul_one]
      have hd : DifferentiableAt ℝ (fun z : P × ℝ => relatorLoop d (entries (F z.1).1, z.2))
          (p, t) :=
        (ContDiffAt.comp (g := relatorLoop d) (p, t) (contDiffAt_relatorLoop (F p).1 t)
          hf).differentiableAt (by simp)
      rw [logForm_left hd]
      simp [logForm, h]
    have h3 : variation (fun z : P × ℝ => pathRep (entries (F z.1).1, z.2)) (p, t) (v, 0)
        R = 0 := by
      rw [variation, fderiv_left (hρ R)]
      simp [h1]
    rw [logCubic, variationCubic, h2, ← hR, h3]
    simp [cubicForm]

section Blocks

variable {μ : Type*} [Fintype μ] {M : ℕ} (A B : ℤ → ℤ → Matrix μ μ ℂ)

variable (M) in
/-- The matrix with the given blocks. -/
def ofBlocks : Matrix (μ × Fin M) (μ × Fin M) ℂ := Matrix.of fun i j => A i.2 j.2 i.1 j.1

/-- The product of two block matrices. -/
theorem ofBlocks_mul : ofBlocks M A * ofBlocks M B =
    ofBlocks M fun i k => ∑ j ∈ Finset.range M, A i j * B j k := by
  ext i k
  simp only [ofBlocks, Matrix.mul_apply, Matrix.of_apply, Matrix.sum_apply,
    Fintype.sum_prod_type_right]
  exact Fin.sum_univ_eq_sum_range (fun j => ∑ a, A i.2 j i.1 a * B j k.2 a k.1) M

/-- The trace of a block matrix. -/
theorem trace_ofBlocks : (ofBlocks M A).trace = ∑ i ∈ Finset.range M, (A i i).trace := by
  rw [Matrix.trace, Fintype.sum_prod_type_right]
  exact Fin.sum_univ_eq_sum_range (fun i => (A i i).trace) M

end Blocks

section Curvature

variable {F : ℝ × ℝ → IrreducibleRep g n d}
  (hm : ∀ ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d), ∀ s ∈ Icc (0 : ℝ) 1,
    ∀ t ∈ Icc (0 : ℝ) 1, IsUnit (relatorFamily d m ((entries ρ, s), t)))
  (hF : ∀ᶠ q in 𝓝 0, ContDiffAt ℝ ∞ (fun q => entries (F q).1) q)

include hm hF

/-- The exterior derivative of the one-form. -/
theorem fderiv_relatorForm_sub (v w : ℝ × ℝ) :
    fderiv ℝ (fun q => relatorForm d m (entries (F q).1) (fderiv ℝ (fun q => entries (F q).1) q w))
        0 v -
      fderiv ℝ (fun q => relatorForm d m (entries (F q).1)
        (fderiv ℝ (fun q => entries (F q).1) q v)) 0 w =
      -(4 * π)⁻¹ * (2 * (∫ t in (0 : ℝ)..1, reTrace (Fin n × Fin 2) (logForm (fun z : (ℝ × ℝ) × ℝ =>
          relatorFamily d m ((entries (F z.1).1, 1), z.2)) (0, t) (v, 0) *
        fderiv ℝ (fun z => logForm (fun z : (ℝ × ℝ) × ℝ =>
          relatorFamily d m ((entries (F z.1).1, 1), z.2)) z (w, 0)) (0, t) (0, 1))) +
        (wordForm (reTrace (Fin n × Fin 2))
            (fun z : (ℝ × ℝ) × ℝ => pathRep (entries (F z.1).1, z.2)) (surfaceWord g) (0, 0)
            (v, 0) (w, 0) -
          wordForm (reTrace (Fin n × Fin 2))
            (fun z : (ℝ × ℝ) × ℝ => pathRep (entries (F z.1).1, z.2)) (surfaceWord g) (0, 1)
            (v, 0) (w, 0))) := by
  let τ := reTrace (Fin n × Fin 2)
  let G (z : ((ℝ × ℝ) × ℝ) × ℝ) := relatorFamily d m ((entries (F z.1.1).1, z.1.2), z.2)
  let ρ (z : (ℝ × ℝ) × ℝ) := pathRep (entries (F z.1).1, z.2)
  have hf := hF.self_of_nhds
  have hG : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ ∞ G ((0, s), t) ∧ IsUnit (G ((0, s), t)) := fun s hs t ht =>
    ⟨(contDiffAt_relatorFamily m (F 0).1 s t).comp
      (f := fun z : ((ℝ × ℝ) × ℝ) × ℝ => ((entries (F z.1.1).1, z.1.2), z.2)) ((0, s), t)
      (((hf.comp ((0, s), t) (contDiffAt_fst.comp _ contDiffAt_fst)).prodMk
        (contDiffAt_snd.comp _ contDiffAt_fst)).prodMk contDiffAt_snd), hm _ s hs t ht⟩
  have hρ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ContDiffAt ℝ ∞ (fun z => ρ z x) (0, t) := fun t _ x =>
    (contDiffAt_pathRep (F 0).1 t x).comp (f := fun z : (ℝ × ℝ) × ℝ => (entries (F z.1).1, z.2))
      (0, t) ((hf.comp (0, t) contDiffAt_fst).prodMk contDiffAt_snd)
  have h1 : ∀ v, (fun q => relatorForm d m (entries (F q).1)
      (fderiv ℝ (fun q => entries (F q).1) q v)) =ᶠ[𝓝 0]
        fun q => -(4 * π)⁻¹ * loopPrimitive τ ρ G q v := fun v => hF.mono fun q hq => by
    beta_reduce
    rw [relatorForm, ← loopPrimitive_comp (f := fun q => entries (F q).1)
      (hq.differentiableAt (by simp))
      (fun s _ t _ => (contDiffAt_relatorFamily m (F q).1 s t).differentiableAt (by simp))
      fun t _ x => (contDiffAt_pathRep (F q).1 t x).differentiableAt (by simp)]
  have h2 : ∀ v, DifferentiableAt ℝ (fun q => loopPrimitive τ ρ G q v) 0 := fun v =>
    ((contDiffAt_loopPrimitive hG hρ v).comp (f := fun q => (q, v)) 0
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
  have h0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v r,
      logForm (fun z : (ℝ × ℝ) × ℝ => relatorLoop d (entries (F z.1).1, z.2)) (0, t) (v, r) =
        logForm G ((0, 0), t) ((v, 0), r) := fun t ht v r => by
    have h : (fun z : (ℝ × ℝ) × ℝ => relatorLoop d (entries (F z.1).1, z.2)) =
        fun z => G ((z.1, 0), z.2) := funext fun z => by simp [G, relatorFamily]
    rw [h]
    exact logForm_comp (x := (0, t)) (f := fun z : (ℝ × ℝ) × ℝ => ((z.1, (0 : ℝ)), z.2))
      ((hG 0 (by simp) t ht).1.differentiableAt (by simp))
      ((hasFDerivAt_fst.prodMk (hasFDerivAt_const _ _)).prodMk hasFDerivAt_snd) (v, r)
  have h3 := fderiv_loopPrimitive_sub (τ := τ) (fun a b => congrArg Complex.re (trace_mul_comm a b))
    hG (Eventually.of_forall fun q s => relatorFamily_one m (F q).1 s) hρ v w fun t ht => by
      have h := logCubic_relatorLoop (d := d) hf (τ := τ) v w t
      rwa [logCubic, h0 t ht, h0 t ht, h0 t ht] at h
  rw [(h1 w).fderiv_eq, (h1 v).fderiv_eq, fderiv_const_mul (h2 w), fderiv_const_mul (h2 v),
    _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub, h3]
  rfl

/-- The trace of the commutator of two derivatives of the idempotents. -/
theorem trace_relatorIdem_mul {v w : ℝ × ℝ}
    {Q₁ Q₂ : Matrix ((Fin n × Fin 2) × Fin (2 * m)) ((Fin n × Fin 2) × Fin (2 * m)) ℂ}
    (hQ₁ : ∀ i j, Q₁ i j = fderiv ℝ (fun q => relatorIdem d m (entries (F q).1) i j) 0 v)
    (hQ₂ : ∀ i j, Q₂ i j = fderiv ℝ (fun q => relatorIdem d m (entries (F q).1) i j) 0 w) :
    (relatorIdem d m (entries (F 0).1) * (Q₁ * Q₂ - Q₂ * Q₁)).trace =
      -(2 * π * Complex.I)⁻¹ * ∫ t in (0 : ℝ)..1, matrixTraceCLM (Fin n × Fin 2)
        (logForm (fun z : (ℝ × ℝ) × ℝ => poly (2 * m) (relatorPoly d m (entries (F z.1).1)) z.2)
            (0, t) (v, 0) *
          fderiv ℝ (fun z => logForm (fun z : (ℝ × ℝ) × ℝ =>
            poly (2 * m) (relatorPoly d m (entries (F z.1).1)) z.2) z (w, 0)) (0, t) (0, 1)) := by
  let T (q : ℝ × ℝ) := toeplitz (2 * m) (relatorPoly d m (entries (F q).1))
  have hq : ∀ s, ContDiffAt ℝ ∞ (fun q => relatorPoly d m (entries (F q).1) s) 0 := fun s =>
    ContDiffAt.comp (g := fun x => relatorPoly d m x s) (0 : ℝ × ℝ)
      (contDiffAt_relatorPoly m (F 0).1 s) hF.self_of_nhds
  have hp : ∀ q, IsPolynomial (2 * m) (relatorPoly d m (entries (F q).1)) := fun q =>
    isPolynomial_trunc m _
  have hu := isUnit_poly_relatorPoly (hm (F 0).1)
  rw [← sum_trace_toeplitz hq hu hp (τ := matrixTraceCLM (Fin n × Fin 2)) trace_mul_comm v w]
  have hQ : ∀ {Q : Matrix ((Fin n × Fin 2) × Fin (2 * m)) ((Fin n × Fin 2) × Fin (2 * m)) ℂ} {v},
      (∀ i j, Q i j = fderiv ℝ (fun q => relatorIdem d m (entries (F q).1) i j) 0 v) →
        Q = ofBlocks (2 * m) fun i j => fderiv ℝ (fun q => T q i j) 0 v := fun h => by
    ext i j
    have h' := ((Matrix.entryLinearMap ℝ ℂ i.1 j.1).toContinuousLinearMap.hasFDerivAt.comp
      (0 : ℝ × ℝ)
      ((contDiffAt_toeplitz hq hu hp i.2 j.2).differentiableAt (by simp)).hasFDerivAt).fderiv
    exact (h i j).trans (congrArg (fun L : ℝ × ℝ →L[ℝ] ℂ => L _) h')
  rw [hQ hQ₁, hQ hQ₂, mul_sub, ← mul_assoc, ← mul_assoc, trace_sub]
  have e : relatorIdem d m (entries (F 0).1) = ofBlocks (2 * m) (T 0) := rfl
  rw [e]
  simp only [ofBlocks_mul, trace_ofBlocks, trace_sum]
  rfl

/-- The pairing of the logarithmic derivatives of the partial sums is that of the polynomials. -/
theorem integral_relatorFamily (v w : ℝ × ℝ) :
    ∫ t in (0 : ℝ)..1, reTrace (Fin n × Fin 2) (logForm (fun z : (ℝ × ℝ) × ℝ =>
          relatorFamily d m ((entries (F z.1).1, 1), z.2)) (0, t) (v, 0) *
        fderiv ℝ (fun z => logForm (fun z : (ℝ × ℝ) × ℝ =>
          relatorFamily d m ((entries (F z.1).1, 1), z.2)) z (w, 0)) (0, t) (0, 1)) =
      (∫ t in (0 : ℝ)..1, matrixTraceCLM (Fin n × Fin 2)
        (logForm (fun z : (ℝ × ℝ) × ℝ => poly (2 * m) (relatorPoly d m (entries (F z.1).1)) z.2)
            (0, t) (v, 0) *
          fderiv ℝ (fun z => logForm (fun z : (ℝ × ℝ) × ℝ =>
            poly (2 * m) (relatorPoly d m (entries (F z.1).1)) z.2) z (w, 0)) (0, t)
              (0, 1))).re := by
  let E (z : (ℝ × ℝ) × ℝ) := relatorFamily d m ((entries (F z.1).1, 1), z.2)
  let G (z : (ℝ × ℝ) × ℝ) := poly (2 * m) (relatorPoly d m (entries (F z.1).1)) z.2
  have hG : ∀ q, ContDiffAt ℝ ∞ (fun q => entries (F q).1) q → ∀ t, ContDiffAt ℝ ∞ G (q, t) :=
    fun q hq t => contDiffAt_poly (q := fun q => relatorPoly d m (entries (F q).1))
      (fun s => ContDiffAt.comp (g := fun x => relatorPoly d m x s) q
        (contDiffAt_relatorPoly m (F q).1 s) hq) t
  have hu : ∀ z, IsUnit (G z) := fun z => isUnit_poly_relatorPoly (hm (F z.1).1) z.2
  have hE : ∀ᶠ q in 𝓝 0, ∀ t v, logForm E (q, t) (v, 0) = logForm G (q, t) (v, 0) := by
    filter_upwards [hF] with q hq t v
    have e : E = fun z => (char (-m) z.2 • 1 : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) * G z :=
      funext fun z => by simp [E, G, relatorFamily, laurent, relatorPoly]
    have hd := (hG q hq t).differentiableAt (by simp)
    have hc : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × ℝ =>
        (char (-m) z.2 • 1 : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ)) (q, t) :=
      ((contDiff_char _).contDiffAt.comp (q, t) contDiffAt_snd).smul contDiffAt_const
    have h0 : char (-m) t ≠ 0 := Complex.exp_ne_zero _
    have hd' : DifferentiableAt ℝ (fun z => char (-m) z.2 • 1 * G z) (q, t) :=
      (hc.differentiableAt (by simp)).mul hd
    rw [e, logForm_left hd', logForm_left hd]
    exact logForm_const_mul (G := fun q => G (q, t))
      ((isUnit_smul_iff (Units.mk0 _ h0) _).2 isUnit_one) (hu (q, t))
      (DifferentiableAt.comp (g := G) (f := fun q => (q, t)) q hd (by fun_prop)) v
  have hf := hF.self_of_nhds
  have hI := intervalIntegrable_of_contDiffAt (p := (0 : ℝ × ℝ))
    (f := fun z => matrixTraceCLM (Fin n × Fin 2) (logForm G z (v, 0) *
      fderiv ℝ (fun z => logForm G z (w, 0)) z (0, 1))) fun t _ =>
      ((matrixTraceCLM (Fin n × Fin 2)).restrictScalars ℝ).contDiff.contDiffAt.comp ((0 : ℝ × ℝ), t)
        ((contDiffAt_logForm (hG 0 hf t) (hu _) _).mul
          (contDiffAt_fderiv_apply (contDiffAt_logForm (hG 0 hf t) (hu _) _) _))
  refine (intervalIntegral.integral_congr fun t _ => ?_).trans
    (Complex.reCLM.intervalIntegral_comp_comm hI)
  have h : (fun z => logForm E z (w, 0)) =ᶠ[𝓝 (0, t)] fun z => logForm G z (w, 0) :=
    (continuousAt_fst.eventually hE).mono fun z hz => hz z.2 w
  exact congrArg Complex.re (congrArg (matrixTraceCLM (Fin n × Fin 2))
    (congrArg₂ (· * ·) (hE.self_of_nhds t v) (by rw [h.fderiv_eq])))

/-- **The curvature of the idempotents of the representations**, with the exterior derivative of the
one-form, is a multiple of the pairing of Atiyah and Bott. -/
theorem curvature_relatorIdem {c c' : (F 0).tangentCocycles}
    {Q₁ Q₂ : Matrix ((Fin n × Fin 2) × Fin (2 * m)) ((Fin n × Fin 2) × Fin (2 * m)) ℂ}
    (hQ₁ : ∀ i j, Q₁ i j = fderiv ℝ (fun q => relatorIdem d m (entries (F q).1) i j) 0 (1, 0))
    (hQ₂ : ∀ i j, Q₂ i j = fderiv ℝ (fun q => relatorIdem d m (entries (F q).1) i j) 0 (0, 1))
    (hc : ∀ x, c.1 (FreeGroup.of x) = Matrix.of (fderiv ℝ (fun q => entries (F q).1) 0 (1, 0) x) *
      star ((F 0).holonomy (FreeGroup.of x)))
    (hc' : ∀ x, c'.1 (FreeGroup.of x) = Matrix.of (fderiv ℝ (fun q => entries (F q).1) 0 (0, 1) x) *
      star ((F 0).holonomy (FreeGroup.of x))) :
    (relatorIdem d m (entries (F 0).1) * (Q₁ * Q₂ - Q₂ * Q₁)).trace.im +
      (fderiv ℝ (fun q => relatorForm d m (entries (F q).1)
          (fderiv ℝ (fun q => entries (F q).1) q (0, 1))) 0 (1, 0) -
        fderiv ℝ (fun q => relatorForm d m (entries (F q).1)
          (fderiv ℝ (fun q => entries (F q).1) q (1, 0))) 0 (0, 1)) =
      -(2 * π) * (2 * atiyahBottPairing c c') := by
  have h1 := wordForm_pathRep_zero F c c' hF hc hc'
  have h2 := wordForm_pathRep_one hF (1, 0) (0, 1)
  have h3 : ∀ z : ℂ, (-(2 * π * Complex.I)⁻¹ * z).im = (2 * π)⁻¹ * z.re := fun z => by
    have h : -(2 * π * Complex.I)⁻¹ = ((2 * π)⁻¹ : ℝ) * Complex.I := by
      rw [_root_.mul_inv_rev, Complex.inv_I]
      push_cast
      ring
    rw [h, mul_assoc, Complex.im_ofReal_mul, Complex.I_mul_im]
  rw [fderiv_relatorForm_sub hm hF, trace_relatorIdem_mul hm hF hQ₁ hQ₂,
    integral_relatorFamily hm hF, h3, h1, h2]
  field_simp
  ring

end Curvature

end FurtherTheory.Faithful
