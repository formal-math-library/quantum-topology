/-
Operators of first order on sections over the cylinder, and their conjugates by exponential
functions of the time.
-/
import Canon.Lemmas.InstantonFloer.Admissible.SobolevSections.TimeFunctions

/-!
# Operators of first order over the cylinder

The operators that the instanton equations give over the cylinder `ℝ × M` are of first order in the
time and bounded from `L²₁` to `L²`.  They need not be local on `M`, as the perturbations are not.
The conjugate of such an operator by an exponential function of the time differs from it by a term
of order zero.  So it is bounded from `exp (-ε t) L²₁` to `exp (-ε t) L²` for each weight `ε`.

## Main definitions

* `InstantonFloer.Admissible.IsCylinderOperator`: the operators of first order.
* `InstantonFloer.Admissible.expConj`: the conjugate of an operator.

## Main results

* `InstantonFloer.Admissible.IsCylinderOperator.conj`: the conjugate is of first order.
* `InstantonFloer.Admissible.IsCylinderOperator.exists_totalNormSq_le`: the operator is bounded for
  each weight.
* `InstantonFloer.Admissible.IsFirstOrder.isCylinderOperator`: differential operators.
-/

open scoped Manifold ContDiff Topology NNReal ENNReal
open Set Filter MeasureTheory
open InstantonWeb FurtherProofs.InstantonKnot.Official

noncomputable section

set_option maxSynthPendingDepth 3

namespace InstantonFloer.Admissible

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}
  {P : BifoldBundle A} {ε B : ℝ} {k : ℕ} {θ : ℝ → ℝ}
  {K : Finset A.Index × (A.Index → Set (Coord 3))} {D : (ℝ → FramePair A) → ℝ → FramePair A}

/-- The weight as a function of the time. -/
theorem totalNormSq_eq_timeMul (K : Finset A.Index × (A.Index → Set (Coord 3))) (ε : ℝ) (k : ℕ)
    (u : ℝ → FramePair A) :
    totalNormSq K ε k u = totalNormSq K 0 k (timeMul (fun t => Real.exp (ε * t)) u) := by
  simp only [totalNormSq, normSq, valueAt_timeMul, zero_mul, Real.exp_zero, one_smul]

/-- The norm of a sum. -/
theorem totalNormSq_add_le (hK : K ∈ compactCovers A) {u v : ℝ → FramePair A}
    (hu : u ∈ testSections P) (hv : v ∈ testSections P) :
    totalNormSq K ε k (u + v) ≤ 2 * (totalNormSq K ε k u + totalNormSq K ε k v) := by
  rw [totalNormSq, totalNormSq, totalNormSq, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi =>
    normSq_add_le (hu.2.1 i) (hv.2.1 i) (hK.1 i hi).1 (hK.1 i hi).2

/-- The product with a bounded function of the time is bounded. -/
theorem totalNormSq_timeMul_le (K : Finset A.Index × (A.Index → Set (Coord 3)))
    (hθ : ∀ t, |θ t| ≤ B) (ε : ℝ) (u : ℝ → FramePair A) :
    totalNormSq K ε 0 (timeMul θ u) ≤ ENNReal.ofReal (B ^ 2) * totalNormSq K ε 0 u := by
  rw [totalNormSq, totalNormSq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [normSq, zero_add, Finset.sum_range_one, enorm_iteratedFDeriv_zero]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun p => ?_
  have h1 {F : Type} [NormedAddCommGroup F] (x : F) : ‖x‖ₑ ^ 2 = ENNReal.ofReal (‖x‖ ^ 2) := by
    rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  rw [valueAt_timeMul, smul_comm, h1, h1, ← ENNReal.ofReal_mul (by positivity), norm_smul, mul_pow]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (hθ p.1) 2) (by positivity))

/-- The product with a function that changes the weight is bounded. -/
theorem IsWeightChange.totalNormSq_timeMul_le {ε' : ℝ} (hθ : IsWeightChange ε ε' θ B) (hk : k ≤ 1)
    (hK : K ∈ compactCovers A) {φ : ℝ → FramePair A} (hφ : φ ∈ testSections P) :
    totalNormSq K ε' k (timeMul θ φ) ≤ ENNReal.ofReal (3 * B ^ 2) * totalNormSq K ε k φ := by
  rw [totalNormSq, totalNormSq, Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => hθ.normSq_timeMul_le hk hφ (hK.1 i hi).1 (hK.1 i hi).2

/-- The commutator of an operator with the time: its symbol in the direction of the time. -/
def timeSymbol (D : (ℝ → FramePair A) → ℝ → FramePair A) (u : ℝ → FramePair A) : ℝ → FramePair A :=
  D (timeMul id u) - timeMul id (D u)

/-- **The operators of first order over the cylinder**: linear maps of the smooth sections with
compact support which are bounded from `L²₁` to `L²` and of first order in the time, so that the
commutator with a function `θ` of the time is the product of `θ'` and of a fixed operator. -/
structure IsCylinderOperator (P : BifoldBundle A) (D : (ℝ → FramePair A) → ℝ → FramePair A) :
    Prop where
  mem_testSections : ∀ φ ∈ testSections P, D φ ∈ testSections P
  isLinearMap : IsLinearMap ℝ fun φ : testSubmodule P => D φ
  timeMul_eq : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → ∀ φ ∈ testSections P,
    D (timeMul θ φ) = timeMul θ (D φ) + timeMul (deriv θ) (timeSymbol D φ)
  exists_le : ∀ K ∈ compactCovers A, ∃ c : ℝ≥0, ∀ φ ∈ testSections P,
    totalNormSq K 0 0 (D φ) ≤ c * totalNormSq K 0 1 φ

section Weights

variable (hm : ∀ φ ∈ testSections P, D φ ∈ testSections P)
  (ht : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → ∀ φ ∈ testSections P,
    D (timeMul θ φ) = timeMul θ (D φ) + timeMul (deriv θ) (timeSymbol D φ))
  {φ : ℝ → FramePair A} (hφ : φ ∈ testSections P)

include hm hφ in
private theorem timeSymbol_mem : timeSymbol D φ ∈ testSections P :=
  (testSubmodule P).sub_mem (hm _ (timeMul_mem_testSections contDiff_id hφ))
    (timeMul_mem_testSections contDiff_id (hm φ hφ))

include ht hφ in
/-- The symbol commutes with functions of the time. -/
private theorem timeSymbol_timeMul (hθ : ContDiff ℝ ∞ θ) :
    timeSymbol D (timeMul θ φ) = timeMul θ (timeSymbol D φ) := by
  have h1 : timeMul id (timeMul θ φ) = timeMul (fun t => t * θ t) φ :=
    funext fun t => smul_smul t (θ t) (φ t)
  have h2 (t : ℝ) : deriv (fun t => t * θ t) t = θ t + t * deriv θ t := by
    have h3 := (hasDerivAt_id' t).fun_mul (hθ.differentiable (by simp) t).hasDerivAt
    simpa using h3.deriv
  rw [timeSymbol, h1, ht (fun t => t * θ t) (contDiff_id.mul hθ) φ hφ, ht θ hθ φ hφ]
  funext t
  simp only [timeMul, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.sub_apply, h2, id]
  module

variable (hK : K ∈ compactCovers A) (hb : ∃ c : ℝ≥0, ∀ φ ∈ testSections P,
  totalNormSq K ε 0 (D φ) ≤ c * totalNormSq K ε 1 φ)

include hm ht hK hb

/-- The symbol is bounded. -/
private theorem exists_timeSymbol_le : ∃ c : ℝ≥0, ∀ φ ∈ testSections P,
    totalNormSq K ε 0 (timeSymbol D φ) ≤ c * totalNormSq K ε 1 φ := by
  obtain ⟨c, hc⟩ := hb
  have hs : IsWeightChange ε ε Real.sin 1 :=
    ⟨Real.contDiff_sin, fun t => by simpa using Real.abs_sin_le_one t, fun t => by
      simpa using Real.abs_cos_le_one t⟩
  have hs' : IsWeightChange ε ε Real.cos 1 :=
    ⟨Real.contDiff_cos, fun t => by simpa using Real.abs_cos_le_one t, fun t => by
      simpa using Real.abs_sin_le_one t⟩
  have h1 {θ η : ℝ → ℝ} (hθ : IsWeightChange ε ε θ 1) (hη : ∀ t, |η t| ≤ 1) {φ : ℝ → FramePair A}
      (hφ : φ ∈ testSections P) : totalNormSq K ε 0 (timeMul η (D (timeMul θ φ))) ≤
        c * (ENNReal.ofReal 3 * totalNormSq K ε 1 φ) := by
    refine (totalNormSq_timeMul_le K hη ε _).trans ?_
    have h2 := (hc _ (timeMul_mem_testSections hθ.contDiff hφ)).trans
      (mul_le_mul' le_rfl (hθ.totalNormSq_timeMul_le le_rfl hK hφ))
    simpa using h2
  refine ⟨12 * c, fun φ hφ => ?_⟩
  have h2 : timeSymbol D φ = timeMul Real.cos (D (timeMul Real.sin φ)) +
      timeMul (-Real.sin) (D (timeMul Real.cos φ)) := by
    rw [ht _ Real.contDiff_sin _ hφ, ht _ Real.contDiff_cos _ hφ]
    funext t
    simp only [timeMul, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.neg_apply, Real.deriv_sin,
      Real.deriv_cos]
    conv_lhs => rw [← one_smul ℝ (timeSymbol D φ t), ← Real.sin_sq_add_cos_sq t]
    module
  rw [h2]
  have hm' {θ η : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hη : ContDiff ℝ ∞ η) :
      timeMul η (D (timeMul θ φ)) ∈ testSections P :=
    timeMul_mem_testSections hη (hm _ (timeMul_mem_testSections hθ hφ))
  refine (totalNormSq_add_le hK (hm' Real.contDiff_sin Real.contDiff_cos)
    (hm' Real.contDiff_cos Real.contDiff_sin.neg)).trans ?_
  refine (mul_le_mul' le_rfl (add_le_add (h1 hs Real.abs_cos_le_one hφ) (h1 hs' (fun t => by
    simpa using Real.abs_sin_le_one t) hφ))).trans_eq ?_
  push_cast
  rw [ENNReal.ofReal_ofNat]
  ring

/-- **An operator that is bounded for one weight** is bounded for each weight. -/
theorem exists_totalNormSq_le_of_weight (ε' : ℝ) : ∃ c : ℝ≥0, ∀ φ ∈ testSections P,
    totalNormSq K ε' 0 (D φ) ≤ c * totalNormSq K ε' 1 φ := by
  obtain ⟨c', hc'⟩ := exists_timeSymbol_le hm ht hK hb
  obtain ⟨c, hc⟩ := hb
  let η := ε' - ε
  let e (t : ℝ) : ℝ := Real.exp (η * t)
  have he : ContDiff ℝ ∞ e := (contDiff_const.mul contDiff_id).exp
  have h1 (k : ℕ) (u : ℝ → FramePair A) :
      totalNormSq K ε' k u = totalNormSq K ε k (timeMul e u) := by
    rw [totalNormSq_eq_timeMul, totalNormSq_eq_timeMul K ε]
    refine congrArg _ (funext fun t => ?_)
    refine Eq.trans ?_ (smul_smul (Real.exp (ε * t)) (e t) (u t)).symm
    rw [← Real.exp_add, ← add_mul, add_sub_cancel]
    rfl
  refine ⟨2 * (c + (η ^ 2).toNNReal * c'), fun φ hφ => ?_⟩
  have hψ := timeMul_mem_testSections he hφ
  have h2 : timeMul e (D φ) =
      D (timeMul e φ) + timeMul (fun _ => -η) (timeSymbol D (timeMul e φ)) := by
    have h3 (t : ℝ) : deriv e t = η * e t := by
      have h4 := ((hasDerivAt_id t).const_mul η).exp
      refine h4.deriv.trans ?_
      simp [e, mul_comm]
    rw [timeSymbol_timeMul ht hφ he, ht e he φ hφ]
    funext t
    simp only [timeMul, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, h3]
    module
  rw [h1, h1, h2]
  refine (totalNormSq_add_le hK (hm _ hψ) (timeMul_mem_testSections contDiff_const
    (timeSymbol_mem hm hψ))).trans ?_
  have h3 := (totalNormSq_timeMul_le K (θ := fun _ => -η) (B := |η|) (fun _ => (abs_neg η).le) ε
    (timeSymbol D (timeMul e φ))).trans (mul_le_mul' le_rfl (hc' _ hψ))
  refine (mul_le_mul' le_rfl (add_le_add (hc _ hψ) h3)).trans_eq ?_
  rw [sq_abs, ENNReal.ofReal]
  push_cast
  ring

end Weights

/-- The conjugate of the operator `D` by the function `exp (g t)` of the time. -/
def expConj (g : ℝ → ℝ) (D : (ℝ → FramePair A) → ℝ → FramePair A) (u : ℝ → FramePair A) :
    ℝ → FramePair A :=
  timeMul (fun t => Real.exp (g t)) (D (timeMul (fun t => Real.exp (-g t)) u))

theorem expConj_timeMul (g : ℝ → ℝ) (D : (ℝ → FramePair A) → ℝ → FramePair A)
    (u : ℝ → FramePair A) : expConj g D (timeMul (fun t => Real.exp (g t)) u) =
      timeMul (fun t => Real.exp (g t)) (D u) := by
  have h : timeMul (fun t => Real.exp (-g t)) (timeMul (fun t => Real.exp (g t)) u) = u :=
    funext fun t => (smul_smul _ _ _).trans (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero,
      one_smul])
  rw [expConj, h]

theorem timeMul_expConj (g : ℝ → ℝ) (D : (ℝ → FramePair A) → ℝ → FramePair A)
    (u : ℝ → FramePair A) : timeMul (fun t => Real.exp (-g t)) (expConj g D u) =
      D (timeMul (fun t => Real.exp (-g t)) u) :=
  funext fun t => (smul_smul _ _ _).trans (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero,
    one_smul])

namespace IsCylinderOperator

section T2

variable [T2Space M]

/-- **One cover and one weight** are enough. -/
theorem of_le (hm : ∀ φ ∈ testSections P, D φ ∈ testSections P)
    (hl : IsLinearMap ℝ fun φ : testSubmodule P => D φ)
    (ht : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → ∀ φ ∈ testSections P,
      D (timeMul θ φ) = timeMul θ (D φ) + timeMul (deriv θ) (timeSymbol D φ))
    (hK : K ∈ compactCovers A) {c : ℝ≥0}
    (hc : ∀ φ ∈ testSections P, totalNormSq K ε 0 (D φ) ≤ c * totalNormSq K ε 1 φ) :
    IsCylinderOperator P D := by
  refine ⟨hm, hl, ht, fun K' hK' => exists_totalNormSq_le_of_weight (ε := ε) hm ht hK' ?_ 0⟩
  obtain ⟨c₀, h₀, hc₀⟩ := exists_totalNormSq_le P hK' hK ε 0
  obtain ⟨c₁, h₁, hc₁⟩ := exists_totalNormSq_le P hK hK' ε 1
  lift c₀ to ℝ≥0 using h₀
  lift c₁ to ℝ≥0 using h₁
  refine ⟨c₀ * (c * c₁), fun φ hφ => (hc₀ _ (hm φ hφ)).trans ?_⟩
  push_cast
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul' le_rfl ((hc φ hφ).trans (mul_le_mul' le_rfl (hc₁ φ hφ)))

end T2

variable (h : IsCylinderOperator P D) {g : ℝ → ℝ} {φ ψ : ℝ → FramePair A}

include h

theorem map_sub (hφ : φ ∈ testSections P) (hψ : ψ ∈ testSections P) : D (φ - ψ) = D φ - D ψ :=
  h.isLinearMap.map_sub ⟨φ, hφ⟩ ⟨ψ, hψ⟩

/-- The conjugate differs by a term of order zero. -/
theorem expConj_eq (hg : ContDiff ℝ ∞ g) (hφ : φ ∈ testSections P) :
    expConj g D φ = D φ - timeMul (deriv g) (timeSymbol D φ) := by
  have h1 (t : ℝ) : deriv (fun t => Real.exp (-g t)) t = -(Real.exp (-g t) * deriv g t) := by
    rw [(hg.differentiable (by simp) t).hasDerivAt.fun_neg.exp.deriv, mul_neg]
  rw [expConj, h.timeMul_eq (fun t => Real.exp (-g t)) hg.neg.exp φ hφ]
  funext t
  have h2 : Real.exp (g t) * Real.exp (-g t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  simp only [timeMul, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.sub_apply, h1]
  linear_combination (norm := module) h2 • (D φ t - deriv g t • timeSymbol D φ t)

/-- The conjugates by the powers of the function are an affine family. -/
theorem expConj_mul (hg : ContDiff ℝ ∞ g) (hφ : φ ∈ testSections P) (τ : ℝ) :
    expConj (fun t => τ * g t) D φ = D φ + τ • (expConj g D φ - D φ) := by
  rw [h.expConj_eq (contDiff_const.mul hg) hφ, h.expConj_eq hg hφ]
  funext t
  simp only [timeMul, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    deriv_const_mul τ (hg.differentiable (by simp) t)]
  module

/-- **The conjugate** of an operator of first order by an exponential function is of first order. -/
theorem conj (hg : ContDiff ℝ ∞ g) (hB : ∀ t, |deriv g t| ≤ B) :
    IsCylinderOperator P (expConj g D) where
  mem_testSections φ hφ := timeMul_mem_testSections hg.exp
    (h.mem_testSections _ (timeMul_mem_testSections hg.neg.exp hφ))
  isLinearMap := by
    have h1 (φ : testSubmodule P) := timeMul_mem_testSections hg.neg.exp φ.2
    refine ⟨fun φ ψ => ?_, fun c φ => ?_⟩
    · simp only [expConj, Submodule.coe_add, map_add]
      exact (congrArg _ (h.isLinearMap.map_add ⟨_, h1 φ⟩ ⟨_, h1 ψ⟩)).trans (map_add _ _ _)
    · simp only [expConj, Submodule.coe_smul, _root_.map_smul]
      exact (congrArg _ (h.isLinearMap.map_smul c ⟨_, h1 φ⟩)).trans (_root_.map_smul _ _ _)
  timeMul_eq θ hθ φ hφ := by
    have h1 (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ) : expConj g D (timeMul θ φ) =
        timeMul θ (expConj g D φ) + timeMul (deriv θ) (timeSymbol D φ) := by
      rw [h.expConj_eq hg (timeMul_mem_testSections hθ hφ), h.expConj_eq hg hφ,
        timeSymbol_timeMul h.timeMul_eq hφ hθ, h.timeMul_eq θ hθ φ hφ]
      funext t
      simp only [timeMul, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.sub_apply]
      module
    have h2 : timeSymbol (expConj g D) φ = timeSymbol D φ := by
      rw [timeSymbol, h1 id contDiff_id, add_sub_cancel_left]
      funext t
      simp [timeMul]
    rw [h1 θ hθ, h2]
  exists_le K hK := by
    obtain ⟨c, hc⟩ := h.exists_le K hK
    obtain ⟨c', hc'⟩ := exists_timeSymbol_le h.mem_testSections h.timeMul_eq hK (h.exists_le K hK)
    have hg' : ContDiff ℝ ∞ fun t => -deriv g t := (contDiff_infty_iff_deriv.1 hg).2.neg
    refine ⟨2 * (c + (B ^ 2).toNNReal * c'), fun φ hφ => ?_⟩
    have h1 : expConj g D φ = D φ + timeMul (fun t => -deriv g t) (timeSymbol D φ) := by
      rw [h.expConj_eq hg hφ, sub_eq_add_neg]
      exact congrArg (D φ + ·) (funext fun t => (neg_smul (deriv g t) (timeSymbol D φ t)).symm)
    rw [h1]
    refine (totalNormSq_add_le hK (h.mem_testSections φ hφ) (timeMul_mem_testSections hg'
      (timeSymbol_mem h.mem_testSections hφ))).trans ?_
    have h2 := (totalNormSq_timeMul_le K (θ := fun t => -deriv g t) (fun t => (abs_neg _).trans_le
      (hB t)) 0 (timeSymbol D φ)).trans (mul_le_mul' le_rfl (hc' φ hφ))
    refine (mul_le_mul' le_rfl (add_le_add (hc φ hφ) h2)).trans_eq ?_
    rw [ENNReal.ofReal]
    push_cast
    ring

/-- **The operator is bounded** for each weight. -/
theorem exists_totalNormSq_le (hK : K ∈ compactCovers A) (ε : ℝ) : ∃ c : ℝ≥0∞, c ≠ ⊤ ∧
    ∀ φ ∈ testSections P, totalNormSq K ε 0 (D φ) ≤ c * totalNormSq K ε 1 φ :=
  let ⟨c, hc⟩ := exists_totalNormSq_le_of_weight h.mem_testSections h.timeMul_eq hK
    (h.exists_le K hK) ε
  ⟨c, ENNReal.coe_ne_top, hc⟩

/-- The difference of two images. -/
theorem isImage_sub {u u' w w' : SectionClass A} (hu : IsImage P ε D u w)
    (hu' : IsImage P ε D u' w') : IsImage P ε D (u - u') (w - w') := by
  obtain ⟨v, x, φ, rfl, rfl, hφ, h1, h2⟩ := hu
  obtain ⟨v', x', φ', rfl, rfl, hφ', h1', h2'⟩ := hu'
  refine ⟨v - v', x - x', fun n => φ n - φ' n, rfl, rfl, fun n =>
    (testSubmodule P).sub_mem (hφ n) (hφ' n), h1.sub h1' hφ hφ', ?_⟩
  simpa only [h.map_sub (hφ _) (hφ' _)] using h2.sub h2' (fun n => h.mem_testSections _ (hφ n))
    fun n => h.mem_testSections _ (hφ' n)

/-- The extension gives the only image. -/
theorem isImage_iff [T2Space M] [CompactSpace M] {u w : SectionClass A}
    (hu : u ∈ sobolevSpace P ε 1) : IsImage P ε D u w ↔ extend P ε D u = w := by
  obtain ⟨K, hK⟩ := (compactCovers_nonempty_iff A).2 inferInstance
  obtain ⟨c, hc, hb⟩ := h.exists_totalNormSq_le hK ε
  exact isImage_iff_extend_eq hK h.mem_testSections (fun _ hφ _ hψ => h.map_sub hφ hψ) hc hb hu

end IsCylinderOperator

/-- Smooth sections with compact support are determined by their values over the charts. -/
theorem eq_of_valueAt_eq {φ ψ : ℝ → FramePair A} (hφ : φ ∈ testSections P)
    (hψ : ψ ∈ testSections P)
    (h : ∀ i, ∀ p : ℝ × Coord 3, p.2 ∈ A.domain i → valueAt φ i p = valueAt ψ i p) : φ = ψ := by
  have h0 (i p) : valueAt φ i p = valueAt ψ i p := by
    by_cases hp : p.2 ∈ A.domain i
    · exact h i p hp
    · have h1 {u : ℝ → FramePair A} (hu : u ∈ testSections P) : valueAt u i p = 0 :=
        Prod.ext ((hu.1 p.1).1.2.1 i p.2 hp) ((hu.1 p.1).2.2.1 i p.2 hp)
      exact (h1 hφ).trans (h1 hψ).symm
  funext t
  exact Prod.ext (funext fun i => funext fun x => congrArg Prod.fst (h0 i (t, x)))
    (funext fun i => funext fun x => congrArg Prod.snd (h0 i (t, x)))

/-- **Differential operators** of first order whose coefficients are bounded are operators of first
order over the cylinder. -/
theorem IsFirstOrder.isCylinderOperator {a : A.Index → ℝ × Coord 3 →
      (ℝ × Coord 3 →L[ℝ] End3 × (Fin 3 → End3)) →L[ℝ] End3 × (Fin 3 → End3)}
    {b : A.Index → ℝ × Coord 3 → End3 × (Fin 3 → End3) →L[ℝ] End3 × (Fin 3 → End3)}
    (h : IsFirstOrder P D a b) : IsCylinderOperator P D := by
  have hd {φ : ℝ → FramePair A} (hφ : φ ∈ testSections P) (i : A.Index) {p : ℝ × Coord 3}
      (hp : p.2 ∈ A.domain i) : DifferentiableAt ℝ (valueAt φ i) p :=
    ((hφ.2.1 i).contDiffAt ((isOpen_univ.prod (A.isOpen_domain i)).mem_nhds
      ⟨trivial, hp⟩)).differentiableAt (by simp)
  have h1 {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) {φ : ℝ → FramePair A} (hφ : φ ∈ testSections P)
      (i : A.Index) {p : ℝ × Coord 3} (hp : p.2 ∈ A.domain i) :
      valueAt (D (timeMul θ φ)) i p = θ p.1 • valueAt (D φ) i p + deriv θ p.1 •
        a i p ((ContinuousLinearMap.fst ℝ ℝ (Coord 3)).smulRight (valueAt φ i p)) := by
    have h2 : HasFDerivAt (fun q : ℝ × Coord 3 => θ q.1)
        (deriv θ p.1 • ContinuousLinearMap.fst ℝ ℝ (Coord 3)) p :=
      (hθ.differentiable (by simp) p.1).hasDerivAt.comp_hasFDerivAt p hasFDerivAt_fst
    have h3 : fderiv ℝ (valueAt (timeMul θ φ) i) p = θ p.1 • fderiv ℝ (valueAt φ i) p +
        deriv θ p.1 • (ContinuousLinearMap.fst ℝ ℝ (Coord 3)).smulRight (valueAt φ i p) := by
      refine (h2.fun_smul (hd hφ i hp).hasFDerivAt).fderiv.trans
        (ContinuousLinearMap.ext fun v => ?_)
      simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, smul_smul, add_apply]
    rw [h.valueAt_eq _ (timeMul_mem_testSections hθ hφ) i p hp, h3, valueAt_timeMul,
      h.valueAt_eq _ hφ i p hp, map_add, map_smul, map_smul, map_smul]
    module
  have hm := h.mem_testSections
  refine ⟨hm, ⟨fun φ ψ => ?_, fun c φ => ?_⟩, fun θ hθ φ hφ => ?_, fun K hK => ?_⟩
  · have h2 := h.map_sub ((testSubmodule P).add_mem φ.2 ψ.2) ψ.2
    rw [add_sub_cancel_right] at h2
    exact sub_eq_iff_eq_add.1 h2.symm
  · refine eq_of_valueAt_eq (hm _ ((testSubmodule P).smul_mem c φ.2))
      ((testSubmodule P).smul_mem c (hm φ φ.2)) fun i p hp =>
        (h1 (contDiff_const (c := c)) φ.2 i hp).trans ?_
    rw [deriv_const, zero_smul, add_zero]
    rfl
  · refine eq_of_valueAt_eq (hm _ (timeMul_mem_testSections hθ hφ)) ((testSubmodule P).add_mem
      (timeMul_mem_testSections hθ (hm φ hφ)) (timeMul_mem_testSections
        (contDiff_infty_iff_deriv.1 hθ).2 (timeSymbol_mem hm hφ))) fun i p hp => ?_
    have h2 : valueAt (timeMul θ (D φ) + timeMul (deriv θ) (timeSymbol D φ)) i p =
      θ p.1 • valueAt (D φ) i p + deriv θ p.1 • (valueAt (D (timeMul id φ)) i p -
        p.1 • valueAt (D φ) i p) := rfl
    rw [h2, h1 hθ hφ i hp, h1 contDiff_id hφ i hp]
    simp
  · obtain ⟨c, hc, h2⟩ := h.exists_totalNormSq_le hK 0
    lift c to ℝ≥0 using hc
    exact ⟨c, h2⟩

end InstantonFloer.Admissible
