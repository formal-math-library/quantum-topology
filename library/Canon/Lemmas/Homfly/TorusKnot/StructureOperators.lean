/-
The operators `G ↦ G / (1 - f θ log V)` and `G ↦ θ G / (1 - f θ log V)` on meromorphic germs.
-/
import Canon.Lemmas.TopologicalRecursion.ResidueCalculus

/-!
# The operators of the one-variable structure

On the curve `V = (1 - s) / (1 - λ s)`, with `θ = s d/ds` and `ζ = s V^(-f)`, the operator `opD` is
`ζ d/dζ` and `opT g` is the function whose expansion in `ζ` is given by Lagrange inversion.  A
polynomial `P` acts as `P(f D)`.

## Main definitions

* `Homfly.TorusKnot.logDerivV`, `Homfly.TorusKnot.kern`: `θ log V` and `1 - f θ log V`.
* `Homfly.TorusKnot.opT`, `Homfly.TorusKnot.opD`, `Homfly.TorusKnot.polyOp`: the operators.
-/

noncomputable section

namespace Homfly.TorusKnot

open Filter TopologicalRecursion
open scoped Topology

/-- The function `θ log V` of `s`. -/
def logDerivV (lam s : ℂ) : ℂ :=
  -s / (1 - s) + lam * s / (1 - lam * s)

/-- The function `1 - f θ log V`, the ratio of `dζ / ζ` and `ds / s`. -/
def kern (f lam s : ℂ) : ℂ :=
  1 - f * logDerivV lam s

/-- The division by `1 - f θ log V`. -/
def opT (f lam : ℂ) (g : ℂ → ℂ) (s : ℂ) : ℂ :=
  g s / kern f lam s

/-- The derivation `ζ d/dζ`. -/
def opD (f lam : ℂ) (G : ℂ → ℂ) (s : ℂ) : ℂ :=
  s * deriv G s / kern f lam s

/-- The polynomial `P` in `f D` applied to `h`. -/
def polyOp (f lam : ℂ) (P : Polynomial ℂ) (h : ℂ → ℂ) (s : ℂ) : ℂ :=
  P.sum fun e c => c * f ^ e * (opD f lam)^[e] h s

variable {f lam a b : ℂ} {G H h : ℂ → ℂ}

/-- The denominator is analytic off the poles. -/
theorem analyticAt_kern (h1 : a ≠ 1) (h2 : lam * a ≠ 1) : AnalyticAt ℂ (kern f lam) a := by
  unfold kern logDerivV
  refine analyticAt_const.sub (analyticAt_const.mul (AnalyticAt.add ?_ ?_))
  · exact analyticAt_id.neg.div (analyticAt_const.sub analyticAt_id) (sub_ne_zero.2 h1.symm)
  · exact (analyticAt_const.mul analyticAt_id).div
      (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) (sub_ne_zero.2 h2.symm)

/-- The denominator is meromorphic. -/
theorem meromorphicAt_kern (f lam a : ℂ) : MeromorphicAt (kern f lam) a :=
  (MeromorphicAt.const _ a).sub <| (MeromorphicAt.const _ a).mul <|
    ((MeromorphicAt.id a).neg.div ((MeromorphicAt.const _ a).sub (MeromorphicAt.id a))).add
      (((MeromorphicAt.const _ a).mul (MeromorphicAt.id a)).div
        ((MeromorphicAt.const _ a).sub ((MeromorphicAt.const _ a).mul (MeromorphicAt.id a))))

/-- Points where no denominator vanishes. -/
def IsRegularPoint (f lam s : ℂ) : Prop :=
  s ≠ 0 ∧ s ≠ 1 ∧ lam * s ≠ 1 ∧ kern f lam s ≠ 0

/-- Near every point the other points are regular. -/
theorem eventually_isRegularPoint (f lam a : ℂ) : ∀ᶠ s in 𝓝[≠] a, IsRegularPoint f lam s := by
  set q : Polynomial ℂ := (1 - Polynomial.X) * (1 - Polynomial.C lam * Polynomial.X) +
    Polynomial.C (f * (1 - lam)) * Polynomial.X with hq
  have hq0 : q ≠ 0 := fun h => by simpa [hq] using congrArg (Polynomial.eval 0) h
  set l : Polynomial ℂ := 1 - Polynomial.C lam * Polynomial.X with hl
  have hl0 : l ≠ 0 := fun h => by simpa [hl] using congrArg (Polynomial.eval 0) h
  set B : Set ℂ := {0, 1} ∪ ({s | q.IsRoot s} ∪ {s | l.IsRoot s}) with hB
  have hfin : (B \ {a}).Finite := ((Set.toFinite _).union
    ((Polynomial.finite_setOfPred_isRoot hq0).union (Polynomial.finite_setOfPred_isRoot hl0))).sdiff
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (hfin.isClosed.isOpen_compl.mem_nhds (show a ∉ B \ {a} by simp))]
    with s (hs : s ≠ a) hs'
  have hsB : s ∉ B := fun h => hs' ⟨h, hs⟩
  simp only [hB, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
    not_or] at hsB
  obtain ⟨⟨h0, h1⟩, hqs, hls⟩ := hsB
  have h1' : 1 - s ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have h2' : 1 - lam * s ≠ 0 := fun h => hls (by simp [hl, Polynomial.IsRoot, h])
  refine ⟨h0, h1, fun h => h2' (by rw [h, sub_self]), fun hk => hqs ?_⟩
  have e : q.eval s = kern f lam s * ((1 - s) * (1 - lam * s)) := by
    simp only [hq, hl, kern, logDerivV, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C]
    linear_combination (f * (1 - lam * s)) * div_mul_cancel₀ (-s) h1' +
      (f * (1 - s)) * div_mul_cancel₀ (lam * s) h2'
  rw [Polynomial.IsRoot, e, hk, zero_mul]

/-- `opT` keeps meromorphic germs. -/
theorem meromorphicAt_opT (h : MeromorphicAt G a) : MeromorphicAt (opT f lam G) a :=
  h.div (meromorphicAt_kern f lam a)

/-- `opD` keeps meromorphic germs. -/
theorem meromorphicAt_opD (h : MeromorphicAt G a) : MeromorphicAt (opD f lam G) a :=
  ((MeromorphicAt.id a).mul h.deriv).div (meromorphicAt_kern f lam a)

/-- The powers of `opD` keep meromorphic germs. -/
theorem meromorphicAt_iterate_opD (h : MeromorphicAt G a) (e : ℕ) :
    MeromorphicAt ((opD f lam)^[e] G) a := by
  induction e with
  | zero => exact h
  | succ e ih => rw [Function.iterate_succ_apply']; exact meromorphicAt_opD ih

/-- `polyOp` keeps meromorphic germs. -/
theorem meromorphicAt_polyOp (h : MeromorphicAt G a) (P : Polynomial ℂ) :
    MeromorphicAt (polyOp f lam P G) a := by
  unfold polyOp
  simp only [Polynomial.sum_def]
  exact MeromorphicAt.fun_sum fun e _ =>
    (MeromorphicAt.const _ a).mul (meromorphicAt_iterate_opD h e)

/-- `opT` keeps analyticity at regular points. -/
theorem analyticAt_opT (hG : AnalyticAt ℂ G a) (ha : IsRegularPoint f lam a) :
    AnalyticAt ℂ (opT f lam G) a :=
  hG.div (analyticAt_kern ha.2.1 ha.2.2.1) ha.2.2.2

/-- `opD` keeps analyticity at regular points. -/
theorem analyticAt_opD (hG : AnalyticAt ℂ G a) (ha : IsRegularPoint f lam a) :
    AnalyticAt ℂ (opD f lam G) a :=
  (analyticAt_id.mul hG.deriv).div (analyticAt_kern ha.2.1 ha.2.2.1) ha.2.2.2

/-- The powers of `opD` keep analyticity at regular points. -/
theorem analyticAt_iterate_opD (hG : AnalyticAt ℂ G a) (ha : IsRegularPoint f lam a) (e : ℕ) :
    AnalyticAt ℂ ((opD f lam)^[e] G) a := by
  induction e with
  | zero => exact hG
  | succ e ih => rw [Function.iterate_succ_apply']; exact analyticAt_opD ih ha

/-- `polyOp` keeps analyticity at regular points. -/
theorem analyticAt_polyOp (hG : AnalyticAt ℂ G a) (ha : IsRegularPoint f lam a)
    (P : Polynomial ℂ) : AnalyticAt ℂ (polyOp f lam P G) a := by
  unfold polyOp
  simp only [Polynomial.sum_def]
  exact Finset.analyticAt_fun_sum _ fun e _ => analyticAt_const.mul (analyticAt_iterate_opD hG ha e)

/-- `opD` sees only punctured germs. -/
theorem opD_congr (h : G =ᶠ[𝓝[≠] a] H) : opD f lam G =ᶠ[𝓝[≠] a] opD f lam H := by
  filter_upwards [h.nhdsNE_deriv] with s hs
  rw [opD, opD, hs]

/-- A constant factor passes through `opD`. -/
theorem opD_const_mul (c : ℂ) (G : ℂ → ℂ) :
    opD f lam (fun s => c * G s) = fun s => c * opD f lam G s := by
  funext s
  rw [opD, opD, deriv_const_mul_field]
  ring

/-- A constant factor passes through the powers of `opD`. -/
theorem iterate_opD_const_mul (c : ℂ) (G : ℂ → ℂ) (e : ℕ) :
    (opD f lam)^[e] (fun s => c * G s) = fun s => c * (opD f lam)^[e] G s := by
  induction e with
  | zero => rfl
  | succ e ih => rw [Function.iterate_succ_apply', ih, opD_const_mul, Function.iterate_succ_apply']

/-- `opD` is additive on meromorphic germs. -/
theorem opD_add (hG : MeromorphicAt G a) (hH : MeromorphicAt H a) :
    opD f lam (fun s => G s + H s) =ᶠ[𝓝[≠] a] fun s => opD f lam G s + opD f lam H s := by
  filter_upwards [hG.eventually_analyticAt, hH.eventually_analyticAt] with s hs hs'
  rw [opD, opD, opD, deriv_fun_add hs.differentiableAt hs'.differentiableAt]
  ring

/-- The powers of `opD` are additive on meromorphic germs. -/
theorem iterate_opD_add (hG : MeromorphicAt G a) (hH : MeromorphicAt H a) (e : ℕ) :
    (opD f lam)^[e] (fun s => G s + H s) =ᶠ[𝓝[≠] a]
      fun s => (opD f lam)^[e] G s + (opD f lam)^[e] H s := by
  induction e with
  | zero => rfl
  | succ e ih =>
    simp only [Function.iterate_succ_apply']
    exact (opD_congr ih).trans
      (opD_add (meromorphicAt_iterate_opD hG e) (meromorphicAt_iterate_opD hH e))

/-- The action is additive in the polynomial. -/
theorem polyOp_add (P Q : Polynomial ℂ) (h : ℂ → ℂ) (s : ℂ) :
    polyOp f lam (P + Q) h s = polyOp f lam P h s + polyOp f lam Q h s :=
  Polynomial.sum_add_index P Q _ (fun _ => by simp) fun _ _ _ => by ring

/-- The action of a monomial. -/
theorem polyOp_monomial (n : ℕ) (c : ℂ) (h : ℂ → ℂ) (s : ℂ) :
    polyOp f lam (Polynomial.monomial n c) h s = c * f ^ n * (opD f lam)^[n] h s :=
  Polynomial.sum_monomial_index c _ (by simp)

/-- The action of a constant. -/
theorem polyOp_C (c : ℂ) (h : ℂ → ℂ) (s : ℂ) :
    polyOp f lam (Polynomial.C c) h s = c * h s := by
  rw [← Polynomial.monomial_zero_left, polyOp_monomial]
  simp

/-- A factor `X` is one more `f D` inside. -/
theorem polyOp_mul_X (P : Polynomial ℂ) (h : ℂ → ℂ) (s : ℂ) :
    polyOp f lam (P * Polynomial.X) h s = polyOp f lam P (fun z => f * opD f lam h z) s := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [add_mul, polyOp_add, polyOp_add, hp, hq]
  | monomial n c =>
    rw [Polynomial.monomial_mul_X, polyOp_monomial, polyOp_monomial, iterate_opD_const_mul,
      Function.iterate_succ_apply]
    ring

/-- A constant factor passes through `polyOp`. -/
theorem polyOp_const_mul (c : ℂ) (P : Polynomial ℂ) (h : ℂ → ℂ) (s : ℂ) :
    polyOp f lam P (fun z => c * h z) s = c * polyOp f lam P h s := by
  rw [polyOp, polyOp, Polynomial.sum_def, Polynomial.sum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [iterate_opD_const_mul]
  ring

/-- A constant factor of the polynomial comes out. -/
theorem polyOp_mul_C (c : ℂ) (P : Polynomial ℂ) (h : ℂ → ℂ) (s : ℂ) :
    polyOp f lam (P * Polynomial.C c) h s = c * polyOp f lam P h s := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [add_mul, polyOp_add, polyOp_add, hp, hq, mul_add]
  | monomial n d =>
    rw [Polynomial.monomial_mul_C, polyOp_monomial, polyOp_monomial]
    ring

/-- A linear factor is applied first. -/
theorem polyOp_mul_X_add_C (hh : MeromorphicAt h a) (P : Polynomial ℂ) (t : ℂ) :
    polyOp f lam (P * (Polynomial.X + Polynomial.C t)) h =ᶠ[𝓝[≠] a]
      polyOp f lam P fun s => f * opD f lam h s + t * h s := by
  have h1 : MeromorphicAt (fun s => f * opD f lam h s) a :=
    (MeromorphicAt.const f a).mul (meromorphicAt_opD hh)
  have h2 : MeromorphicAt (fun s => t * h s) a := (MeromorphicAt.const t a).mul hh
  filter_upwards [(Finset.eventually_all P.support).2 fun e _ =>
    iterate_opD_add (f := f) (lam := lam) h1 h2 e] with s hs
  rw [mul_add, polyOp_add, polyOp_mul_X, polyOp_mul_C, ← polyOp_const_mul]
  simp only [polyOp, Polynomial.sum_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e he => by rw [hs e he]; ring

/-! ### A simple pole of the denominator -/

/-- The germ at `b` has a pole of order at most `k`. -/
def PoleLE (b : ℂ) (k : ℕ) (G : ℂ → ℂ) : Prop :=
  ∃ H : ℂ → ℂ, AnalyticAt ℂ H b ∧ ∀ᶠ z in 𝓝[≠] b, G z = H z / (z - b) ^ k

/-- A germ with a bounded pole is meromorphic. -/
theorem PoleLE.meromorphicAt {k : ℕ} (h : PoleLE b k G) : MeromorphicAt G b := by
  obtain ⟨H, hH, he⟩ := h
  exact (hH.meromorphicAt.div (((MeromorphicAt.id b).sub (.const b b)).pow k)).congr
    (EventuallyEq.symm he)

/-- Only the punctured germ matters. -/
theorem PoleLE.congr {k : ℕ} (h : PoleLE b k G) (he : G =ᶠ[𝓝[≠] b] H) : PoleLE b k H := by
  obtain ⟨K, hK, hK'⟩ := h
  exact ⟨K, hK, by filter_upwards [hK', he] with z hz hz'; rw [← hz', hz]⟩

/-- The derivative of an analytic germ over a power. -/
theorem deriv_div_pow {K : ℂ → ℂ} {z : ℂ} (hK : DifferentiableAt ℂ K z) (hz : z ≠ b) (k : ℕ) :
    deriv (fun w => K w / (w - b) ^ k) z =
      ((z - b) * deriv K z - k * K z) / (z - b) ^ (k + 1) := by
  have hz' : z - b ≠ 0 := sub_ne_zero.2 hz
  have h := hK.hasDerivAt.fun_div (((hasDerivAt_id' z).sub_const b).fun_pow k) (pow_ne_zero k hz')
  rw [h.deriv]
  rcases k with _ | k
  · simp only [pow_zero, CharP.cast_eq_zero, zero_mul, mul_zero, sub_zero, zero_add, pow_one]
    field_simp
  · simp only [Nat.add_sub_cancel, mul_one]
    field_simp
    ring

section Pole

variable {η : ℂ → ℂ}

/-- Where `opD` has a coefficient with a simple zero it does not raise the order of a pole. -/
theorem PoleLE.opD {k : ℕ} (hη : AnalyticAt ℂ η b)
    (hker : ∀ᶠ z in 𝓝[≠] b, z / kern f lam z = (z - b) * η z) (h : PoleLE b k G) :
    PoleLE b k (opD f lam G) := by
  obtain ⟨K, hK, he⟩ := h
  refine ⟨fun z => η z * ((z - b) * deriv K z - k * K z), by fun_prop, ?_⟩
  filter_upwards [Filter.EventuallyEq.nhdsNE_deriv he, hker, self_mem_nhdsWithin,
    nhdsWithin_le_nhds hK.eventually_analyticAt] with z hz hk (hzb : z ≠ b) hKz
  have hz' : z - b ≠ 0 := sub_ne_zero.2 hzb
  rw [Homfly.TorusKnot.opD, hz, deriv_div_pow hKz.differentiableAt hzb, mul_div_right_comm, hk]
  field_simp
  ring

/-- With the weight `k` the leading term of a pole of order `k` is killed. -/
theorem PoleLE.step {k : ℕ} {ε : ℂ} (hη : AnalyticAt ℂ η b)
    (hker : ∀ᶠ z in 𝓝[≠] b, z / kern f lam z = (z - b) * η z) (hfη : f * η b = ε)
    (h : PoleLE b (k + 1) G) :
    PoleLE b k fun z => f * Homfly.TorusKnot.opD f lam G z + ε * (k + 1 : ℕ) * G z := by
  obtain ⟨K, hK, he⟩ := h
  set N := fun z => f * η z * ((z - b) * deriv K z - (k + 1 : ℕ) * K z) + ε * (k + 1 : ℕ) * K z
    with hN
  have hNa : AnalyticAt ℂ N b := by fun_prop
  have hN0 : N b = 0 := by simp [hN, hfη]; ring
  obtain ⟨p, hp⟩ := hNa
  refine ⟨dslope N b, ⟨_, hp.has_fpower_series_dslope_fslope⟩, ?_⟩
  filter_upwards [he, Filter.EventuallyEq.nhdsNE_deriv he, hker, self_mem_nhdsWithin,
    nhdsWithin_le_nhds hK.eventually_analyticAt] with z hz hzd hk (hzb : z ≠ b) hKz
  have hz' : z - b ≠ 0 := sub_ne_zero.2 hzb
  rw [dslope_of_ne _ hzb, slope_def_field, hN0, sub_zero, Homfly.TorusKnot.opD, hzd,
    deriv_div_pow hKz.differentiableAt hzb, mul_div_right_comm, hk, hz, hN]
  field_simp
  ring

/-- Germs without pole stay so. -/
theorem PoleLE.polyOp {k : ℕ} (hη : AnalyticAt ℂ η b)
    (hker : ∀ᶠ z in 𝓝[≠] b, z / kern f lam z = (z - b) * η z) (h : PoleLE b k G)
    (P : Polynomial ℂ) : PoleLE b k (polyOp f lam P G) := by
  have hit : ∀ e, PoleLE b k ((Homfly.TorusKnot.opD f lam)^[e] G) := fun e => by
    induction e with
    | zero => exact h
    | succ e ih => rw [Function.iterate_succ_apply']; exact ih.opD hη hker
  choose K hK he using hit
  refine ⟨fun z => ∑ e ∈ P.support, P.coeff e * f ^ e * K e z,
    Finset.analyticAt_fun_sum _ fun e _ => analyticAt_const.mul (hK e), ?_⟩
  filter_upwards [(Finset.eventually_all P.support).2 fun e _ => he e] with z hz
  rw [Homfly.TorusKnot.polyOp, Polynomial.sum_def, Finset.sum_div]
  exact Finset.sum_congr rfl fun e hes => by rw [hz e hes]; ring

/-- The factors `f D + ε t`, `1 ≤ t < p`, remove a pole of order `p - 1`. -/
theorem PoleLE.polyOp_prod {ε : ℂ} (hη : AnalyticAt ℂ η b)
    (hker : ∀ᶠ z in 𝓝[≠] b, z / kern f lam z = (z - b) * η z) (hfη : f * η b = ε) :
    ∀ (p : ℕ) (M : Polynomial ℂ) (G : ℂ → ℂ), PoleLE b (p - 1) G →
      PoleLE b 0 (Homfly.TorusKnot.polyOp f lam
        (M * ∏ t ∈ Finset.Ico 1 p, (Polynomial.X + Polynomial.C (ε * (t : ℂ)))) G)
  | 0, M, G, h => by simpa using h.polyOp hη hker M
  | 1, M, G, h => by simpa using h.polyOp hη hker M
  | p + 2, M, G, h => by
    rw [Finset.prod_Ico_succ_top (by omega), ← mul_assoc]
    refine PoleLE.congr ?_ (polyOp_mul_X_add_C h.meromorphicAt _ _).symm
    refine PoleLE.polyOp_prod hη hker hfη (p + 1) M _ ?_
    exact h.step hη hker hfη

end Pole

end Homfly.TorusKnot
