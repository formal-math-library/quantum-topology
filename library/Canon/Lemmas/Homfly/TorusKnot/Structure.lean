/-
The one-variable structure of the connected invariants of a torus knot.
-/
import Canon.Lemmas.Homfly.TorusKnot.Curve
import Canon.Lemmas.Homfly.TorusKnot.StructureOperators
import Canon.Lemmas.TopologicalRecursion.DeckInvolution
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The one-variable structure

For polynomials `P i` and rational functions `g i` the function `Φ = ∑ P i (f D) (T (g i))` has
`∑ P i (f m) [s^m] V^(f m) g i` as its coefficient of `ζ^m`, and `Ω` is `Φ dζ / ζ` written in
`s`.  For the vertex data `P = c ∏ (X + t) ∏ (X - t)`, `g = u1^p u2^q s^(-j)`, the poles of `Ω` at
`1 / λ` and `1` cancel, `Ω` vanishes at infinity and `Φ + Φ ∘ σ` is holomorphic at the
ramification points.  The same holds after an insertion of `log V`.

## Main definitions

* `Homfly.TorusKnot.structureFun`, `Homfly.TorusKnot.structureDiff`: `Φ` and `Ω`.
* `Homfly.TorusKnot.structureLogFun`, `Homfly.TorusKnot.structureRat`: the insertion of a branch
  `L` of `log V` and its part without `L`.

## Main results

* `Homfly.TorusKnot.exists_analyticAt_polyOp_add_comp`: holomorphy of `Φ + Φ ∘ σ`.
* `Homfly.TorusKnot.residue_structureDiff`: the coefficients at `0` (Lagrange inversion).
* `Homfly.TorusKnot.residue_structureRat_add`: the same after the insertion.
* `Homfly.TorusKnot.structureDiff_eq_sum_residue`: decomposition into principal parts.
-/

noncomputable section

namespace Homfly.TorusKnot

open Filter TopologicalRecursion
open scoped Topology

/-! ### Definitions -/

/-- The function `λ s / (1 - λ s)`, with a pole at `1 / λ`. -/
def u1 (lam s : ℂ) : ℂ :=
  lam * s / (1 - lam * s)

/-- The function `s / (1 - s)`, with a pole at `1`. -/
def u2 (s : ℂ) : ℂ :=
  s / (1 - s)

/-- The functions `u1^p u2^q s^(-j)` of the vertex series. -/
def structureTerm (lam : ℂ) (p q j : ℕ) (s : ℂ) : ℂ :=
  u1 lam s ^ p * u2 s ^ q * s⁻¹ ^ j

/-- The polynomials `c ∏_(1 ≤ t < p) (a + t) ∏_(1 ≤ t < q) (a - t)` of the vertex series. -/
def structurePoly (c : Polynomial ℂ) (p q : ℕ) : Polynomial ℂ :=
  c * (∏ t ∈ Finset.Ico 1 p, (Polynomial.X + Polynomial.C (t : ℂ))) *
    ∏ t ∈ Finset.Ico 1 q, (Polynomial.X - Polynomial.C (t : ℂ))

/-- A branch near `0` of `log V`. -/
def vLog (lam s : ℂ) : ℂ :=
  Complex.log (1 - s) - Complex.log (1 - lam * s)

/-- The power `V^a` near `0`. -/
def vPow (lam a s : ℂ) : ℂ :=
  Complex.exp (a * vLog lam s)

variable {ι : Type*} [Fintype ι]

/-- The function `∑ P i (a) g i (s)`. -/
def structureW (P : ι → Polynomial ℂ) (g : ι → ℂ → ℂ) (a s : ℂ) : ℂ :=
  ∑ i, (P i).eval a * g i s

/-- The function `Φ = ∑ P i (f D) (T (g i))`. -/
def structureFun (f lam : ℂ) (P : ι → Polynomial ℂ) (g : ι → ℂ → ℂ) (s : ℂ) : ℂ :=
  ∑ i, polyOp f lam (P i) (opT f lam (g i)) s

/-- The differential `Ω = Φ dζ / ζ`, written in `s`. -/
def structureDiff (f lam : ℂ) (P : ι → Polynomial ℂ) (g : ι → ℂ → ℂ) (s : ℂ) : ℂ :=
  kern f lam s / s * structureFun f lam P g s

/-- The part without `L` of `D^e (L G)`, for a branch `L` of `log V`. -/
def logDefect (f lam : ℂ) (G : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => fun _ => 0
  | e + 1 => fun s =>
    opD f lam (logDefect f lam G e) s + logDerivV lam s / kern f lam s * (opD f lam)^[e] G s

/-- The insertion `∑ P i' (f D) (T (g i)) + P i (f D) (T (L g i))`. -/
def structureLogFun (f lam : ℂ) (P : ι → Polynomial ℂ) (g : ι → ℂ → ℂ) (L : ℂ → ℂ) (s : ℂ) : ℂ :=
  ∑ i, (polyOp f lam (Polynomial.derivative (P i)) (opT f lam (g i)) s +
    polyOp f lam (P i) (opT f lam fun w => L w * g i w) s)

/-- The part of `structureLogFun` without `L`. -/
def structureRat (f lam : ℂ) (P : ι → Polynomial ℂ) (g : ι → ℂ → ℂ) (s : ℂ) : ℂ :=
  ∑ i, (polyOp f lam (Polynomial.derivative (P i)) (opT f lam (g i)) s +
    (P i).sum fun e c => c * f ^ e * logDefect f lam (opT f lam (g i)) e s)

variable {f lam a b : ℂ} {G g : ℂ → ℂ} {P : ι → Polynomial ℂ} {gs : ι → ℂ → ℂ}

/-! ### Analyticity -/

/-- `θ log V` is meromorphic. -/
theorem meromorphicAt_logDerivV (lam a : ℂ) : MeromorphicAt (logDerivV lam) a :=
  ((MeromorphicAt.id a).neg.div ((MeromorphicAt.const _ a).sub (MeromorphicAt.id a))).add
    (((MeromorphicAt.const _ a).mul (MeromorphicAt.id a)).div
      ((MeromorphicAt.const _ a).sub ((MeromorphicAt.const _ a).mul (MeromorphicAt.id a))))

/-- `θ log V` is analytic off its poles. -/
theorem analyticAt_logDerivV (h1 : a ≠ 1) (h2 : lam * a ≠ 1) :
    AnalyticAt ℂ (logDerivV lam) a :=
  (analyticAt_id.neg.div (analyticAt_const.sub analyticAt_id) (sub_ne_zero.2 h1.symm)).add
    ((analyticAt_const.mul analyticAt_id).div
      (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) (sub_ne_zero.2 h2.symm))

/-- The terms of the vertex series are meromorphic. -/
theorem meromorphicAt_structureTerm (lam : ℂ) (p q j : ℕ) (a : ℂ) :
    MeromorphicAt (structureTerm lam p q j) a :=
  (((((MeromorphicAt.const _ a).mul (MeromorphicAt.id a)).div
    ((MeromorphicAt.const _ a).sub ((MeromorphicAt.const _ a).mul (MeromorphicAt.id a)))).pow p).mul
    (((MeromorphicAt.id a).div ((MeromorphicAt.const _ a).sub (MeromorphicAt.id a))).pow q)).mul
    ((MeromorphicAt.id a).inv.pow j)

/-- The terms of the vertex series are analytic off `0`, `1` and `1 / λ`. -/
theorem analyticAt_structureTerm (p q j : ℕ) (h0 : a ≠ 0) (h1 : a ≠ 1) (h2 : lam * a ≠ 1) :
    AnalyticAt ℂ (structureTerm lam p q j) a := by
  have h1' : 1 - a ≠ 0 := sub_ne_zero.2 h1.symm
  have h2' : 1 - lam * a ≠ 0 := sub_ne_zero.2 h2.symm
  exact ((((analyticAt_const.mul analyticAt_id).div
    (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) h2').pow p).mul
    ((analyticAt_id.div (analyticAt_const.sub analyticAt_id) h1').pow q)).mul
    ((analyticAt_id.inv h0).pow j)

/-- `Φ` is meromorphic. -/
theorem meromorphicAt_structureFun (hg : ∀ i, MeromorphicAt (gs i) a) :
    MeromorphicAt (structureFun f lam P gs) a :=
  MeromorphicAt.fun_sum fun i _ => meromorphicAt_polyOp (meromorphicAt_opT (hg i)) _

/-- `Ω` is meromorphic. -/
theorem meromorphicAt_structureDiff (hg : ∀ i, MeromorphicAt (gs i) a) :
    MeromorphicAt (structureDiff f lam P gs) a :=
  ((meromorphicAt_kern f lam a).div (MeromorphicAt.id a)).mul (meromorphicAt_structureFun hg)

/-- `Φ` is analytic at regular points. -/
theorem analyticAt_structureFun (hg : ∀ i, AnalyticAt ℂ (gs i) a)
    (ha : IsRegularPoint f lam a) : AnalyticAt ℂ (structureFun f lam P gs) a :=
  Finset.analyticAt_fun_sum _ fun i _ => analyticAt_polyOp (analyticAt_opT (hg i) ha) ha _

/-- `Ω` is analytic at regular points. -/
theorem analyticAt_structureDiff (hg : ∀ i, AnalyticAt ℂ (gs i) a)
    (ha : IsRegularPoint f lam a) : AnalyticAt ℂ (structureDiff f lam P gs) a :=
  ((analyticAt_kern ha.2.1 ha.2.2.1).div analyticAt_id ha.1).mul (analyticAt_structureFun hg ha)

/-- The defects are meromorphic. -/
theorem meromorphicAt_logDefect (hG : MeromorphicAt G a) (e : ℕ) :
    MeromorphicAt (logDefect f lam G e) a := by
  induction e with
  | zero => exact MeromorphicAt.const 0 a
  | succ e ih =>
    exact (meromorphicAt_opD ih).add (((meromorphicAt_logDerivV lam a).div
      (meromorphicAt_kern f lam a)).mul (meromorphicAt_iterate_opD hG e))

/-- The defects are analytic at regular points. -/
theorem analyticAt_logDefect (hG : AnalyticAt ℂ G a) (ha : IsRegularPoint f lam a) (e : ℕ) :
    AnalyticAt ℂ (logDefect f lam G e) a := by
  induction e with
  | zero => exact analyticAt_const
  | succ e ih =>
    exact (analyticAt_opD ih ha).add (((analyticAt_logDerivV ha.2.1 ha.2.2.1).div
      (analyticAt_kern ha.2.1 ha.2.2.1) ha.2.2.2).mul (analyticAt_iterate_opD hG ha e))

/-- The part without `L` is meromorphic. -/
theorem meromorphicAt_structureRat (hg : ∀ i, MeromorphicAt (gs i) a) :
    MeromorphicAt (structureRat f lam P gs) a := by
  unfold structureRat
  simp only [Polynomial.sum_def]
  exact MeromorphicAt.fun_sum fun i _ => (meromorphicAt_polyOp (meromorphicAt_opT (hg i)) _).add
    (MeromorphicAt.fun_sum fun e _ =>
      (MeromorphicAt.const _ a).mul (meromorphicAt_logDefect (meromorphicAt_opT (hg i)) e))

/-- The part without `L` is analytic at regular points. -/
theorem analyticAt_structureRat (hg : ∀ i, AnalyticAt ℂ (gs i) a)
    (ha : IsRegularPoint f lam a) : AnalyticAt ℂ (structureRat f lam P gs) a := by
  unfold structureRat
  simp only [Polynomial.sum_def]
  exact Finset.analyticAt_fun_sum _ fun i _ =>
    (analyticAt_polyOp (analyticAt_opT (hg i) ha) ha _).add (Finset.analyticAt_fun_sum _ fun e _ =>
      analyticAt_const.mul (analyticAt_logDefect (analyticAt_opT (hg i) ha) ha e))

/-! ### The insertion of a branch of `log V` -/

/-- `D^e (L G) = L D^e G` plus the defect. -/
theorem iterate_opD_mul_eventuallyEq {L : ℂ → ℂ} (hL : AnalyticAt ℂ L a)
    (hL' : ∀ᶠ s in 𝓝 a, s * deriv L s = logDerivV lam s) (hG : MeromorphicAt G a) (e : ℕ) :
    (opD f lam)^[e] (fun s => L s * G s) =ᶠ[𝓝[≠] a]
      fun s => L s * (opD f lam)^[e] G s + logDefect f lam G e s := by
  induction e with
  | zero => exact Eventually.of_forall fun s => (add_zero _).symm
  | succ e ih =>
    rw [Function.iterate_succ_apply']
    refine (opD_congr ih).trans ?_
    filter_upwards [(meromorphicAt_iterate_opD (f := f) (lam := lam) hG e).eventually_analyticAt,
      (meromorphicAt_logDefect (f := f) (lam := lam) hG e).eventually_analyticAt,
      nhdsWithin_le_nhds hL', nhdsWithin_le_nhds hL.eventually_analyticAt] with s h1 h2 h3 h4
    rw [opD, deriv_fun_add (h4.fun_mul h1).differentiableAt h2.differentiableAt,
      deriv_fun_mul h4.differentiableAt h1.differentiableAt, Function.iterate_succ_apply']
    simp only [logDefect, opD, ← h3]
    ring

/-- **The insertion.**  On punctured neighbourhoods `ΦL = L Φ + Rat`. -/
theorem structureLogFun_eventuallyEq {L : ℂ → ℂ} (hL : AnalyticAt ℂ L a)
    (hL' : ∀ᶠ s in 𝓝 a, s * deriv L s = logDerivV lam s)
    (hg : ∀ i, MeromorphicAt (gs i) a) :
    structureLogFun f lam P gs L =ᶠ[𝓝[≠] a]
      fun s => structureRat f lam P gs s + L s * structureFun f lam P gs s := by
  have h : ∀ i, ∀ e ∈ (P i).support,
      ∀ᶠ s in 𝓝[≠] a, (opD f lam)^[e] (fun w => L w * opT f lam (gs i) w) s =
        L s * (opD f lam)^[e] (opT f lam (gs i)) s + logDefect f lam (opT f lam (gs i)) e s :=
    fun i e _ => iterate_opD_mul_eventuallyEq hL hL' (meromorphicAt_opT (hg i)) e
  filter_upwards [eventually_all.2 fun i => (Finset.eventually_all _).2 (h i)] with s hs
  simp only [structureLogFun, structureRat, structureFun, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_assoc, show (opT f lam fun w => L w * gs i w) = fun w => L w * opT f lam (gs i) w from
    funext fun w => mul_div_assoc _ _ _]
  simp only [polyOp, Polynomial.sum_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun e he => ?_
  rw [hs i e he]
  ring

/-! ### At a ramification point -/

section Ramification

variable {σ : ℂ → ℂ}

/-- `dζ / ζ` written in `s` is analytic. -/
theorem analyticAt_kern_div (h0 : a ≠ 0) (h1 : a ≠ 1) (h2 : lam * a ≠ 1) :
    AnalyticAt ℂ (fun s => kern f lam s / s) a :=
  (analyticAt_kern h1 h2).div analyticAt_id h0

/-- `opD` keeps the holomorphy of `G + G ∘ σ` at a ramification point. -/
theorem exists_analyticAt_opD_add_comp (h0 : a ≠ 0) (h1 : a ≠ 1) (h2 : lam * a ≠ 1)
    (hk : kern f lam a = 0) (hk' : deriv (fun s => kern f lam s / s) a ≠ 0)
    (hσ : IsDeckInvolution (fun s => kern f lam s / s) a σ) (hG : MeromorphicAt G a)
    (hs : ∃ H, AnalyticAt ℂ H a ∧ (fun z => G z + G (σ z)) =ᶠ[𝓝[≠] a] H) :
    ∃ H, AnalyticAt ℂ H a ∧
      (fun z => opD f lam G z + opD f lam G (σ z)) =ᶠ[𝓝[≠] a] H := by
  obtain ⟨H, hH, hHe⟩ := hs
  have hinv := hσ.eventually_apply_apply
  have hne := hσ.eventually_ne
  obtain ⟨hσa, hσan, hσd, hσe, -⟩ := hσ
  have hlim : Tendsto σ (𝓝 a) (𝓝 a) := by
    have := hσan.continuousAt.tendsto
    rwa [hσa] at this
  have hlim' : Tendsto σ (𝓝[≠] a) (𝓝[≠] a) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim.mono_left nhdsWithin_le_nhds, hne.mono fun z hz => hz.2⟩
  have hHσ : H =ᶠ[𝓝 a] fun z => H (σ z) := by
    have h : H =ᶠ[𝓝[≠] a] fun z => H (σ z) := by
      filter_upwards [hHe, hlim'.eventually hHe, nhdsWithin_le_nhds hinv] with z e1 e2 e3
      rw [← e1, ← e2, e3, add_comm]
    refine eventually_nhdsWithin_iff.1 h |>.mono fun z hz => ?_
    rcases eq_or_ne z a with rfl | hza
    · simp only [hσa]
    · exact hz hza
  have hd0 : deriv H a = 0 := by
    have h := hHσ.deriv_eq
    have hc : HasDerivAt (fun z => H (σ z)) (deriv H a * -1) a := by
      refine HasDerivAt.comp a ?_ (by simpa [hσd] using hσan.differentiableAt.hasDerivAt)
      rw [hσa]
      exact hH.differentiableAt.hasDerivAt
    rw [hc.deriv] at h
    linear_combination (1 / 2 : ℂ) * h
  set k1 := dslope (kern f lam) a with hk1
  have hk1a : AnalyticAt ℂ k1 a := by
    obtain ⟨s, hs⟩ := analyticAt_kern (f := f) h1 h2
    exact ⟨_, hs.has_fpower_series_dslope_fslope⟩
  have hk10 : k1 a ≠ 0 := by
    rw [hk1, dslope_same]
    intro h
    refine hk' ?_
    rw [((analyticAt_kern (f := f) h1 h2).differentiableAt.hasDerivAt.fun_div (hasDerivAt_id' a)
      h0).deriv, h, hk]
    simp
  have hH' : AnalyticAt ℂ (dslope (deriv H) a) a := by
    obtain ⟨s, hs⟩ := hH.deriv
    exact ⟨_, hs.has_fpower_series_dslope_fslope⟩
  refine ⟨fun z => z * dslope (deriv H) a z / k1 z, (analyticAt_id.mul hH').div hk1a hk10, ?_⟩
  filter_upwards [Filter.EventuallyEq.nhdsNE_deriv hHe, hlim'.eventually hG.eventually_analyticAt,
    hG.eventually_analyticAt, nhdsWithin_le_nhds hσan.eventually_analyticAt,
    nhdsWithin_le_nhds hσe, self_mem_nhdsWithin, eventually_isRegularPoint f lam a,
    hlim'.eventually (eventually_isRegularPoint f lam a)] with
    z hz hGσ hGz hσz hcov (hza : z ≠ a) hr hrσ
  have hd : deriv (fun w => G w + G (σ w)) z = deriv G z + deriv G (σ z) * deriv σ z :=
    (hGz.differentiableAt.hasDerivAt.fun_add
      (hGσ.differentiableAt.hasDerivAt.comp z hσz.differentiableAt.hasDerivAt)).deriv
  rw [hd] at hz
  have e1 : σ z / kern f lam (σ z) = deriv σ z * (z / kern f lam z) := by
    have := hr.1
    have := hrσ.1
    have := hr.2.2.2
    have := hrσ.2.2.2
    field_simp at hcov ⊢
    linear_combination -hcov
  have e2 : deriv H z = (z - a) * dslope (deriv H) a z := by
    have := sub_smul_dslope (deriv H) a z
    rw [smul_eq_mul, hd0, sub_zero] at this
    exact this.symm
  have e3 : kern f lam z = (z - a) * k1 z := by
    have := sub_smul_dslope (kern f lam) a z
    rw [smul_eq_mul, hk, sub_zero] at this
    exact this.symm
  calc opD f lam G z + opD f lam G (σ z)
      = z * deriv G z / kern f lam z + deriv G (σ z) * (σ z / kern f lam (σ z)) := by
        simp only [opD]; ring
    _ = z * (deriv G z + deriv G (σ z) * deriv σ z) / kern f lam z := by rw [e1]; ring
    _ = z * dslope (deriv H) a z / k1 z := by
        rw [hz, e2, e3, mul_left_comm, mul_div_mul_left _ _ (sub_ne_zero.2 hza)]

/-- `T g + T g ∘ σ` is holomorphic at a ramification point. -/
theorem exists_analyticAt_opT_add_comp (h0 : a ≠ 0) (h1 : a ≠ 1) (h2 : lam * a ≠ 1)
    (hk : kern f lam a = 0) (hk' : deriv (fun s => kern f lam s / s) a ≠ 0)
    (hσ : IsDeckInvolution (fun s => kern f lam s / s) a σ) (hg : AnalyticAt ℂ g a) :
    ∃ H, AnalyticAt ℂ H a ∧
      (fun z => opT f lam g z + opT f lam g (σ z)) =ᶠ[𝓝[≠] a] H := by
  set k1 := dslope (kern f lam) a with hk1
  have hk1a : AnalyticAt ℂ k1 a := by
    obtain ⟨s, hs⟩ := analyticAt_kern (f := f) h1 h2
    exact ⟨_, hs.has_fpower_series_dslope_fslope⟩
  have hk10 : k1 a ≠ 0 := by
    rw [hk1, dslope_same]
    intro h
    refine hk' ?_
    rw [((analyticAt_kern (f := f) h1 h2).differentiableAt.hasDerivAt.fun_div (hasDerivAt_id' a)
      h0).deriv, h, hk]
    simp
  obtain ⟨hσa, hσan, hσd, -⟩ := hσ
  have hd : AnalyticAt ℂ (dslope σ a) a := by
    obtain ⟨s, hs⟩ := hσan
    exact ⟨_, hs.has_fpower_series_dslope_fslope⟩
  have hda : dslope σ a a = -1 := by rw [dslope_same, hσd]
  set r := fun z => g z / k1 z + g (σ z) / k1 (σ z) / dslope σ a z with hr
  have hgk : AnalyticAt ℂ (fun z => g z / k1 z) a := hg.fun_div hk1a hk10
  have hra : AnalyticAt ℂ r a :=
    hgk.add ((AnalyticAt.fun_comp (g := fun z => g z / k1 z) (by rwa [hσa]) hσan).fun_div hd
      (by rw [hda]; norm_num))
  have hr0 : r a = 0 := by simp [hr, hσa, hσd, div_neg]
  obtain ⟨p, hp⟩ := hra
  refine ⟨dslope r a, ⟨_, hp.has_fpower_series_dslope_fslope⟩, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z (hza : z ≠ a)
  have hs' := sub_smul_dslope σ a z
  have e3 : ∀ w, kern f lam w = (w - a) * k1 w := fun w => by
    have := sub_smul_dslope (kern f lam) a w
    rw [smul_eq_mul, hk, sub_zero] at this
    exact this.symm
  rw [smul_eq_mul, hσa] at hs'
  rw [dslope_of_ne _ hza, slope_def_field, hr0, sub_zero]
  simp only [opT, hr, e3, ← hs', div_eq_mul_inv, mul_inv]
  ring

/-- **Holomorphy of `P(f D) T g + P(f D) T g ∘ σ`** at a ramification point. -/
theorem exists_analyticAt_polyOp_add_comp (h0 : a ≠ 0) (h1 : a ≠ 1) (h2 : lam * a ≠ 1)
    (hk : kern f lam a = 0) (hk' : deriv (fun s => kern f lam s / s) a ≠ 0)
    (hσ : IsDeckInvolution (fun s => kern f lam s / s) a σ) (hg : AnalyticAt ℂ g a)
    (Q : Polynomial ℂ) :
    ∃ H, AnalyticAt ℂ H a ∧ (fun z => polyOp f lam Q (opT f lam g) z +
      polyOp f lam Q (opT f lam g) (σ z)) =ᶠ[𝓝[≠] a] H := by
  have hit : ∀ e, ∃ H, AnalyticAt ℂ H a ∧ (fun z => (opD f lam)^[e] (opT f lam g) z +
      (opD f lam)^[e] (opT f lam g) (σ z)) =ᶠ[𝓝[≠] a] H := fun e => by
    induction e with
    | zero => exact exists_analyticAt_opT_add_comp h0 h1 h2 hk hk' hσ hg
    | succ e ih =>
      simp only [Function.iterate_succ_apply']
      exact exists_analyticAt_opD_add_comp h0 h1 h2 hk hk' hσ
        (meromorphicAt_iterate_opD (meromorphicAt_opT hg.meromorphicAt) e) ih
  choose H hH he using hit
  refine ⟨fun z => ∑ e ∈ Q.support, Q.coeff e * f ^ e * H e z,
    Finset.analyticAt_fun_sum _ fun e _ => analyticAt_const.mul (hH e), ?_⟩
  filter_upwards [(Finset.eventually_all Q.support).2 fun e _ => he e] with z hz
  rw [polyOp, polyOp, Polynomial.sum_def, Polynomial.sum_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e hes => by rw [← hz e hes]; ring

/-- `Φ + Φ ∘ σ` is holomorphic at a ramification point. -/
theorem exists_analyticAt_structureFun_add_comp (h0 : a ≠ 0) (h1 : a ≠ 1) (h2 : lam * a ≠ 1)
    (hk : kern f lam a = 0) (hk' : deriv (fun s => kern f lam s / s) a ≠ 0)
    (hσ : IsDeckInvolution (fun s => kern f lam s / s) a σ)
    (hg : ∀ i, AnalyticAt ℂ (gs i) a) :
    ∃ H, AnalyticAt ℂ H a ∧ (fun z => structureFun f lam P gs z +
      structureFun f lam P gs (σ z)) =ᶠ[𝓝[≠] a] H := by
  choose H hH he using fun i =>
    exists_analyticAt_polyOp_add_comp h0 h1 h2 hk hk' hσ (hg i) (P i)
  refine ⟨fun z => ∑ i, H i z, Finset.analyticAt_fun_sum _ fun i _ => hH i, ?_⟩
  filter_upwards [eventually_all.2 he] with z hz
  rw [structureFun, structureFun, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => hz i

/-- After the insertion of a branch `L` of `log V` the sum over the two sheets is holomorphic. -/
theorem exists_analyticAt_structureRat_add_comp (h0 : a ≠ 0) (h1 : a ≠ 1) (h2 : lam * a ≠ 1)
    (hk : kern f lam a = 0) (hk' : deriv (fun s => kern f lam s / s) a ≠ 0)
    (hσ : IsDeckInvolution (fun s => kern f lam s / s) a σ)
    (hg : ∀ i, AnalyticAt ℂ (gs i) a) {L : ℂ → ℂ} (hL : AnalyticAt ℂ L a)
    (hL' : ∀ᶠ s in 𝓝 a, s * deriv L s = logDerivV lam s) :
    ∃ H, AnalyticAt ℂ H a ∧ (fun z =>
      (structureRat f lam P gs z + L z * structureFun f lam P gs z) +
      (structureRat f lam P gs (σ z) + L (σ z) * structureFun f lam P gs (σ z))) =ᶠ[𝓝[≠] a] H := by
  choose H hH he using fun i => exists_analyticAt_polyOp_add_comp h0 h1 h2 hk hk' hσ (hg i)
    (Polynomial.derivative (P i))
  choose K hK ke using fun i => exists_analyticAt_polyOp_add_comp h0 h1 h2 hk hk' hσ
    (hL.fun_mul (hg i)) (P i)
  have hlim : Tendsto σ (𝓝[≠] a) (𝓝[≠] a) := by
    have hc := hσ.2.1.continuousAt.tendsto
    rw [hσ.1] at hc
    exact tendsto_nhdsWithin_iff.2
      ⟨hc.mono_left nhdsWithin_le_nhds, hσ.eventually_ne.mono fun z hz => hz.2⟩
  have heq := structureLogFun_eventuallyEq (f := f) (P := P) hL hL' fun i => (hg i).meromorphicAt
  refine ⟨fun z => ∑ i, (H i z + K i z),
    Finset.analyticAt_fun_sum _ fun i _ => (hH i).add (hK i), ?_⟩
  filter_upwards [heq, hlim.eventually heq, eventually_all.2 he,
    eventually_all.2 ke] with z e1 e2 e3 e4
  rw [← e1, ← e2, structureLogFun, structureLogFun, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [← e3 i, ← e4 i]; ring

end Ramification

/-! ### At the origin -/

/-- The branch of `log V` is analytic at `0`. -/
theorem analyticAt_vLog (lam : ℂ) : AnalyticAt ℂ (vLog lam) 0 :=
  ((analyticAt_const.sub analyticAt_id).clog (by simp)).sub
    ((analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).clog (by simp))

/-- The powers of `V` are analytic at `0`. -/
theorem analyticAt_vPow (lam a : ℂ) : AnalyticAt ℂ (vPow lam a) 0 :=
  (analyticAt_const.mul (analyticAt_vLog lam)).cexp

/-- The derivative of the branch of `log V`. -/
theorem eventually_hasDerivAt_vLog (lam : ℂ) :
    ∀ᶠ s in 𝓝 (0 : ℂ),
      HasDerivAt (vLog lam) (-1 / (1 - s) + lam / (1 - lam * s)) s := by
  have h : ∀ c : ℂ, ∀ᶠ s in 𝓝 (0 : ℂ), 1 - c * s ∈ Complex.slitPlane := fun c =>
    (Continuous.continuousAt (by fun_prop)).eventually_mem
      (Complex.isOpen_slitPlane.mem_nhds (by simp))
  filter_upwards [h 1, h lam] with s hs hs'
  rw [one_mul] at hs
  refine ((((hasDerivAt_id' s).const_sub 1).clog hs).fun_sub
    ((((hasDerivAt_id' s).const_mul lam).const_sub 1).clog hs')).congr_deriv ?_
  ring

/-- The branch of `log V` has the derivative of `log V`. -/
theorem eventually_mul_deriv_vLog (lam : ℂ) :
    ∀ᶠ s in 𝓝 (0 : ℂ), s * deriv (vLog lam) s = logDerivV lam s := by
  filter_upwards [eventually_hasDerivAt_vLog lam] with s hs
  rw [hs.deriv, logDerivV]
  ring

/-- One step of Lagrange inversion: `D` multiplies the coefficient of `ζ^m` by `m`. -/
theorem residue_opD_mul (hG : MeromorphicAt G 0) (m : ℤ) :
    residue (fun s => opD f lam G s * (kern f lam s / s * (s ^ m)⁻¹ * vPow lam (f * m) s)) 0 =
      m * residue (fun s => G s * (kern f lam s / s * (s ^ m)⁻¹ * vPow lam (f * m) s)) 0 := by
  set E := fun s : ℂ => s ^ (-m) * vPow lam (f * m) s with hE
  have hEm : MeromorphicAt E 0 :=
    ((MeromorphicAt.id 0).zpow (-m)).mul (analyticAt_vPow _ _).meromorphicAt
  have hK : MeromorphicAt (fun s => kern f lam s / s * (s ^ m)⁻¹ * vPow lam (f * m) s) 0 :=
    (((meromorphicAt_kern f lam 0).div (MeromorphicAt.id 0)).mul
      ((MeromorphicAt.id 0).zpow m).inv).mul (analyticAt_vPow _ _).meromorphicAt
  have hd := residue_deriv (hG.fun_mul hEm)
  have he : deriv (fun s => G s * E s) =ᶠ[𝓝[≠] 0] fun s =>
      opD f lam G s * (kern f lam s / s * (s ^ m)⁻¹ * vPow lam (f * m) s) -
        m * (G s * (kern f lam s / s * (s ^ m)⁻¹ * vPow lam (f * m) s)) := by
    filter_upwards [hG.eventually_analyticAt, self_mem_nhdsWithin,
      eventually_isRegularPoint f lam 0,
      nhdsWithin_le_nhds (eventually_hasDerivAt_vLog lam)] with s hGs (hs0 : s ≠ 0) hr hv
    have hEd := (hasDerivAt_zpow (-m) s (Or.inl hs0)).fun_mul ((hv.const_mul (f * m)).cexp)
    simp only [hE, vPow]
    rw [(hGs.differentiableAt.hasDerivAt.fun_mul hEd).deriv]
    have hker : kern f lam s = 1 - f * (s * (-1 / (1 - s) + lam / (1 - lam * s))) := by
      rw [kern, logDerivV]; ring
    simp only [opD, zpow_sub_one₀ hs0, zpow_neg, Int.cast_neg]
    have := hr.2.2.2
    field_simp
    rw [hker]
    ring
  rw [residue_congr he, residue_sub ((meromorphicAt_opD hG).fun_mul hK)
    ((MeromorphicAt.const _ 0).fun_mul (hG.fun_mul hK)),
    residue_const_mul (hG.fun_mul hK)] at hd
  exact sub_eq_zero.1 hd

/-- **Lagrange inversion.**  The coefficient of `ζ^m` of `Q(f D) T g` is
`Q(f m) [s^m] V^(f m) g`. -/
theorem residue_polyOp_opT_mul (hg : MeromorphicAt g 0) (Q : Polynomial ℂ) (m : ℤ) :
    residue (fun s => polyOp f lam Q (opT f lam g) s *
        (kern f lam s / s * (s ^ m)⁻¹ * vPow lam (f * m) s)) 0 =
      Q.eval (f * m) * residue (fun s => g s * vPow lam (f * m) s * (s ^ (m + 1))⁻¹) 0 := by
  set K := fun s => kern f lam s / s * (s ^ m)⁻¹ * vPow lam (f * m) s with hK
  have hKm : MeromorphicAt K 0 :=
    (((meromorphicAt_kern f lam 0).div (MeromorphicAt.id 0)).mul
      ((MeromorphicAt.id 0).zpow m).inv).mul (analyticAt_vPow _ _).meromorphicAt
  have hT := meromorphicAt_opT (f := f) (lam := lam) hg
  have hit : ∀ e, residue (fun s => (opD f lam)^[e] (opT f lam g) s * K s) 0 =
      (m : ℂ) ^ e * residue (fun s => g s * vPow lam (f * m) s * (s ^ (m + 1))⁻¹) 0 := fun e => by
    induction e with
    | zero =>
      rw [pow_zero, one_mul]
      refine residue_congr ?_
      filter_upwards [self_mem_nhdsWithin, eventually_isRegularPoint f lam 0]
        with s (hs : s ≠ 0) hr
      have := hr.2.2.2
      simp only [Function.iterate_zero, id_eq, opT, hK, zpow_add_one₀ hs]
      field_simp
    | succ e ih =>
      simp only [Function.iterate_succ_apply', hK] at ih ⊢
      rw [residue_opD_mul (meromorphicAt_iterate_opD hT e), ih, pow_succ]
      ring
  have hterm : ∀ e ∈ Q.support,
      MeromorphicAt (fun s => (opD f lam)^[e] (opT f lam g) s * K s) 0 :=
    fun e _ => (meromorphicAt_iterate_opD hT e).fun_mul hKm
  simp only [polyOp, Polynomial.sum_def, Finset.sum_mul, mul_assoc _ _ (_ * vPow lam _ _)]
  rw [residue_sum _ fun e he => (MeromorphicAt.const _ 0).fun_mul (hterm e he),
    Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [residue_const_mul (hterm e he), hit e]
  ring

/-- **The coefficients of `Ω`.** -/
theorem residue_structureDiff (hg : ∀ i, MeromorphicAt (gs i) 0) (m : ℤ) :
    residue (fun s => structureDiff f lam P gs s * (s ^ m)⁻¹ * vPow lam (f * m) s) 0 =
      residue (fun s => structureW P gs (f * m) s * vPow lam (f * m) s * (s ^ (m + 1))⁻¹) 0 := by
  have hKm : MeromorphicAt (fun s => kern f lam s / s * (s ^ m)⁻¹ * vPow lam (f * m) s) 0 :=
    (((meromorphicAt_kern f lam 0).div (MeromorphicAt.id 0)).mul
      ((MeromorphicAt.id 0).zpow m).inv).mul (analyticAt_vPow _ _).meromorphicAt
  have hL : ∀ i, MeromorphicAt (fun s => gs i s * vPow lam (f * m) s * (s ^ (m + 1))⁻¹) 0 :=
    fun i => ((hg i).fun_mul (analyticAt_vPow _ _).meromorphicAt).fun_mul
      ((MeromorphicAt.id 0).zpow (m + 1)).inv
  calc residue (fun s => structureDiff f lam P gs s * (s ^ m)⁻¹ * vPow lam (f * m) s) 0
      = residue (fun s => ∑ i, polyOp f lam (P i) (opT f lam (gs i)) s *
          (kern f lam s / s * (s ^ m)⁻¹ * vPow lam (f * m) s)) 0 := by
        congr 1
        funext s
        rw [← Finset.sum_mul, structureDiff, structureFun]
        ring
    _ = ∑ i, (P i).eval (f * m) *
          residue (fun s => gs i s * vPow lam (f * m) s * (s ^ (m + 1))⁻¹) 0 := by
        rw [residue_sum _ fun i _ =>
          (meromorphicAt_polyOp (meromorphicAt_opT (hg i)) _).fun_mul hKm]
        exact Finset.sum_congr rfl fun i _ => residue_polyOp_opT_mul (hg i) (P i) m
    _ = residue (fun s => ∑ i, (P i).eval (f * m) *
          (gs i s * vPow lam (f * m) s * (s ^ (m + 1))⁻¹)) 0 := by
        rw [residue_sum _ fun i _ => (MeromorphicAt.const _ 0).fun_mul (hL i)]
        exact Finset.sum_congr rfl fun i _ => (residue_const_mul (hL i) _).symm
    _ = _ := by
        congr 1
        funext s
        simp only [structureW, Finset.sum_mul, mul_assoc]

/-- **The coefficients of the insertion.** -/
theorem residue_structureRat_add (hg : ∀ i, MeromorphicAt (gs i) 0) (m : ℤ) :
    residue (fun s => (structureRat f lam P gs s + vLog lam s * structureFun f lam P gs s) *
        (kern f lam s / s) * (s ^ m)⁻¹ * vPow lam (f * m) s) 0 =
      residue (fun s => (structureW (fun i => Polynomial.derivative (P i)) gs (f * m) s +
        vLog lam s * structureW P gs (f * m) s) * vPow lam (f * m) s * (s ^ (m + 1))⁻¹) 0 := by
  have hKm : MeromorphicAt (fun s => kern f lam s / s * (s ^ m)⁻¹ * vPow lam (f * m) s) 0 :=
    (((meromorphicAt_kern f lam 0).div (MeromorphicAt.id 0)).mul
      ((MeromorphicAt.id 0).zpow m).inv).mul (analyticAt_vPow _ _).meromorphicAt
  have hLg : ∀ i, MeromorphicAt (fun w => vLog lam w * gs i w) 0 :=
    fun i => (analyticAt_vLog lam).meromorphicAt.fun_mul (hg i)
  have hL : ∀ (u : ℂ → ℂ), MeromorphicAt u 0 →
      MeromorphicAt (fun s => u s * vPow lam (f * m) s * (s ^ (m + 1))⁻¹) 0 := fun u hu =>
    (hu.fun_mul (analyticAt_vPow _ _).meromorphicAt).fun_mul
      ((MeromorphicAt.id 0).zpow (m + 1)).inv
  calc residue (fun s => (structureRat f lam P gs s + vLog lam s * structureFun f lam P gs s) *
        (kern f lam s / s) * (s ^ m)⁻¹ * vPow lam (f * m) s) 0
      = residue (fun s => ∑ i,
          (polyOp f lam (Polynomial.derivative (P i)) (opT f lam (gs i)) s *
              (kern f lam s / s * (s ^ m)⁻¹ * vPow lam (f * m) s) +
            polyOp f lam (P i) (opT f lam fun w => vLog lam w * gs i w) s *
              (kern f lam s / s * (s ^ m)⁻¹ * vPow lam (f * m) s))) 0 := by
        refine residue_congr ?_
        filter_upwards [structureLogFun_eventuallyEq (f := f) (P := P) (analyticAt_vLog lam)
          (eventually_mul_deriv_vLog lam) hg] with s hs
        simp only [← hs, ← add_mul, ← Finset.sum_mul, structureLogFun]
        ring
    _ = ∑ i, ((Polynomial.derivative (P i)).eval (f * m) *
            residue (fun s => gs i s * vPow lam (f * m) s * (s ^ (m + 1))⁻¹) 0 +
          (P i).eval (f * m) * residue (fun s =>
            (vLog lam s * gs i s) * vPow lam (f * m) s * (s ^ (m + 1))⁻¹) 0) := by
        rw [residue_sum _ fun i _ =>
          ((meromorphicAt_polyOp (meromorphicAt_opT (hg i)) _).fun_mul hKm).fun_add
            ((meromorphicAt_polyOp (meromorphicAt_opT (hLg i)) _).fun_mul hKm)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [residue_add ((meromorphicAt_polyOp (meromorphicAt_opT (hg i)) _).fun_mul hKm)
          ((meromorphicAt_polyOp (meromorphicAt_opT (hLg i)) _).fun_mul hKm),
          residue_polyOp_opT_mul (hg i), residue_polyOp_opT_mul (hLg i)]
    _ = residue (fun s => ∑ i, ((Polynomial.derivative (P i)).eval (f * m) *
            (gs i s * vPow lam (f * m) s * (s ^ (m + 1))⁻¹) +
          (P i).eval (f * m) *
            ((vLog lam s * gs i s) * vPow lam (f * m) s * (s ^ (m + 1))⁻¹))) 0 := by
        rw [residue_sum _ fun i _ => ((MeromorphicAt.const _ 0).fun_mul (hL _ (hg i))).fun_add
          ((MeromorphicAt.const _ 0).fun_mul (hL _ (hLg i)))]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [residue_add ((MeromorphicAt.const _ 0).fun_mul (hL _ (hg i)))
          ((MeromorphicAt.const _ 0).fun_mul (hL _ (hLg i))),
          residue_const_mul (hL _ (hg i)), residue_const_mul (hL _ (hLg i))]
    _ = _ := by
        congr 1
        funext s
        simp only [structureW, add_mul, Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib]
        congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring

/-! ### At the poles `1 / λ` and `1` -/

/-- Division by the denominator lowers the order of a pole at one of its poles. -/
theorem poleLE_opT {η K : ℂ → ℂ} {p : ℕ} (hb : b ≠ 0) (hη : AnalyticAt ℂ η b)
    (hker : ∀ᶠ z in 𝓝[≠] b, z / kern f lam z = (z - b) * η z) (hK : AnalyticAt ℂ K b)
    (hg : ∀ᶠ z in 𝓝[≠] b, g z = K z / (z - b) ^ p) : PoleLE b (p - 1) (opT f lam g) := by
  have hz0 : ∀ᶠ z in 𝓝[≠] b, z ≠ 0 := nhdsWithin_le_nhds (eventually_ne_nhds hb)
  rcases p with _ | p
  · refine ⟨fun z => K z * ((z - b) * η z) / z,
      (hK.mul ((analyticAt_id.sub analyticAt_const).mul hη)).div analyticAt_id hb, ?_⟩
    filter_upwards [hg, hker, hz0] with z hz hk h0
    rw [← hk, opT, hz]
    simp
    field_simp
  · refine ⟨fun z => K z * η z / z, (hK.mul hη).div analyticAt_id hb, ?_⟩
    filter_upwards [hg, hker, hz0, self_mem_nhdsWithin] with z hz hk h0 (hzb : z ≠ b)
    have := sub_ne_zero.2 hzb
    rw [opT, hz, Nat.add_sub_cancel, div_eq_mul_inv _ (kern f lam z),
      show (kern f lam z)⁻¹ = (z - b) * η z / z by rw [← hk]; field_simp]
    field_simp
    ring

/-- At `1 / λ` the coefficient of `opD` has a simple zero with slope `1 / f`. -/
theorem exists_coefficient_inv (hf : f ≠ 0) (hl0 : lam ≠ 0) (hl1 : lam ≠ 1) :
    ∃ η, AnalyticAt ℂ η lam⁻¹ ∧
      (∀ᶠ z in 𝓝[≠] lam⁻¹, z / kern f lam z = (z - lam⁻¹) * η z) ∧ f * η lam⁻¹ = 1 := by
  have hb1 : 1 - lam⁻¹ ≠ 0 := sub_ne_zero.2 fun h => hl1 (inv_eq_one.1 h.symm)
  set Kb := fun z : ℂ => (z - lam⁻¹) * (1 + f * (z / (1 - z))) + f * z with hKb
  have hK0 : Kb lam⁻¹ ≠ 0 := by simp [hKb, hf, hl0]
  have hKa : AnalyticAt ℂ Kb lam⁻¹ :=
    ((analyticAt_id.sub analyticAt_const).mul (analyticAt_const.add (analyticAt_const.mul
      (analyticAt_id.div (analyticAt_const.sub analyticAt_id) hb1)))).add
      (analyticAt_const.mul analyticAt_id)
  refine ⟨fun z => z / Kb z, analyticAt_id.div hKa hK0, ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin, eventually_isRegularPoint f lam lam⁻¹]
      with z (hz : z ≠ lam⁻¹) hr
    have h2 : 1 - lam * z ≠ 0 := sub_ne_zero.2 (Ne.symm hr.2.2.1)
    have e : kern f lam z * (z - lam⁻¹) = Kb z := by
      have : (z - lam⁻¹) * (lam * z / (1 - lam * z)) = -z := by
        rw [show z - lam⁻¹ = -(1 - lam * z) * lam⁻¹ by field_simp; ring]
        linear_combination (-lam⁻¹) * mul_div_cancel₀ (lam * z) h2 - z * mul_inv_cancel₀ hl0
      simp only [hKb, kern, logDerivV]
      linear_combination (-f) * this
    rw [← e, ← mul_div_assoc, mul_comm (z - lam⁻¹) z,
      mul_div_mul_right _ _ (sub_ne_zero.2 hz)]
  · simp only [hKb, sub_self, zero_mul, zero_add]
    field_simp

/-- At `1` the coefficient of `opD` has a simple zero with slope `-1 / f`. -/
theorem exists_coefficient_one (hf : f ≠ 0) (hl1 : lam ≠ 1) :
    ∃ η, AnalyticAt ℂ η 1 ∧
      (∀ᶠ z in 𝓝[≠] (1 : ℂ), z / kern f lam z = (z - 1) * η z) ∧ f * η 1 = -1 := by
  have hb1 : 1 - lam * 1 ≠ 0 := by simpa [sub_eq_zero] using Ne.symm hl1
  set Kb := fun z : ℂ => (z - 1) * (1 - f * (lam * z / (1 - lam * z))) - f * z with hKb
  have hK0 : Kb 1 ≠ 0 := by simp [hKb, hf]
  have hKa : AnalyticAt ℂ Kb 1 :=
    ((analyticAt_id.sub analyticAt_const).mul (analyticAt_const.sub (analyticAt_const.mul
      ((analyticAt_const.mul analyticAt_id).div
        (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) hb1)))).sub
      (analyticAt_const.mul analyticAt_id)
  refine ⟨fun z => z / Kb z, analyticAt_id.div hKa hK0, ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin, eventually_isRegularPoint f lam 1]
      with z (hz : z ≠ 1) hr
    have h1 : 1 - z ≠ 0 := sub_ne_zero.2 (Ne.symm hz)
    have e : kern f lam z * (z - 1) = Kb z := by
      have : (z - 1) * (-z / (1 - z)) = z := by field_simp; ring
      simp only [hKb, kern, logDerivV]
      linear_combination (-f) * this
    rw [← e]
    have := hr.2.2.2
    have := sub_ne_zero.2 hz
    field_simp
  · simp only [hKb, sub_self, zero_mul, zero_sub]
    field_simp

/-- At a pole of `θ log V`, where `Φ` is regular and `W 0 / s` has no residue, `Ω` is regular. -/
theorem exists_analyticAt_structureDiff {η : ℂ → ℂ} (hη : AnalyticAt ℂ η b) (hη0 : η b ≠ 0)
    (hker : ∀ᶠ z in 𝓝[≠] b, z / kern f lam z = (z - b) * η z)
    (hg : ∀ i, MeromorphicAt (gs i) b)
    (hP : ∀ i, PoleLE b 0 (polyOp f lam (P i) (opT f lam (gs i))))
    (hres : residue (fun s => structureW P gs 0 s / s) b = 0) :
    ∃ H, AnalyticAt ℂ H b ∧ structureDiff f lam P gs =ᶠ[𝓝[≠] b] H := by
  choose K hK he using hP
  set N := fun z => (∑ i, K i z) / η z with hN
  have hNa : AnalyticAt ℂ N b := (Finset.analyticAt_fun_sum _ fun i _ => hK i).fun_div hη hη0
  have hΩ : structureDiff f lam P gs =ᶠ[𝓝[≠] b] fun z => N z / (z - b) := by
    filter_upwards [hker, eventually_all.2 he] with z hk hz
    simp only [structureDiff, structureFun, hN, hz, pow_zero, div_one]
    rw [show kern f lam z / z = (z / kern f lam z)⁻¹ from (inv_div _ _).symm, hk, mul_inv]
    ring
  have hres' : residue (structureDiff f lam P gs) b = 0 := by
    have hterm : ∀ i e, MeromorphicAt
        (fun s => (P i).coeff e * f ^ e *
          (kern f lam s / s * (opD f lam)^[e] (opT f lam (gs i)) s)) b := fun i e =>
      (MeromorphicAt.const _ b).fun_mul (((meromorphicAt_kern f lam b).div
        (MeromorphicAt.id b)).fun_mul (meromorphicAt_iterate_opD (meromorphicAt_opT (hg i)) e))
    have hgi : ∀ i, MeromorphicAt (fun s => gs i s / s) b :=
      fun i => (hg i).fun_div (MeromorphicAt.id b)
    calc residue (structureDiff f lam P gs) b
        = residue (fun s => ∑ i, ∑ e ∈ (P i).support, (P i).coeff e * f ^ e *
            (kern f lam s / s * (opD f lam)^[e] (opT f lam (gs i)) s)) b := by
          congr 1
          funext s
          simp only [structureDiff, structureFun, polyOp, Polynomial.sum_def, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun e _ => by ring
      _ = ∑ i, ∑ e ∈ (P i).support,
            if e = 0 then (P i).coeff e * residue (fun s => gs i s / s) b else 0 := by
          rw [residue_sum _ fun i _ => MeromorphicAt.fun_sum fun e _ => hterm i e]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [residue_sum _ fun e _ => hterm i e]
          refine Finset.sum_congr rfl fun e _ => ?_
          rcases e with _ | e
          · rw [if_pos rfl, ← residue_const_mul (hgi i)]
            refine residue_congr ?_
            filter_upwards [eventually_isRegularPoint f lam b] with s hr
            have := hr.2.2.2
            have := hr.1
            simp only [pow_zero, mul_one, Function.iterate_zero, id_eq, opT]
            field_simp
          · have hm : MeromorphicAt
                (fun s => kern f lam s / s * (opD f lam)^[e + 1] (opT f lam (gs i)) s) b :=
              ((meromorphicAt_kern f lam b).fun_div (MeromorphicAt.id b)).fun_mul
                (meromorphicAt_iterate_opD (meromorphicAt_opT (hg i)) _)
            rw [if_neg (by omega), residue_const_mul hm]
            refine mul_eq_zero_of_right _ ((residue_congr ?_).trans
              (residue_deriv (meromorphicAt_iterate_opD (f := f) (lam := lam)
                (meromorphicAt_opT (f := f) (lam := lam) (hg i)) e)))
            filter_upwards [eventually_isRegularPoint f lam b] with s hr
            have := hr.2.2.2
            have := hr.1
            rw [Function.iterate_succ_apply', opD]
            field_simp
      _ = residue (fun s => structureW P gs 0 s / s) b := by
          simp only [structureW, Finset.sum_div, mul_div_assoc]
          rw [residue_sum _ fun i _ => (MeromorphicAt.const _ b).fun_mul (hgi i)]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [residue_const_mul (hgi i), Finset.sum_ite_eq', ← Polynomial.coeff_zero_eq_eval_zero]
          split_ifs with h
          · rfl
          · rw [Polynomial.notMem_support_iff.1 h, zero_mul]
      _ = 0 := hres
  rw [residue_congr hΩ, residue_div_sub hNa] at hres'
  obtain ⟨p, hp⟩ := hNa
  refine ⟨dslope N b, ⟨_, hp.has_fpower_series_dslope_fslope⟩, hΩ.trans ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ b)
  rw [dslope_of_ne _ hz, slope_def_field, hres', sub_zero]

/-! ### At infinity -/

/-- The germ at infinity is analytic, with value `v`. -/
def AtInfty (G : ℂ → ℂ) (v : ℂ) : Prop :=
  ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧ H 0 = v ∧ ∀ᶠ t in 𝓝[≠] 0, G t⁻¹ = H t

/-- A germ analytic at infinity tends to its value. -/
theorem AtInfty.tendsto {v : ℂ} (h : AtInfty G v) : Tendsto G (cocompact ℂ) (𝓝 v) := by
  obtain ⟨H, hH, hv, he⟩ := h
  have h1 : Tendsto (fun t : ℂ => G t⁻¹) (𝓝[≠] 0) (𝓝 v) :=
    (hv ▸ hH.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (EventuallyEq.symm he)
  rw [← Metric.cobounded_eq_cocompact]
  simpa [Function.comp_def] using h1.comp tendsto_inv₀_cobounded'

/-- The function `λ / (t - λ)` is analytic at `0`; for `λ = 0` it vanishes. -/
theorem analyticAt_div_sub (lam : ℂ) : AnalyticAt ℂ (fun t => lam / (t - lam)) 0 := by
  rcases eq_or_ne lam 0 with rfl | hl0
  · simpa using analyticAt_const
  · exact analyticAt_const.div (analyticAt_id.sub analyticAt_const) (by simpa using hl0)

/-- The denominator has a non-zero limit at infinity: `1`, or `1 - f` if `λ = 0`. -/
theorem exists_atInfty_kern (h : lam ≠ 0 ∨ f ≠ 1) : ∃ v ≠ 0, AtInfty (kern f lam) v := by
  refine ⟨1 - f * (1 / (1 - 0) + lam / (0 - lam)), ?_,
    fun t => 1 - f * (1 / (1 - t) + lam / (t - lam)), ?_, rfl, ?_⟩
  · rcases eq_or_ne lam 0 with rfl | hl0
    · simpa [sub_eq_zero] using (h.resolve_left (by simp)).symm
    · simp [hl0]
  · exact analyticAt_const.sub (analyticAt_const.mul ((analyticAt_const.div
      (analyticAt_const.sub analyticAt_id) (by simp)).add (analyticAt_div_sub lam)))
  · filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    have e1 : -t⁻¹ / (1 - t⁻¹) = 1 / (1 - t) := by
      rw [show 1 - t⁻¹ = -((1 - t) * t⁻¹) by field_simp; ring, neg_div_neg_eq,
        ← mul_div_mul_right 1 (1 - t) (inv_ne_zero ht), one_mul]
    have e2 : lam * t⁻¹ / (1 - lam * t⁻¹) = lam / (t - lam) := by
      rw [show 1 - lam * t⁻¹ = (t - lam) * t⁻¹ by field_simp,
        mul_div_mul_right _ _ (inv_ne_zero ht)]
    rw [kern, logDerivV, e1, e2]

/-- The terms of the vertex series are analytic at infinity. -/
theorem exists_atInfty_structureTerm (lam : ℂ) (p q j : ℕ) :
    ∃ v, AtInfty (structureTerm lam p q j) v := by
  refine ⟨_, fun t => (lam / (t - lam)) ^ p * (1 / (t - 1)) ^ q * t ^ j, ?_, rfl, ?_⟩
  · exact (((analyticAt_div_sub lam).pow p).mul ((analyticAt_const.div
      (analyticAt_id.sub analyticAt_const) (by simp)).pow q)).mul (analyticAt_id.pow j)
  · filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    have e1 : u1 lam t⁻¹ = lam / (t - lam) := by
      rw [u1, show 1 - lam * t⁻¹ = (t - lam) * t⁻¹ by field_simp,
        mul_div_mul_right _ _ (inv_ne_zero ht)]
    have e2 : u2 t⁻¹ = 1 / (t - 1) := by
      rw [u2, show 1 - t⁻¹ = (t - 1) * t⁻¹ by field_simp,
        ← mul_div_mul_right 1 (t - 1) (inv_ne_zero ht), one_mul]
    rw [structureTerm, e1, e2, inv_inv]

/-- A property of punctured neighbourhoods holds near the points that are near. -/
theorem eventually_eventually_nhds_of_nhdsNE {p : ℂ → Prop} {a : ℂ} (h : ∀ᶠ t in 𝓝[≠] a, p t) :
    ∀ᶠ t in 𝓝[≠] a, ∀ᶠ w in 𝓝 t, p w := by
  obtain ⟨U, hU, hUo, ha⟩ := eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hUo.mem_nhds ha)] with t (ht : t ≠ a) htU
  filter_upwards [hUo.mem_nhds htU, eventually_ne_nhds ht] with w hw hwa using hU w hw hwa

/-- `opD` kills the value at infinity. -/
theorem AtInfty.opD {v : ℂ} (hk : lam ≠ 0 ∨ f ≠ 1) (h : AtInfty G v) : AtInfty (opD f lam G) 0 := by
  obtain ⟨H, hH, -, he⟩ := h
  obtain ⟨k, hk0, K, hK, hK1, hKe⟩ := exists_atInfty_kern hk
  refine ⟨fun t => -t * deriv H t / K t,
    (analyticAt_id.neg.mul hH.deriv).div hK (by rwa [hK1]), by simp, ?_⟩
  filter_upwards [eventually_eventually_nhds_of_nhdsNE he, hKe, self_mem_nhdsWithin,
    nhdsWithin_le_nhds hH.eventually_analyticAt] with t ht hk (ht0 : t ≠ 0) hHt
  have hev : G =ᶠ[𝓝 t⁻¹] fun s => H s⁻¹ := by
    have hc : Tendsto (fun s : ℂ => s⁻¹) (𝓝 t⁻¹) (𝓝 t) := by
      simpa using (continuousAt_inv₀ (inv_ne_zero ht0)).tendsto
    filter_upwards [hc.eventually ht] with s hs
    simpa using hs
  have hd : HasDerivAt (fun s => H s⁻¹) (deriv H t * -(t⁻¹ ^ 2)⁻¹) t⁻¹ := by
    refine HasDerivAt.comp t⁻¹ ?_ (hasDerivAt_inv (inv_ne_zero ht0))
    rw [inv_inv]
    exact hHt.differentiableAt.hasDerivAt
  rw [Homfly.TorusKnot.opD, hev.deriv_eq, hd.deriv, hk]
  field_simp

/-- `Q(f D) T g` is analytic at infinity. -/
theorem AtInfty.polyOp_opT {v : ℂ} (hk : lam ≠ 0 ∨ f ≠ 1) (h : AtInfty g v) (Q : Polynomial ℂ) :
    ∃ w, AtInfty (Homfly.TorusKnot.polyOp f lam Q (opT f lam g)) w := by
  have hit : ∀ e, ∃ w, AtInfty ((Homfly.TorusKnot.opD f lam)^[e] (opT f lam g)) w := fun e => by
    induction e with
    | zero =>
      obtain ⟨H, hH, -, he⟩ := h
      obtain ⟨k, hk0, K, hK, hK1, hKe⟩ := exists_atInfty_kern hk
      refine ⟨_, fun t => H t / K t, hH.fun_div hK (by rwa [hK1]), rfl, ?_⟩
      filter_upwards [he, hKe] with t ht hk'
      simp only [Function.iterate_zero, id_eq]
      rw [opT, ht, hk']
    | succ e ih =>
      obtain ⟨w, hw⟩ := ih
      exact ⟨0, by rw [Function.iterate_succ_apply']; exact hw.opD hk⟩
  choose w K hK _ he using hit
  refine ⟨_, fun t => ∑ e ∈ Q.support, Q.coeff e * f ^ e * K e t,
    Finset.analyticAt_fun_sum _ fun e _ => analyticAt_const.mul (hK e), rfl, ?_⟩
  filter_upwards [(Finset.eventually_all Q.support).2 fun e _ => he e] with t ht
  rw [Homfly.TorusKnot.polyOp, Polynomial.sum_def]
  exact Finset.sum_congr rfl fun e hes => by rw [ht e hes]

/-! ### The vertex data -/

section Data

variable {c : ι → Polynomial ℂ} {p q j : ι → ℕ}

/-- At `1 / λ` the differential of the vertex data is regular. -/
theorem exists_analyticAt_structureDiff_inv (hf : f ≠ 0) (hl0 : lam ≠ 0) (hl1 : lam ≠ 1)
    (hres : residue (fun s => structureW (fun i => structurePoly (c i) (p i) (q i))
      (fun i => structureTerm lam (p i) (q i) (j i)) 0 s / s) lam⁻¹ = 0) :
    ∃ H, AnalyticAt ℂ H lam⁻¹ ∧ structureDiff f lam (fun i => structurePoly (c i) (p i) (q i))
      (fun i => structureTerm lam (p i) (q i) (j i)) =ᶠ[𝓝[≠] lam⁻¹] H := by
  obtain ⟨η, hη, hker, hfη⟩ := exists_coefficient_inv hf hl0 hl1
  refine exists_analyticAt_structureDiff hη (fun h => by simp [h] at hfη) hker
    (fun i => meromorphicAt_structureTerm _ _ _ _ _) (fun i => ?_) hres
  have hb1 : 1 - lam⁻¹ ≠ 0 := sub_ne_zero.2 fun h => hl1 (inv_eq_one.1 h.symm)
  have hg : PoleLE lam⁻¹ (p i - 1) (opT f lam (structureTerm lam (p i) (q i) (j i))) := by
    refine poleLE_opT (K := fun z => (-z) ^ p i * (u2 z ^ q i * z⁻¹ ^ j i)) (inv_ne_zero hl0) hη
      hker ((analyticAt_id.neg.pow _).mul (((analyticAt_id.div
        (analyticAt_const.sub analyticAt_id) hb1).pow _).mul
          ((analyticAt_id.inv (inv_ne_zero hl0)).pow _))) ?_
    filter_upwards with z
    have e : u1 lam z = -z / (z - lam⁻¹) := by
      rw [u1, show 1 - lam * z = lam * -(z - lam⁻¹) by field_simp; ring,
        mul_div_mul_left _ _ hl0, div_neg, neg_div]
    rw [structureTerm, e, div_pow]
    ring
  have := hg.polyOp_prod hη hker hfη (p i)
    (c i * ∏ t ∈ Finset.Ico 1 (q i), (Polynomial.X - Polynomial.C (t : ℂ)))
  simp only [one_mul] at this
  rwa [mul_right_comm] at this

/-- At `1` the differential of the vertex data is regular. -/
theorem exists_analyticAt_structureDiff_one (hf : f ≠ 0) (hl1 : lam ≠ 1)
    (hres : residue (fun s => structureW (fun i => structurePoly (c i) (p i) (q i))
      (fun i => structureTerm lam (p i) (q i) (j i)) 0 s / s) 1 = 0) :
    ∃ H, AnalyticAt ℂ H 1 ∧ structureDiff f lam (fun i => structurePoly (c i) (p i) (q i))
      (fun i => structureTerm lam (p i) (q i) (j i)) =ᶠ[𝓝[≠] (1 : ℂ)] H := by
  obtain ⟨η, hη, hker, hfη⟩ := exists_coefficient_one hf hl1
  refine exists_analyticAt_structureDiff hη (fun h => by simp [h] at hfη) hker
    (fun i => meromorphicAt_structureTerm _ _ _ _ _) (fun i => ?_) hres
  have hb1 : 1 - lam * 1 ≠ 0 := by simpa [sub_eq_zero] using Ne.symm hl1
  have hg : PoleLE 1 (q i - 1) (opT f lam (structureTerm lam (p i) (q i) (j i))) := by
    refine poleLE_opT (K := fun z => (-z) ^ q i * (u1 lam z ^ p i * z⁻¹ ^ j i)) one_ne_zero hη
      hker ((analyticAt_id.neg.pow _).mul ((((analyticAt_const.mul analyticAt_id).div
        (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) hb1).pow _).mul
          ((analyticAt_id.inv one_ne_zero).pow _))) ?_
    filter_upwards with z
    have e : u2 z = -z / (z - 1) := by
      rw [u2, ← neg_sub z 1, div_neg, neg_div]
    rw [structureTerm, e, div_pow]
    ring
  have := hg.polyOp_prod hη hker hfη (q i)
    (c i * ∏ t ∈ Finset.Ico 1 (p i), (Polynomial.X + Polynomial.C (t : ℂ)))
  simpa [structurePoly, ← sub_eq_add_neg] using this

/-- **The differential of the vertex data is the sum of its principal parts** at `0` and at the
ramification points. -/
theorem structureDiff_eq_sum_residue (hf : f ≠ 0) (hk : lam ≠ 0 ∨ f ≠ 1) (hl1 : lam ≠ 1)
    (R : Finset ℂ) (hR : ∀ s, s ≠ 0 → s ≠ 1 → lam * s ≠ 1 → kern f lam s = 0 → s ∈ R)
    (hres1 : residue (fun s => structureW (fun i => structurePoly (c i) (p i) (q i))
      (fun i => structureTerm lam (p i) (q i) (j i)) 0 s / s) 1 = 0)
    (hresl : lam ≠ 0 → residue (fun s => structureW (fun i => structurePoly (c i) (p i) (q i))
      (fun i => structureTerm lam (p i) (q i) (j i)) 0 s / s) lam⁻¹ = 0)
    {x : ℂ} (hx : x ∉ R) (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hxl : lam * x ≠ 1) :
    structureDiff f lam (fun i => structurePoly (c i) (p i) (q i))
        (fun i => structureTerm lam (p i) (q i) (j i)) x =
      ∑ a ∈ insert 0 R, residue (fun z => structureDiff f lam
        (fun i => structurePoly (c i) (p i) (q i))
        (fun i => structureTerm lam (p i) (q i) (j i)) z / (x - z)) a := by
  set P := fun i => structurePoly (c i) (p i) (q i) with hP
  set gs := fun i => structureTerm lam (p i) (q i) (j i) with hgs
  set Ω := structureDiff f lam P gs with hΩ
  have hm : ∀ a, MeromorphicAt Ω a := fun a =>
    meromorphicAt_structureDiff fun i => meromorphicAt_structureTerm _ _ _ _ _
  have hext : ∀ z ∉ insert (0 : ℂ) R, ∃ H, AnalyticAt ℂ H z ∧ Ω =ᶠ[𝓝[≠] z] H := by
    intro z hz
    simp only [Finset.mem_insert, not_or] at hz
    by_cases h1 : z = 1
    · subst h1
      exact exists_analyticAt_structureDiff_one hf hl1 hres1
    by_cases h2 : lam * z = 1
    · obtain rfl : z = lam⁻¹ := eq_inv_of_mul_eq_one_right h2
      have hl0 : lam ≠ 0 := fun h => by simp [h] at h2
      exact exists_analyticAt_structureDiff_inv hf hl0 hl1 (hresl hl0)
    exact ⟨Ω, analyticAt_structureDiff
      (fun i => analyticAt_structureTerm _ _ _ hz.1 h1 h2)
      ⟨hz.1, h1, h2, fun hk => hz.2 (hR z hz.1 h1 h2 hk)⟩, EventuallyEq.rfl⟩
  set F := fun z => limUnder (𝓝[≠] z) Ω with hF
  have hFan : ∀ z, AnalyticAt ℂ Ω z → F z = Ω z := fun z hz =>
    (hz.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq
  have hFe : ∀ z, F =ᶠ[𝓝[≠] z] Ω := fun z => (hm z).eventually_analyticAt.mono hFan
  have hFS : ∀ z ∉ insert (0 : ℂ) R, AnalyticAt ℂ F z := by
    intro z hz
    obtain ⟨H, hH, he⟩ := hext z hz
    refine hH.congr (EventuallyEq.symm
      ((eventually_nhdsWithin_iff.1 ((hFe z).trans he)).mono fun w hw => ?_))
    rcases eq_or_ne w z with rfl | hwz
    · exact ((hH.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (EventuallyEq.symm he)).limUnder_eq
    · exact hw hwz
  have hlim : Tendsto F (cocompact ℂ) (𝓝 0) := by
    choose v hv using fun i => exists_atInfty_structureTerm lam (p i) (q i) (j i)
    choose w H hH hH0 he using fun i => (hv i).polyOp_opT hk (P i)
    obtain ⟨k, -, K, hK, -, hKe⟩ := exists_atInfty_kern hk
    have h1 : AtInfty Ω 0 := by
      refine ⟨fun t => K t * t * ∑ i, H i t,
        (hK.mul analyticAt_id).mul (Finset.analyticAt_fun_sum _ fun i _ => hH i), by simp, ?_⟩
      filter_upwards [hKe, eventually_all.2 he] with t hk ht
      simp only [hΩ, structureDiff, structureFun, hk, ← ht, div_inv_eq_mul]
      rfl
    refine h1.tendsto.congr' ?_
    rw [← Metric.cobounded_eq_cocompact]
    have hfin : ∀ᶠ z in Bornology.cobounded ℂ, z ∉ insert 1 (insert lam⁻¹ (insert 0 R)) := by
      rw [Metric.cobounded_eq_cocompact]
      exact (Finset.finite_toSet _).isCompact.compl_mem_cocompact
    filter_upwards [hfin] with z hz
    simp only [Finset.mem_insert, not_or] at hz
    have h2 : lam * z ≠ 1 := fun h => hz.2.1 (eq_inv_of_mul_eq_one_right h)
    exact (hFan z (analyticAt_structureDiff
      (fun i => analyticAt_structureTerm _ _ _ hz.2.2.1 hz.1 h2)
      ⟨hz.2.2.1, hz.1, h2, fun hk => hz.2.2.2 (hR z hz.2.2.1 hz.1 h2 hk)⟩)).symm
  have hxS : x ∉ insert (0 : ℂ) R := by simp [hx, hx0]
  have hxΩ : AnalyticAt ℂ Ω x := analyticAt_structureDiff
    (fun i => analyticAt_structureTerm _ _ _ hx0 hx1 hxl)
    ⟨hx0, hx1, hxl, fun hk => hx (hR x hx0 hx1 hxl hk)⟩
  rw [← hFan x hxΩ, eq_sum_residue_div_sub hFS (fun a _ => (hm a).congr (hFe a).symm) hlim hxS]
  exact Finset.sum_congr rfl fun a _ => residue_congr
    ((hFe a).mono fun z hz => by simp only [hz])

end Data

/-! ### The curve of the torus knot -/

/-- `dx` is `P` times `dζ / ζ` for `f = Q / P`, `λ = l ^ 2`. -/
theorem spectralDx_eq_mul_kern_div {P Q : ℕ} (hP : P ≠ 0) (l : ℂˣ) {s : ℂ} (hs : s ≠ 0)
    (hs1 : s ≠ 1) (hs2 : (l : ℂ) ^ 2 * s ≠ 1) :
    spectralDx P Q l s =
      (P : ℂ) * (kern ((Q : ℂ) / P) ((l : ℂ) ^ 2) s / s) := by
  have hP' : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hP
  rw [spectralDx_eq hs hs1 hs2, kern, logDerivV]
  simp only [div_eq_mul_inv]
  field_simp
  ring

/-- A conjugation of the sheets of the curve is one for `dζ / ζ`. -/
theorem isDeckInvolution_kern_div {P Q : ℕ} (hP : P ≠ 0) {l : ℂˣ} {σ : ℂ → ℂ} (ha : a ≠ 0)
    (ha1 : a ≠ 1) (ha2 : (l : ℂ) ^ 2 * a ≠ 1)
    (hσ : IsDeckInvolution (spectralDx P Q l) a σ) :
    IsDeckInvolution (fun s => kern ((Q : ℂ) / P) ((l : ℂ) ^ 2) s / s) a σ := by
  obtain ⟨hσa, hσan, hσd, hσe, hs⟩ := hσ
  have hlim : Tendsto σ (𝓝 a) (𝓝 a) := by
    have := hσan.continuousAt.tendsto
    rwa [hσa] at this
  obtain ⟨hdx, h0, h1⟩ := hs
  have hgood : ∀ᶠ s in 𝓝 a, s ≠ 0 ∧ s ≠ 1 ∧ (l : ℂ) ^ 2 * s ≠ 1 :=
    (eventually_ne_nhds ha).and ((eventually_ne_nhds ha1).and
      ((continuousAt_const.mul continuousAt_id).eventually_ne ha2))
  have he : (fun s => kern ((Q : ℂ) / P) ((l : ℂ) ^ 2) s / s) =ᶠ[𝓝 a]
      fun s => (P : ℂ)⁻¹ * spectralDx P Q l s :=
    hgood.mono fun s hs => by
      simp [spectralDx_eq_mul_kern_div hP l hs.1 hs.2.1 hs.2.2, hP]
  refine ⟨hσa, hσan, hσd, ?_, (analyticAt_const.mul hdx).congr he.symm, ?_, ?_⟩
  rotate_left
  · show kern ((Q : ℂ) / P) ((l : ℂ) ^ 2) a / a = 0
    rw [he.eq_of_nhds]
    simp [h0]
  · rw [he.deriv_eq, deriv_const_mul_field]
    simp [hP, h1]
  filter_upwards [hσe, hgood, hlim.eventually hgood] with z hz h1 h2
  rw [spectralDx_eq_mul_kern_div hP l h1.1 h1.2.1 h1.2.2,
    spectralDx_eq_mul_kern_div hP l h2.1 h2.2.1 h2.2.2, mul_assoc] at hz
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 hP) hz

end Homfly.TorusKnot
