/-
The components of the space of lifted five-term configurations.
-/
import Canon.Lemmas.FurtherTheory.FlattenedBloch.FiveTermComponent

/-!
# The components of the lifted five-term configurations

The logarithms of `x`, `1 - x`, `y`, `1 - y` and `x - y` form a cover of the space of the pairs
`x ≠ y` in `ℂ ∖ {0, 1}`. It is path connected: each of the five numbers can be turned once around
`0` while the other four logarithms come back. The log-parameters of a lifted five-term
configuration are a linear function of such logarithms and of the half periods given by the
integers `p₀`, `q₀`, `p₁`, `q₁` and `q₂`. So two configurations are joined by a path of
configurations exactly when the parities of these five integers agree, and there are `2⁵` components.

## Main results

* `FurtherNotions.FiveTermComponents.joinedIn_iff_parity`.
* `FurtherNotions.FiveTermComponents.card_zerothHomotopy`.
-/

namespace FurtherNotions.FiveTermComponents

open FurtherTheory.FlattenedBlochGroup FlattenedBloch Complex Set

open scoped Real

/-- The logarithms of `x`, `1 - x`, `y`, `1 - y` and `x - y`. -/
def logarithms : Set (Fin 5 → ℂ) :=
  {w | exp (w 0) + exp (w 1) = 1 ∧ exp (w 2) + exp (w 3) = 1 ∧ exp (w 4) = exp (w 0) - exp (w 2)}

/-- The pair below a point of the cover. -/
theorem mem_fivePairs {w : Fin 5 → ℂ} (hw : w ∈ logarithms) :
    (exp (w 0), exp (w 2)) ∈ fivePairs := by
  obtain ⟨h₁, h₂, h₃⟩ := hw
  refine ⟨exp_ne_zero _, fun h => exp_ne_zero (w 1) ?_, exp_ne_zero _,
    fun h => exp_ne_zero (w 3) ?_, fun h => exp_ne_zero (w 4) ?_⟩ <;> simp only at h
  · linear_combination h₁ - h
  · linear_combination h₂ - h
  · linear_combination h₃ + h

/-- From every point of the cover a path leads to a point over any other pair. -/
theorem exists_joinedIn_over {w : Fin 5 → ℂ} (hw : w ∈ logarithms) {v : ℂ × ℂ}
    (hv : v ∈ fivePairs) :
    ∃ z ∈ logarithms, exp (z 0) = v.1 ∧ exp (z 2) = v.2 ∧ JoinedIn logarithms w z := by
  obtain ⟨γ, hγ⟩ := joinedIn_fivePairs (mem_fivePairs hw) hv
  have hx : Continuous fun t => (γ t).1 := continuous_fst.comp γ.continuous
  have hy : Continuous fun t => (γ t).2 := continuous_snd.comp γ.continuous
  obtain ⟨h₁, h₂, h₃⟩ := hw
  let g : Fin 5 → unitInterval → ℂ := ![fun t => (γ t).1, fun t => 1 - (γ t).1, fun t => (γ t).2,
    fun t => 1 - (γ t).2, fun t => (γ t).1 - (γ t).2]
  have hg : ∀ i, Continuous (g i) := by
    intro i
    fin_cases i
    exacts [hx, continuous_const.sub hx, hy, continuous_const.sub hy, hx.sub hy]
  have hg₀ : ∀ i t, g i t ≠ 0 := by
    intro i t
    obtain ⟨a₀, a₁, b₀, b₁, hab⟩ := hγ t
    fin_cases i
    exacts [a₀, sub_ne_zero.2 a₁.symm, b₀, sub_ne_zero.2 b₁.symm, sub_ne_zero.2 hab]
  have hgw : ∀ i, exp (w i) = g i 0 := by
    intro i
    fin_cases i
    · show exp (w 0) = (γ 0).1
      rw [γ.source]
    · show exp (w 1) = 1 - (γ 0).1
      rw [γ.source]
      linear_combination h₁
    · show exp (w 2) = (γ 0).2
      rw [γ.source]
    · show exp (w 3) = 1 - (γ 0).2
      rw [γ.source]
      linear_combination h₂
    · show exp (w 4) = (γ 0).1 - (γ 0).2
      rw [γ.source]
      exact h₃
  choose f hf hf₀ hfg using fun i => exists_log_path (hg i) (hg₀ i) (hgw i)
  have hT : ∀ t, (fun i => f i t) ∈ logarithms := fun t => by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [hfg, g, Matrix.cons_val] <;> ring
  refine ⟨fun i => f i 1, hT 1, ?_, ?_, ⟨⟨⟨fun t i => f i t, continuous_pi hf⟩, funext hf₀, rfl⟩, hT⟩⟩
  · simp only [hfg, g, Matrix.cons_val, γ.target]
  · simp only [hfg, g, Matrix.cons_val, γ.target]

/-- Full periods may be added to the logarithms along a path. -/
theorem joinedIn_add_periods {w z : Fin 5 → ℂ} (h : JoinedIn logarithms w z) (n : Fin 5 → ℤ) :
    JoinedIn logarithms (fun i => w i + n i * (2 * π * I)) fun i => z i + n i * (2 * π * I) := by
  obtain ⟨γ, hγ⟩ := h
  refine ⟨γ.map (f := fun w i => w i + n i * (2 * π * I)) (by fun_prop), fun t => ?_⟩
  have := hγ t
  simp only [logarithms, mem_ofPred_eq, Path.map_coe, Function.comp_apply, exp_add,
    exp_int_mul_two_pi_mul_I, mul_one] at this ⊢
  exact this

/-- A logarithm of `C (1 - c u)` that comes back when `u` turns around `0` inside the circle of
radius `1 / ‖c‖`. -/
theorem exists_closed_logarithm {u : ℝ → ℂ} (hu : Continuous u) (h : u 1 = u 0) {C c b : ℂ}
    (hc : ∀ t, ‖c * u t‖ < 1) (hb : exp b = C * (1 - c * u 0)) :
    ∃ β : ℝ → ℂ, Continuous β ∧ β 0 = b ∧ β 1 = b ∧ ∀ t, exp (β t) = C * (1 - c * u t) := by
  have hs : ∀ t, 1 - c * u t ∈ slitPlane := fun t => by
    rw [sub_eq_add_neg]
    exact mem_slitPlane_of_norm_lt_one (by rw [norm_neg]; exact hc t)
  refine ⟨fun t => log (1 - c * u t) + (b - log (1 - c * u 0)),
    (Continuous.clog (by fun_prop) hs).add continuous_const, by ring, by simp only [h]; ring, fun t => ?_⟩
  have h₀ := slitPlane_ne_zero (hs 0)
  rw [exp_add, exp_sub, exp_log (slitPlane_ne_zero (hs t)), exp_log h₀, hb]
  field_simp

/-- One of the five logarithms changes by full periods along a path, if its number is small enough
and the other four numbers are `C (1 - c u)`, where `u` is this number. -/
theorem joinedIn_turn {w : Fin 5 → ℂ} (j : Fin 5) (k : ℤ) (C c : Fin 5 → ℂ)
    (hc : ∀ i, i ≠ j → ‖c i‖ * ‖exp (w j)‖ < 1)
    (hw : ∀ i, i ≠ j → exp (w i) = C i * (1 - c i * exp (w j)))
    (hT : ∀ z : Fin 5 → ℂ, (∀ i, i ≠ j → exp (z i) = C i * (1 - c i * exp (z j))) →
      z ∈ logarithms) :
    JoinedIn logarithms w fun i => w i + (Pi.single j k : Fin 5 → ℤ) i * (2 * π * I) := by
  let a : ℝ → ℂ := fun t => w j + t * (k * (2 * π * I))
  have ha : Continuous a := by fun_prop
  have hn : ∀ t, ‖exp (a t)‖ = ‖exp (w j)‖ := fun t => by
    rw [norm_exp, norm_exp]
    congr 1
    simp [a]
  have h₀ : a 0 = w j := by simp [a]
  have h₁ : a 1 = w j + k * (2 * π * I) := by simp [a]
  have he : exp (a 1) = exp (a 0) := by
    rw [h₀, h₁, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  have key : ∀ i, ∃ β : ℝ → ℂ, Continuous β ∧ β 0 = w i ∧
      β 1 = w i + (Pi.single j k : Fin 5 → ℤ) i * (2 * π * I) ∧
      (i = j → β = a) ∧ (i ≠ j → ∀ t, exp (β t) = C i * (1 - c i * exp (a t))) := by
    intro i
    by_cases hij : i = j
    · subst hij
      exact ⟨a, ha, h₀, by simp [h₁], fun _ => rfl, fun h => absurd rfl h⟩
    · obtain ⟨β, h, e₀, e₁, e⟩ := exists_closed_logarithm (u := fun t => exp (a t)) (C := C i)
        (c := c i) (b := w i) (by fun_prop) he (fun t => by rw [norm_mul, hn]; exact hc i hij)
        (by rw [h₀]; exact hw i hij)
      exact ⟨β, h, e₀, by simp [e₁, hij], fun h => absurd h hij, fun _ => e⟩
  choose β hβ hβ₀ hβ₁ hj hC using key
  refine JoinedIn.ofLine (f := fun t i => β i t) (continuous_pi hβ).continuousOn (funext hβ₀)
    (funext hβ₁) ?_
  rintro _ ⟨t, -, rfl⟩
  exact hT _ fun i hij => by simp only [hC i hij, hj j rfl]

/-- Over some pair each of the five logarithms changes by full periods along a path. -/
theorem exists_turn (j : Fin 5) : ∃ v ∈ fivePairs, ∀ w ∈ logarithms, exp (w 0) = v.1 →
    exp (w 2) = v.2 → ∀ k : ℤ,
      JoinedIn logarithms w fun i => w i + (Pi.single j k : Fin 5 → ℤ) i * (2 * π * I) := by
  have small : ∀ {x y : ℂ}, x ≠ 0 → x ≠ 1 → y ≠ 0 → y ≠ 1 → x ≠ y → ∀ C c : Fin 5 → ℂ,
      (∀ i, i ≠ j → ‖c i‖ * ‖![x, 1 - x, y, 1 - y, x - y] j‖ < 1) →
      (∀ i, i ≠ j → ![x, 1 - x, y, 1 - y, x - y] i =
        C i * (1 - c i * ![x, 1 - x, y, 1 - y, x - y] j)) →
      (∀ z : Fin 5 → ℂ, (∀ i, i ≠ j → exp (z i) = C i * (1 - c i * exp (z j))) →
        z ∈ logarithms) →
      ∃ v ∈ fivePairs, ∀ w ∈ logarithms, exp (w 0) = v.1 → exp (w 2) = v.2 → ∀ k : ℤ,
        JoinedIn logarithms w fun i => w i + (Pi.single j k : Fin 5 → ℤ) i * (2 * π * I) := by
    intro x y h₀ h₁ h₂ h₃ h₄ C c hc hw hT
    refine ⟨(x, y), ⟨h₀, h₁, h₂, h₃, h₄⟩, fun w hz e₀ e₂ k => ?_⟩
    have e : ∀ i, exp (w i) = ![x, 1 - x, y, 1 - y, x - y] i := by
      obtain ⟨k₁, k₂, k₃⟩ := hz
      rw [e₀] at k₁ k₃
      rw [e₂] at k₂ k₃
      intro i
      fin_cases i
      exacts [e₀, eq_sub_of_add_eq' k₁, e₂, eq_sub_of_add_eq' k₂, k₃]
    exact joinedIn_turn j k C c (fun i hi => by rw [e]; exact hc i hi)
      (fun i hi => by rw [e, e]; exact hw i hi) hT
  fin_cases j
  · refine small (x := 1 / 4) (y := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ![0, 1, 1 / 2, 1 / 2, -1 / 2] ![0, 1, 0, 0, 2] (fun i hi => ?_) (fun i hi => ?_)
      fun z hz => ?_
    · fin_cases i <;> first | exact absurd rfl hi | norm_num
    · fin_cases i <;> first | exact absurd rfl hi | norm_num
    · have h₁ : exp (z 1) = 1 * (1 - 1 * exp (z 0)) := hz 1 (by decide)
      have h₂ : exp (z 2) = 1 / 2 * (1 - 0 * exp (z 0)) := hz 2 (by decide)
      have h₃ : exp (z 3) = 1 / 2 * (1 - 0 * exp (z 0)) := hz 3 (by decide)
      have h₄ : exp (z 4) = -1 / 2 * (1 - 2 * exp (z 0)) := hz 4 (by decide)
      exact ⟨by linear_combination h₁, by linear_combination h₂ + h₃, by linear_combination h₄ + h₂⟩
  · refine small (x := 3 / 4) (y := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ![1, 0, 1 / 2, 1 / 2, 1 / 2] ![1, 0, 0, 0, 2] (fun i hi => ?_) (fun i hi => ?_)
      fun z hz => ?_
    · fin_cases i <;> first | exact absurd rfl hi | norm_num
    · fin_cases i <;> first | exact absurd rfl hi | norm_num
    · have h₀ : exp (z 0) = 1 * (1 - 1 * exp (z 1)) := hz 0 (by decide)
      have h₂ : exp (z 2) = 1 / 2 * (1 - 0 * exp (z 1)) := hz 2 (by decide)
      have h₃ : exp (z 3) = 1 / 2 * (1 - 0 * exp (z 1)) := hz 3 (by decide)
      have h₄ : exp (z 4) = 1 / 2 * (1 - 2 * exp (z 1)) := hz 4 (by decide)
      exact ⟨by linear_combination h₀, by linear_combination h₂ + h₃, by linear_combination h₄ - h₀ + h₂⟩
  · refine small (x := 1 / 2) (y := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ![1 / 2, 1 / 2, 0, 1, 1 / 2] ![0, 0, 0, 1, 2] (fun i hi => ?_) (fun i hi => ?_)
      fun z hz => ?_
    · fin_cases i <;> first | exact absurd rfl hi | norm_num
    · fin_cases i <;> first | exact absurd rfl hi | norm_num
    · have h₀ : exp (z 0) = 1 / 2 * (1 - 0 * exp (z 2)) := hz 0 (by decide)
      have h₁ : exp (z 1) = 1 / 2 * (1 - 0 * exp (z 2)) := hz 1 (by decide)
      have h₃ : exp (z 3) = 1 * (1 - 1 * exp (z 2)) := hz 3 (by decide)
      have h₄ : exp (z 4) = 1 / 2 * (1 - 2 * exp (z 2)) := hz 4 (by decide)
      exact ⟨by linear_combination h₀ + h₁, by linear_combination h₃, by linear_combination h₄ - h₀⟩
  · refine small (x := 1 / 2) (y := 3 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ![1 / 2, 1 / 2, 1, 0, -1 / 2] ![0, 0, 1, 0, 2] (fun i hi => ?_) (fun i hi => ?_)
      fun z hz => ?_
    · fin_cases i <;> first | exact absurd rfl hi | norm_num
    · fin_cases i <;> first | exact absurd rfl hi | norm_num
    · have h₀ : exp (z 0) = 1 / 2 * (1 - 0 * exp (z 3)) := hz 0 (by decide)
      have h₁ : exp (z 1) = 1 / 2 * (1 - 0 * exp (z 3)) := hz 1 (by decide)
      have h₂ : exp (z 2) = 1 * (1 - 1 * exp (z 3)) := hz 2 (by decide)
      have h₄ : exp (z 4) = -1 / 2 * (1 - 2 * exp (z 3)) := hz 4 (by decide)
      exact ⟨by linear_combination h₀ + h₁, by linear_combination h₂, by linear_combination h₄ - h₀ + h₂⟩
  · refine small (x := 3 / 4) (y := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ![1 / 2, 1 / 2, 1 / 2, 1 / 2, 0] ![-2, 2, 0, 0, 0] (fun i hi => ?_) (fun i hi => ?_)
      fun z hz => ?_
    · fin_cases i <;> first | exact absurd rfl hi | norm_num
    · fin_cases i <;> first | exact absurd rfl hi | norm_num
    · have h₀ : exp (z 0) = 1 / 2 * (1 - -2 * exp (z 4)) := hz 0 (by decide)
      have h₁ : exp (z 1) = 1 / 2 * (1 - 2 * exp (z 4)) := hz 1 (by decide)
      have h₂ : exp (z 2) = 1 / 2 * (1 - 0 * exp (z 4)) := hz 2 (by decide)
      have h₃ : exp (z 3) = 1 / 2 * (1 - 0 * exp (z 4)) := hz 3 (by decide)
      exact ⟨by linear_combination h₀ + h₁, by linear_combination h₂ + h₃, by linear_combination -h₀ + h₂⟩

/-- Every point of the cover is joined to its translates by full periods. -/
theorem joinedIn_periods {w : Fin 5 → ℂ} (hw : w ∈ logarithms) (n : Fin 5 → ℤ) :
    JoinedIn logarithms w fun i => w i + n i * (2 * π * I) := by
  have one : ∀ z ∈ logarithms, ∀ (j : Fin 5) (k : ℤ),
      JoinedIn logarithms z fun i => z i + (Pi.single j k : Fin 5 → ℤ) i * (2 * π * I) := by
    intro z hz j k
    obtain ⟨v, hv, h⟩ := exists_turn j
    obtain ⟨y, hy, h₀, h₂, hzy⟩ := exists_joinedIn_over hz hv
    exact (hzy.trans (h y hy h₀ h₂ k)).trans (joinedIn_add_periods hzy.symm _)
  have all : ∀ s : Finset (Fin 5), JoinedIn logarithms w
      fun i => w i + (∑ j ∈ s, Pi.single j (n j) : Fin 5 → ℤ) i * (2 * π * I) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using JoinedIn.refl hw
    | insert j s hj ih =>
      convert ih.trans (one _ ih.target_mem j (n j)) using 2 with i
      rw [Finset.sum_insert hj, Pi.add_apply]
      push_cast
      ring
  simpa [Finset.univ_sum_single] using all Finset.univ

/-- The cover is path connected. -/
theorem joinedIn_logarithms {w z : Fin 5 → ℂ} (hw : w ∈ logarithms) (hz : z ∈ logarithms) :
    JoinedIn logarithms w z := by
  obtain ⟨y, hy, e₀, e₂, hwy⟩ := exists_joinedIn_over hw (mem_fivePairs hz)
  simp only at e₀ e₂
  have e : ∀ i, exp (z i) = exp (y i) := by
    obtain ⟨a₁, a₂, a₃⟩ := hz
    obtain ⟨b₁, b₂, b₃⟩ := hy
    intro i
    fin_cases i
    · exact e₀.symm
    · show exp (z 1) = exp (y 1)
      linear_combination a₁ - b₁ + e₀
    · exact e₂.symm
    · show exp (z 3) = exp (y 3)
      linear_combination a₂ - b₂ + e₂
    · show exp (z 4) = exp (y 4)
      linear_combination a₃ - b₃ - e₀ + e₂
  choose n hn using fun i => exp_eq_exp_iff_exists_int.1 (e i)
  convert hwy.trans (joinedIn_periods hy n) using 2 with i
  exact hn i

/-- The log-parameters of the lifted five-term configurations. -/
def configurations : Set (Fin 5 → Fin 3 → ℂ) :=
  {w | ∃ H : Fin 5 → Flattening, IsLiftedFiveTerm H ∧ w = fun i => (H i).logParam}

/-- Three numbers with sum zero, given by the first two. -/
def triple (a b : ℂ) : Fin 3 → ℂ :=
  ![a, b, -a - b]

/-- The log-parameters given by five logarithms and by the half periods of five integers `p₀`, `q₀`,
`p₁`, `q₁`, `q₂`. -/
noncomputable def logParams (n : Fin 5 → ℤ) (w : Fin 5 → ℂ) : Fin 5 → Fin 3 → ℂ :=
  ![triple (w 0 + n 0 * π * I) (-w 1 + n 1 * π * I),
    triple (w 2 + n 2 * π * I) (-w 3 + n 3 * π * I),
    triple (w 2 - w 0 + (n 2 - n 0 : ℤ) * π * I) (-(w 4 - w 0) + n 4 * π * I),
    triple (w 2 - w 0 + w 1 - w 3 + (n 2 - n 0 + n 3 - n 1 : ℤ) * π * I)
      (-(w 4 - w 0 - w 3) + (n 4 - n 3 : ℤ) * π * I),
    triple (w 1 - w 3 + (n 3 - n 1 : ℤ) * π * I) (-(w 4 - w 3) + (n 4 - n 3 - n 0 : ℤ) * π * I)]

/-- The log-parameters depend continuously on the logarithms. -/
theorem continuous_logParams (n : Fin 5 → ℤ) : Continuous (logParams n) := by
  refine continuous_pi fun i => continuous_pi fun k => ?_
  fin_cases i <;> fin_cases k <;> simp only [logParams, triple] <;> fun_prop

/-- The five integers that determine the integers of a lifted five-term configuration of given
shapes. -/
def integers (F : Fin 5 → Flattening) : Fin 5 → ℤ :=
  ![(F 0).p, (F 0).q, (F 1).p, (F 1).q, (F 2).q]

/-- The parities of the integers of a flattening from its log-parameters. -/
theorem parity_eq {F : Flattening} {a b : ℂ} (ha : exp a = F.z.1) (hb : exp b = 1 - F.z.1)
    (p q : ℤ) (h₀ : F.logParam 0 = a + p * π * I) (h₁ : F.logParam 1 = -b + q * π * I) :
    (F.p : ZMod 2) = p ∧ (F.q : ZMod 2) = q := by
  have h₀ : log F.z.1 + F.p * π * I = a + p * π * I := h₀
  have h₁ : -log (1 - F.z.1) + F.q * π * I = -b + q * π * I := h₁
  have hz : 1 - F.z.1 ≠ 0 := sub_ne_zero.2 F.z.2.2.symm
  rw [← exp_half_period_eq_iff, ← exp_half_period_eq_iff]
  constructor
  · rw [eq_sub_of_add_eq' h₀, exp_sub, exp_add, exp_log F.z.2.1, ha]
    field_simp [F.z.2.1]
  · rw [eq_sub_of_add_eq' h₁, exp_sub, exp_add, exp_neg, exp_neg, exp_log hz, hb]
    field_simp

/-- They are those of a lifted five-term configuration whose integers have the given parities. -/
theorem exists_configuration (n : Fin 5 → ℤ) {w : Fin 5 → ℂ} (hw : w ∈ logarithms) :
    ∃ H : Fin 5 → Flattening, IsLiftedFiveTerm H ∧ (logParams n w = fun i => (H i).logParam) ∧
      ∀ i, (integers H i : ZMod 2) = n i := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := mem_fivePairs hw
  obtain ⟨k₁, k₂, k₃⟩ := hw
  set x := exp (w 0) with hx
  set y := exp (w 2) with hy
  have ex : exp (w 1) = 1 - x := by linear_combination k₁
  have ey : exp (w 3) = 1 - y := by linear_combination k₂
  simp only at h₀ h₁ h₂ h₃ h₄
  have e₁ : 1 - y ≠ 0 := sub_ne_zero.2 (Ne.symm h₃)
  have e₂ : y - 1 ≠ 0 := sub_ne_zero.2 h₃
  obtain ⟨F₀, z₀, l₀⟩ := exists_flattening hx.symm ex (n 0) (n 1)
  obtain ⟨F₁, z₁, l₁⟩ := exists_flattening hy.symm ey (n 2) (n 3)
  obtain ⟨F₂, z₂, l₂⟩ := exists_flattening (z := y / x) (a := w 2 - w 0) (b := w 4 - w 0)
    (by rw [exp_sub]) (by rw [exp_sub, k₃, ← hx]; field_simp) (n 2 - n 0) (n 4)
  obtain ⟨F₃, z₃, l₃⟩ := exists_flattening (z := (1 - x⁻¹) / (1 - y⁻¹))
    (a := w 2 - w 0 + w 1 - w 3) (b := w 4 - w 0 - w 3)
    (by rw [exp_sub, exp_add, exp_sub, ex, ey]; field_simp; ring)
    (by rw [exp_sub, exp_sub, k₃, ey]; field_simp; ring) (n 2 - n 0 + n 3 - n 1) (n 4 - n 3)
  obtain ⟨F₄, z₄, l₄⟩ := exists_flattening (z := (1 - x) / (1 - y)) (a := w 1 - w 3)
    (b := w 4 - w 3) (by rw [exp_sub, ex, ey]) (by rw [exp_sub, k₃, ey]; field_simp; ring)
    (n 3 - n 1) (n 4 - n 3 - n 0)
  refine ⟨![F₀, F₁, F₂, F₃, F₄], ⟨⟨x, y, h₀, h₁, h₂, h₃, h₄, fun i => ?_⟩, ?_, ?_, ?_, ?_, ?_⟩,
    funext fun i => ?_, ?_⟩
  · fin_cases i
    exacts [z₀, z₁, z₂, z₃, z₄]
  · show F₂.logParam 0 = F₁.logParam 0 - F₀.logParam 0
    rw [l₀, l₁, l₂]
    simp only [Matrix.cons_val]
    push_cast
    ring
  · show F₃.logParam 0 = F₁.logParam 0 - F₀.logParam 0 + F₁.logParam 1 - F₀.logParam 1
    rw [l₀, l₁, l₃]
    simp only [Matrix.cons_val]
    push_cast
    ring
  · show F₃.logParam 1 = F₂.logParam 1 - F₁.logParam 1
    rw [l₁, l₂, l₃]
    simp only [Matrix.cons_val]
    push_cast
    ring
  · show F₄.logParam 0 = F₁.logParam 1 - F₀.logParam 1
    rw [l₀, l₁, l₄]
    simp only [Matrix.cons_val]
    push_cast
    ring
  · show F₄.logParam 1 = F₂.logParam 1 - F₁.logParam 1 - F₀.logParam 0
    rw [l₀, l₁, l₂, l₄]
    simp only [Matrix.cons_val]
    push_cast
    ring
  · fin_cases i
    exacts [l₀.symm, l₁.symm, l₂.symm, l₃.symm, l₄.symm]
  · have p₀ := parity_eq (hx.symm.trans z₀.symm) (ex.trans (by rw [z₀])) (n 0) (n 1)
      (congrFun l₀ 0) (congrFun l₀ 1)
    have p₁ := parity_eq (hy.symm.trans z₁.symm) (ey.trans (by rw [z₁])) (n 2) (n 3)
      (congrFun l₁ 0) (congrFun l₁ 1)
    have p₂ := parity_eq (F := F₂) (a := w 2 - w 0) (b := w 4 - w 0) (by rw [exp_sub, z₂])
      (by rw [exp_sub, k₃, ← hx, z₂]; field_simp) (n 2 - n 0) (n 4) (congrFun l₂ 0) (congrFun l₂ 1)
    intro i
    fin_cases i
    exacts [p₀.1, p₀.2, p₁.1, p₁.2, p₂.2]

/-- The log-parameters of every lifted five-term configuration are given by logarithms and by any
integers of the same parities. -/
theorem exists_logParams_eq {F : Fin 5 → Flattening} (hF : IsLiftedFiveTerm F) (n : Fin 5 → ℤ)
    (hn : ∀ i, (integers F i : ZMod 2) = n i) :
    ∃ w ∈ logarithms, logParams n w = fun i => (F i).logParam := by
  obtain ⟨⟨x, y, h₀, h₁, h₂, h₃, h₄, hz⟩, k₂, k₃, l₃, k₄, l₄⟩ := hF
  have p : ∀ (G : Flattening) (m : ℤ), (G.p : ZMod 2) = m →
      exp (G.logParam 0 - m * π * I) = G.z.1 := fun G m hm => by
    have h := (exp_half_period_eq_iff _ _).2 hm
    show exp (log G.z.1 + G.p * π * I - m * π * I) = _
    rw [exp_sub, exp_add, exp_log G.z.2.1, h, mul_div_cancel_right₀ _ (exp_ne_zero _)]
  have q : ∀ (G : Flattening) (m : ℤ), (G.q : ZMod 2) = m →
      exp (-G.logParam 1 + m * π * I) = 1 - G.z.1 := fun G m hm => by
    have h := (exp_half_period_eq_iff _ _).2 hm
    show exp (-(-log (1 - G.z.1) + G.q * π * I) + m * π * I) = _
    rw [exp_add, exp_neg, exp_add, exp_neg, exp_log (sub_ne_zero.2 G.z.2.2.symm), h]
    field_simp [exp_ne_zero]
  have e₀ := p (F 0) (n 0) (hn 0)
  have e₁ := q (F 0) (n 1) (hn 1)
  have e₂ := p (F 1) (n 2) (hn 2)
  have e₃ := q (F 1) (n 3) (hn 3)
  have e₄ := q (F 2) (n 4) (hn 4)
  have t : ∀ G : Flattening, G.logParam = triple (G.logParam 0) (G.logParam 1) := fun G => rfl
  refine ⟨![(F 0).logParam 0 - n 0 * π * I, -(F 0).logParam 1 + n 1 * π * I,
    (F 1).logParam 0 - n 2 * π * I, -(F 1).logParam 1 + n 3 * π * I,
    (F 0).logParam 0 - n 0 * π * I + (-(F 2).logParam 1 + n 4 * π * I)], ⟨?_, ?_, ?_⟩,
    funext fun i => ?_⟩
  · show exp ((F 0).logParam 0 - n 0 * π * I) + exp (-(F 0).logParam 1 + n 1 * π * I) = 1
    rw [e₀, e₁]
    ring
  · show exp ((F 1).logParam 0 - n 2 * π * I) + exp (-(F 1).logParam 1 + n 3 * π * I) = 1
    rw [e₂, e₃]
    ring
  · show exp ((F 0).logParam 0 - n 0 * π * I + (-(F 2).logParam 1 + n 4 * π * I)) =
      exp ((F 0).logParam 0 - n 0 * π * I) - exp ((F 1).logParam 0 - n 2 * π * I)
    rw [exp_add, e₀, e₂, e₄, hz, hz, hz]
    show x * (1 - y / x) = x - y
    field_simp
  · rw [t (F i)]
    fin_cases i <;> refine congrArg₂ triple ?_ ?_ <;> simp only [Matrix.cons_val] <;> push_cast
    · ring
    · ring
    · ring
    · ring
    · linear_combination -k₂
    · ring
    · linear_combination -k₃
    · linear_combination -l₃
    · linear_combination -k₄
    · linear_combination -l₄

/-- Two lifted five-term configurations are joined by a path of lifted configurations exactly when
the parities of `p₀`, `q₀`, `p₁`, `q₁` and `q₂` agree. -/
theorem joinedIn_iff_parity {F G : Fin 5 → Flattening} (hF : IsLiftedFiveTerm F)
    (hG : IsLiftedFiveTerm G) :
    JoinedIn configurations (fun i => (F i).logParam) (fun i => (G i).logParam) ↔
      ∀ i, (integers F i : ZMod 2) = integers G i := by
  constructor
  · rintro ⟨γ, hγ⟩
    have key : ∀ i, ((F i).p : ZMod 2) = (G i).p ∧ ((F i).q : ZMod 2) = (G i).q := fun i =>
      (FurtherTheory.FlattenedBlochGroup.joinedIn_iff_parity (F i) (G i)).1
        ⟨γ.map (f := fun w => (w i 0, w i 1)) (by fun_prop), fun t => by
          obtain ⟨H, -, hH⟩ := hγ t
          exact ⟨H i, by simp [hH]⟩⟩
    intro i
    fin_cases i
    exacts [(key 0).1, (key 0).2, (key 1).1, (key 1).2, (key 2).2]
  · intro h
    obtain ⟨w, hw, ew⟩ := exists_logParams_eq hF (integers G) h
    obtain ⟨z, hz, ez⟩ := exists_logParams_eq hG (integers G) fun _ => rfl
    rw [← ew, ← ez]
    obtain ⟨γ, hγ⟩ := joinedIn_logarithms hw hz
    refine ⟨γ.map (continuous_logParams _), fun t => ?_⟩
    obtain ⟨H, hH, e, -⟩ := exists_configuration (integers G) (hγ t)
    exact ⟨H, hH, e⟩

/-- A point of the cover. -/
theorem nonempty_logarithms : logarithms.Nonempty := by
  have h₀ : exp (log (1 / 2)) = 1 / 2 := exp_log (by norm_num)
  have h₁ : exp (log (1 / 4)) = 1 / 4 := exp_log (by norm_num)
  have h₂ : exp (log (3 / 4)) = 3 / 4 := exp_log (by norm_num)
  refine ⟨![log (1 / 2), log (1 / 2), log (1 / 4), log (3 / 4), log (1 / 4)], ?_, ?_, ?_⟩ <;>
    simp only [Matrix.cons_val, h₀, h₁, h₂] <;> norm_num

/-- **The space of lifted five-term configurations has `2⁵` path components.** -/
theorem card_zerothHomotopy : Nat.card (ZerothHomotopy configurations) = 2 ^ 5 := by
  choose H hH e using fun x : configurations => x.2
  let f : configurations → Fin 5 → ZMod 2 := fun x i => integers (H x) i
  have hf : ∀ x y, Joined x y ↔ f x = f y := fun x y => by
    rw [← joinedIn_iff_joined x.2 y.2, e x, e y, joinedIn_iff_parity (hH x) (hH y)]
    exact funext_iff.symm
  refine (Nat.card_congr (Equiv.ofBijective (Quotient.lift f fun x y h => (hf x y).1 h)
    ⟨?_, fun s => ?_⟩)).trans ?_
  · rintro ⟨x⟩ ⟨y⟩ h
    exact Quotient.sound ((hf x y).2 h)
  · obtain ⟨w, hw⟩ := nonempty_logarithms
    obtain ⟨G, hG, eG, hs⟩ := exists_configuration (fun i => (s i).val) hw
    let x : configurations := ⟨logParams _ w, G, hG, eG⟩
    have hx : H x = G := funext fun i => logParam_injective (congrFun ((e x).symm.trans eG) i)
    refine ⟨Quotient.mk _ x, funext fun i => ?_⟩
    show (integers (H x) i : ZMod 2) = s i
    rw [hx, hs]
    simp
  · simp

end FurtherNotions.FiveTermComponents
