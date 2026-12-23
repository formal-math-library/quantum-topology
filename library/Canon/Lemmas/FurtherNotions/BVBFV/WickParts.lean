/-
Integration by parts for Gaussian averages.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.LineChange
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.Value

/-!
# Integration by parts in Wick's rule

The average over the lines of `∂ᵣ g + (∂ᵣ h) g`, where `exp h` is the Gaussian weight, is zero: it
is the integral of the derivative of `exp h · g`.  Wick's rule defines the average as a sum, which
is finite on the functions with boundedly many more lines than parameters in their arguments; these
contain the polynomials and are closed under products and derivatives.

## Main results

* `FurtherNotions.WickParts.gaussianExpectation_add`: the average is additive.
* `FurtherNotions.WickParts.insertion_gaussianExpectation`: derivatives along parameters pass the
  average.
* `FurtherNotions.WickParts.gaussianExpectation_parts`: integration by parts.
-/

open BVBFV

noncomputable section

namespace FurtherNotions.WickParts

variable {m : ℕ} {deg : Fin m → ℤ} {q : Matrix (Fin m) (Fin m) ℝ} {ħ : ℝ} {W : GradedSpace.{0}}
  {f g h : List (W.prod (lineSpace deg)).Point → ℂ} {N M : ℤ}

/-- One for a vector of a line, minus one for a parameter. -/
def excess : (W.prod (lineSpace deg)).Point → ℤ
  | ⟨Sum.inl _, _⟩ => -1
  | ⟨Sum.inr _, _⟩ => 1

/-- The function vanishes on the lists with more than `N` more lines than parameters. -/
def IsBounded (N : ℤ) (g : List (W.prod (lineSpace deg)).Point → ℂ) : Prop :=
  ∀ l, N < (l.map excess).sum → g l = 0

/-- A function that is bounded by `N` is bounded by every larger number. -/
theorem IsBounded.mono (hg : IsBounded N g) (h : N ≤ M) : IsBounded M g := fun l hl =>
  hg l (h.trans_lt hl)

/-- The sum of two functions bounded by `N` is bounded by `N`. -/
protected theorem IsBounded.add (hf : IsBounded N f) (hg : IsBounded N g) :
    IsBounded N (f + g) := fun l hl =>
  (congrArg₂ (· + ·) (hf l hl) (hg l hl)).trans (add_zero 0)

/-- A multiple of a function bounded by `N` is bounded by `N`. -/
protected theorem IsBounded.smul (hg : IsBounded N g) (c : ℂ) : IsBounded N (c • g) := fun l hl =>
  (congrArg (c * ·) (hg l hl)).trans (mul_zero c)

/-- A finite sum of functions bounded by `N` is bounded by `N`. -/
protected theorem IsBounded.sum {ι : Type*} {s : Finset ι}
    {G : ι → List (W.prod (lineSpace deg)).Point → ℂ} (hG : ∀ i ∈ s, IsBounded N (G i)) :
    IsBounded N (∑ i ∈ s, G i) := fun l hl =>
  (Finset.sum_apply l s G).trans (Finset.sum_eq_zero fun i hi => hG i hi l hl)

/-- The derivative along a vector of a line lowers the bound by one, and that along a parameter
raises it by one. -/
protected theorem IsBounded.insertion (hg : IsBounded N g) (x : (W.prod (lineSpace deg)).Point) :
    IsBounded (N - excess x) (insertion x g) := fun l hl =>
  hg (x :: l) (by rw [List.map_cons, List.sum_cons]; omega)

/-- A twisted function has the same bound. -/
protected theorem IsBounded.twist (hg : IsBounded N g) (a : ℤ) :
    IsBounded N (twist a g) := fun l hl =>
  (congrArg (_ * ·) (hg l hl)).trans (mul_zero _)

/-- The bounds of two factors add up. -/
protected theorem IsBounded.mul (hf : IsBounded N f) (hg : IsBounded M g) :
    IsBounded (N + M) (mul f g) := by
  intro l
  induction l generalizing f g N M with
  | nil =>
    intro hl
    rw [mul_nil]
    rcases lt_or_ge N 0 with h | h
    · rw [hf [] h, zero_mul]
    · rw [hg [] (show M < 0 from by have : N + M < 0 := hl; omega), mul_zero]
  | cons x l ih =>
    intro hl
    rw [List.map_cons, List.sum_cons] at hl
    rw [mul_cons, ih (hf.insertion x) hg (by omega), ih (hf.twist _) (hg.insertion x) (by omega),
      add_zero]

/-- The constant function `1` is bounded by `0`. -/
theorem isBounded_one : IsBounded 0 (one : List (W.prod (lineSpace deg)).Point → ℂ) := by
  rintro (_ | ⟨x, l⟩) hl
  · exact absurd hl (lt_irrefl 0)
  · rfl

/-- The powers of a function bounded by `0` are bounded by `0`. -/
protected theorem IsBounded.pow (hf : IsBounded 0 f) (k : ℕ) : IsBounded 0 (pow f k) := by
  induction k with
  | zero => exact isBounded_one
  | succ k ih => exact hf.mul ih

/-- The exponential of a function bounded by `0` is bounded by `0`. -/
protected theorem IsBounded.exp (hf : IsBounded 0 f) : IsBounded 0 (exp f) := fun l hl =>
  Finset.sum_eq_zero fun k _ => by
    have h : IsBounded 0 fun k : List (W.prod (lineSpace deg)).Point =>
        if k.length = 0 then 0 else f k := fun k hk => by
      dsimp only
      split_ifs
      exacts [rfl, hf k hk]
    rw [h.pow k l hl, smul_zero]

/-- A contraction lowers the bound by two. -/
protected theorem IsBounded.contraction (hg : IsBounded N g) :
    IsBounded (N - 2) (contraction deg q W g) := by
  rw [contraction_eq_sum]
  exact IsBounded.sum fun r _ => IsBounded.sum fun s _ =>
    (((hg.insertion (linePoint deg W r)).insertion (linePoint deg W s)).smul _).mono
      (show N - 1 - 1 ≤ N - 2 by omega)

/-- Each of several contractions lowers the bound by two. -/
theorem IsBounded.iterate_contraction (hg : IsBounded N g) (k : ℕ) :
    IsBounded (N - 2 * k) ((contraction deg q W)^[k] g) := by
  induction k with
  | zero => exact hg.mono (by simp)
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.contraction.mono (by push_cast; omega)

/-- A list of parameters has as excess the negative of its length. -/
theorem sum_excess_parameters (l : List W.Point) :
    ((l.map (parameterPoint deg W)).map excess).sum = -l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, ih, List.length_cons]
    show -1 + _ = _
    push_cast
    ring

/-- Contractions beyond a bound vanish on lists of parameters. -/
theorem IsBounded.iterate_contraction_eq_zero (hg : IsBounded N g) {k : ℕ} (l : List W.Point)
    (hk : N + l.length < k) : (contraction deg q W)^[k] g (l.map (parameterPoint deg W)) = 0 :=
  hg.iterate_contraction k _ (by rw [sum_excess_parameters]; omega)

/-- The series of the average of a bounded function has finitely many terms. -/
theorem IsBounded.summable (hg : IsBounded N g) (l : List W.Point) :
    Summable (wickTerm deg q ħ W g l) :=
  summable_of_hasFiniteSupport ((Set.finite_Iic (N + l.length).toNat).subset fun _ hk => not_lt.1
    fun h => hk (mul_eq_zero_of_right _ (hg.iterate_contraction_eq_zero l (Int.lt_of_toNat_lt h))))

/-- The average of a bounded function is a finite sum. -/
theorem IsBounded.gaussianExpectation_apply (hg : IsBounded N g) (l : List W.Point) {K : ℕ}
    (hK : N + l.length < K) : gaussianExpectation deg q ħ W g l =
      ∑ k ∈ Finset.range K, (Complex.I * ħ / 2) ^ k / (k.factorial : ℂ) *
        (contraction deg q W)^[k] g (l.map (parameterPoint deg W)) :=
  tsum_eq_sum fun k hk => mul_eq_zero_of_right _
    (hg.iterate_contraction_eq_zero l (by rw [Finset.mem_range] at hk; omega))

/-- Contraction is additive. -/
theorem contraction_add (f g : List (W.prod (lineSpace deg)).Point → ℂ) :
    contraction deg q W (f + g) = contraction deg q W f + contraction deg q W g := by
  funext l
  simp only [contraction, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- The average of bounded functions is additive. -/
theorem gaussianExpectation_add (hf : IsBounded N f) (hg : IsBounded M g) :
    gaussianExpectation deg q ħ W (f + g) =
      gaussianExpectation deg q ħ W f + gaussianExpectation deg q ħ W g := by
  have hadd : ∀ k, (contraction deg q W)^[k] (f + g) =
      (contraction deg q W)^[k] f + (contraction deg q W)^[k] g := fun k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, contraction_add, Function.iterate_succ_apply',
        Function.iterate_succ_apply']
  have hf' := hf.mono (le_max_left N M)
  have hg' := hg.mono (le_max_right N M)
  funext l
  obtain ⟨K, hK⟩ : ∃ K : ℕ, max N M + l.length < K := ⟨(max N M + l.length + 1).toNat, by omega⟩
  rw [Pi.add_apply, (hf'.add hg').gaussianExpectation_apply l hK,
    hf'.gaussianExpectation_apply l hK, hg'.gaussianExpectation_apply l hK,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [hadd, Pi.add_apply, mul_add]

/-- The average of a finite sum of bounded functions. -/
theorem gaussianExpectation_sum {ι : Type*} (s : Finset ι)
    {G : ι → List (W.prod (lineSpace deg)).Point → ℂ} (hG : ∀ i, IsBounded N (G i)) :
    gaussianExpectation deg q ħ W (∑ i ∈ s, G i) =
      ∑ i ∈ s, gaussianExpectation deg q ħ W (G i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    simpa using gaussianExpectation_smul (q := q) (ħ := ħ) (0 : ℂ)
      (0 : List (W.prod (lineSpace deg)).Point → ℂ)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      gaussianExpectation_add (hG i) (IsBounded.sum fun j _ => hG j), ih]

variable (hpar : ∀ r s, q⁻¹ r s ≠ 0 → Even (deg r + deg s))

include hpar in
/-- Contractions commute with derivatives. -/
theorem contraction_insertion (hg : g ∈ formalFunctionals (W.prod (lineSpace deg)) ℂ)
    (x : (W.prod (lineSpace deg)).Point) :
    contraction deg q W (insertion x g) = insertion x (contraction deg q W g) := by
  funext l
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  by_cases hrs : q⁻¹ r s = 0
  · rw [hrs, Complex.ofReal_zero, zero_mul, zero_mul]
  refine congrArg _ ?_
  show g ([] ++ x :: linePoint deg W r :: linePoint deg W s :: l) =
    g (linePoint deg W r :: linePoint deg W s :: x :: l)
  rw [hg.2.2]
  show _ * g ([linePoint deg W r] ++ x :: linePoint deg W s :: l) = _
  rw [hg.2.2, ← mul_assoc, ← koszulSign_add_right,
    koszulSign_of_even _ (show Even ((W.prod (lineSpace deg)).degree (linePoint deg W r).1 +
      (W.prod (lineSpace deg)).degree (linePoint deg W s).1) from hpar r s hrs), one_mul]
  rfl

include hpar in
/-- Iterated contractions commute with derivatives. -/
theorem iterate_contraction_insertion (hg : g ∈ formalFunctionals (W.prod (lineSpace deg)) ℂ)
    (x : (W.prod (lineSpace deg)).Point) (k : ℕ) :
    (contraction deg q W)^[k] (insertion x g) = insertion x ((contraction deg q W)^[k] g) := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, contraction_insertion hpar hg, ih (contraction_mem hg),
      ← Function.iterate_succ_apply]

include hpar in
/-- **Derivatives along parameters pass the average.** -/
theorem insertion_gaussianExpectation (hg : g ∈ formalFunctionals (W.prod (lineSpace deg)) ℂ)
    (x : W.Point) : insertion x (gaussianExpectation deg q ħ W g) =
      gaussianExpectation deg q ħ W (insertion (parameterPoint deg W x) g) :=
  funext fun _ => tsum_congr fun k => congrArg _
    (congrFun (iterate_contraction_insertion hpar hg (parameterPoint deg W x) k) _).symm

/-- A function of bounded order is bounded. -/
theorem isBounded_of_length {n : ℕ} (hg : ∀ l, n < l.length → g l = 0) :
    IsBounded n g := fun l hl =>
  hg l (by
    have h : ∀ l : List (W.prod (lineSpace deg)).Point, (l.map excess).sum ≤ l.length := fun l => by
      induction l with
      | nil => exact le_rfl
      | cons x l ih =>
        have hx : excess x ≤ 1 := by rcases x with ⟨_ | _, _⟩ <;> simp [excess]
        rw [List.map_cons, List.sum_cons, List.length_cons]
        push_cast
        omega
    have := h l
    omega)

/-- The derivative of the quadratic weight along a line. -/
abbrev source (q : Matrix (Fin m) (Fin m) ℝ) (c : ℂ) (W : GradedSpace.{0}) (t : Fin m) :
    List (W.prod (lineSpace deg)).Point → ℂ :=
  insertion (linePoint deg W t) (lineQuadratic deg q c W)

/-- The derivative of the quadratic weight along a line is bounded by `1`. -/
theorem isBounded_source (c : ℂ) (t : Fin m) : IsBounded (deg := deg) 1 (source q c W t) :=
  ((isBounded_of_length (n := 2) fun l hl => lineQuadratic_of_length_ne _ l hl.ne').insertion
    (linePoint deg W t)).mono (show ((2 : ℕ) : ℤ) - 1 ≤ 1 by norm_num)

/-- The second derivatives of the quadratic weight along lines are constant. -/
theorem insertion_source (c : ℂ) (t r : Fin m) :
    insertion (linePoint deg W r) (source q c W t) = (c * (q t r : ℂ)) • one := by
  funext l
  rcases l with _ | ⟨x, l⟩
  · show c * (((1 : ℝ) * (1 : ℝ) * q t r : ℝ) : ℂ) = c * (q t r : ℂ) * 1
    rw [one_mul, one_mul, mul_one]
  · exact (mul_zero _).symm

variable (hq : ∀ r s, q r s ≠ 0 → Even (deg r + deg s))

include hq in
/-- The derivative along a line of a product with a first derivative of the weight, by the graded
product rule. -/
theorem insertion_source_mul (c : ℂ) (t r : Fin m) (g : List (W.prod (lineSpace deg)).Point → ℂ) :
    insertion (linePoint deg W r) (mul (source q c W t) g) = (c * (q t r : ℂ)) • g +
      koszulSign ℂ (deg r) (deg t) • mul (source q c W t) (insertion (linePoint deg W r) g) := by
  have h : twist (deg r) (source q c W t) = koszulSign ℂ (deg r) (deg t) • source q c W t :=
    (twist_insertion_of_twist (m := 0)
      (fun b => by rw [twist_lineQuadratic hq, koszulSign_zero_right, one_smul])
      (linePoint deg W t) (deg r)).trans (by rw [add_zero]; rfl)
  funext l
  refine (mul_cons _ _ _ _).trans ?_
  rw [insertion_source, BVBFV.smul_mul', one_mul',
    show (W.prod (lineSpace deg)).degree (linePoint deg W r).1 = deg r from rfl, h,
    BVBFV.smul_mul']
  rfl

variable (hdet : q.det ≠ 0) (hsym : ∀ r s, q r s = koszulSign ℝ (deg r) (deg s) * q s r)

include hq hdet hsym in
/-- **A contraction of a source times a function.** -/
theorem contraction_source_mul (c : ℂ) (t : Fin m) (g : List (W.prod (lineSpace deg)).Point → ℂ) :
    contraction deg q W (mul (source q c W t) g) = mul (source q c W t) (contraction deg q W g) +
      (2 * c) • insertion (linePoint deg W t) g := by
  have hinv := fun r s => even_of_inv_apply_ne_zero hdet hq (r := r) (s := s)
  have hleft : ∀ s, ∑ r, (q t r : ℂ) * (q⁻¹ r s : ℂ) = if t = s then 1 else 0 := fun s => by
    have h := congrFun (congrFun (Matrix.mul_nonsing_inv q (Ne.isUnit hdet)) t) s
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    split_ifs at h ⊢ <;> exact_mod_cast h
  have hright : ∀ r, ∑ s, (q⁻¹ r s : ℂ) * (q s t : ℂ) = if r = t then 1 else 0 := fun r => by
    have h := congrFun (congrFun (Matrix.nonsing_inv_mul q (Ne.isUnit hdet)) r) t
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    split_ifs at h ⊢ <;> exact_mod_cast h
  have hsign : ∀ r s, (q⁻¹ r s : ℂ) * (koszulSign ℂ (deg r) (deg t) * (q t s : ℂ)) =
      (q⁻¹ r s : ℂ) * (q s t : ℂ) := fun r s => by
    by_cases hrs : q⁻¹ r s = 0
    · rw [hrs, Complex.ofReal_zero, zero_mul, zero_mul]
    have h := koszulSign_of_even (R := ℂ) (deg t) (hinv r s hrs)
    rw [koszulSign_add_right, koszulSign_comm (deg t) (deg r)] at h
    have h' := koszulSign_mul_self (R := ℂ) (deg t) (deg s)
    have hs : (q s t : ℂ) = koszulSign ℂ (deg t) (deg s) * (q t s : ℂ) := by
      rw [hsym s t, koszulSign_comm (deg s)]
      push_cast [koszulSign]
      rfl
    rw [hs]
    linear_combination (q⁻¹ r s : ℂ) * (q t s : ℂ) * (koszulSign ℂ (deg t) (deg s) * h -
      koszulSign ℂ (deg r) (deg t) * h')
  have hpair : ∀ r s, (q⁻¹ r s : ℂ) * (koszulSign ℂ (deg r) (deg t) *
      koszulSign ℂ (deg s) (deg t)) = (q⁻¹ r s : ℂ) := fun r s => by
    by_cases hrs : q⁻¹ r s = 0
    · rw [hrs, Complex.ofReal_zero, zero_mul]
    rw [← koszulSign_add_left, koszulSign_comm, koszulSign_of_even _ (hinv r s hrs), mul_one]
  rw [contraction_eq_sum, contraction_eq_sum]
  simp only [mul_finset_sum', BVBFV.mul_smul', insertion_source_mul hq]
  funext l
  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  set A : Fin m → ℂ := fun r => insertion (linePoint deg W r) g l
  set B : Fin m → Fin m → ℂ := fun r s =>
    mul (source q c W t) (insertion (linePoint deg W s) (insertion (linePoint deg W r) g)) l
  have hterm : ∀ r s, (q⁻¹ r s : ℂ) * insertion (linePoint deg W s) ((c * (q t r : ℂ)) • g +
      koszulSign ℂ (deg r) (deg t) • mul (source q c W t) (insertion (linePoint deg W r) g)) l =
      c * ((q t r : ℂ) * (q⁻¹ r s : ℂ)) * A s + c * ((q⁻¹ r s : ℂ) * (q s t : ℂ)) * A r +
        (q⁻¹ r s : ℂ) * B r s := fun r s => by
    have h : insertion (linePoint deg W s)
        (mul (source q c W t) (insertion (linePoint deg W r) g)) l =
          c * (q t s : ℂ) * A r + koszulSign ℂ (deg s) (deg t) * B r s :=
      congrFun (insertion_source_mul hq c t s (insertion (linePoint deg W r) g)) l
    show (q⁻¹ r s : ℂ) * (c * (q t r : ℂ) * A s + koszulSign ℂ (deg r) (deg t) *
      insertion (linePoint deg W s) (mul (source q c W t) (insertion (linePoint deg W r) g)) l) = _
    rw [h]
    linear_combination c * A r * hsign r s + B r s * hpair r s
  simp only [hterm, Finset.sum_add_distrib]
  have h₁ : ∑ r, ∑ s, c * ((q t r : ℂ) * (q⁻¹ r s : ℂ)) * A s = c * A t := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, ← Finset.mul_sum, hleft, mul_ite, mul_one, mul_zero, ite_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have h₂ : ∑ r, ∑ s, c * ((q⁻¹ r s : ℂ) * (q s t : ℂ)) * A r = c * A t := by
    simp only [← Finset.sum_mul, ← Finset.mul_sum, hright, mul_ite, mul_one, mul_zero, ite_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [h₁, h₂]
  ring

include hq hdet hsym in
/-- The iterated contractions of a source times a function. -/
theorem iterate_contraction_source_mul (hg : g ∈ formalFunctionals (W.prod (lineSpace deg)) ℂ)
    (c : ℂ) (t : Fin m) (k : ℕ) : (contraction deg q W)^[k + 1] (mul (source q c W t) g) =
      mul (source q c W t) ((contraction deg q W)^[k + 1] g) +
        (2 * (k + 1) * c) • (contraction deg q W)^[k] (insertion (linePoint deg W t) g) := by
  have hinv := fun r s => even_of_inv_apply_ne_zero hdet hq (r := r) (s := s)
  induction k with
  | zero => simpa using contraction_source_mul hq hdet hsym c t g
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, contraction_add, contraction_smul,
      contraction_source_mul hq hdet hsym,
      ← Function.iterate_succ_apply' (f := contraction deg q W),
      ← Function.iterate_succ_apply' (f := contraction deg q W), add_assoc,
      ← iterate_contraction_insertion hinv hg, ← add_smul]
    push_cast
    congr 2
    ring

/-- A source times a function vanishes on parameters. -/
theorem source_mul_parameters (c : ℂ) (t : Fin m) (g : List (W.prod (lineSpace deg)).Point → ℂ)
    (l : List W.Point) : mul (source q c W t) g (l.map (parameterPoint deg W)) = 0 := by
  rw [mul_comp_map (parameterPoint deg W) fun _ => rfl,
    show (fun k : List W.Point => source q c W t (k.map (parameterPoint deg W))) = 0 from
      funext fun k => by rcases k with _ | ⟨x, _ | ⟨y, k⟩⟩ <;> rfl, zero_mul']
  rfl

include hq hdet hsym in
/-- **Integration by parts**: the average of a derivative of the weight times a function. -/
theorem gaussianExpectation_parts (hħ : ħ ≠ 0)
    (hg : g ∈ formalFunctionals (W.prod (lineSpace deg)) ℂ) (hN : IsBounded N g) (t : Fin m) :
    gaussianExpectation deg q ħ W (insertion (linePoint deg W t) g +
      mul (source q (Complex.I / ħ) W t) g) = 0 := by
  have h₁ : IsBounded N (insertion (linePoint deg W t) g) :=
    (hN.insertion _).mono (show N - 1 ≤ N by omega)
  have h₂ : IsBounded (N + 1) (mul (source q (Complex.I / ħ) W t) g) :=
    ((isBounded_source _ t).mul hN).mono (add_comm 1 N).le
  rw [gaussianExpectation_add h₁ h₂]
  funext l
  obtain ⟨K, hK⟩ : ∃ K : ℕ, N + l.length < K := ⟨(N + l.length + 1).toNat, by omega⟩
  rw [Pi.add_apply, h₁.gaussianExpectation_apply l hK,
    h₂.gaussianExpectation_apply l (K := K + 1) (by push_cast; omega), Finset.sum_range_succ',
    Function.iterate_zero_apply, source_mul_parameters, mul_zero, add_zero,
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [iterate_contraction_source_mul hq hdet hsym hg, Pi.add_apply, source_mul_parameters, zero_add,
    Pi.smul_apply, smul_eq_mul, pow_succ, Nat.factorial_succ]
  have hħ' : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hħ
  have hk : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast k.succ_ne_zero
  have hf : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  push_cast
  field_simp
  rw [Complex.I_sq]
  ring

/-- A formal function, read on lists of parameters. -/
theorem parameters_mem (hg : g ∈ formalFunctionals (W.prod (lineSpace deg)) ℂ) :
    (fun l : List W.Point => g (l.map (parameterPoint deg W))) ∈ formalFunctionals W ℂ := by
  refine ⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x y => ?_⟩ <;>
    simp only [List.map_append, List.map_cons]
  exacts [hg.1 _ _ (Sum.inl i) v v', hg.2.1 _ _ (Sum.inl i) c v, hg.2.2 _ _ _ _]

/-- The average of a bounded formal function is a formal function. -/
theorem gaussianExpectation_mem (hN : IsBounded N g)
    (hg : g ∈ formalFunctionals (W.prod (lineSpace deg)) ℂ) :
    gaussianExpectation deg q ħ W g ∈ formalFunctionals W ℂ := by
  have hmem : ∀ k, (contraction deg q W)^[k] g ∈ formalFunctionals (W.prod (lineSpace deg)) ℂ :=
    fun k => by
      induction k with
      | zero => exact hg
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact contraction_mem ih
  have hsum : ∀ K : ℕ, (fun l : List W.Point => ∑ k ∈ Finset.range K,
      (Complex.I * ħ / 2) ^ k / (k.factorial : ℂ) *
        (contraction deg q W)^[k] g (l.map (parameterPoint deg W))) ∈ formalFunctionals W ℂ :=
    fun K => by
      convert Submodule.sum_mem (formalFunctionals W ℂ) fun k (_ : k ∈ Finset.range K) =>
        Submodule.smul_mem _ ((Complex.I * ħ / 2) ^ k / (k.factorial : ℂ)) (parameters_mem (hmem k))
      simp
  refine ⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x y => ?_⟩
  · obtain ⟨K, hK⟩ : ∃ K : ℕ, N + (pre.length + (post.length + 1)) < K :=
      ⟨(N + (pre.length + (post.length + 1)) + 1).toNat, by omega⟩
    have hlen : ∀ z : W.Point, N + ((pre ++ z :: post).length : ℤ) < K := fun z => by
      simpa using hK
    rw [hN.gaussianExpectation_apply _ (hlen _), hN.gaussianExpectation_apply _ (hlen _),
      hN.gaussianExpectation_apply _ (hlen _)]
    exact (hsum K).1 pre post i v v'
  · obtain ⟨K, hK⟩ : ∃ K : ℕ, N + (pre.length + (post.length + 1)) < K :=
      ⟨(N + (pre.length + (post.length + 1)) + 1).toNat, by omega⟩
    have hlen : ∀ z : W.Point, N + ((pre ++ z :: post).length : ℤ) < K := fun z => by
      simpa using hK
    rw [hN.gaussianExpectation_apply _ (hlen _), hN.gaussianExpectation_apply _ (hlen _)]
    exact (hsum K).2.1 pre post i c v
  · obtain ⟨K, hK⟩ : ∃ K : ℕ, N + (pre.length + (post.length + 1 + 1)) < K :=
      ⟨(N + (pre.length + (post.length + 1 + 1)) + 1).toNat, by omega⟩
    have hlen : ∀ z z' : W.Point, N + ((pre ++ z :: z' :: post).length : ℤ) < K := fun z z' => by
      simpa using hK
    rw [hN.gaussianExpectation_apply _ (hlen _ _), hN.gaussianExpectation_apply _ (hlen _ _)]
    exact (hsum K).2.2 pre post x y

end FurtherNotions.WickParts
