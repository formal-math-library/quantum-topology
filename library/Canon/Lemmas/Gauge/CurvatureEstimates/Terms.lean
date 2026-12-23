/-
Lower order terms in the covariant derivatives of the curvature, uniformly in a family.
-/
import Canon.Lemmas.Gauge.CurvatureEstimates.Basic

/-!
# Lower order terms in the covariant derivatives of the curvature

For a family of connection forms `a c` on an open set, `Lower k` is the class of expressions built
from the tensors of order at most `k` by sums, brackets and multiplication with coefficients all
of whose derivatives are bounded uniformly in the family, and `Lin k` the subclass of those which
are affine in the tensor of order `k + 1`.  Both carry pointwise bounds, uniform in the family.

## Main definitions

* `Gauge.CurvatureEstimates.UnifSmooth`: smooth functions with uniformly bounded derivatives.
* `Gauge.CurvatureEstimates.Lower`, `Gauge.CurvatureEstimates.Lin`,
  `Gauge.CurvatureEstimates.Top`: the classes of expressions.

## Main results

* `Gauge.CurvatureEstimates.Lower.exists_lin_covD`, `Gauge.CurvatureEstimates.Top.covD`: covariant
  derivatives raise the order by one.
* `Gauge.CurvatureEstimates.Lower.exists_bound`, `Gauge.CurvatureEstimates.Top.exists_bound`: the
  bounds.
-/

open scoped ContDiff RealInnerProductSpace
open Set

noncomputable section

namespace Gauge.CurvatureEstimates

variable {n : ℕ} {ι : Type*} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The partial derivative along a word, the first letter first. -/
def pdList : List (Fin n) → (Space n → ℝ) → Space n → ℝ
  | [], f => f
  | i :: l, f => pdList l (pd i f)

/-- A family of smooth functions on `U` whose derivatives of each order are bounded uniformly. -/
def UnifSmooth (U : Set (Space n)) (f : ι → Space n → ℝ) : Prop :=
  (∀ c, ContDiffOn ℝ ∞ (f c) U) ∧
    ∀ l : List (Fin n), ∃ C, ∀ c, ∀ x ∈ U, |pdList l (f c) x| ≤ C

variable {U : Set (Space n)}

/-- A uniformly smooth family is uniformly bounded. -/
theorem UnifSmooth.exists_bound {f : ι → Space n → ℝ} (hf : UnifSmooth U f) :
    ∃ C, 0 ≤ C ∧ ∀ c, ∀ x ∈ U, |f c x| ≤ C := by
  obtain ⟨C, hC⟩ := hf.2 []
  exact ⟨max C 0, le_max_right _ _, fun c x hx => (hC c x hx).trans (le_max_left _ _)⟩

/-- The partial derivatives of a uniformly smooth family are uniformly smooth. -/
theorem UnifSmooth.pd (hU : IsOpen U) {f : ι → Space n → ℝ} (hf : UnifSmooth U f) (i : Fin n) :
    UnifSmooth U fun c => CurvatureEstimates.pd i (f c) :=
  ⟨fun c => contDiffOn_pd hU (hf.1 c) i, fun l => hf.2 (i :: l)⟩

/-- The iterated partial derivatives of a negative. -/
theorem pdList_neg : ∀ (l : List (Fin n)) (f : Space n → ℝ) (x : Space n),
    pdList l (fun y => -f y) x = -pdList l f x
  | [], f, x => rfl
  | i :: l, f, x => by
    have h : CurvatureEstimates.pd i (fun y => -f y) = fun y => -CurvatureEstimates.pd i f y :=
      funext (pd_neg f i)
    rw [pdList, h, pdList_neg l, pdList]

/-- The negative of a uniformly smooth family is uniformly smooth. -/
theorem UnifSmooth.neg {f : ι → Space n → ℝ} (hf : UnifSmooth U f) :
    UnifSmooth U fun c x => -f c x :=
  ⟨fun c => (hf.1 c).neg, fun l => by simpa [pdList_neg] using hf.2 l⟩

/-- The iterated partial derivatives of a constant. -/
theorem pdList_const (r : ℝ) : ∀ (l : List (Fin n)) (x : Space n),
    pdList l (fun _ => r) x = if l = [] then r else 0
  | [], x => by simp [pdList]
  | i :: l, x => by
    have h : CurvatureEstimates.pd i (fun _ : Space n => r) = fun _ => 0 := funext (pd_const i r)
    rw [pdList, h, pdList_const 0 l x]
    simp

/-- Constants are uniformly smooth. -/
theorem unifSmooth_const (U : Set (Space n)) (r : ℝ) :
    UnifSmooth U fun (_ : ι) (_ : Space n) => r :=
  ⟨fun _ => contDiffOn_const, fun l => ⟨|r|, fun _ x _ => by
    rw [pdList_const]; split_ifs <;> simp⟩⟩

variable (β : InvariantBracket V) (U) (a : ι → Fin n → Space n → V)

/-- Expressions in the covariant derivatives of the curvature of order at most `k`. -/
inductive Lower : ℕ → (ι → Space n → V) → Prop
  | term {j k : ℕ} (h : j ≤ k) (I : Fin (j + 2) → Fin n) :
      Lower k fun c => covTensor β (a c) j I
  | zero (k : ℕ) : Lower k fun _ _ => 0
  | coeff {k : ℕ} {w : ι → Space n → ℝ} {f : ι → Space n → V} :
      UnifSmooth U w → Lower k f → Lower k fun c x => w c x • f c x
  | add {k : ℕ} {f g : ι → Space n → V} :
      Lower k f → Lower k g → Lower k fun c x => f c x + g c x
  | bracket {k : ℕ} {f g : ι → Space n → V} :
      Lower k f → Lower k g → Lower k fun c x => β.toCLM (f c x) (g c x)
  | congr {k : ℕ} {f g : ι → Space n → V} :
      (∀ c, EqOn (f c) (g c) U) → Lower k f → Lower k g

/-- Expressions which are affine in the tensor of order `k + 1`, with coefficients of lower
order. -/
inductive Lin (k : ℕ) : (ι → Space n → V) → Prop
  | low {f : ι → Space n → V} : Lower U β a k f → Lin k f
  | top (I : Fin (k + 1 + 2) → Fin n) : Lin k fun c => covTensor β (a c) (k + 1) I
  | coeff {w : ι → Space n → ℝ} {f : ι → Space n → V} :
      UnifSmooth U w → Lin k f → Lin k fun c x => w c x • f c x
  | add {f g : ι → Space n → V} : Lin k f → Lin k g → Lin k fun c x => f c x + g c x
  | bracket {f g : ι → Space n → V} :
      Lower U β a k f → Lin k g → Lin k fun c x => β.toCLM (f c x) (g c x)
  | congr {f g : ι → Space n → V} : (∀ c, EqOn (f c) (g c) U) → Lin k f → Lin k g

/-- The expressions allowed at order `k` in the equation for the tensor of order `k`: any bracket
expression in the curvature for `k = 0`, and those affine in the tensor of order `k` for
`k > 0`. -/
def Base : ℕ → (ι → Space n → V) → Prop
  | 0, f => Lower U β a 0 f
  | k + 1, f => Lin U β a k f

/-- A combination of the tensor of order `k + 1` with coefficients which do not depend on the
connection, and of an expression of `Base k`. -/
inductive Top (k : ℕ) : (ι → Space n → V) → Prop
  | base {f : ι → Space n → V} : Base U β a k f → Top k f
  | top {w : ι → Space n → ℝ} (hw : UnifSmooth U w) (I : Fin (k + 1 + 2) → Fin n) :
      Top k fun c x => w c x • covTensor β (a c) (k + 1) I x
  | add {f g : ι → Space n → V} : Top k f → Top k g → Top k fun c x => f c x + g c x
  | congr {f g : ι → Space n → V} : (∀ c, EqOn (f c) (g c) U) → Top k f → Top k g

variable {β U a}

/-- The order of an expression may be raised. -/
theorem Lower.mono {j k : ℕ} {f : ι → Space n → V} (h : Lower U β a j f) (hjk : j ≤ k) :
    Lower U β a k f := by
  induction h with
  | term h I => exact .term (h.trans hjk) I
  | zero => exact .zero k
  | coeff hw _ ih => exact .coeff hw (ih hjk)
  | add _ _ ih ih' => exact .add (ih hjk) (ih' hjk)
  | bracket _ _ ih ih' => exact .bracket (ih hjk) (ih' hjk)
  | congr h _ ih => exact .congr h (ih hjk)

/-- An affine expression is an expression of the next order. -/
theorem Lin.lower {k : ℕ} {f : ι → Space n → V} (h : Lin U β a k f) :
    Lower U β a (k + 1) f := by
  induction h with
  | low h => exact h.mono k.le_succ
  | top I => exact .term le_rfl I
  | coeff hw _ ih => exact .coeff hw ih
  | add _ _ ih ih' => exact .add ih ih'
  | bracket hf _ ih => exact .bracket (hf.mono k.le_succ) ih
  | congr h _ ih => exact .congr h ih

/-- The basic expressions of order `k` are expressions of order at most `k`. -/
theorem Base.lower : ∀ {k : ℕ} {f : ι → Space n → V}, Base U β a k f → Lower U β a k f
  | 0, _, h => h
  | _ + 1, _, h => Lin.lower h

/-- Finite sums of expressions. -/
theorem Lower.sum {k : ℕ} {σ : Type*} (s : Finset σ) {f : σ → ι → Space n → V}
    (h : ∀ j ∈ s, Lower U β a k (f j)) : Lower U β a k fun c x => ∑ j ∈ s, f j c x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Lower.zero k
  | insert j s hj ih =>
    exact .congr (fun c x _ => (Finset.sum_insert (f := fun i => f i c x) hj).symm)
      (.add (h j (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- The zero expression. -/
theorem Base.zero : ∀ k, Base U β a k (fun _ _ => (0 : V))
  | 0 => Lower.zero 0
  | k + 1 => Lin.low (Lower.zero k)

/-- Finite sums of combinations. -/
theorem Top.sum {k : ℕ} {σ : Type*} (s : Finset σ) {f : σ → ι → Space n → V}
    (h : ∀ j ∈ s, Top U β a k (f j)) : Top U β a k fun c x => ∑ j ∈ s, f j c x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Top.base (Base.zero k)
  | insert j s hj ih =>
    exact .congr (fun c x _ => (Finset.sum_insert (f := fun i => f i c x) hj).symm)
      (.add (h j (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- The negative of an affine expression. -/
theorem Lin.neg {k : ℕ} {f : ι → Space n → V} (h : Lin U β a k f) :
    Lin U β a k fun c x => -f c x :=
  .congr (fun c x _ => neg_one_smul ℝ (f c x)) (.coeff (unifSmooth_const U (-1 : ℝ)) h)

/-- The negative of an expression. -/
theorem Lower.neg {k : ℕ} {f : ι → Space n → V} (h : Lower U β a k f) :
    Lower U β a k fun c x => -f c x :=
  .congr (fun c x _ => neg_one_smul ℝ (f c x)) (.coeff (unifSmooth_const U (-1 : ℝ)) h)

/-- The negative of a combination. -/
theorem Top.neg {k : ℕ} {f : ι → Space n → V} (h : Top U β a k f) :
    Top U β a k fun c x => -f c x := by
  induction h with
  | @base f hf =>
    refine .base ?_
    rcases k with _ | j
    · exact Lower.neg (show Lower U β a 0 f from hf)
    · exact Lin.neg (show Lin U β a j f from hf)
  | top hw I => exact .congr (fun c x _ => neg_smul _ _) (.top hw.neg I)
  | @add f g _ _ ih ih' => exact .congr (fun c x _ => (neg_add (f c x) (g c x)).symm) (ih.add ih')
  | congr h _ ih => exact .congr (fun c x hx => congrArg Neg.neg (h c hx)) ih

variable (hU : IsOpen U) (ha : ∀ c i, ContDiffOn ℝ ∞ (a c i) U)
include hU ha

/-- Expressions are smooth. -/
theorem Lower.contDiffOn {k : ℕ} {f : ι → Space n → V} (h : Lower U β a k f) (c : ι) :
    ContDiffOn ℝ ∞ (f c) U := by
  induction h with
  | term _ I => exact contDiffOn_covTensor hU (ha c) _ I
  | zero => exact contDiffOn_const
  | coeff hw _ ih => exact (hw.1 c).smul ih
  | add _ _ ih ih' => exact ih.add ih'
  | bracket _ _ ih ih' => exact contDiffOn_bracket ih ih'
  | congr h _ ih => exact ih.congr fun x hx => (h c hx).symm

/-- Combinations are smooth. -/
theorem Top.contDiffOn {k : ℕ} {f : ι → Space n → V} (h : Top U β a k f) (c : ι) :
    ContDiffOn ℝ ∞ (f c) U := by
  induction h with
  | base hf => exact (Base.lower hf).contDiffOn hU ha c
  | top hw I => exact (hw.1 c).smul (contDiffOn_covTensor hU (ha c) _ I)
  | add _ _ ih ih' => exact ih.add ih'
  | congr h _ ih => exact ih.congr fun x hx => (h c hx).symm

/-- The covariant derivative of an expression of order at most `k` is affine in the tensor of
order `k + 1`. -/
theorem Lower.exists_lin_covD {k : ℕ} {f : ι → Space n → V} (h : Lower U β a k f) (m : Fin n) :
    Lin U β a k fun c => covD β (a c) m (f c) := by
  have hd : ∀ {φ : Space n → V}, ContDiffOn ℝ ∞ φ U → ∀ {x : Space n}, x ∈ U →
      DifferentiableAt ℝ φ x := fun hφ _ hx => differentiableAt_of_contDiffOn hU hφ hx
  induction h with
  | @term j k hjk I =>
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · exact .congr (fun c x _ => by rw [covTensor_cons]) (.top (Fin.cons m I))
    · exact .congr (fun c x _ => by rw [covTensor_cons])
        (.low (.term (Nat.succ_le_of_lt hlt) (Fin.cons m I)))
  | zero k => exact .congr (fun c x _ => (covD_zero m x).symm) (.low (.zero k))
  | @coeff k w f hw hf ih =>
    refine .congr (fun c x hx => ?_) (.add (.low (.coeff (hw.pd hU m) hf)) (.coeff hw ih))
    exact (covD_smul (differentiableAt_of_contDiffOn hU (hw.1 c) hx)
      (hd (hf.contDiffOn hU ha c) hx) m).symm
  | @add k f g hf hg ih ih' =>
    exact .congr (fun c x hx => (covD_add (hd (hf.contDiffOn hU ha c) hx)
      (hd (hg.contDiffOn hU ha c) hx) m).symm) (.add ih ih')
  | @bracket k f g hf hg ih ih' =>
    refine .congr (fun c x hx => ?_) (.add (Lin.bracket hg ih).neg (.bracket hf ih'))
    show -β.toCLM (g c x) _ + _ = _
    rw [covD_bracket (hd (hf.contDiffOn hU ha c) hx) (hd (hg.contDiffOn hU ha c) hx),
      β.skew (g c x), neg_neg]
  | @congr k f g h hf ih =>
    exact .congr (fun c x hx => covD_congr hU (h c) hx m) ih

/-- The covariant derivative of a combination of order `k` is a combination of order `k + 1`. -/
theorem Top.covD {k : ℕ} {f : ι → Space n → V} (h : Top U β a k f) (m : Fin n) :
    Top U β a (k + 1) fun c => CurvatureEstimates.covD β (a c) m (f c) := by
  induction h with
  | base hf => exact .base (show Lin U β a k _ from (Base.lower hf).exists_lin_covD hU ha m)
  | @top w hw I =>
    refine .congr (fun c x hx => ?_) (.add (.base (show Lin U β a k _ from
      Lin.coeff (hw.pd hU m) (Lin.top I))) (.top hw (Fin.cons m I)))
    show _ + w c x • covTensor β (a c) (k + 1 + 1) (Fin.cons m I) x = _
    rw [covTensor_cons, covD_smul (differentiableAt_of_contDiffOn hU (hw.1 c) hx)
      (differentiableAt_of_contDiffOn hU (contDiffOn_covTensor hU (ha c) _ I) hx)]
  | @add f g hf hg ih ih' =>
    exact .congr (fun c x hx => (covD_add
      (differentiableAt_of_contDiffOn hU (hf.contDiffOn hU ha c) hx)
      (differentiableAt_of_contDiffOn hU (hg.contDiffOn hU ha c) hx) m).symm) (.add ih ih')
  | @congr f g h hf ih => exact .congr (fun c x hx => covD_congr hU (h c) hx m) ih

omit hU ha

/-- An expression of order at most `k` is bounded where the tensors of order at most `k` are,
uniformly in the family. -/
theorem Lower.exists_bound {k : ℕ} {f : ι → Space n → V} (h : Lower U β a k f) (M : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ c, ∀ x ∈ U, (∀ j ≤ k, covNormSq β (a c) j x ≤ M) → ‖f c x‖ ≤ C := by
  induction h with
  | term h I =>
    exact ⟨√M, Real.sqrt_nonneg _, fun c x _ hb =>
      (norm_covTensor_le _ I x).trans (Real.sqrt_le_sqrt (hb _ h))⟩
  | zero => exact ⟨0, le_rfl, fun c x _ _ => by simp⟩
  | @coeff k w f hw hf ih =>
    obtain ⟨C, hC0, hC⟩ := ih
    obtain ⟨Cw, hw0, hCw⟩ := hw.exists_bound
    refine ⟨Cw * C, mul_nonneg hw0 hC0, fun c x hx hb => ?_⟩
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hCw c x hx) (hC c x hx hb) (norm_nonneg _) hw0
  | add _ _ ih ih' =>
    obtain ⟨C, hC0, hC⟩ := ih
    obtain ⟨C', hC0', hC'⟩ := ih'
    exact ⟨C + C', add_nonneg hC0 hC0', fun c x hx hb =>
      (norm_add_le _ _).trans (add_le_add (hC c x hx hb) (hC' c x hx hb))⟩
  | bracket _ _ ih ih' =>
    obtain ⟨C, hC0, hC⟩ := ih
    obtain ⟨C', hC0', hC'⟩ := ih'
    exact ⟨‖β.toCLM‖ * C * C', by positivity, fun c x hx hb =>
      (β.toCLM.le_opNorm₂ _ _).trans (by gcongr <;> first | exact hC c x hx hb | exact hC' c x hx hb)⟩
  | @congr k f g h _ ih =>
    obtain ⟨C, hC0, hC⟩ := ih
    exact ⟨C, hC0, fun c x hx hb => h c hx ▸ hC c x hx hb⟩

/-- An affine expression grows at most linearly in the tensor of order `k + 1` where the tensors
of lower order are bounded. -/
theorem Lin.exists_bound {k : ℕ} {f : ι → Space n → V} (h : Lin U β a k f) (M : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ c, ∀ x ∈ U, (∀ j ≤ k, covNormSq β (a c) j x ≤ M) →
      ‖f c x‖ ≤ C * (√(covNormSq β (a c) (k + 1) x) + 1) := by
  induction h with
  | low h =>
    obtain ⟨C, hC0, hC⟩ := h.exists_bound M
    exact ⟨C, hC0, fun c x hx hb => (hC c x hx hb).trans
      (le_mul_of_one_le_right hC0 (le_add_of_nonneg_left (Real.sqrt_nonneg _)))⟩
  | top I =>
    exact ⟨1, zero_le_one, fun c x _ _ => by
      rw [one_mul]; exact (norm_covTensor_le _ I x).trans (le_add_of_nonneg_right zero_le_one)⟩
  | @coeff w f hw _ ih =>
    obtain ⟨C, hC0, hC⟩ := ih
    obtain ⟨Cw, hw0, hCw⟩ := hw.exists_bound
    refine ⟨Cw * C, mul_nonneg hw0 hC0, fun c x hx hb => ?_⟩
    rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul (hCw c x hx) (hC c x hx hb) (norm_nonneg _) hw0
  | add _ _ ih ih' =>
    obtain ⟨C, hC0, hC⟩ := ih
    obtain ⟨C', hC0', hC'⟩ := ih'
    refine ⟨C + C', add_nonneg hC0 hC0', fun c x hx hb => ?_⟩
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hC c x hx hb) (hC' c x hx hb))
  | @bracket f g hf _ ih =>
    obtain ⟨C, hC0, hC⟩ := hf.exists_bound M
    obtain ⟨C', hC0', hC'⟩ := ih
    refine ⟨‖β.toCLM‖ * C * C', by positivity, fun c x hx hb => ?_⟩
    calc ‖β.toCLM (f c x) (g c x)‖ ≤ ‖β.toCLM‖ * ‖f c x‖ * ‖g c x‖ := β.toCLM.le_opNorm₂ _ _
      _ ≤ ‖β.toCLM‖ * C * (C' * (√(covNormSq β (a c) (k + 1) x) + 1)) := by
        gcongr
        · exact hC c x hx hb
        · exact hC' c x hx hb
      _ = _ := by ring
  | @congr f g h _ ih =>
    obtain ⟨C, hC0, hC⟩ := ih
    exact ⟨C, hC0, fun c x hx hb => h c hx ▸ hC c x hx hb⟩

/-- A combination of order `k` is the sum of a part linear in the tensor of order `k + 1` and of
a part bounded by an affine function of the tensor of order `k`. -/
theorem Top.exists_bound {k : ℕ} {f : ι → Space n → V} (h : Top U β a k f) (M : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ c, ∀ x ∈ U, (∀ j < k, covNormSq β (a c) j x ≤ M) →
      (k = 0 → covNormSq β (a c) 0 x ≤ M) →
      ‖f c x‖ ≤ C * (√(covNormSq β (a c) (k + 1) x) + √(covNormSq β (a c) k x) + 1) := by
  induction h with
  | @base f hf =>
    rcases k with _ | j
    · obtain ⟨C, hC0, hC⟩ := Lower.exists_bound (show Lower U β a 0 f from hf) M
      refine ⟨C, hC0, fun c x hx _ h0 => (hC c x hx fun j hj => ?_).trans
        (le_mul_of_one_le_right hC0 (le_add_of_nonneg_left (by positivity)))⟩
      rw [Nat.le_zero.1 hj]
      exact h0 rfl
    · obtain ⟨C, hC0, hC⟩ := Lin.exists_bound (show Lin U β a j f from hf) M
      refine ⟨C, hC0, fun c x hx hb _ => (hC c x hx fun i hi => hb i (by omega)).trans ?_⟩
      gcongr
      exact le_add_of_nonneg_left (Real.sqrt_nonneg _)
  | @top w hw I =>
    obtain ⟨Cw, hw0, hCw⟩ := hw.exists_bound
    refine ⟨Cw, hw0, fun c x hx _ _ => ?_⟩
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul (hCw c x hx) ((norm_covTensor_le _ I x).trans ?_) (norm_nonneg _) hw0
    linarith [Real.sqrt_nonneg (covNormSq β (a c) k x)]
  | add _ _ ih ih' =>
    obtain ⟨C, hC0, hC⟩ := ih
    obtain ⟨C', hC0', hC'⟩ := ih'
    refine ⟨C + C', add_nonneg hC0 hC0', fun c x hx hb h0 => ?_⟩
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hC c x hx hb h0) (hC' c x hx hb h0))
  | @congr f g h _ ih =>
    obtain ⟨C, hC0, hC⟩ := ih
    exact ⟨C, hC0, fun c x hx hb h0 => h c hx ▸ hC c x hx hb h0⟩

end Gauge.CurvatureEstimates
