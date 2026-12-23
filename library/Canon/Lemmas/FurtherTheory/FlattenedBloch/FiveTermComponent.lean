/-
The lifted five-term configurations as translates of a component.
-/
import Canon.Lemmas.FurtherTheory.FlattenedBloch.Components

/-!
# Lifted five-term configurations by paths

Five flattenings lie over the five-term locus if their shapes are `x`, `y`, `y / x`, ... for some
`x ≠ y`. The five linear identities of a lifted five-term configuration hold all along a path of
such 5-tuples if they hold at one end, since the two sides differ by half periods. They hold where
all shapes lie in the upper half-plane and all integers vanish. From such a point every other point
of the locus is reached by a path, and two lifted configurations of the same shapes differ by
integers that satisfy the same identities.

## Main results

* `FurtherTheory.FlattenedBlochGroup.isLiftedFiveTerm_of_joinedIn`
* `FurtherTheory.FlattenedBlochGroup.isLiftedFiveTerm_of_im_pos`
* `FurtherTheory.FlattenedBlochGroup.exists_joinedIn`
-/

namespace FurtherTheory.FlattenedBlochGroup

open FlattenedBloch Complex Set

open scoped Real

/-- The shapes `x`, `y`, `y / x`, ... of a five-term relation. -/
noncomputable def fiveShapes (x y : ℂ) : Fin 5 → ℂ :=
  ![x, y, y / x, (1 - x⁻¹) / (1 - y⁻¹), (1 - x) / (1 - y)]

/-- The pairs `x ≠ y` in `ℂ ∖ {0, 1}`. -/
def fivePairs : Set (ℂ × ℂ) :=
  {w | w.1 ≠ 0 ∧ w.1 ≠ 1 ∧ w.2 ≠ 0 ∧ w.2 ≠ 1 ∧ w.1 ≠ w.2}

/-- The log-parameters of the 5-tuples of flattenings over the five-term locus. -/
def fiveLocus : Set (Fin 5 → Fin 3 → ℂ) :=
  {w | ∃ H : Fin 5 → Flattening, (∃ u ∈ fivePairs, ∀ i, (H i).z.1 = fiveShapes u.1 u.2 i) ∧
    w = fun i => (H i).logParam}

/-- The five shapes and their complements to `1`. -/
theorem fiveShapes_eq {x y : ℂ} (h : (x, y) ∈ fivePairs) :
    fiveShapes x y = ![x, y, y / x, y * (1 - x) / (x * (1 - y)), (1 - x) / (1 - y)] ∧
      ∀ i, 1 - fiveShapes x y i =
        ![1 - x, 1 - y, (x - y) / x, (x - y) / (x * (1 - y)), (x - y) / (1 - y)] i := by
  obtain ⟨hx₀, hx₁, hy₀, hy₁, hxy⟩ := h
  have ex : (1 : ℂ) - x ≠ 0 := sub_ne_zero.2 (Ne.symm hx₁)
  have ey : (1 : ℂ) - y ≠ 0 := sub_ne_zero.2 (Ne.symm hy₁)
  have ey' : y - 1 ≠ 0 := sub_ne_zero.2 hy₁
  simp only at hx₀ hy₀
  have e₃ : (1 - x⁻¹) / (1 - y⁻¹) = y * (1 - x) / (x * (1 - y)) := by
    field_simp
    ring
  refine ⟨by rw [fiveShapes, e₃], fun i => ?_⟩
  rw [fiveShapes, e₃]
  fin_cases i
  · rfl
  · rfl
  · show 1 - y / x = (x - y) / x
    field_simp
  · show 1 - y * (1 - x) / (x * (1 - y)) = (x - y) / (x * (1 - y))
    field_simp
    ring
  · show 1 - (1 - x) / (1 - y) = (x - y) / (1 - y)
    field_simp
    ring

/-- The five shapes are neither `0` nor `1`. -/
theorem fiveShapes_ne {x y : ℂ} (h : (x, y) ∈ fivePairs) (i : Fin 5) :
    fiveShapes x y i ≠ 0 ∧ 1 - fiveShapes x y i ≠ 0 := by
  rw [(fiveShapes_eq h).2, (fiveShapes_eq h).1]
  obtain ⟨hx₀, hx₁, hy₀, hy₁, hxy⟩ := h
  have ex : (1 : ℂ) - x ≠ 0 := sub_ne_zero.2 (Ne.symm hx₁)
  have ey : (1 : ℂ) - y ≠ 0 := sub_ne_zero.2 (Ne.symm hy₁)
  have exy : x - y ≠ 0 := sub_ne_zero.2 hxy
  simp only at hx₀ hy₀
  fin_cases i <;> simp [hx₀, hy₀, ex, ey, exy]

/-- The differences of the two sides of the five linear identities. -/
def defect (w : Fin 5 → Fin 3 → ℂ) : Fin 5 → ℂ :=
  ![w 2 0 - w 1 0 + w 0 0, w 3 0 - w 1 0 + w 0 0 - w 1 1 + w 0 1, w 3 1 - w 2 1 + w 1 1,
    w 4 0 - w 1 1 + w 0 1, w 4 1 - w 2 1 + w 1 1 + w 0 0]

/-- A 5-tuple over the five-term locus is a lifted configuration if its defects vanish. -/
theorem isLiftedFiveTerm_iff_defect (F : Fin 5 → Flattening) : IsLiftedFiveTerm F ↔
    (∃ u ∈ fivePairs, ∀ i, (F i).z.1 = fiveShapes u.1 u.2 i) ∧
      defect (fun i => (F i).logParam) = 0 := by
  constructor
  · rintro ⟨⟨x, y, h₀, h₁, h₂, h₃, h₄, h⟩, k₂, k₃, l₃, k₄, l₄⟩
    refine ⟨⟨(x, y), ⟨h₀, h₁, h₂, h₃, h₄⟩, h⟩, funext fun i => ?_⟩
    fin_cases i
    · show (F 2).logParam 0 - (F 1).logParam 0 + (F 0).logParam 0 = 0
      linear_combination k₂
    · show (F 3).logParam 0 - (F 1).logParam 0 + (F 0).logParam 0 - (F 1).logParam 1 +
        (F 0).logParam 1 = 0
      linear_combination k₃
    · show (F 3).logParam 1 - (F 2).logParam 1 + (F 1).logParam 1 = 0
      linear_combination l₃
    · show (F 4).logParam 0 - (F 1).logParam 1 + (F 0).logParam 1 = 0
      linear_combination k₄
    · show (F 4).logParam 1 - (F 2).logParam 1 + (F 1).logParam 1 + (F 0).logParam 0 = 0
      linear_combination l₄
  · rintro ⟨⟨⟨x, y⟩, ⟨h₀, h₁, h₂, h₃, h₄⟩, h⟩, hd⟩
    have k : ∀ i, defect (fun i => (F i).logParam) i = 0 := congrFun hd
    have k₂ := k 0
    have k₃ := k 1
    have l₃ := k 2
    have k₄ := k 3
    have l₄ := k 4
    simp only [defect, Matrix.cons_val] at k₂ k₃ l₃ k₄ l₄
    exact ⟨⟨x, y, h₀, h₁, h₂, h₃, h₄, h⟩, by linear_combination k₂, by linear_combination k₃,
      by linear_combination l₃, by linear_combination k₄, by linear_combination l₄⟩

/-- Over the five-term locus the defects are half periods. -/
theorem exp_two_mul_defect {w : Fin 5 → Fin 3 → ℂ} (hw : w ∈ fiveLocus) (i : Fin 5) :
    exp (2 * defect w i) = 1 := by
  obtain ⟨H, ⟨⟨x, y⟩, hu, hH⟩, rfl⟩ := hw
  have a : ∀ i, exp (2 * (H i).logParam 0) = fiveShapes x y i ^ 2 := fun i => by
    rw [(exp_two_mul_logParam _).1, hH]
  have b : ∀ i, exp (2 * (H i).logParam 1) = ((1 - fiveShapes x y i) ^ 2)⁻¹ := fun i => by
    rw [← hH, ← (exp_two_mul_logParam _).2, exp_neg, inv_inv]
  rw [(fiveShapes_eq hu).1] at a
  simp only [(fiveShapes_eq hu).2] at b
  obtain ⟨hx₀, hx₁, hy₀, hy₁, hxy⟩ := hu
  have ex : (1 : ℂ) - x ≠ 0 := sub_ne_zero.2 (Ne.symm hx₁)
  have ey : (1 : ℂ) - y ≠ 0 := sub_ne_zero.2 (Ne.symm hy₁)
  have exy : x - y ≠ 0 := sub_ne_zero.2 hxy
  simp only at hx₀ hy₀
  have a₀ := a 0
  have a₁ := a 1
  have a₂ := a 2
  have a₃ := a 3
  have a₄ := a 4
  have b₀ := b 0
  have b₁ := b 1
  have b₂ := b 2
  have b₃ := b 3
  have b₄ := b 4
  simp only [Matrix.cons_val] at a₀ a₁ a₂ a₃ a₄ b₀ b₁ b₂ b₃ b₄
  fin_cases i
  · show exp (2 * ((H 2).logParam 0 - (H 1).logParam 0 + (H 0).logParam 0)) = 1
    rw [mul_add, mul_sub, exp_add, exp_sub, a₀, a₁, a₂]
    field_simp
  · show exp (2 * ((H 3).logParam 0 - (H 1).logParam 0 + (H 0).logParam 0 - (H 1).logParam 1 +
        (H 0).logParam 1)) = 1
    rw [mul_add, mul_sub, mul_add, mul_sub, exp_add, exp_sub, exp_add, exp_sub, a₀, a₁, a₃, b₀, b₁]
    field_simp
  · show exp (2 * ((H 3).logParam 1 - (H 2).logParam 1 + (H 1).logParam 1)) = 1
    rw [mul_add, mul_sub, exp_add, exp_sub, b₁, b₂, b₃]
    field_simp
  · show exp (2 * ((H 4).logParam 0 - (H 1).logParam 1 + (H 0).logParam 1)) = 1
    rw [mul_add, mul_sub, exp_add, exp_sub, a₄, b₀, b₁]
    field_simp
  · show exp (2 * ((H 4).logParam 1 - (H 2).logParam 1 + (H 1).logParam 1 +
        (H 0).logParam 0)) = 1
    rw [mul_add, mul_add, mul_sub, exp_add, exp_add, exp_sub, a₀, b₁, b₂, b₄]
    field_simp

/-- The defects depend continuously on the log-parameters. -/
theorem continuous_defect (i : Fin 5) : Continuous fun w => defect w i := by
  fin_cases i <;> simp only [defect] <;> fun_prop

/-- The defects are constant along a path over the five-term locus. -/
theorem defect_eq_of_joinedIn {v w : Fin 5 → Fin 3 → ℂ} (h : JoinedIn fiveLocus v w) :
    defect v = defect w := by
  obtain ⟨γ, hγ⟩ := h
  funext i
  have h := isCoveringMap_exp.const_of_comp (g := fun t => 2 * defect (γ t) i)
    (continuous_const.mul ((continuous_defect i).comp γ.continuous))
    (fun s t => Subtype.ext (by
      show exp (2 * defect (γ s) i) = exp (2 * defect (γ t) i)
      rw [exp_two_mul_defect (hγ s), exp_two_mul_defect (hγ t)])) 0 1
  simpa using h

/-- A path over the five-term locus that starts at a lifted configuration ends at one. -/
theorem isLiftedFiveTerm_of_joinedIn {F G : Fin 5 → Flattening} (hF : IsLiftedFiveTerm F)
    (h : JoinedIn fiveLocus (fun i => (F i).logParam) fun i => (G i).logParam) :
    IsLiftedFiveTerm G := by
  obtain ⟨H, hH, e⟩ := h.target_mem
  obtain rfl : G = H := funext fun i => logParam_injective (congrFun e i)
  exact (isLiftedFiveTerm_iff_defect G).2
    ⟨hH, (defect_eq_of_joinedIn h).symm.trans ((isLiftedFiveTerm_iff_defect F).1 hF).2⟩

/-- The principal logarithm of a quotient of two points of one open half-plane. -/
theorem log_div_of_im_mul_im_pos {a b : ℂ} (h : 0 < a.im * b.im) :
    log (a / b) = log a - log b := by
  have ha : a ≠ 0 := fun e => by simp [e] at h
  have hb : b ≠ 0 := fun e => by simp [e] at h
  have key : -π < arg a - arg b ∧ arg a - arg b < π := by
    have hπ : ∀ c : ℂ, c.im ≠ 0 → arg c < π := fun c hc => arg_lt_pi_iff.2 (Or.inr hc)
    rcases mul_pos_iff.1 h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · have := hπ a h₁.ne'
      have := hπ b h₂.ne'
      have := arg_nonneg_iff.2 h₁.le
      have := arg_nonneg_iff.2 h₂.le
      constructor <;> linarith
    · have := neg_pi_lt_arg a
      have := neg_pi_lt_arg b
      have := arg_neg_iff.2 h₁
      have := arg_neg_iff.2 h₂
      constructor <;> linarith
  rw [← log_exp (x := log a - log b), exp_sub, exp_log ha, exp_log hb] <;>
    simp only [sub_im, log_im]
  · exact key.1
  · exact key.2.le

/-- If all five shapes lie in the upper half-plane, then the flattenings with vanishing integers
are a lifted configuration. -/
theorem isLiftedFiveTerm_of_im_pos {F : Fin 5 → Flattening} {u : ℂ × ℂ} (hu : u ∈ fivePairs)
    (h : ∀ i, (F i).z.1 = fiveShapes u.1 u.2 i) (hF : ∀ i, 0 < (F i).z.1.im)
    (hp : ∀ i, (F i).p = 0) (hq : ∀ i, (F i).q = 0) : IsLiftedFiveTerm F := by
  obtain ⟨x, y⟩ := u
  have up : ∀ i j k, (F k).z.1 = (F i).z.1 / (F j).z.1 →
      log (F k).z.1 = log (F i).z.1 - log (F j).z.1 := fun i j k e => by
    rw [e, log_div_of_im_mul_im_pos (mul_pos (hF i) (hF j))]
  have hn : ∀ i, (1 - (F i).z.1).im < 0 := fun i => by simpa using hF i
  have low : ∀ (i j : Fin 5) (c : ℂ), c = (1 - (F i).z.1) / (1 - (F j).z.1) →
      log c = log (1 - (F i).z.1) - log (1 - (F j).z.1) := fun i j c e => by
    rw [e, log_div_of_im_mul_im_pos (mul_pos_of_neg_of_neg (hn i) (hn j))]
  have z : ∀ i, (F i).z.1 = _ := fun i => (h i).trans (congrFun (fiveShapes_eq hu).1 i)
  have w : ∀ i, 1 - (F i).z.1 = _ := fun i =>
    (congrArg (1 - ·) (h i)).trans ((fiveShapes_eq hu).2 i)
  have hu' := hu
  obtain ⟨hx₀, hx₁, hy₀, hy₁, hxy⟩ := hu'
  have ex : (1 : ℂ) - x ≠ 0 := sub_ne_zero.2 (Ne.symm hx₁)
  have ey : (1 : ℂ) - y ≠ 0 := sub_ne_zero.2 (Ne.symm hy₁)
  have exy : x - y ≠ 0 := sub_ne_zero.2 hxy
  simp only at hx₀ hy₀
  have k₁ := up 1 0 2 (by simp [z])
  have k₂ := up 3 2 4 (by simp only [z, Matrix.cons_val]; field_simp)
  have k₃ := low 2 1 (1 - (F 3).z.1) (by simp only [w, Matrix.cons_val]; field_simp)
  have k₄ := low 0 1 (F 4).z.1 (by simp only [w]; simp [z])
  have k₅ := low 4 3 (F 0).z.1 (by simp only [w]; simp only [z, Matrix.cons_val]; field_simp)
  refine ⟨⟨x, y, hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2, h⟩, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Flattening.logParam, Matrix.cons_val, hp, hq, Int.cast_zero, zero_mul, add_zero]
  · exact k₁
  · linear_combination k₁ - k₂ + k₄
  · linear_combination -k₃
  · linear_combination k₄
  · linear_combination k₅ - k₃

/-- The complement of finitely many numbers is path connected. -/
theorem isPathConnected_compl {s : Set ℂ} (hs : s.Finite) : IsPathConnected sᶜ := by
  refine Set.Countable.isPathConnected_compl_of_one_lt_rank ?_ hs.countable
  rw [Complex.rank_real_complex]
  exact Nat.one_lt_ofNat

/-- The pairs `x ≠ y` in `ℂ ∖ {0, 1}` are joined by paths. -/
theorem joinedIn_fivePairs {u v : ℂ × ℂ} (hu : u ∈ fivePairs) (hv : v ∈ fivePairs) :
    JoinedIn fivePairs u v := by
  obtain ⟨c, hc⟩ := (Set.toFinite {0, 1, u.1, v.1}).exists_notMem
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hc
  have snd : ∀ a b c : ℂ, (a, b) ∈ fivePairs → (a, c) ∈ fivePairs →
      JoinedIn fivePairs (a, b) (a, c) := fun a b c hb hc => by
    obtain ⟨γ, hγ⟩ := (isPathConnected_compl (Set.toFinite {0, 1, a})).joinedIn b
      (by simpa using ⟨hb.2.2.1, hb.2.2.2.1, Ne.symm hb.2.2.2.2⟩) c
      (by simpa using ⟨hc.2.2.1, hc.2.2.2.1, Ne.symm hc.2.2.2.2⟩)
    refine ⟨γ.map (f := fun w => (a, w)) (by fun_prop), fun t => ?_⟩
    have h := hγ t
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at h
    exact ⟨hb.1, hb.2.1, h.1, h.2.1, Ne.symm h.2.2⟩
  have swap : ∀ {a b : ℂ × ℂ}, JoinedIn fivePairs a b → JoinedIn fivePairs a.swap b.swap :=
    fun ⟨γ, hγ⟩ => ⟨γ.map (f := Prod.swap) continuous_swap, fun t =>
      ⟨(hγ t).2.2.1, (hγ t).2.2.2.1, (hγ t).1, (hγ t).2.1, Ne.symm (hγ t).2.2.2.2⟩⟩
  have k₁ := snd u.1 u.2 c hu ⟨hu.1, hu.2.1, hc.1, hc.2.1, Ne.symm hc.2.2.1⟩
  have k₂ := swap (snd c u.1 v.1 ⟨hc.1, hc.2.1, hu.1, hu.2.1, hc.2.2.1⟩
    ⟨hc.1, hc.2.1, hv.1, hv.2.1, hc.2.2.2⟩)
  exact (k₁.trans k₂).trans (snd v.1 c v.2 ⟨hv.1, hv.2.1, hc.1, hc.2.1, Ne.symm hc.2.2.2⟩ hv)

/-- The log-parameters of a flattening from any two logarithms of `z` and `1 - z`, moved by half
periods. -/
theorem exists_flattening {z a b : ℂ} (ha : exp a = z) (hb : exp b = 1 - z) (p q : ℤ) :
    ∃ F : Flattening, F.z.1 = z ∧ F.logParam = ![a + p * π * I, -b + q * π * I,
      -(a + p * π * I) - (-b + q * π * I)] := by
  have h₀ : z ≠ 0 := ha ▸ exp_ne_zero a
  have h₁ : 1 - z ≠ 0 := hb ▸ exp_ne_zero b
  obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 (ha.trans (exp_log h₀).symm)
  obtain ⟨l, hl⟩ := exp_eq_exp_iff_exists_int.1 (hb.trans (exp_log h₁).symm)
  have e₀ : log z + ((p + 2 * k : ℤ) : ℂ) * π * I = a + p * π * I := by
    rw [hk]
    push_cast
    ring
  have e₁ : -log (1 - z) + ((q - 2 * l : ℤ) : ℂ) * π * I = -b + q * π * I := by
    rw [hl]
    push_cast
    ring
  exact ⟨⟨⟨z, h₀, fun h => h₁ (sub_eq_zero.2 h.symm)⟩, p + 2 * k, q - 2 * l⟩, rfl, by
    simp only [Flattening.logParam, e₀, e₁]⟩

/-- From every 5-tuple over the five-term locus a path leads to a 5-tuple over any other pair. -/
theorem exists_joinedIn {F : Fin 5 → Flattening} {u v : ℂ × ℂ} (hu : u ∈ fivePairs)
    (hF : ∀ i, (F i).z.1 = fiveShapes u.1 u.2 i) (hv : v ∈ fivePairs) :
    ∃ G : Fin 5 → Flattening, (∀ i, (G i).z.1 = fiveShapes v.1 v.2 i) ∧
      JoinedIn fiveLocus (fun i => (F i).logParam) fun i => (G i).logParam := by
  obtain ⟨γ, hγ⟩ := joinedIn_fivePairs hu hv
  have hs : ∀ i, Continuous fun t => fiveShapes (γ t).1 (γ t).2 i := fun i => by
    have hx : Continuous fun t => (γ t).1 := continuous_fst.comp γ.continuous
    have hy : Continuous fun t => (γ t).2 := continuous_snd.comp γ.continuous
    have ex : ∀ t, 1 - (γ t).2 ≠ 0 := fun t => sub_ne_zero.2 (Ne.symm (hγ t).2.2.2.1)
    rw [show (fun t => fiveShapes (γ t).1 (γ t).2 i) = fun t => _ from
      funext fun t => congrFun (fiveShapes_eq (hγ t)).1 i]
    fin_cases i
    · exact hx
    · exact hy
    · exact hy.div hx fun t => (hγ t).1
    · exact (hy.mul (continuous_const.sub hx)).div (hx.mul (continuous_const.sub hy)) fun t =>
        mul_ne_zero (hγ t).1 (ex t)
    · exact (continuous_const.sub hx).div (continuous_const.sub hy) ex
  choose α hα hα₀ hαs using fun i => exists_log_path (hs i) (fun t => (fiveShapes_ne (hγ t) i).1)
    (exp_log (fiveShapes_ne (hγ 0) i).1)
  choose β hβ hβ₀ hβs using fun i => exists_log_path (g := fun t => 1 - fiveShapes (γ t).1 (γ t).2 i)
    (continuous_const.sub (hs i)) (fun t => (fiveShapes_ne (hγ t) i).2)
    (exp_log (fiveShapes_ne (hγ 0) i).2)
  choose H hH hHw using fun t i => exists_flattening (hαs i t) (hβs i t) (F i).p (F i).q
  refine ⟨H 1, fun i => by rw [hH, γ.target], ⟨⟨⟨fun t i => (H t i).logParam, ?_⟩, ?_, rfl⟩,
    fun t => ⟨H t, ⟨γ t, hγ t, hH t⟩, rfl⟩⟩⟩
  · simp only [hHw]
    refine continuous_pi fun i => continuous_pi fun k => ?_
    have := hα i
    have := hβ i
    fin_cases k <;> simp only <;> fun_prop
  · funext i
    show (H 0 i).logParam = _
    rw [hHw, hα₀, hβ₀, γ.source, ← hF]
    rfl

/-- The integers of two lifted configurations of the same shapes differ by a solution of the same
five linear equations. -/
theorem sub_eq_of_isLiftedFiveTerm {F G : Fin 5 → Flattening} (hF : IsLiftedFiveTerm F)
    (hG : IsLiftedFiveTerm G) (h : ∀ i, (F i).z = (G i).z) :
    (F 2).p - (G 2).p = (F 1).p - (G 1).p - ((F 0).p - (G 0).p) ∧
    (F 3).p - (G 3).p = (F 1).p - (G 1).p - ((F 0).p - (G 0).p) + ((F 1).q - (G 1).q) -
      ((F 0).q - (G 0).q) ∧
    (F 3).q - (G 3).q = (F 2).q - (G 2).q - ((F 1).q - (G 1).q) ∧
    (F 4).p - (G 4).p = (F 1).q - (G 1).q - ((F 0).q - (G 0).q) ∧
    (F 4).q - (G 4).q = (F 2).q - (G 2).q - ((F 1).q - (G 1).q) - ((F 0).p - (G 0).p) := by
  obtain ⟨-, k₂, k₃, l₃, k₄, l₄⟩ := hF
  obtain ⟨-, m₂, m₃, n₃, m₄, n₄⟩ := hG
  have hπ : (π : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero
  simp only [Flattening.logParam, Matrix.cons_val, h] at k₂ k₃ l₃ k₄ l₄ m₂ m₃ n₃ m₄ n₄
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> apply Int.cast_injective (α := ℂ) <;>
    apply mul_right_cancel₀ hπ <;> push_cast
  · linear_combination k₂ - m₂
  · linear_combination k₃ - m₃
  · linear_combination l₃ - n₃
  · linear_combination k₄ - m₄
  · linear_combination l₄ - n₄

end FurtherTheory.FlattenedBlochGroup
