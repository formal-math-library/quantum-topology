/-
The preliminary framed Kontsevich integral of the round unknot with a horizontal framing, in every
degree.
-/
import Canon.Kontsevich.PreliminaryFramed
import Canon.Lemmas.Kontsevich.Milnor.Hierarchy.Insertion
import Canon.Lemmas.Kontsevich.ShearPush
import Canon.Lemmas.FurtherNotions.FramedIntegral.NestedChords
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# The round unknot and its sheared copies in every degree

The framed knots `Kontsevich.shearRound a b` are the round unknot with the horizontal unit vector
`(cos (b + a t), sin (b + a t), 0)` at the height `t`. A point of the copy `K_ε` has the height of
the point of `K` from which it comes, so the chords of a pairing at decreasing heights are nested
on the circle of parameters, and their diagram is a power of the diagram `Θ` with one chord. The
iterated integrals of one function over decreasing heights are the powers of its integral, divided
by factorials. So `Z(K, K_ε)` is the exponential of its term of degree one.

-/

noncomputable section

namespace ComparisonTheorems.FramedIntegral

open ChordDiagram Kontsevich MeasureTheory Set Topology

variable {m : ℕ}

/-- The parameter in `(-π/2, 3π/2)` of the rising (`true`) or the falling (`false`) point of height
`t` of the round circle. -/
def roundFoot (t : ℝ) (u : Bool) : ℝ := bif u then Real.arcsin t else Real.pi - Real.arcsin t

/-- The parameters `upFoot` and `downFoot` are the representatives in `[0, 2π)`. -/
theorem toIcoMod_roundFoot {t : ℝ} (h1 : -1 < t) (h2 : t < 1) (u : Bool) :
    toIcoMod Real.two_pi_pos 0 (roundFoot t u) = bif u then upFoot t else downFoot t := by
  have hpi := Real.pi_pos
  have ha := Real.neg_pi_div_two_lt_arcsin.2 h1
  have hb := Real.arcsin_lt_pi_div_two.2 h2
  rw [toIcoMod_eq_iff]
  cases u
  · exact ⟨⟨(downFoot_pos h2).le, by rw [zero_add]; exact downFoot_lt_two_pi h1⟩, 0, by
      simp [roundFoot, downFoot]⟩
  · refine ⟨⟨upFoot_nonneg h1, by rw [zero_add]; exact upFoot_lt_two_pi h2⟩,
      if 0 ≤ t then 0 else -1, ?_⟩
    unfold upFoot roundFoot
    split_ifs <;> simp

/-- The parameters of `roundFoot` lie in the window `[-π/2, 3π/2)`. -/
theorem toIcoMod_roundFoot_self {t : ℝ} (h1 : -1 < t) (h2 : t < 1) (u : Bool) :
    toIcoMod Real.two_pi_pos (-(Real.pi / 2)) (roundFoot t u) = roundFoot t u := by
  have hpi := Real.pi_pos
  have ha := Real.neg_pi_div_two_lt_arcsin.2 h1
  have hb := Real.arcsin_lt_pi_div_two.2 h2
  rw [toIcoMod_eq_self]
  cases u <;> simp only [roundFoot, cond_true, cond_false] <;> constructor <;> linarith

/-- Half a turn of the circle minus the height angle: the distance of the two points of the height
`t` from the highest point. -/
theorem abs_roundFoot_sub (t : ℝ) (u : Bool) :
    |roundFoot t u - Real.pi / 2| = Real.pi / 2 - Real.arcsin t := by
  have h := Real.arcsin_le_pi_div_two t
  cases u
  · rw [abs_of_nonneg] <;> simp only [roundFoot, cond_false] <;> linarith
  · rw [abs_of_nonpos] <;> simp only [roundFoot, cond_true] <;> linarith

/-- The diagram of a choice `x` of a rising or a falling point on each of the two curves at each of
`m` decreasing heights: it does not depend on the heights. -/
def roundDiagram (x : Fin m → Bool × Bool) : OnCircles 1 :=
  ofEndpoints fun j s => ((0 : Fin 1),
    bif bif s then (x j).2 else (x j).1 then -((j : ℝ) + 1) else (j : ℝ) + 1)

/-- The diagram of the pairing that a choice of rising and falling points gives at the decreasing
heights `τ`. -/
theorem diagram_shearPair {τ : Fin m → ℝ} (hτ : StrictAnti τ) (h : ∀ j, -1 < τ j ∧ τ j < 1)
    (x : Fin m → Bool × Bool) :
    preliminaryFramedIntegral.diagram (fun j => shearPair (τ j) (x j)) = roundDiagram x := by
  have e1 : preliminaryFramedIntegral.diagram (fun j => shearPair (τ j) (x j)) =
      ofEndpoints fun j s => ((0 : Fin 1), toIcoMod Real.two_pi_pos 0
        (roundFoot (τ j) (bif s then (x j).2 else (x j).1))) := by
    unfold preliminaryFramedIntegral.diagram
    congr 1
    funext j s
    rw [toIcoMod_roundFoot (h j).1 (h j).2]
    cases s <;> rfl
  have e2 := ofEndpoints_toIcoMod Real.two_pi_pos
    (fun j s => ((0 : Fin 1), roundFoot (τ j) (bif s then (x j).2 else (x j).1)))
    fun _ => -(Real.pi / 2)
  rw [e1, ← e2]
  refine ofEndpoints_congr (fun _ _ => rfl) fun j s j' s' _ => ?_
  show toIcoMod _ _ _ ≤ toIcoMod _ _ _ ↔ _
  rw [toIcoMod_roundFoot_self (h j).1 (h j).2, toIcoMod_roundFoot_self (h j').1 (h j').2]
  have hle : Real.arcsin (τ j) ≤ Real.arcsin (τ j') ↔ (j' : ℝ) ≤ j := by
    rw [Real.strictMonoOn_arcsin.le_iff_le ⟨(h j).1.le, (h j).2.le⟩ ⟨(h j').1.le, (h j').2.le⟩,
      hτ.le_iff_ge, Nat.cast_le, Fin.val_fin_le]
  have hle' : Real.arcsin (τ j') ≤ Real.arcsin (τ j) ↔ (j : ℝ) ≤ j' := by
    rw [Real.strictMonoOn_arcsin.le_iff_le ⟨(h j').1.le, (h j').2.le⟩ ⟨(h j).1.le, (h j).2.le⟩,
      hτ.le_iff_ge, Nat.cast_le, Fin.val_fin_le]
  have hb := Real.arcsin_lt_pi_div_two.2 (h j).2
  have hb' := Real.arcsin_lt_pi_div_two.2 (h j').2
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hj' : (0 : ℝ) ≤ j' := Nat.cast_nonneg _
  show _ ↔ (bif bif s then (x j).2 else (x j).1 then -((j : ℝ) + 1) else (j : ℝ) + 1) ≤
    bif bif s' then (x j').2 else (x j').1 then -((j' : ℝ) + 1) else (j' : ℝ) + 1
  cases (bif s then (x j).2 else (x j).1) <;> cases (bif s' then (x j').2 else (x j').1) <;>
    simp only [roundFoot, cond_true, cond_false]
  · rw [sub_le_sub_iff_left, hle', add_le_add_iff_right]
  · constructor <;> intro <;> linarith
  · constructor <;> intro <;> linarith
  · rw [hle, neg_le_neg_iff, add_le_add_iff_right]

/-- The class of the diagram of a choice of points at `m` decreasing heights is `Θ ^ m`. -/
theorem of_roundDiagram (x : Fin m → Bool × Bool) :
    Space.of ℂ (roundDiagram x) = Space.of ℂ theta ^ m :=
  of_ofEndpoints_nested _ 0 (fun j => (j : ℝ) + 1) (fun i j hij => by simpa using hij)
    (fun j => by positivity) fun j s => by
      have hj : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
      rw [sub_zero]
      cases (bif s then (x j).2 else (x j).1) <;>
        simp only [cond_true, cond_false, abs_neg, abs_of_nonneg hj]

/-- **Iterated integrals of one function.** The integral of `g (τ 0) ⋯ g (τ (m - 1))` over the
decreasing sequences `τ` is the `m`-th power of the integral of `g`, divided by `m!`. -/
theorem setIntegral_strictAnti_prod {g : ℝ → ℂ} (hg : Integrable g) (m : ℕ) :
    ∫ τ in {τ : Fin m → ℝ | StrictAnti τ}, ∏ j, g (τ j) = (∫ t, g t) ^ m / (m.factorial : ℂ) := by
  induction m with
  | zero =>
    have hset : {τ : Fin 0 → ℝ | StrictAnti τ} = univ :=
      eq_univ_of_forall fun τ => Subsingleton.strictAnti τ
    have hv : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac fun i => i.elim0 := by
      rw [volume_pi]
      exact Measure.pi_of_empty _ _
    rw [hset, Measure.restrict_univ, hv]
    simp
  | succ m ih =>
    have hG : Integrable fun p : ℝ × (Fin m → ℝ) => g p.1 * ∏ j, g (p.2 j) :=
      hg.mul_prod (Integrable.fintype_prod fun _ => hg)
    have h1 := Milnor.sum_setIntegral_strictAnti_insertNth hG
    have h2 : ∀ i : Fin (m + 1),
        ∫ p in {p : ℝ × (Fin m → ℝ) | StrictAnti (i.insertNth p.1 p.2 : Fin (m + 1) → ℝ)},
          g p.1 * ∏ j, g (p.2 j) = ∫ τ in {τ : Fin (m + 1) → ℝ | StrictAnti τ}, ∏ j, g (τ j) := by
      intro i
      rw [← Milnor.setIntegral_strictAnti_succAbove i fun p => g p.1 * ∏ j, g (p.2 j)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
      exact (Fin.prod_univ_succAbove (fun j => g (τ j)) i).symm
    simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have h3 : ∫ s, ∫ τ' in {τ' : Fin m → ℝ | StrictAnti τ'}, g s * ∏ j, g (τ' j) =
        (∫ t, g t) * ((∫ t, g t) ^ m / (m.factorial : ℂ)) := by
      simp only [integral_const_mul, ih, integral_mul_const]
    rw [h3] at h1
    have hm : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 m.succ_ne_zero
    have hf : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 m.factorial_ne_zero
    rw [Nat.factorial_succ, Nat.cast_mul, eq_div_iff (mul_ne_zero hm hf)]
    linear_combination (m.factorial : ℂ) * h1 + (∫ t, g t) ^ (m + 1) * (mul_inv_cancel₀ hf)

/-! ### The weights of the pairs of a level -/

variable (a b : ℝ) {ε : ℝ}

/-- The weight of the pair of points `y` of the round circle and its sheared copy at the height
`t`. -/
def roundWeight (ε t : ℝ) (y : Bool × Bool) : ℂ :=
  pushWeight roundCurve (shearCurve a b ε) (shearPair t y)

/-- The sum of the four weights of a level. -/
theorem sum_roundWeight (hε : ε ≠ 0) {t : ℝ} (h1 : -1 < t) (h2 : t < 1)
    (hd : shearDen a b ε t ≠ 0) :
    ∑ y, roundWeight a b ε t y =
      2 * (a * Complex.I) + -1 * (shearNum a b ε t / shearDen a b ε t) := by
  unfold roundWeight
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  simp only [shearPair, cond_true, cond_false]
  rw [pushWeight_shear_up_up a b hε h1 h2, pushWeight_shear_down_down a b hε h1 h2,
    pushWeight_shear_up_down a b ε h1 h2, pushWeight_shear_down_up a b ε h1 h2,
    ← shearCross_add h1 h2 hd]
  ring

/-- The form of a chord from a rising to a falling point is integrable over the heights. -/
theorem integrableOn_shearCross (hg : ∀ t ∈ Icc (-1 : ℝ) 1, shearDen a b ε t ≠ 0) {δ : ℝ}
    (hδ : δ ^ 2 = 1) : IntegrableOn (shearCross a b ε δ) (Ioo (-1) 1) := by
  have h1 : IntegrableOn (fun x : ℝ => 1 / Real.sqrt (1 - x ^ 2)) (Ioo (-1) 1) :=
    (intervalIntegral.integrableOn_deriv_of_nonneg (g := Real.arcsin)
      Real.continuous_arcsin.continuousOn
      (fun x hx => Real.hasDerivAt_arcsin hx.1.ne' hx.2.ne)
      (fun x _ => div_nonneg zero_le_one (Real.sqrt_nonneg _))).mono_set Ioo_subset_Ioc_self
  have hh : Continuous halfChord := by
    unfold halfChord
    fun_prop
  set D : ℝ → ℂ := fun t => ((δ * (2 * halfChord t) : ℝ) : ℂ) - shearChord a b ε t with hD
  have hDc : Continuous D :=
    (Complex.continuous_ofReal.comp (continuous_const.mul (continuous_const.mul hh))).sub
      (continuous_shearChord a b ε)
  have hD0 : ∀ t ∈ Icc (-1 : ℝ) 1, D t ≠ 0 := by
    intro t ht h
    refine hg t ht ?_
    have hsq : (halfChord t : ℂ) ^ 2 = 1 - (t : ℂ) ^ 2 := by exact_mod_cast halfChord_sq ht.1 ht.2
    have hδ' : (δ : ℂ) ^ 2 = 1 := by exact_mod_cast hδ
    have h' : ((δ * (2 * halfChord t) : ℝ) : ℂ) = shearChord a b ε t := sub_eq_zero.1 h
    unfold shearDen
    rw [← h']
    push_cast
    linear_combination (-4 : ℂ) * hsq - 4 * (halfChord t : ℂ) ^ 2 * hδ'
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (by norm_num))
    hDc.norm.continuousOn (s := Icc (-1 : ℝ) 1)
  have hc : 0 < ‖D t₀‖ := norm_pos_iff.2 (hD0 t₀ ht₀)
  refine Integrable.mono' (h1.mul_const ((2 + |a| * |ε|) / ‖D t₀‖)) ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    have hN : Measurable fun t : ℝ => -((δ * (2 * t / halfChord t) : ℝ) : ℂ) -
        a * Complex.I * shearChord a b ε t :=
      (Complex.measurable_ofReal.comp
        (((measurable_id.const_mul 2).div hh.measurable).const_mul δ)).neg.sub
        ((continuous_shearChord a b ε).measurable.const_mul _)
    exact hN.div hDc.measurable
  · refine (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun t ht => ?_)
    have hx := halfChord_pos ht.1 ht.2
    have hx1 : halfChord t ≤ 1 := Real.sqrt_le_one.2 (by nlinarith)
    have hδ1 : |δ| = 1 := by
      rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, hδ, one_pow]
    have hnum : ‖-((δ * (2 * t / halfChord t) : ℝ) : ℂ) - a * Complex.I * shearChord a b ε t‖ ≤
        1 / halfChord t * (2 + |a| * |ε|) := by
      refine (norm_sub_le _ _).trans ?_
      have e1 : ‖-((δ * (2 * t / halfChord t) : ℝ) : ℂ)‖ ≤ 1 / halfChord t * 2 := by
        rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_mul, hδ1, one_mul, abs_div,
          abs_of_pos hx, abs_mul, abs_two, div_mul_eq_mul_div, one_mul]
        exact div_le_div_of_nonneg_right
          (by nlinarith [abs_le.2 ⟨ht.1.le, ht.2.le⟩]) hx.le
      have e2 : ‖(a : ℂ) * Complex.I * shearChord a b ε t‖ ≤ 1 / halfChord t * (|a| * |ε|) := by
        unfold shearChord
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_exp_ofReal_mul_I, mul_one,
          mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        exact le_mul_of_one_le_left (by positivity) ((one_le_div hx).2 hx1)
      rw [mul_add]
      exact add_le_add e1 e2
    calc ‖shearCross a b ε δ t‖ = _ / ‖D t‖ := norm_div _ _
      _ ≤ 1 / halfChord t * (2 + |a| * |ε|) / ‖D t₀‖ :=
        div_le_div₀ (by positivity) hnum hc (hmin ⟨ht.1.le, ht.2.le⟩)
      _ = 1 / halfChord t * ((2 + |a| * |ε|) / ‖D t₀‖) := mul_div_assoc _ _ _

/-- The weights of the pairs of points are integrable over the heights. -/
theorem integrableOn_roundWeight (hε : ε ≠ 0)
    (hg : ∀ t ∈ Icc (-1 : ℝ) 1, shearDen a b ε t ≠ 0) (y : Bool × Bool) :
    IntegrableOn (fun t => roundWeight a b ε t y) (Ioo (-1) 1) := by
  have hc : IntegrableOn (fun _ : ℝ => (a : ℂ) * Complex.I) (Ioo (-1) 1) :=
    integrableOn_const (by simp)
  unfold roundWeight
  rcases y with ⟨_ | _, _ | _⟩
  · exact hc.congr_fun (fun t ht => (pushWeight_shear_down_down a b hε ht.1 ht.2).symm)
      measurableSet_Ioo
  · exact (integrableOn_shearCross a b hg (δ := -1) (by norm_num)).neg.congr_fun
      (fun t ht => (pushWeight_shear_down_up a b ε ht.1 ht.2).symm) measurableSet_Ioo
  · exact (integrableOn_shearCross a b hg (δ := 1) (by norm_num)).neg.congr_fun
      (fun t ht => (pushWeight_shear_up_down a b ε ht.1 ht.2).symm) measurableSet_Ioo
  · exact hc.congr_fun (fun t ht => (pushWeight_shear_up_up a b hε ht.1 ht.2).symm)
      measurableSet_Ioo

/-! ### The integral in every degree -/

/-- The pairs of the level `t`: one of the two points of the circle and one of the two points of its
copy. -/
theorem isPair_shearRound_iff (h₁ : Real.sin (b + a) ≠ 0) (h₂ : Real.sin (b - a) ≠ 0) {t : ℝ}
    (h : -1 < t ∧ t < 1) (q : ℝ × ℝ) :
    preliminaryFramedIntegral.IsPair (shearRound a b h₁ h₂) ε t q ↔ ∃ y, shearPair t y = q := by
  have h' := pushPair_shear_iff a b ε h q
  rw [← shiftPoint_shearRound a b h₁ h₂] at h'
  refine Iff.trans h' ⟨?_, ?_⟩
  · obtain ⟨q₁, q₂⟩ := q
    rintro ⟨rfl | rfl, rfl | rfl⟩
    exacts [⟨(true, true), rfl⟩, ⟨(true, false), rfl⟩, ⟨(false, true), rfl⟩, ⟨(false, false), rfl⟩]
  · rintro ⟨⟨_ | _, _ | _⟩, rfl⟩
    exacts [⟨Or.inr rfl, Or.inr rfl⟩, ⟨Or.inr rfl, Or.inl rfl⟩, ⟨Or.inl rfl, Or.inr rfl⟩,
      ⟨Or.inl rfl, Or.inl rfl⟩]

/-- The pairings at heights between `-1` and `1` with a given diagram are given by choices of a
rising or a falling point on each of the two curves. -/
theorem setOf_pairing_shearRound_eq (h₁ : Real.sin (b + a) ≠ 0) (h₂ : Real.sin (b - a) ≠ 0)
    {τ : Fin m → ℝ} (hτ : StrictAnti τ) (h : ∀ j, -1 < τ j ∧ τ j < 1) (D : OnCircles 1) :
    {P : Fin m → ℝ × ℝ |
        (∀ j, preliminaryFramedIntegral.IsPair (shearRound a b h₁ h₂) ε (τ j) (P j)) ∧
          preliminaryFramedIntegral.diagram P = D} =
      (fun (x : Fin m → Bool × Bool) j => shearPair (τ j) (x j)) '' {x | roundDiagram x = D} := by
  ext P
  constructor
  · rintro ⟨hP, hD⟩
    choose x hx using fun j => (isPair_shearRound_iff a b h₁ h₂ (h j) (P j)).1 (hP j)
    have hPx : (fun j => shearPair (τ j) (x j)) = P := funext hx
    exact ⟨x, by rw [mem_ofPred_eq, ← diagram_shearPair hτ h, hPx, hD], hPx⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨fun j => (isPair_shearRound_iff a b h₁ h₂ (h j) _).2 ⟨x j, rfl⟩,
      (diagram_shearPair hτ h x).trans hx⟩

/-- The weight of a pair of a level between `-1` and `1`, and zero at all other heights. -/
def levelWeight (ε : ℝ) (y : Bool × Bool) : ℝ → ℂ :=
  (Ioo (-1) 1).indicator fun t => roundWeight a b ε t y

/-- The extended weights are integrable. -/
theorem integrable_levelWeight (hε : ε ≠ 0) (hg : ∀ t ∈ Icc (-1 : ℝ) 1, shearDen a b ε t ≠ 0)
    (y : Bool × Bool) : Integrable (levelWeight a b ε y) :=
  (integrable_indicator_iff measurableSet_Ioo).2 (integrableOn_roundWeight a b hε hg y)

/-- The integrand of the coefficient of a chord diagram at heights between `-1` and `1`. -/
theorem finsum_pairing_shearRound (h₁ : Real.sin (b + a) ≠ 0) (h₂ : Real.sin (b - a) ≠ 0)
    {τ : Fin m → ℝ} (hτ : StrictAnti τ) (h : ∀ j, τ j ∈ Ioo (-1 : ℝ) 1) (D : OnCircles 1) :
    ∑ᶠ P ∈ {P : Fin m → ℝ × ℝ |
        (∀ j, preliminaryFramedIntegral.IsPair (shearRound a b h₁ h₂) ε (τ j) (P j)) ∧
          preliminaryFramedIntegral.diagram P = D},
      ∏ j, (preliminaryFramedIntegral.sign ((shearRound a b h₁ h₂).toFun 0) (P j).1 *
        preliminaryFramedIntegral.sign
          (preliminaryFramedIntegral.copy (shearRound a b h₁ h₂) ε) (P j).2 *
        preliminaryFramedIntegral.pairForm (shearRound a b h₁ h₂) ε (P j)) =
      ∑ x : Fin m → Bool × Bool with roundDiagram x = D,
        ∏ j, levelWeight a b ε (x j) (τ j) := by
  have hw : ∀ q : ℝ × ℝ, preliminaryFramedIntegral.sign ((shearRound a b h₁ h₂).toFun 0) q.1 *
      preliminaryFramedIntegral.sign
        (preliminaryFramedIntegral.copy (shearRound a b h₁ h₂) ε) q.2 *
      preliminaryFramedIntegral.pairForm (shearRound a b h₁ h₂) ε q =
        pushWeight roundCurve (shearCurve a b ε) q := by
    intro q
    rw [← shiftPoint_shearRound a b h₁ h₂]
    rfl
  have hinj : Function.Injective fun (x : Fin m → Bool × Bool) j => shearPair (τ j) (x j) :=
    fun x y hxy => funext fun j => shearPair_injective (h j).1 (h j).2 (congrFun hxy j)
  simp only [hw]
  rw [setOf_pairing_shearRound_eq a b h₁ h₂ hτ h D, finsum_mem_image hinj.injOn,
    finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)]
  refine Finset.sum_congr (by ext x; simp) fun x _ => Finset.prod_congr rfl fun j _ => ?_
  exact (indicator_of_mem (h j) fun t => roundWeight a b ε t (x j)).symm

/-- The levels of the round unknot with a horizontal framing are the decreasing sequences of
heights between `-1` and `1`. -/
theorem levels_shearRound (h₁ : Real.sin (b + a) ≠ 0) (h₂ : Real.sin (b - a) ≠ 0) :
    preliminaryFramedIntegral.levels (shearRound a b h₁ h₂) ε m =
      {τ | StrictAnti τ} ∩ univ.pi fun _ => Ioo (-1) 1 := by
  have h : ∀ t, preliminaryFramedIntegral.IsRegularLevel (shearRound a b h₁ h₂) ε t ↔
      -1 < t ∧ t < 1 := by
    intro t
    have h := pushLevel_shear_iff a b ε t
    rw [← shiftPoint_shearRound a b h₁ h₂] at h
    exact h
  ext τ
  simp only [preliminaryFramedIntegral.levels, h, mem_ofPred_eq, mem_inter_iff, mem_univ_pi,
    mem_Ioo]

/-- The coefficient of a chord diagram in `Z(K, K_ε)` for the round unknot with a horizontal
framing. -/
theorem coefficient_shearRound (h₁ : Real.sin (b + a) ≠ 0) (h₂ : Real.sin (b - a) ≠ 0)
    (hε : ε ≠ 0) (hg : ∀ t ∈ Icc (-1 : ℝ) 1, shearDen a b ε t ≠ 0) (D : OnCircles 1) :
    preliminaryFramedIntegral.coefficient (shearRound a b h₁ h₂) ε m D =
      ((4 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m * ∑ x : Fin m → Bool × Bool with roundDiagram x = D,
        ∫ τ in {τ : Fin m → ℝ | StrictAnti τ}, ∏ j, levelWeight a b ε (x j) (τ j) := by
  have hS : MeasurableSet {τ : Fin m → ℝ | StrictAnti τ} := Invariance.measurableSet_strictAnti m
  have hLm : MeasurableSet ({τ : Fin m → ℝ | StrictAnti τ} ∩ univ.pi fun _ => Ioo (-1) 1) :=
    hS.inter (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)
  have h0 : ∀ τ ∈ {τ : Fin m → ℝ | StrictAnti τ} \
      ({τ : Fin m → ℝ | StrictAnti τ} ∩ univ.pi fun _ => Ioo (-1) 1),
      ∑ x : Fin m → Bool × Bool with roundDiagram x = D,
        ∏ j, levelWeight a b ε (x j) (τ j) = 0 := by
    intro τ hτ
    obtain ⟨j, hj⟩ : ∃ j, τ j ∉ Ioo (-1 : ℝ) 1 := by
      by_contra! h
      exact hτ.2 ⟨hτ.1, mem_univ_pi.2 h⟩
    exact Finset.sum_eq_zero fun x _ =>
      Finset.prod_eq_zero (Finset.mem_univ j) (indicator_of_notMem hj _)
  have hF := setIntegral_congr_fun (μ := volume) hLm fun τ hτ =>
    finsum_pairing_shearRound (ε := ε) a b h₁ h₂ hτ.1 (mem_univ_pi.1 hτ.2) D
  have hG := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume) hS
    inter_subset_left h0
  have hI := integral_finsetSum (μ := volume.restrict {τ : Fin m → ℝ | StrictAnti τ})
    {x : Fin m → Bool × Bool | roundDiagram x = D}
    (f := fun x τ => ∏ j, levelWeight a b ε (x j) (τ j))
    fun x _ => (Integrable.fintype_prod fun j =>
      integrable_levelWeight a b hε hg (x j)).integrableOn
  unfold preliminaryFramedIntegral.coefficient
  rw [levels_shearRound, hF, ← hG, hI]

/-- The sum over all choices of points of the integrals over the decreasing sequences of heights. -/
theorem sum_setIntegral_levelWeight (hε : ε ≠ 0)
    (hg : ∀ t ∈ Icc (-1 : ℝ) 1, shearDen a b ε t ≠ 0) (m : ℕ) :
    ∑ x : Fin m → Bool × Bool, ∫ τ in {τ : Fin m → ℝ | StrictAnti τ},
      ∏ j, levelWeight a b ε (x j) (τ j) =
      (∫ t, ∑ y, levelWeight a b ε y t) ^ m / (m.factorial : ℂ) := by
  have hI := integral_finsetSum (μ := volume.restrict {τ : Fin m → ℝ | StrictAnti τ})
    Finset.univ (f := fun (x : Fin m → Bool × Bool) τ => ∏ j, levelWeight a b ε (x j) (τ j))
    fun x _ => (Integrable.fintype_prod fun j =>
      integrable_levelWeight a b hε hg (x j)).integrableOn
  have hs : Integrable fun t => ∑ y, levelWeight a b ε y t :=
    integrable_finsetSum Finset.univ fun y _ => integrable_levelWeight a b hε hg y
  rw [← hI, ← setIntegral_strictAnti_prod hs m]
  simp only [Finset.prod_univ_sum, Fintype.piFinset_univ]

/-- **The round unknot with a horizontal framing.** The integral `Z(K, K_ε)` is the exponential of
its term of degree one, a multiple of the diagram `Θ` with one chord. -/
theorem preliminaryFramedIntegral_shearRound_apply (h₁ : Real.sin (b + a) ≠ 0)
    (h₂ : Real.sin (b - a) ≠ 0) (hε : ε ≠ 0)
    (hg : ∀ t ∈ Icc (-1 : ℝ) 1, shearDen a b ε t ≠ 0) (m : ℕ) :
    (preliminaryFramedIntegral (shearRound a b h₁ h₂) ε m : Space ℂ 1) =
      (((4 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∫ t, ∑ y, levelWeight a b ε y t) ^ m /
        (m.factorial : ℂ)) • Space.of ℂ theta ^ m := by
  change preliminaryFramedIntegral.term (shearRound a b h₁ h₂) ε m = _
  unfold preliminaryFramedIntegral.term
  have h1 : ∑ᶠ (D : OnCircles 1) (_ : D.order = m),
      preliminaryFramedIntegral.coefficient (shearRound a b h₁ h₂) ε m D • Space.of ℂ D =
      ∑ D ∈ OnCircles.ofOrder 1 m,
        preliminaryFramedIntegral.coefficient (shearRound a b h₁ h₂) ε m D • Space.of ℂ D := by
    rw [← finsum_mem_coe_finset]
    exact finsum_congr fun D => by
      simp only [Finset.mem_coe, OnCircles.mem_ofOrder]
  have h2 : ∀ x : Fin m → Bool × Bool, roundDiagram x ∈ OnCircles.ofOrder 1 m := fun x =>
    OnCircles.mem_ofOrder.2 (order_ofEndpoints _)
  rw [h1, mul_pow, mul_div_assoc, ← sum_setIntegral_levelWeight a b hε hg, Finset.mul_sum,
    Finset.sum_smul, ← Finset.sum_fiberwise_of_maps_to fun x _ => h2 x]
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [coefficient_shearRound a b h₁ h₂ hε hg, Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [← of_roundDiagram x, (Finset.mem_filter.1 hx).2]

/-- The sum of the four extended weights of a level. -/
theorem sum_levelWeight (hε : ε ≠ 0) (hg : ∀ t ∈ Icc (-1 : ℝ) 1, shearDen a b ε t ≠ 0) :
    (fun t => ∑ y, levelWeight a b ε y t) = (Ioo (-1 : ℝ) 1).indicator fun t =>
      2 * (a * Complex.I) + -1 * (shearNum a b ε t / shearDen a b ε t) := by
  funext t
  by_cases ht : t ∈ Ioo (-1 : ℝ) 1
  · simp only [levelWeight, indicator_of_mem ht]
    exact sum_roundWeight a b hε ht.1 ht.2 (hg t ⟨ht.1.le, ht.2.le⟩)
  · simp only [levelWeight, indicator_of_notMem ht, Finset.sum_const_zero]

/-! ### Framings with any number of turns -/

/-- The round unknot with the horizontal framing that makes `w` half turns from the lowest to the
highest point, on each half of the circle. -/
def turnRound (w : ℤ) : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1 :=
  shearRound (w * (Real.pi / 2)) ((w + 1) * (Real.pi / 2))
    (by
      have : ((w : ℝ) + 1) * (Real.pi / 2) + w * (Real.pi / 2) = Real.pi / 2 + w * Real.pi := by
        ring
      rw [this, Real.sin_add_int_mul_pi, Real.sin_pi_div_two, mul_one]
      exact zpow_ne_zero _ (by norm_num))
    (by
      have : ((w : ℝ) + 1) * (Real.pi / 2) - w * (Real.pi / 2) = Real.pi / 2 := by
        ring
      rw [this, Real.sin_pi_div_two]
      exact one_ne_zero)

/-- The square of the horizontal vector of the framing of `turnRound`. -/
theorem shearChord_turn_sq (w : ℤ) (ε t : ℝ) :
    shearChord (w * (Real.pi / 2)) ((w + 1) * (Real.pi / 2)) ε t ^ 2 =
      -(((ε ^ 2 : ℝ) : ℂ) * Complex.exp (((w * Real.pi * (1 + t) : ℝ) : ℂ) * Complex.I)) := by
  unfold shearChord
  rw [mul_pow, ← Complex.exp_nat_mul]
  have : ((2 : ℕ) : ℂ) *
      ((((w + 1) * (Real.pi / 2) + w * (Real.pi / 2) * t : ℝ) : ℂ) * Complex.I) =
      ((w * Real.pi * (1 + t) : ℝ) : ℂ) * Complex.I + Real.pi * Complex.I := by
    push_cast
    ring
  rw [this, Complex.exp_add, Complex.exp_pi_mul_I]
  push_cast
  ring

/-- The cosine lies above the line of slope `-1` through its highest point. -/
theorem one_sub_abs_le_cos (x : ℝ) : 1 - |x| ≤ Real.cos x := by
  rcases le_total |x| 2 with h | h
  · have h1 := Real.one_sub_sq_div_two_le_cos (x := x)
    rw [← sq_abs] at h1
    nlinarith [abs_nonneg x]
  · linarith [Real.neg_one_le_cos x]

/-- For small `ε` the function `shearDen` of `turnRound` has a positive real part. -/
theorem shearDen_turn_mem_slitPlane (w : ℤ) (hε : ε ≠ 0) (h : ε ^ 2 * |(w : ℝ)| ≤ 1) :
    ∀ t ∈ Icc (-1 : ℝ) 1,
      shearDen (w * (Real.pi / 2)) ((w + 1) * (Real.pi / 2)) ε t ∈ Complex.slitPlane := by
  intro t ht
  have hre : (shearDen (w * (Real.pi / 2)) ((w + 1) * (Real.pi / 2)) ε t).re =
      4 * (1 - t ^ 2) + ε ^ 2 * Real.cos (w * Real.pi * (1 + t)) := by
    unfold shearDen
    rw [shearChord_turn_sq, Complex.sub_re, Complex.ofReal_re, Complex.neg_re,
      Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    ring
  have hpi := Real.pi_le_four
  have hpi0 := Real.pi_pos
  have hε2 : 0 < ε ^ 2 := by positivity
  have key : ∀ u : ℝ, 0 ≤ u → u ≤ 1 - t ^ 2 →
      Real.cos (w * Real.pi * (1 + t)) = Real.cos (w * Real.pi * u) →
      0 < 4 * (1 - t ^ 2) + ε ^ 2 * Real.cos (w * Real.pi * (1 + t)) := by
    intro u hu hut hcos
    have h1 := one_sub_abs_le_cos (w * Real.pi * u)
    rw [abs_mul, abs_mul, abs_of_pos hpi0, abs_of_nonneg hu] at h1
    have h2 : ε ^ 2 * (|(w : ℝ)| * Real.pi * u) ≤ 4 * u := by
      have : ε ^ 2 * (|(w : ℝ)| * Real.pi * u) = ε ^ 2 * |(w : ℝ)| * (Real.pi * u) := by ring
      rw [this]
      have h3 : Real.pi * u ≤ 4 * u := mul_le_mul_of_nonneg_right hpi hu
      have h4 : 0 ≤ Real.pi * u := by positivity
      have h5 : 0 ≤ ε ^ 2 * |(w : ℝ)| := by positivity
      nlinarith
    rw [hcos]
    nlinarith
  rw [Complex.mem_slitPlane_iff]
  left
  rw [hre]
  rcases le_total t 0 with h0 | h0
  · exact key (1 + t) (by linarith [ht.1]) (by nlinarith [ht.1]) rfl
  · refine key (1 - t) (by linarith [ht.2]) (by nlinarith [ht.2]) ?_
    have : (w : ℝ) * Real.pi * (1 + t) = w * (2 * Real.pi) - w * Real.pi * (1 - t) := by ring
    rw [this, Real.cos_int_mul_two_pi_sub]

/-- **The round unknot with any framing number.** If the horizontal framing makes `w` half turns on
each half of the circle, then `Z(K, K_ε)` is `exp (w Θ / 2)` for all small `ε`. -/
theorem preliminaryFramedIntegral_turnRound_apply (w : ℤ) (hε : ε ≠ 0)
    (h : ε ^ 2 * |(w : ℝ)| ≤ 1) (m : ℕ) :
    (preliminaryFramedIntegral (turnRound w) ε m : Space ℂ 1) =
      (((w : ℂ) / 2) ^ m / (m.factorial : ℂ)) • Space.of ℂ theta ^ m := by
  have hg := shearDen_turn_mem_slitPlane w hε h
  have hg0 := fun t ht => Complex.slitPlane_ne_zero (hg t ht)
  have hlog : shearDen (w * (Real.pi / 2)) ((w + 1) * (Real.pi / 2)) ε 1 =
      shearDen (w * (Real.pi / 2)) ((w + 1) * (Real.pi / 2)) ε (-1) := by
    unfold shearDen
    rw [shearChord_turn_sq, shearChord_turn_sq]
    have e1 : ((w * Real.pi * (1 + 1) : ℝ) : ℂ) * Complex.I =
        (w : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      ring
    rw [e1, Complex.exp_int_mul_two_pi_mul_I]
    norm_num
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  unfold turnRound
  rw [preliminaryFramedIntegral_shearRound_apply _ _ _ _ hε hg0, sum_levelWeight _ _ hε hg0,
    integral_indicator measurableSet_Ioo, integral_shear_of_sign _ _ ε (-1) hg, hlog, sub_self,
    mul_zero, add_zero]
  congr 3
  push_cast
  field_simp

/-- As `ε` tends to zero, `Z(K, K_ε)` is `exp (w Θ / 2)` in the end. -/
theorem eventually_preliminaryFramedIntegral_turnRound_apply (w : ℤ) (m : ℕ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), (preliminaryFramedIntegral (turnRound w) ε m : Space ℂ 1) =
      (((w : ℂ) / 2) ^ m / (m.factorial : ℂ)) • Space.of ℂ theta ^ m := by
  have hc : Filter.Tendsto (fun ε : ℝ => ε ^ 2 * |(w : ℝ)|) (𝓝[>] 0) (𝓝 0) := by
    have : ContinuousAt (fun ε : ℝ => ε ^ 2 * |(w : ℝ)|) 0 := by fun_prop
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hc.eventually (eventually_le_nhds zero_lt_one)] with ε h0 h1
  exact preliminaryFramedIntegral_turnRound_apply w (ne_of_gt h0) h1 m

end ComparisonTheorems.FramedIntegral

end
