/-
The round unknot with a horizontal framing: `Z(K, K_ε)` in every degree.
-/
import Canon.Kontsevich.Framed
import Canon.Lemmas.Kontsevich.FramedLimit.ChordFamilyBasic
import Canon.Lemmas.Kontsevich.Milnor.Hierarchy.Insertion
import Canon.Lemmas.Kontsevich.ShearPush
import Canon.Lemmas.FurtherNotions.PushOffIntegral.NeighbouringFeet
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# The round unknot with a horizontal framing

At every height four chords run from the round unknot with a horizontal framing to its copy, and no
two chords at different heights cross.  So the integral `Z(K, K_ε)` is the exponential of a multiple
of the diagram `Θ` with one chord.

## Main definitions

* `Kontsevich.ShearedUnknot.shearChords`: the four chords of a height.
* `Kontsevich.ShearedUnknot.turnRound`: the round unknot with a framing that makes `m` half turns on
  the way up.

## Main results

* `Kontsevich.ShearedUnknot.preliminaryFramedIntegral_shearRound`: the value of the integral.
* `Kontsevich.ShearedUnknot.preliminaryFramedIntegral_shearRound_of_lt`: it is `1` at distances
  larger than the diameter of the circle.
* `Kontsevich.ShearedUnknot.preliminaryFramedIntegral_turnRound`: it is `exp (m Θ / 2)` for `m` half
  turns and small distances.
-/

open ChordDiagram MeasureTheory

open Complex (I)

noncomputable section

namespace Kontsevich.ShearedUnknot

open FramedLimit

/-! ### The four chords of a level -/

/-- The chords between the round circle and its sheared copy: the rising or the falling point of the
circle and the rising or the falling point of the copy. -/
def shearChords (a b ε : ℝ) : ChordFamily (Bool × Bool) where
  form q := Set.indicator (Set.Ioo (-1) 1) fun t => (4 * (Real.pi : ℂ) * I)⁻¹ *
    pushWeight roundCurve (shearCurve a b ε) (shearPair t q)
  foot q s t := bif s then (shearPair t q).2 else (shearPair t q).1

/-- The feet of the chords depend measurably on the height. -/
theorem measurable_shearChords_foot (a b ε : ℝ) (q : Bool × Bool) (s : Bool) :
    Measurable ((shearChords a b ε).foot q s) := by
  have hu : Measurable upFoot := by
    unfold upFoot
    exact Measurable.ite (measurableSet_le measurable_const measurable_id)
      Real.measurable_arcsin (measurable_const.add Real.measurable_arcsin)
  have hd : Measurable downFoot := by
    unfold downFoot
    exact measurable_const.sub Real.measurable_arcsin
  obtain ⟨q₁, q₂⟩ := q
  cases s <;> cases q₁ <;> cases q₂ <;> first | exact hu | exact hd

variable {a b ε : ℝ}

/-! ### The forms are integrable -/

/-- The inverse of the half chord of a height is integrable. -/
theorem integrableOn_inv_halfChord : IntegrableOn (fun t => (halfChord t)⁻¹) (Set.Icc (-1) 1) := by
  rw [integrableOn_Icc_iff_integrableOn_Ioc]
  refine intervalIntegral.integrableOn_deriv_of_nonneg (g := Real.arcsin)
    Real.continuous_arcsin.continuousOn (fun t ht => ?_) fun t _ => ?_
  · have h := Real.hasDerivAt_arcsin (ne_of_gt ht.1) (ne_of_lt ht.2)
    rw [one_div] at h
    exact h
  · exact inv_nonneg.2 (Real.sqrt_nonneg _)

/-- The form of a chord from a rising to a falling point is integrable. -/
theorem integrableOn_shearCross {δ : ℝ} (hδ : |δ| = 1)
    (hg : ∀ t ∈ Set.Icc (-1 : ℝ) 1, shearDen a b ε t ≠ 0) :
    IntegrableOn (shearCross a b ε δ) (Set.Icc (-1) 1) := by
  have hδ2 : (δ : ℂ) ^ 2 = 1 := by
    have h : δ ^ 2 = 1 := by rw [← sq_abs, hδ, one_pow]
    exact_mod_cast h
  have hχ := continuous_shearChord a b ε
  have hh : Continuous halfChord := by
    unfold halfChord
    fun_prop
  -- the chord is not zero
  have hne : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      ((δ * (2 * halfChord t) : ℝ) : ℂ) - shearChord a b ε t ≠ 0 := by
    intro t ht h
    refine hg t ht ?_
    have hsq : (halfChord t : ℂ) ^ 2 = 1 - (t : ℂ) ^ 2 := by
      exact_mod_cast halfChord_sq ht.1 ht.2
    have hx : shearChord a b ε t = δ * (2 * halfChord t) := by
      push_cast at h
      linear_combination -h
    unfold shearDen
    rw [hx]
    push_cast
    linear_combination (-4 * (halfChord t : ℂ) ^ 2) * hδ2 - 4 * hsq
  have hden : ContinuousOn (fun t => (((δ * (2 * halfChord t) : ℝ) : ℂ) - shearChord a b ε t)⁻¹)
      (Set.Icc (-1) 1) :=
    ContinuousOn.inv₀ ((Complex.continuous_ofReal.comp (by fun_prop)).sub hχ).continuousOn hne
  have hnum : IntegrableOn (fun t => -((δ * (2 * t / halfChord t) : ℝ) : ℂ) -
      a * I * shearChord a b ε t) (Set.Icc (-1) 1) := by
    refine Integrable.sub (Integrable.neg (Integrable.ofReal ?_))
      (continuous_const.mul hχ).continuousOn.integrableOn_Icc
    have h := integrableOn_inv_halfChord.continuousOn_mul (g' := fun t => (halfChord t)⁻¹)
      (g := fun t => δ * (2 * t)) (by fun_prop) isCompact_Icc
    refine h.congr (Filter.Eventually.of_forall fun t => ?_)
    show δ * (2 * t) * (halfChord t)⁻¹ = δ * (2 * t / halfChord t)
    rw [div_eq_mul_inv, mul_assoc, mul_assoc]
  exact hnum.mul_continuousOn hden isCompact_Icc

/-- The forms of the four chords are integrable. -/
theorem integrable_shearChords_form (hε : ε ≠ 0)
    (hg : ∀ t ∈ Set.Icc (-1 : ℝ) 1, shearDen a b ε t ≠ 0) (q : Bool × Bool) :
    Integrable ((shearChords a b ε).form q) := by
  refine (integrable_indicator_iff measurableSet_Ioo).2 (Integrable.const_mul ?_ _)
  have hconst : IntegrableOn (fun _ => (a * I : ℂ)) (Set.Ioo (-1 : ℝ) 1) :=
    integrableOn_const measure_Ioo_lt_top.ne
  have hcross : ∀ {δ : ℝ}, |δ| = 1 → IntegrableOn (fun t => -shearCross a b ε δ t)
      (Set.Ioo (-1) 1) := fun hδ =>
    ((integrableOn_shearCross hδ hg).mono_set Set.Ioo_subset_Icc_self).neg
  obtain ⟨x, y⟩ := q
  cases x <;> cases y
  · exact hconst.congr_fun (fun t ht => (pushWeight_shear_down_down a b hε ht.1 ht.2).symm)
      measurableSet_Ioo
  · exact (hcross (by rw [abs_neg, abs_one])).congr_fun
      (fun t ht => (pushWeight_shear_down_up a b ε ht.1 ht.2).symm) measurableSet_Ioo
  · exact (hcross abs_one).congr_fun
      (fun t ht => (pushWeight_shear_up_down a b ε ht.1 ht.2).symm) measurableSet_Ioo
  · exact hconst.congr_fun (fun t ht => (pushWeight_shear_up_up a b hε ht.1 ht.2).symm)
      measurableSet_Ioo

/-! ### The sum over the pairings -/

variable (h₁ : Real.sin (b + a) ≠ 0) (h₂ : Real.sin (b - a) ≠ 0)

/-- The pairs of a level are the four pairs `shearPair`. -/
theorem isPair_shearRound_iff {t : ℝ} (ht : -1 < t ∧ t < 1) (q : ℝ × ℝ) :
    preliminaryFramedIntegral.IsPair (shearRound a b h₁ h₂) ε t q ↔ ∃ x, shearPair t x = q := by
  have h := pushPair_shear_iff a b ε ht q
  rw [← shiftPoint_shearRound a b h₁ h₂] at h
  refine Iff.trans h ⟨?_, ?_⟩
  · obtain ⟨q₁, q₂⟩ := q
    rintro ⟨rfl | rfl, rfl | rfl⟩
    exacts [⟨(true, true), rfl⟩, ⟨(true, false), rfl⟩, ⟨(false, true), rfl⟩, ⟨(false, false), rfl⟩]
  · rintro ⟨⟨x, y⟩, rfl⟩
    cases x <;> cases y <;> simp [shearPair]

/-- The sum over the pairings with the diagram `D` is a sum over the words in the four chords. -/
theorem finsum_pairings_shearRound {m : ℕ} (D : OnCircles 1) {τ : Fin m → ℝ}
    (hτ : ∀ j, -1 < τ j ∧ τ j < 1) :
    ((4 * (Real.pi : ℂ) * I)⁻¹) ^ m *
      (∑ᶠ P ∈ {P : Fin m → ℝ × ℝ |
          (∀ j, preliminaryFramedIntegral.IsPair (shearRound a b h₁ h₂) ε (τ j) (P j)) ∧
            preliminaryFramedIntegral.diagram P = D},
        ∏ j, (preliminaryFramedIntegral.sign ((shearRound a b h₁ h₂).toFun 0) (P j).1 *
          preliminaryFramedIntegral.sign
            (preliminaryFramedIntegral.copy (shearRound a b h₁ h₂) ε) (P j).2 *
          preliminaryFramedIntegral.pairForm (shearRound a b h₁ h₂) ε (P j))) =
      ∑ w : Fin m → Bool × Bool, (∏ j, (shearChords a b ε).form (w j) (τ j)) *
        Set.indicator {D} (fun _ => 1) ((shearChords a b ε).diagram w τ) := by
  classical
  set f : (Fin m → Bool × Bool) → Fin m → ℝ × ℝ := fun w j => shearPair (τ j) (w j) with hf
  have hinj : Function.Injective f := fun w w' h =>
    funext fun j => shearPair_injective (hτ j).1 (hτ j).2 (congrFun h j)
  set B : Finset (Fin m → Bool × Bool) :=
    Finset.univ.filter fun w => preliminaryFramedIntegral.diagram (f w) = D with hB
  have hset : {P : Fin m → ℝ × ℝ |
      (∀ j, preliminaryFramedIntegral.IsPair (shearRound a b h₁ h₂) ε (τ j) (P j)) ∧
        preliminaryFramedIntegral.diagram P = D} = f '' (B : Set (Fin m → Bool × Bool)) := by
    ext P
    simp only [isPair_shearRound_iff h₁ h₂ (hτ _), Set.mem_ofPred_eq, Set.mem_image, hB,
      Finset.coe_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      choose w hw using h1
      have hfw : f w = P := funext hw
      exact ⟨w, by rw [hfw]; exact h2, hfw⟩
    · rintro ⟨w, h1, rfl⟩
      exact ⟨fun j => ⟨w j, rfl⟩, h1⟩
  have hcopy : preliminaryFramedIntegral.copy (shearRound a b h₁ h₂) ε = shearCurve a b ε :=
    shiftPoint_shearRound a b h₁ h₂ ε
  have hweight : ∀ q : ℝ × ℝ,
      preliminaryFramedIntegral.sign ((shearRound a b h₁ h₂).toFun 0) q.1 *
        preliminaryFramedIntegral.sign
          (preliminaryFramedIntegral.copy (shearRound a b h₁ h₂) ε) q.2 *
        preliminaryFramedIntegral.pairForm (shearRound a b h₁ h₂) ε q =
          pushWeight roundCurve (shearCurve a b ε) q := by
    intro q
    unfold preliminaryFramedIntegral.pairForm
    rw [hcopy]
    rfl
  have hform : ∀ (q : Bool × Bool) (j : Fin m), (shearChords a b ε).form q (τ j) =
      (4 * (Real.pi : ℂ) * I)⁻¹ * pushWeight roundCurve (shearCurve a b ε) (shearPair (τ j) q) :=
    fun q j => Set.indicator_of_mem (s := Set.Ioo (-1 : ℝ) 1) (hτ j) fun t =>
      (4 * (Real.pi : ℂ) * I)⁻¹ * pushWeight roundCurve (shearCurve a b ε) (shearPair t q)
  have hdiag : ∀ w, (shearChords a b ε).diagram w τ = preliminaryFramedIntegral.diagram (f w) :=
    fun _ => rfl
  simp only [hweight, hform, hdiag, hset]
  rw [finsum_mem_image (hinj.injOn), finsum_mem_coe_finset, Finset.mul_sum, hB, Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  by_cases h : preliminaryFramedIntegral.diagram (f w) = D
  · rw [if_pos h, Set.indicator_of_mem (by exact h), mul_one]
  · rw [if_neg h, Set.indicator_of_notMem (by exact h), mul_zero]

/-- The coefficient of a chord diagram in `Z(K, K_ε)` for the round unknot with a horizontal
framing, as a sum over the words in the four chords. -/
theorem coefficient_shearRound (m : ℕ) (D : OnCircles 1)
    (hint : ∀ q, Integrable ((shearChords a b ε).form q)) :
    preliminaryFramedIntegral.coefficient (shearRound a b h₁ h₂) ε m D =
      (shearChords a b ε).value m (Set.indicator {D} fun _ => 1) := by
  have hlevel : ∀ t, preliminaryFramedIntegral.IsRegularLevel (shearRound a b h₁ h₂) ε t ↔
      -1 < t ∧ t < 1 := by
    intro t
    have h := pushLevel_shear_iff a b ε t
    rw [← shiftPoint_shearRound a b h₁ h₂] at h
    exact h
  have hlevels : preliminaryFramedIntegral.levels (shearRound a b h₁ h₂) ε m =
      {τ | StrictAnti τ} ∩ ⋂ j, {τ | -1 < τ j ∧ τ j < 1} := by
    ext τ
    simp [preliminaryFramedIntegral.levels, hlevel]
  have hmeas : MeasurableSet (preliminaryFramedIntegral.levels (shearRound a b h₁ h₂) ε m) := by
    rw [hlevels]
    exact (Invariance.measurableSet_strictAnti m).inter (MeasurableSet.iInter fun j =>
      (measurable_pi_apply j) measurableSet_Ioo)
  unfold ChordFamily.value preliminaryFramedIntegral.coefficient
  rw [← integral_finsetSum _ fun w _ => ((shearChords a b ε).integrable_integrand hint
    (measurable_shearChords_foot a b ε) w _).integrableOn, ← integral_const_mul]
  rw [setIntegral_congr_fun hmeas fun τ hτ =>
    finsum_pairings_shearRound h₁ h₂ D fun j => (hlevel _).1 (hτ.2 j)]
  refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (Invariance.measurableSet_strictAnti m)
    (fun τ hτ => hτ.1) fun τ hτ => Finset.sum_eq_zero fun w _ => ?_).symm
  obtain ⟨j, hj⟩ : ∃ j, τ j ∉ Set.Ioo (-1 : ℝ) 1 := by
    by_contra h
    push Not at h
    exact hτ.2 ⟨hτ.1, fun j => (hlevel _).2 (h j)⟩
  have h0 : (shearChords a b ε).form (w j) (τ j) = 0 := Set.indicator_of_notMem hj fun t =>
    (4 * (Real.pi : ℂ) * I)⁻¹ * pushWeight roundCurve (shearCurve a b ε) (shearPair t (w j))
  rw [Finset.prod_eq_zero (Finset.mem_univ j) h0, zero_mul]

/-! ### The value of the integral -/

/-- The integral of a product of equal factors over the decreasing sequences. -/
theorem setIntegral_strictAnti_prod {f : ℝ → ℂ} (hf : Integrable f) (m : ℕ) :
    ∫ τ in {τ : Fin m → ℝ | StrictAnti τ}, ∏ j, f (τ j) = (∫ t, f t) ^ m / (m.factorial : ℂ) := by
  induction m with
  | zero =>
    have huniv : {τ : Fin 0 → ℝ | StrictAnti τ} = Set.univ :=
      Set.eq_univ_of_forall fun τ => Subsingleton.strictAnti τ
    rw [huniv, Measure.restrict_univ, volume_pi, Measure.pi_of_empty, integral_dirac]
    simp
  | succ m ih =>
    have h := Milnor.sum_integral_strictAnti_insert (d := m) (Q := Unit)
      (fun _ s _ τ' => f s * ∏ j, f (τ' j)) fun _ _ =>
        hf.mul_prod (Integrable.fintype_prod (f := fun _ => f) fun _ => hf)
    simp only [Fintype.sum_unique, integral_const_mul, ih, integral_mul_const] at h
    have h1 : ∀ τ : Fin (m + 1) → ℝ, ∑ i, f (τ i) * ∏ j, f (τ (i.succAbove j)) =
        ((m + 1 : ℕ) : ℂ) * ∏ j, f (τ j) := by
      intro τ
      rw [Finset.sum_congr rfl fun i _ => (Fin.prod_univ_succAbove (fun j => f (τ j)) i).symm,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [h1, integral_const_mul] at h
    have h2 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 m.succ_ne_zero
    have h3 : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 m.factorial_ne_zero
    rw [Nat.factorial_succ, Nat.cast_mul, eq_div_iff (mul_ne_zero h2 h3), pow_succ']
    field_simp at h
    linear_combination h

/-- Of finitely many chords of the round circle at different heights one has no foot of another one
between its two feet. -/
theorem exists_neighbours {m : ℕ} {τ : Fin (m + 1) → ℝ} (hτ : StrictAnti τ)
    (h : ∀ j, -1 < τ j ∧ τ j < 1) (w : Fin (m + 1) → Bool × Bool) :
    ∃ j, ∀ i, i ≠ j → ∀ c s s',
      ¬((shearChords a b ε).foot (w j) s (τ j) ≤ (shearChords a b ε).foot (w i) c (τ i) ∧
        (shearChords a b ε).foot (w i) c (τ i) ≤ (shearChords a b ε).foot (w j) s' (τ j)) := by
  have hfoot : ∀ i c, (shearChords a b ε).foot (w i) c (τ i) = upFoot (τ i) ∨
      (shearChords a b ε).foot (w i) c (τ i) = downFoot (τ i) := by
    intro i c
    unfold shearChords shearPair
    rcases w i with ⟨x, y⟩
    cases c <;> cases x <;> cases y <;> first | exact Or.inl rfl | exact Or.inr rfl
  -- it is enough that the points of the other levels are not between the points of the level
  suffices hj : ∃ j, ∀ i, i ≠ j → ∀ x, x = upFoot (τ i) ∨ x = downFoot (τ i) →
      (x < upFoot (τ j) ∧ x < downFoot (τ j)) ∨ (upFoot (τ j) < x ∧ downFoot (τ j) < x) by
    obtain ⟨j, hj⟩ := hj
    refine ⟨j, fun i hi c s s' ⟨h4, h5⟩ => ?_⟩
    rcases hj i hi _ (hfoot i c) with h6 | h6
    · rcases hfoot j s with h7 | h7 <;> rw [h7] at h4
      exacts [h4.not_gt h6.1, h4.not_gt h6.2]
    · rcases hfoot j s' with h7 | h7 <;> rw [h7] at h5
      exacts [h5.not_gt h6.1, h5.not_gt h6.2]
  have hpi := Real.pi_pos
  have hlt : ∀ {x y : ℝ}, -1 < x → x < y → y < 1 → Real.arcsin x < Real.arcsin y :=
    fun hx hxy hy => Real.strictMonoOn_arcsin ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ hxy
  have hle := fun i => Real.arcsin_le_pi_div_two (τ i)
  have hge := fun i => Real.neg_pi_div_two_le_arcsin (τ i)
  unfold upFoot downFoot
  by_cases h0 : 0 ≤ τ 0
  · -- the highest chord
    refine ⟨0, fun i hi x hx => ?_⟩
    have h1 := hlt (h i).1 (hτ (Fin.pos_iff_ne_zero.2 hi)) (h 0).2
    rw [if_pos h0]
    rcases hx with rfl | rfl
    · split_ifs with hi0
      · exact Or.inl ⟨h1, by linarith [hle 0]⟩
      · exact Or.inr ⟨by linarith [hle 0, hge i], by linarith [hge i, Real.arcsin_nonneg.2 h0]⟩
    · exact Or.inr ⟨by linarith [hle 0], by linarith⟩
  · -- the lowest chord
    refine ⟨Fin.last m, fun i hi x hx => ?_⟩
    have h1 := hlt (h (Fin.last m)).1 (hτ (Fin.lt_last_iff_ne_last.2 hi)) (h i).2
    have hneg : ∀ i, ¬ 0 ≤ τ i := fun i hi => h0 (hi.trans (hτ.antitone (Fin.zero_le i)))
    rw [if_neg (hneg _)] at hx ⊢
    rcases hx with rfl | rfl
    · exact Or.inr ⟨by linarith, by linarith [hge (Fin.last m)]⟩
    · exact Or.inl ⟨by linarith [hge (Fin.last m)], by linarith⟩

/-- The chord diagram of a word in the four chords is a power of the diagram with one chord, modulo
the four-term relations: no two of the chords cross. -/
theorem of_diagram_shearChords {m : ℕ} {τ : Fin m → ℝ} (hτ : StrictAnti τ)
    (h : ∀ j, -1 < τ j ∧ τ j < 1) (w : Fin m → Bool × Bool) :
    Space.of ℂ ((shearChords a b ε).diagram w τ) =
      Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide)) ^ m := by
  induction m with
  | zero =>
    rw [pow_zero, Space.one_eq_of]
    congr 1
  | succ m ih =>
    obtain ⟨j, hj⟩ := exists_neighbours (a := a) (b := b) (ε := ε) hτ h w
    rw [pow_succ', ← ih (hτ.comp_strictMono j.strictMono_succAbove) (fun i => h _)
      fun i => w (j.succAbove i)]
    exact NeighbouringFeet.of_ofEndpoints_of_neighbours ℂ _ j fun i hi c s s' => hj i hi c s s'

/-- The sum of the forms of the four chords of a height. -/
theorem sum_shearChords_form (hε : ε ≠ 0) (hg : ∀ t ∈ Set.Icc (-1 : ℝ) 1, shearDen a b ε t ≠ 0) :
    (fun t => ∑ q, (shearChords a b ε).form q t) = Set.indicator (Set.Ioo (-1) 1) fun t =>
      (4 * (Real.pi : ℂ) * I)⁻¹ *
        (2 * (a * I) + -1 * (shearNum a b ε t / shearDen a b ε t)) := by
  funext t
  unfold shearChords
  by_cases ht : t ∈ Set.Ioo (-1 : ℝ) 1
  · simp only [Set.indicator_of_mem ht]
    rw [← shearCross_add ht.1 ht.2 (hg t ⟨ht.1.le, ht.2.le⟩), ← Finset.mul_sum,
      Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    simp only [shearPair, cond_true, cond_false]
    rw [pushWeight_shear_up_up a b hε ht.1 ht.2, pushWeight_shear_down_down a b hε ht.1 ht.2,
      pushWeight_shear_up_down a b ε ht.1 ht.2, pushWeight_shear_down_up a b ε ht.1 ht.2]
    ring
  · simp only [Set.indicator_of_notMem ht, Finset.sum_const_zero]

/-- **The round unknot with a horizontal framing.** The integral `Z(K, K_ε)` is the exponential of a
multiple of the diagram `Θ` with one chord. -/
theorem preliminaryFramedIntegral_shearRound (hε : ε ≠ 0)
    (hg : ∀ t ∈ Set.Icc (-1 : ℝ) 1, shearDen a b ε t ≠ 0) :
    preliminaryFramedIntegral (shearRound a b h₁ h₂) ε = framedIntegral.expTheta
      ((4 * (Real.pi : ℂ) * I)⁻¹ * ∫ t in Set.Ioo (-1 : ℝ) 1,
        (2 * (a * I) + -1 * (shearNum a b ε t / shearDen a b ε t))) := by
  have hint := integrable_shearChords_form hε hg
  have hfoot := measurable_shearChords_foot a b ε
  funext m
  apply Subtype.ext
  have h1 : (preliminaryFramedIntegral (shearRound a b h₁ h₂) ε m : Space ℂ 1) =
      (shearChords a b ε).term m := by
    change preliminaryFramedIntegral.term _ _ _ = _
    unfold preliminaryFramedIntegral.term ChordFamily.term
    simp only [coefficient_shearRound h₁ h₂ m _ hint]
  rw [h1, ← integral_const_mul, ← integral_indicator measurableSet_Ioo,
    ← sum_shearChords_form hε hg]
  change _ = _ • Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide)) ^ m
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => ?_)
  rw [map_sub, sub_eq_zero, map_smul, smul_eq_mul, (shearChords a b ε).map_term hint hfoot,
    ← setIntegral_strictAnti_prod (integrable_finsetSum _ fun q _ => hint q)]
  simp only [Finset.prod_univ_sum, Fintype.piFinset_univ]
  rw [integral_finsetSum _ fun w _ =>
    ((shearChords a b ε).integrable_prod_form hint w).integrableOn, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← integral_mul_const]
  refine setIntegral_congr_fun (Invariance.measurableSet_strictAnti m) fun τ hτ => ?_
  by_cases h : ∀ j, -1 < τ j ∧ τ j < 1
  · exact congrArg (fun x => (∏ j, (shearChords a b ε).form (w j) (τ j)) * φ x)
      (of_diagram_shearChords hτ h w)
  · obtain ⟨j, hj⟩ := not_forall.1 h
    have h0 : (shearChords a b ε).form (w j) (τ j) = 0 :=
      Set.indicator_of_notMem (s := Set.Ioo (-1 : ℝ) 1) hj fun t =>
        (4 * (Real.pi : ℂ) * I)⁻¹ * pushWeight roundCurve (shearCurve a b ε) (shearPair t (w j))
    have hp : ∏ j, (shearChords a b ε).form (w j) (τ j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) h0
    simp only [hp, zero_mul]

/-- A copy at a distance larger than the diameter of the circle is not linked with it: the integral
`Z(K, K_ε)` is `exp (0 · Θ) = 1`. -/
theorem preliminaryFramedIntegral_shearRound_of_lt (hε : 2 < ε) :
    preliminaryFramedIntegral (shearRound a b h₁ h₂) ε = framedIntegral.expTheta 0 := by
  -- the product of the two crossing chords, seen from the framing
  set e : ℝ → ℂ := shearChord (-(2 * a)) (-(2 * b)) 1
  have he (t : ℝ) : e t = Complex.exp (((-(2 * b) + -(2 * a) * t : ℝ) : ℂ) * I) := by
    simp only [e]
    unfold shearChord
    rw [Complex.ofReal_one, one_mul]
  set u : ℝ → ℂ := fun t => -(shearDen a b ε t * e t)
  have hu (t : ℝ) : u t = ((ε ^ 2 : ℝ) : ℂ) - ((4 * (1 - t ^ 2) : ℝ) : ℂ) * e t := by
    have h : Complex.exp (((b + a * t : ℝ) : ℂ) * I) ^ 2 * e t = 1 := by
      rw [he, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_zero]
      congr 1
      push_cast
      ring
    simp only [u]
    unfold shearDen shearChord
    push_cast at h ⊢
    linear_combination (ε : ℂ) ^ 2 * h
  have hmem : ∀ t ∈ Set.Icc (-1 : ℝ) 1, u t ∈ Complex.slitPlane := by
    intro t ht
    rw [Complex.mem_slitPlane_iff, hu, he, Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul,
      Complex.exp_ofReal_mul_I_re]
    left
    have h1 := Real.cos_le_one (-(2 * b) + -(2 * a) * t)
    have h2 : 0 ≤ 4 * (1 - t ^ 2) := by nlinarith [ht.1, ht.2]
    nlinarith [mul_le_mul_of_nonneg_left h1 h2, sq_nonneg t]
  have hne : ∀ t ∈ Set.Icc (-1 : ℝ) 1, shearDen a b ε t ≠ 0 ∧ e t ≠ 0 := fun t ht =>
    mul_ne_zero_iff.1 (neg_ne_zero.1 (Complex.slitPlane_ne_zero (hmem t ht)))
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  have hderiv : ∀ t ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt (fun s => -Complex.log (u s))
      (2 * (a * I) + -1 * (shearNum a b ε t / shearDen a b ε t)) t := by
    intro t ht
    rw [Set.uIcc_of_le hle] at ht
    obtain ⟨h1, h2⟩ := hne t ht
    refine ((((hasDerivAt_shearDen a b ε t).mul (hasDerivAt_shearChord _ _ 1 t)).neg.clog_real
      (hmem t ht)).neg).congr_deriv ?_
    change -(-(shearNum a b ε t * e t + shearDen a b ε t * (((-(2 * a) : ℝ) : ℂ) * I * e t)) /
      -(shearDen a b ε t * e t)) = _
    push_cast
    field_simp
    ring
  have hcont : ContinuousOn (fun t : ℝ => 2 * (a * I) + -1 * (shearNum a b ε t / shearDen a b ε t))
      (Set.uIcc (-1 : ℝ) 1) := by
    rw [Set.uIcc_of_le hle]
    refine continuousOn_const.add (continuousOn_const.mul ?_)
    exact (continuous_shearNum a b ε).continuousOn.div (continuous_shearDen a b ε).continuousOn
      fun t ht => (hne t ht).1
  rw [preliminaryFramedIntegral_shearRound h₁ h₂ (by linarith) fun t ht => (hne t ht).1,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable, hu, hu,
    one_pow, neg_one_sq, sub_self, mul_zero, Complex.ofReal_zero, zero_mul, zero_mul, sub_self,
    mul_zero]

/-! ### The framings of the round unknot -/

/-- The cosine of an integral multiple of `π` is not zero. -/
theorem cos_int_mul_pi_ne_zero (m : ℤ) : Real.cos (m * Real.pi) ≠ 0 := by
  intro h
  have h1 := Real.abs_cos_int_mul_pi m
  rw [h, abs_zero] at h1
  exact one_ne_zero h1.symm

/-- The round unknot with a horizontal framing that is perpendicular to the plane of the circle at
the lowest point and makes `m` half turns on each of the two ways up to the highest point. -/
def turnRound (m : ℤ) : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1 :=
  shearRound (m * Real.pi / 2) (Real.pi / 2 + m * Real.pi / 2)
    (by
      rw [show Real.pi / 2 + m * Real.pi / 2 + m * Real.pi / 2 = m * Real.pi + Real.pi / 2 by ring,
        Real.sin_add_pi_div_two]
      exact cos_int_mul_pi_ne_zero m)
    (by
      rw [add_sub_cancel_right, Real.sin_pi_div_two]
      exact one_ne_zero)

/-- The function `shearDen` for the framing of `turnRound`. -/
theorem shearDen_turn (m : ℤ) (ε t : ℝ) :
    shearDen (m * Real.pi / 2) (Real.pi / 2 + m * Real.pi / 2) ε t =
      ((4 * (1 - t ^ 2) : ℝ) : ℂ) +
        ((ε ^ 2 : ℝ) : ℂ) * Complex.exp (((m * Real.pi * (1 + t) : ℝ) : ℂ) * I) := by
  unfold shearDen shearChord
  rw [mul_pow, ← Complex.exp_nat_mul, show ((2 : ℕ) : ℂ) *
      (((Real.pi / 2 + m * Real.pi / 2 + m * Real.pi / 2 * t : ℝ) : ℂ) * I) =
        Real.pi * I + ((m * Real.pi * (1 + t) : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_add, Complex.exp_pi_mul_I]
  push_cast
  ring

/-- For a small distance `ε` the function `shearDen` avoids the negative real axis. -/
theorem shearDen_turn_mem_slitPlane (m : ℤ) {ε : ℝ} (h0 : ε ≠ 0) (h2 : ε ^ 2 * |(m : ℝ)| < 2) :
    ∀ t ∈ Set.Icc (-1 : ℝ) 1, shearDen (m * Real.pi / 2) (Real.pi / 2 + m * Real.pi / 2) ε t ∈
      Complex.slitPlane := by
  intro t ht
  rw [Complex.mem_slitPlane_iff, shearDen_turn, Complex.add_re, Complex.ofReal_re,
    Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  left
  have hε : 0 < ε ^ 2 := by positivity
  have ht1 : |t| ≤ 1 := abs_le.2 ht
  have hsq : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
  have hpi := Real.pi_pos
  -- the angle of the framing, measured from the nearer end
  have hcos : Real.cos (m * Real.pi * (1 + t)) = Real.cos (|(m : ℝ)| * Real.pi * (1 - |t|)) := by
    have h1 : Real.cos (m * Real.pi * (1 - t)) = Real.cos (m * Real.pi * (1 + t)) := by
      rw [show m * Real.pi * (1 - t) = m * (2 * Real.pi) - m * Real.pi * (1 + t) by ring,
        Real.cos_int_mul_two_pi_sub]
    have h2 : Real.cos (m * Real.pi * (1 + t)) = Real.cos (m * Real.pi * (1 - |t|)) := by
      rcases abs_choice t with h | h <;> rw [h]
      · exact h1.symm
      · rw [sub_neg_eq_add]
    rw [h2, ← Real.cos_abs (m * Real.pi * (1 - |t|)), abs_mul, abs_mul, abs_of_pos hpi,
      abs_of_nonneg (by linarith : 0 ≤ 1 - |t|)]
  rw [hcos]
  by_cases h : |(m : ℝ)| * (1 - |t|) < 1 / 2
  · have h3 : 0 < Real.cos (|(m : ℝ)| * Real.pi * (1 - |t|)) := by
      refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
      · have : 0 ≤ |(m : ℝ)| * Real.pi * (1 - |t|) := by
          have := abs_nonneg (m : ℝ)
          have : 0 ≤ 1 - |t| := by linarith
          positivity
        linarith
      · nlinarith
    have h4 : 0 ≤ 4 * (1 - t ^ 2) := by nlinarith [abs_nonneg t]
    have h5 := mul_pos hε h3
    linarith
  · have h3 := Real.neg_one_le_cos (|(m : ℝ)| * Real.pi * (1 - |t|))
    have hm : 0 < |(m : ℝ)| := by
      rcases (abs_nonneg (m : ℝ)).lt_or_eq with h' | h'
      · exact h'
      · rw [← h', zero_mul] at h
        exact absurd (by norm_num) h
    have h4 : 1 / 2 ≤ |(m : ℝ)| * (1 - |t|) := not_lt.1 h
    have h5 : ε ^ 2 < 4 * (1 - t ^ 2) := by
      rw [hsq]
      have h6 : 0 ≤ 1 - |t| := by linarith
      have h7 : ε ^ 2 * |(m : ℝ)| < 4 * (1 - |t|) * |(m : ℝ)| := by linarith
      have h8 := lt_of_mul_lt_mul_right h7 hm.le
      nlinarith [abs_nonneg t]
    nlinarith

/-- The integral `Z(K, K_ε)` of the round unknot whose framing makes `m` half turns is
`exp (m Θ / 2)`. -/
theorem preliminaryFramedIntegral_turnRound (m : ℤ) {ε : ℝ} (h0 : ε ≠ 0)
    (h2 : ε ^ 2 * |(m : ℝ)| < 2) :
    preliminaryFramedIntegral (turnRound m) ε = framedIntegral.expTheta (m / 2) := by
  have hg := shearDen_turn_mem_slitPlane m h0 h2
  refine (preliminaryFramedIntegral_shearRound _ _ h0 fun t ht =>
    Complex.slitPlane_ne_zero (hg t ht)).trans ?_
  rw [integral_shear_of_sign _ _ _ _ hg]
  have h1 : Complex.exp (((m * Real.pi * (1 + 1) : ℝ) : ℂ) * I) = 1 := by
    rw [show ((m * Real.pi * (1 + 1) : ℝ) : ℂ) * I = m * (2 * Real.pi * I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
  have h3 : Complex.exp (((m * Real.pi * (1 + -1) : ℝ) : ℂ) * I) = 1 := by
    rw [add_neg_cancel, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  rw [shearDen_turn, shearDen_turn, h1, h3, one_pow, neg_one_sq, sub_self, mul_zero, add_zero]
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast
  field_simp

end Kontsevich.ShearedUnknot

end
