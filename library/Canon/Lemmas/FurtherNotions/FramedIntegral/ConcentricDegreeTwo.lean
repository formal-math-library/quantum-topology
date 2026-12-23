/-
The preliminary framed Kontsevich integral of a round circle and a concentric circle in degree two.
-/
import Canon.Lemmas.FurtherNotions.FramedIntegral.ConcentricCircles
import Canon.Lemmas.ChordDiagram.TwoChords
import Canon.Lemmas.ChordDiagram.EndpointsOrder
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Two chords between a round circle and a concentric circle

Let `K` be the round unknot with the radial framing and `K_ε` its copy, the concentric circle of
radius `1 + ε`. The coefficient of the diagram of two crossing chords in `Z(K, K_ε)` is a real
number, and it is at most `-1 / (6400 π²)` for every `0 < ε ≤ 1`: near the highest point of the
circles, two short chords whose heights differ by less than `ε` cross each other.

* `FurtherNotions.Concentric.re_coefficient_cross_le`: the bound.
-/

noncomputable section

namespace FurtherNotions.Concentric

open Kontsevich ChordDiagram MeasureTheory Set

/-- The set of parameters at which a configuration of chords on one circle, with feet that are
measurable functions of the parameters, has a given diagram is measurable. -/
theorem measurableSet_ofEndpoints_eq {α : Type*} [MeasurableSpace α] {m : ℕ}
    (e : α → Fin m → Bool → ℝ) (he : ∀ j b, Measurable fun a => e a j b) (D : OnCircles 1) :
    MeasurableSet {a | ofEndpoints (fun j b => ((0 : Fin 1), e a j b)) = D} := by
  classical
  let p : α → (Fin m × Bool) × (Fin m × Bool) → Prop := fun a x =>
    e a x.1.1 x.1.2 ≤ e a x.2.1 x.2.2
  have hp : ∀ a a', p a = p a' → ofEndpoints (fun j b => ((0 : Fin 1), e a j b)) =
      ofEndpoints (fun j b => ((0 : Fin 1), e a' j b)) := by
    intro a a' h
    exact ofEndpoints_congr (fun _ _ => rfl) fun j s j' s' _ =>
      iff_of_eq (congrFun h ((j, s), (j', s')))
  have hq : ∀ q : (Fin m × Bool) × (Fin m × Bool) → Prop, MeasurableSet {a | p a = q} := by
    intro q
    have : {a | p a = q} = ⋂ x, {a | p a x ↔ q x} := by
      ext a
      simp only [mem_ofPred_eq, mem_iInter, funext_iff, eq_iff_iff]
    rw [this]
    refine MeasurableSet.iInter fun x => ?_
    have hx : MeasurableSet {a | p a x} :=
      measurableSet_le (he x.1.1 x.1.2) (he x.2.1 x.2.2)
    by_cases h : q x
    · simpa only [h, iff_true] using hx
    · simp only [h, iff_false]
      exact hx.compl
  have : {a | ofEndpoints (fun j b => ((0 : Fin 1), e a j b)) = D} =
      ⋃ q ∈ {q | ∃ a, p a = q ∧ ofEndpoints (fun j b => ((0 : Fin 1), e a j b)) = D},
        {a | p a = q} := by
    ext a
    simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
    constructor
    · intro h
      exact ⟨p a, ⟨a, rfl, h⟩, rfl⟩
    · rintro ⟨q, ⟨a', h1, h2⟩, h3⟩
      rw [hp a a' (h3.trans h1.symm), h2]
  rw [this]
  exact MeasurableSet.biUnion (Set.to_countable _) fun q _ => hq q

/-- The rising foot of a level is a measurable function of the height. -/
theorem measurable_upFoot : Measurable upFoot := by
  unfold upFoot
  exact Measurable.ite measurableSet_Ici Real.measurable_arcsin
    (Real.measurable_arcsin.const_add _)

/-- The falling foot of a level is a measurable function of the height. -/
theorem measurable_downFoot : Measurable downFoot := by
  unfold downFoot
  exact Real.measurable_arcsin.const_sub _

/-- The pair of a point of the round circle and a point of the concentric circle of radius `R` at
the height `t`, given by the choice of the rising (`true`) or the falling (`false`) half of each
circle. -/
def point (R t : ℝ) (x : Bool × Bool) : ℝ × ℝ :=
  (bif x.1 then upFoot t else downFoot t, bif x.2 then upFoot (t / R) else downFoot (t / R))

/-- Two pairs, one at each of two heights. -/
def pairing (R : ℝ) (τ : Fin 2 → ℝ) (x : Fin 2 → Bool × Bool) (j : Fin 2) : ℝ × ℝ :=
  point R (τ j) (x j)

/-- The pairs of a level that are given by different choices are different. -/
theorem point_injective {R : ℝ} (hR : 1 < R) {t : ℝ} (h1 : -1 < t) (h2 : t < 1) :
    Function.Injective (point R t) := by
  have hR0 : 0 < R := by linarith
  have h1' : -1 < t / R := by
    rw [lt_div_iff₀ hR0]
    linarith
  have h2' : t / R < 1 := by
    rw [div_lt_iff₀ hR0]
    linarith
  have hu := upFoot_ne_downFoot h1 h2
  have hu' := upFoot_ne_downFoot h1' h2'
  rintro ⟨x, y⟩ ⟨x', y'⟩ h
  have hx : (bif x then upFoot t else downFoot t) = bif x' then upFoot t else downFoot t :=
    congrArg Prod.fst h
  have hy : (bif y then upFoot (t / R) else downFoot (t / R)) =
      bif y' then upFoot (t / R) else downFoot (t / R) :=
    congrArg Prod.snd h
  have ex : x = x' := by
    cases x <;> cases x' <;> simp at hx ⊢
    · exact hu hx.symm
    · exact hu hx
  have ey : y = y' := by
    cases y <;> cases y' <;> simp at hy ⊢
    · exact hu' hy.symm
    · exact hu' hy
  rw [ex, ey]

/-- The diagram of two crossing chords on a circle. -/
def cross : OnCircles 1 := OnCircles.mk ![[0, 1, 0, 1]] (by decide)

/-- The pairings at two heights between `-1` and `1` whose chords cross are given by choices of the
halves of the circles. -/
theorem setOf_pairing_eq {ε : ℝ} (hε : 0 < ε) {τ : Fin 2 → ℝ} (hτ : ∀ j, -1 < τ j ∧ τ j < 1) :
    {P : Fin 2 → ℝ × ℝ | (∀ j, preliminaryFramedIntegral.IsPair radialRound ε (τ j) (P j)) ∧
        preliminaryFramedIntegral.diagram P = cross} =
      pairing (1 + ε) τ ''
        {x | preliminaryFramedIntegral.diagram (pairing (1 + ε) τ x) = cross} := by
  ext P
  constructor
  · rintro ⟨hP, hD⟩
    have h : ∀ j, ∃ x : Bool × Bool, P j = point (1 + ε) (τ j) x := by
      intro j
      rcases (isPair_iff hε (hτ j).1 (hτ j).2 (P j)).1 (hP j) with ⟨h | h, h' | h'⟩
      · exact ⟨(true, true), Prod.ext h h'⟩
      · exact ⟨(true, false), Prod.ext h h'⟩
      · exact ⟨(false, true), Prod.ext h h'⟩
      · exact ⟨(false, false), Prod.ext h h'⟩
    choose x hx using h
    have hPx : P = pairing (1 + ε) τ x := funext hx
    exact ⟨x, by rw [mem_ofPred_eq, ← hPx, hD], hPx.symm⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun j => (isPair_iff hε (hτ j).1 (hτ j).2 _).2 ?_, hx⟩
    unfold pairing point
    constructor
    · cases (x j).1
      · exact Or.inr rfl
      · exact Or.inl rfl
    · cases (x j).2
      · exact Or.inr rfl
      · exact Or.inl rfl

/-- The sum over the crossing pairings at two heights of their forms: the number of these pairings
times the common value of the form. -/
def crossSum (R : ℝ) (τ : Fin 2 → ℝ) : ℝ :=
  open Classical in
  ∑ x : Fin 2 → Bool × Bool,
    if preliminaryFramedIntegral.diagram (pairing R τ x) = cross then
      weight R (τ 0) * weight R (τ 1) else 0

/-- The integrand of the coefficient of the crossing diagram. -/
theorem finsum_pairing_eq {ε : ℝ} (hε : 0 < ε) {τ : Fin 2 → ℝ} (hτ : ∀ j, -1 < τ j ∧ τ j < 1) :
    (∑ᶠ P ∈ {P : Fin 2 → ℝ × ℝ |
        (∀ j, preliminaryFramedIntegral.IsPair radialRound ε (τ j) (P j)) ∧
          preliminaryFramedIntegral.diagram P = cross},
      ∏ j, (preliminaryFramedIntegral.sign (radialRound.toFun 0) (P j).1 *
        preliminaryFramedIntegral.sign (preliminaryFramedIntegral.copy radialRound ε) (P j).2 *
        preliminaryFramedIntegral.pairForm radialRound ε (P j))) =
      (crossSum (1 + ε) τ : ℂ) := by
  classical
  have hinj : Function.Injective (pairing (1 + ε) τ) := by
    intro x y h
    funext j
    exact point_injective (by linarith) (hτ j).1 (hτ j).2 (congrFun h j)
  have hval : ∀ P ∈ {P : Fin 2 → ℝ × ℝ |
        (∀ j, preliminaryFramedIntegral.IsPair radialRound ε (τ j) (P j)) ∧
          preliminaryFramedIntegral.diagram P = cross},
      ∏ j, (preliminaryFramedIntegral.sign (radialRound.toFun 0) (P j).1 *
        preliminaryFramedIntegral.sign (preliminaryFramedIntegral.copy radialRound ε) (P j).2 *
        preliminaryFramedIntegral.pairForm radialRound ε (P j)) =
      ((weight (1 + ε) (τ 0) * weight (1 + ε) (τ 1) : ℝ) : ℂ) := by
    intro P hP
    rw [Fin.prod_univ_two, pairWeight_eq hε (hτ 0).1 (hτ 0).2 (hP.1 0),
      pairWeight_eq hε (hτ 1).1 (hτ 1).2 (hP.1 1), Complex.ofReal_mul]
  rw [finsum_mem_congr rfl hval, setOf_pairing_eq hε hτ, finsum_mem_image hinj.injOn,
    finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)]
  unfold crossSum
  rw [← Finset.sum_filter, Complex.ofReal_sum]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext x
  simp

/-- Two chords on a circle whose feet are apart, all feet of the first before all feet of the
second, do not cross. -/
theorem ofEndpoints_ne_cross (e : Fin 2 → Bool → ℝ) (h : ∀ b b', e 0 b < e 1 b')
    (h0 : e 0 false ≠ e 0 true) (h1 : e 1 false ≠ e 1 true) :
    ofEndpoints (fun j b => ((0 : Fin 1), e j b)) ≠ cross := by
  have key : ∀ l : List (Fin 2 × Bool),
      l.Perm [((0 : Fin 2), false), (0, true), (1, false), (1, true)] →
      (l.Pairwise fun x y => e x.1 x.2 < e y.1 y.2) →
      l.map (fun x => (x.1 : ℕ)) = [0, 0, 1, 1] →
      ofEndpoints (fun j b => ((0 : Fin 1), e j b)) ≠ cross := by
    intro l hp hs hl hc
    have hw : endpointWords (fun j b => ((0 : Fin 1), e j b)) = ![[0, 0, 1, 1]] := by
      funext c
      rw [endpointWords_two_eq _ c hp hs, hl, Subsingleton.elim c 0]
      rfl
    have h2 := congrArg Subtype.val hc
    change codes (endpointWords fun j b => ((0 : Fin 1), e j b)) = codes ![[0, 1, 0, 1]] at h2
    rw [hw] at h2
    exact codes_0011_ne_codes_0101 h2
  rcases lt_or_gt_of_ne h0 with h0 | h0 <;> rcases lt_or_gt_of_ne h1 with h1 | h1
  · exact key [(0, false), (0, true), (1, false), (1, true)] (by decide) (by simp [h, h0, h1]) rfl
  · exact key [(0, false), (0, true), (1, true), (1, false)] (by decide) (by simp [h, h0, h1]) rfl
  · exact key [(0, true), (0, false), (1, false), (1, true)] (by decide) (by simp [h, h0, h1]) rfl
  · exact key [(0, true), (0, false), (1, true), (1, false)] (by decide) (by simp [h, h0, h1]) rfl

/-- Two chords on a circle whose feet alternate, the feet of the second and of the first chord
coming in turn, cross. -/
theorem ofEndpoints_eq_cross (e : Fin 2 → Bool → ℝ) (h1 : e 1 true < e 0 true)
    (h2 : e 0 true < e 1 false) (h3 : e 1 false < e 0 false) :
    ofEndpoints (fun j b => ((0 : Fin 1), e j b)) = cross := by
  have hw : endpointWords (fun j b => ((0 : Fin 1), e j b)) = ![[1, 0, 1, 0]] := by
    funext c
    rw [endpointWords_two_eq _ c (l := [(1, true), (0, true), (1, false), (0, false)]) (by decide)
      (by simp [h1, h2, h3, h1.trans h2, h2.trans h3, (h1.trans h2).trans h3]),
      Subsingleton.elim c 0]
    rfl
  refine Subtype.ext ?_
  change codes (endpointWords fun j b => ((0 : Fin 1), e j b)) = codes ![[0, 1, 0, 1]]
  rw [hw, codes_1010_eq_codes_0101]

/-- On the upper half of the circle the feet of a level lie before `π`. -/
theorem feet_lt_pi {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    upFoot t < Real.pi ∧ downFoot t < Real.pi := by
  have h := Real.arcsin_pos.2 h0
  have h' := Real.arcsin_lt_pi_div_two.2 h1
  unfold upFoot downFoot
  rw [if_pos h0.le]
  constructor <;> linarith [Real.pi_pos]

/-- On the lower half of the circle the feet of a level lie after `π`. -/
theorem pi_lt_feet {t : ℝ} (h0 : t < 0) (h1 : -1 < t) :
    Real.pi < upFoot t ∧ Real.pi < downFoot t := by
  have h := Real.arcsin_lt_zero.2 h0
  have h' := Real.neg_pi_div_two_lt_arcsin.2 h1
  unfold upFoot downFoot
  rw [if_neg (not_le.2 h0)]
  constructor <;> linarith [Real.pi_pos]

/-- The sines of the two feet of a pair. -/
theorem sin_point {R : ℝ} (hR : 1 < R) {t : ℝ} (h1 : -1 < t) (h2 : t < 1) (x : Bool × Bool) :
    Real.sin (point R t x).1 = t ∧ Real.sin (point R t x).2 = t / R := by
  have hR0 : 0 < R := by linarith
  have h1' : -1 < t / R := by
    rw [lt_div_iff₀ hR0]
    linarith
  have h2' : t / R < 1 := by
    rw [div_lt_iff₀ hR0]
    linarith
  unfold point
  constructor
  · cases x.1
    · exact sin_downFoot h1.le h2.le
    · exact sin_upFoot h1.le h2.le
  · cases x.2
    · exact sin_downFoot h1'.le h2'.le
    · exact sin_upFoot h1'.le h2'.le

/-- The two feet of a pair at a height other than `0` are different. -/
theorem point_fst_ne_snd {R : ℝ} (hR : 1 < R) {t : ℝ} (h1 : -1 < t) (h2 : t < 1) (h0 : t ≠ 0)
    (x : Bool × Bool) : (point R t x).1 ≠ (point R t x).2 := by
  intro h
  have h' := sin_point hR h1 h2 x
  rw [← h, h'.1] at h'
  have h3 : t * R = t := (eq_div_iff (by linarith : R ≠ 0)).1 h'.2
  have h4 : t * (R - 1) = 0 := by linarith
  rcases mul_eq_zero.1 h4 with h5 | h5
  · exact h0 h5
  · linarith

/-- A pair above the height `0` and a pair below it do not cross. -/
theorem diagram_pairing_ne_cross {R : ℝ} (hR : 1 < R) {τ : Fin 2 → ℝ} (h1 : -1 < τ 1)
    (h1' : τ 1 < 0) (h0 : 0 < τ 0) (h0' : τ 0 < 1) (x : Fin 2 → Bool × Bool) :
    preliminaryFramedIntegral.diagram (pairing R τ x) ≠ cross := by
  have hR0 : 0 < R := by linarith
  have hu := feet_lt_pi h0 h0'
  have hu' := feet_lt_pi (div_pos h0 hR0) ((div_lt_one hR0).2 (h0'.trans hR))
  have hd := pi_lt_feet h1' h1
  have hd' := pi_lt_feet (div_neg_of_neg_of_pos h1' hR0) (by
    rw [lt_div_iff₀ hR0]
    linarith)
  refine ofEndpoints_ne_cross (fun j b => bif b then (pairing R τ x j).2 else (pairing R τ x j).1)
    ?_ (point_fst_ne_snd hR (by linarith) h0' h0.ne' _)
    (point_fst_ne_snd hR h1 (by linarith) h1'.ne _)
  intro b b'
  refine lt_trans (b := Real.pi) ?_ ?_
  · unfold pairing point
    cases b
    · cases (x 0).1
      · exact hu.2
      · exact hu.1
    · cases (x 0).2
      · exact hu'.2
      · exact hu'.1
  · unfold pairing point
    cases b'
    · cases (x 1).1
      · exact hd.2
      · exact hd.1
    · cases (x 1).2
      · exact hd'.2
      · exact hd'.1

/-- The weight has the sign of the height. -/
theorem weight_nonneg {R t : ℝ} (hR : 0 < R) (ht : 0 ≤ t) : 0 ≤ weight R t :=
  div_nonneg ht (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hR.le (Real.sqrt_nonneg _)))

/-- The weight has the sign of the height. -/
theorem weight_nonpos {R t : ℝ} (hR : 0 < R) (ht : t ≤ 0) : weight R t ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg ht
    (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hR.le (Real.sqrt_nonneg _)))

/-- If the diagram of a pairing is the crossing one then its form is not negative. -/
theorem weight_mul_weight_nonneg {R : ℝ} (hR : 1 < R) {τ : Fin 2 → ℝ} (h1 : -1 < τ 1)
    (h0 : τ 0 < 1) (h : τ 1 < τ 0) {x : Fin 2 → Bool × Bool}
    (hx : preliminaryFramedIntegral.diagram (pairing R τ x) = cross) :
    0 ≤ weight R (τ 0) * weight R (τ 1) := by
  have hR0 : 0 < R := by linarith
  rcases le_or_gt 0 (τ 1) with h1' | h1'
  · exact mul_nonneg (weight_nonneg hR0 (h1'.trans h.le)) (weight_nonneg hR0 h1')
  · rcases le_or_gt (τ 0) 0 with h0' | h0'
    · exact mul_nonneg_of_nonpos_of_nonpos (weight_nonpos hR0 h0') (weight_nonpos hR0 h1'.le)
    · exact absurd hx (diagram_pairing_ne_cross hR h1 h1' h0' h0 x)

/-- The integrand of the coefficient of the crossing diagram is not negative. -/
theorem crossSum_nonneg {R : ℝ} (hR : 1 < R) {τ : Fin 2 → ℝ} (h1 : -1 < τ 1)
    (h0 : τ 0 < 1) (h : τ 1 < τ 0) : 0 ≤ crossSum R τ := by
  unfold crossSum
  refine Finset.sum_nonneg fun x _ => ?_
  split_ifs with hx
  · exact weight_mul_weight_nonneg hR h1 h0 h hx
  · exact le_rfl

/-- Two short chords on the rising halves of the circles cross when the heights `t₁ < t₀` satisfy
`t₀ < R t₁`. -/
theorem diagram_pairing_eq_cross {R : ℝ} (hR : 1 < R) {τ : Fin 2 → ℝ} (h1 : 0 < τ 1)
    (h0 : τ 0 < 1) (h : τ 1 < τ 0) (h' : τ 0 < R * τ 1) :
    preliminaryFramedIntegral.diagram (pairing R τ fun _ => (true, true)) = cross := by
  have hR0 : 0 < R := by linarith
  have e : ∀ t, 0 < t → upFoot t = Real.arcsin t := fun t ht => if_pos ht.le
  have hlt : ∀ {a b : ℝ}, 0 < a → a < b → b ≤ 1 → Real.arcsin a < Real.arcsin b :=
    fun ha hab hb => Real.strictMonoOn_arcsin ⟨by linarith, by linarith⟩ ⟨by linarith, hb⟩ hab
  have hd : τ 0 / R < τ 1 := by
    rw [div_lt_iff₀ hR0]
    linarith
  refine ofEndpoints_eq_cross
    (fun j b => bif b then (pairing R τ (fun _ => (true, true)) j).2
      else (pairing R τ (fun _ => (true, true)) j).1) ?_ ?_ ?_
  · show upFoot (τ 1 / R) < upFoot (τ 0 / R)
    rw [e _ (div_pos h1 hR0), e _ (div_pos (h1.trans h) hR0)]
    exact hlt (div_pos h1 hR0) (div_lt_div_of_pos_right h hR0) (by linarith)
  · show upFoot (τ 0 / R) < upFoot (τ 1)
    rw [e _ h1, e _ (div_pos (h1.trans h) hR0)]
    exact hlt (div_pos (h1.trans h) hR0) hd (by linarith)
  · show upFoot (τ 1) < upFoot (τ 0)
    rw [e _ h1, e _ (h1.trans h)]
    exact hlt h1 h h0.le

/-- Within `ε / 2` of the height of the round circle the weight is at least `1 / (5 ε)`. -/
theorem le_weight {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {t : ℝ} (h1 : 1 - ε / 2 < t) (h2 : t < 1) :
    1 / (5 * ε) ≤ weight (1 + ε) t := by
  have hR : (0 : ℝ) < 1 + ε := by positivity
  have ht : 1 / 2 < t := by linarith
  have h2' : t / (1 + ε) < 1 := by
    rw [div_lt_iff₀ hR]
    linarith
  have h1' : -1 < t / (1 + ε) := by
    rw [lt_div_iff₀ hR]
    linarith
  have hx := halfChord_pos (by linarith : -1 < t) h2
  have hy := halfChord_pos h1' h2'
  have hx2 := halfChord_sq (by linarith : -1 ≤ t) h2.le
  have hy2 := halfChord_sq h1'.le h2'.le
  have hy2' : ((1 + ε) * halfChord (t / (1 + ε))) ^ 2 = (1 + ε) ^ 2 - t ^ 2 := by
    rw [mul_pow, hy2, div_pow, mul_sub, mul_one, mul_div_cancel₀ _ (by positivity)]
  unfold weight
  set x := halfChord t
  set y := (1 + ε) * halfChord (t / (1 + ε)) with hydef
  have hy0 : 0 < y := by positivity
  have hxle : x ^ 2 ≤ ε := by
    rw [hx2]
    nlinarith
  have hyle : y ^ 2 ≤ 6 * ε := by
    rw [hy2']
    nlinarith
  have hxy : x * y ≤ 5 / 2 * ε := by
    refine le_of_sq_le_sq (a := x * y) ?_ (by positivity)
    rw [mul_pow]
    calc x ^ 2 * y ^ 2 ≤ ε * (6 * ε) := by gcongr
      _ ≤ (5 / 2 * ε) ^ 2 := by nlinarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Near the highest point of the circles the integrand of the coefficient of the crossing diagram
is at least `1 / (25 ε²)`. -/
theorem le_crossSum {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {τ : Fin 2 → ℝ} (h1 : 1 - ε / 2 < τ 1)
    (h : τ 1 < τ 0) (h0 : τ 0 < 1) : 1 / (25 * ε ^ 2) ≤ crossSum (1 + ε) τ := by
  classical
  have hR : (1 : ℝ) < 1 + ε := by linarith
  have ht1 : 0 < τ 1 := by linarith
  have hcross := diagram_pairing_eq_cross hR ht1 h0 h (by nlinarith)
  have hw0 := le_weight hε hε1 (h1.trans h) h0
  have hw1 := le_weight hε hε1 h1 (h.trans h0)
  have hp : 0 < 1 / (5 * ε) := by positivity
  calc 1 / (25 * ε ^ 2) = 1 / (5 * ε) * (1 / (5 * ε)) := by
        field_simp
        norm_num
    _ ≤ weight (1 + ε) (τ 0) * weight (1 + ε) (τ 1) :=
      mul_le_mul hw0 hw1 hp.le (hp.le.trans hw0)
    _ ≤ crossSum (1 + ε) τ := by
      unfold crossSum
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun x =>
        if preliminaryFramedIntegral.diagram (pairing (1 + ε) τ x) = cross then
          weight (1 + ε) (τ 0) * weight (1 + ε) (τ 1) else 0) (fun x _ => ?_)
        (Finset.mem_univ fun _ => (true, true)))
      · rw [if_pos hcross]
      · split_ifs with hx
        · exact weight_mul_weight_nonneg hR (by linarith) h0 h hx
        · exact le_rfl

/-- The pairs of heights `1 > t₁ > t₂ > -1`. -/
def inner : Set (Fin 2 → ℝ) := {τ | -1 < τ 1 ∧ τ 1 < τ 0 ∧ τ 0 < 1}

/-- The set of the pairs of heights between `-1` and `1` is measurable. -/
theorem measurableSet_inner : MeasurableSet inner :=
  (measurableSet_lt measurable_const (measurable_pi_apply 1)).inter
    ((measurableSet_lt (measurable_pi_apply 1) (measurable_pi_apply 0)).inter
      (measurableSet_lt (measurable_pi_apply 0) measurable_const))

/-- The levels of degree two. -/
theorem mem_levels_two {ε : ℝ} (hε : 0 < ε) (τ : Fin 2 → ℝ) :
    τ ∈ preliminaryFramedIntegral.levels radialRound ε 2 ↔
      τ 1 < τ 0 ∧ ∀ j, (-(1 + ε) < τ j ∧ τ j < 1 + ε) ∧ τ j ≠ 1 ∧ τ j ≠ -1 := by
  have hτ : StrictAnti τ ↔ τ 1 < τ 0 := by
    rw [Fin.strictAnti_iff_succ_lt, Fin.forall_fin_one]
    rfl
  unfold preliminaryFramedIntegral.levels
  simp only [mem_ofPred_eq, isRegularLevel_iff hε, hτ]

/-- The set of the levels of degree two is measurable. -/
theorem measurableSet_levels {ε : ℝ} (hε : 0 < ε) :
    MeasurableSet (preliminaryFramedIntegral.levels radialRound ε 2) := by
  have : preliminaryFramedIntegral.levels radialRound ε 2 =
      {τ | τ 1 < τ 0} ∩ ⋂ j : Fin 2, (fun τ : Fin 2 → ℝ => τ j) ⁻¹'
        (Ioo (-(1 + ε)) (1 + ε) ∩ ({1}ᶜ ∩ {-1}ᶜ)) := by
    ext τ
    rw [mem_levels_two hε]
    simp only [mem_inter_iff, mem_ofPred_eq, mem_iInter, mem_preimage, mem_Ioo, mem_compl_iff,
      mem_singleton_iff]
  rw [this]
  exact (measurableSet_lt (measurable_pi_apply 1) (measurable_pi_apply 0)).inter
    (MeasurableSet.iInter fun j => measurable_pi_apply j (measurableSet_Ioo.inter
      ((measurableSet_singleton _).compl.inter (measurableSet_singleton _).compl)))

/-- The integrand of the coefficient of the crossing diagram is measurable. -/
theorem measurable_crossSum (R : ℝ) : Measurable (crossSum R) := by
  classical
  have hw : Measurable (weight R) := by
    unfold weight
    exact measurable_id.div (continuous_halfChord.measurable.mul
      ((continuous_halfChord.measurable.comp (measurable_id.div_const R)).const_mul R))
  unfold crossSum
  refine Finset.measurable_sum _ fun x _ => Measurable.ite ?_
    ((hw.comp (measurable_pi_apply 0)).mul (hw.comp (measurable_pi_apply 1))) measurable_const
  refine measurableSet_ofEndpoints_eq
    (fun τ j b => bif b then (pairing R τ x j).2 else (pairing R τ x j).1) (fun j b => ?_) cross
  unfold pairing point
  cases b
  · cases (x j).1
    · exact measurable_downFoot.comp (measurable_pi_apply j)
    · exact measurable_upFoot.comp (measurable_pi_apply j)
  · cases (x j).2
    · exact measurable_downFoot.comp ((measurable_id.div_const R).comp (measurable_pi_apply j))
    · exact measurable_upFoot.comp ((measurable_id.div_const R).comp (measurable_pi_apply j))

/-- The weight is integrable over the heights between `-1` and `1`. -/
theorem integrableOn_weight {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (weight (1 + ε)) (Ioo (-1) 1) := by
  have hR : (0 : ℝ) < 1 + ε := by positivity
  have h1 : IntegrableOn (fun x : ℝ => 1 / Real.sqrt (1 - x ^ 2)) (Ioo (-1) 1) :=
    (intervalIntegral.integrableOn_deriv_of_nonneg (g := Real.arcsin)
      Real.continuous_arcsin.continuousOn
      (fun x hx => Real.hasDerivAt_arcsin hx.1.ne' hx.2.ne)
      (fun x _ => div_nonneg zero_le_one (Real.sqrt_nonneg _))).mono_set Ioo_subset_Ioc_self
  set c : ℝ := Real.sqrt ((1 + ε) ^ 2 - 1) with hc
  have hc0 : 0 < c := Real.sqrt_pos.2 (by nlinarith)
  refine Integrable.mono' (h1.mul_const (1 / c)) ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    unfold weight
    exact measurable_id.div (continuous_halfChord.measurable.mul
      ((continuous_halfChord.measurable.comp (measurable_id.div_const _)).const_mul _))
  · refine (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun t ht => ?_)
    have hx := halfChord_pos ht.1 ht.2
    have h2' : t / (1 + ε) < 1 := by
      rw [div_lt_iff₀ hR]
      linarith [ht.2]
    have h1' : -1 < t / (1 + ε) := by
      rw [lt_div_iff₀ hR]
      linarith [ht.1]
    have hy := halfChord_pos h1' h2'
    have hy2 : ((1 + ε) * halfChord (t / (1 + ε))) ^ 2 = (1 + ε) ^ 2 - t ^ 2 := by
      rw [mul_pow, halfChord_sq h1'.le h2'.le, div_pow, mul_sub, mul_one,
        mul_div_cancel₀ _ (by positivity)]
    have hcy : c ≤ (1 + ε) * halfChord (t / (1 + ε)) := by
      rw [hc]
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [hy2]
      nlinarith [ht.1, ht.2]
    have ht1 : |t| ≤ 1 := abs_le.2 ⟨ht.1.le, ht.2.le⟩
    unfold weight
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < halfChord t *
      ((1 + ε) * halfChord (t / (1 + ε))))]
    change _ ≤ 1 / halfChord t * (1 / c)
    rw [one_div_mul_one_div]
    gcongr

/-- The integrand of the coefficient of the crossing diagram is integrable. -/
theorem integrableOn_crossSum {ε : ℝ} (hε : 0 < ε) : IntegrableOn (crossSum (1 + ε)) inner := by
  classical
  have h1 : Integrable (fun τ : Fin 2 → ℝ =>
      ∏ j, (Ioo (-1 : ℝ) 1).indicator (fun t => |weight (1 + ε) t|) (τ j)) :=
    Integrable.fintype_prod fun _ =>
      (integrable_indicator_iff measurableSet_Ioo).2 (integrableOn_weight hε).abs
  refine Integrable.mono' (h1.integrableOn.const_mul (Fintype.card (Fin 2 → Bool × Bool) : ℝ))
    (measurable_crossSum _).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_inner).2 (Filter.Eventually.of_forall fun τ hτ => ?_)
  have h0 : τ 0 ∈ Ioo (-1 : ℝ) 1 := ⟨hτ.1.trans hτ.2.1, hτ.2.2⟩
  have h1 : τ 1 ∈ Ioo (-1 : ℝ) 1 := ⟨hτ.1, hτ.2.1.trans hτ.2.2⟩
  rw [Fin.prod_univ_two, indicator_of_mem h0, indicator_of_mem h1, ← abs_mul]
  unfold crossSum
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← Finset.card_univ]
  refine Finset.sum_le_card_nsmul _ _ _ fun x _ => ?_
  split_ifs
  · exact le_of_eq (Real.norm_eq_abs _)
  · rw [norm_zero]
    exact abs_nonneg _

/-- The integral of the integrand of the crossing diagram is at least `1 / 400`, for every copy at
a distance of at most one. -/
theorem le_integral_crossSum {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    1 / 400 ≤ ∫ τ in inner, crossSum (1 + ε) τ := by
  set Q : Set (Fin 2 → ℝ) := univ.pi fun j =>
    Ioo ((![1 - ε / 4, 1 - ε / 2] : Fin 2 → ℝ) j) ((![1, 1 - ε / 4] : Fin 2 → ℝ) j) with hQ
  have hmem : ∀ τ ∈ Q, (1 - ε / 4 < τ 0 ∧ τ 0 < 1) ∧ 1 - ε / 2 < τ 1 ∧ τ 1 < 1 - ε / 4 := by
    intro τ hτ
    exact ⟨hτ 0 (mem_univ _), hτ 1 (mem_univ _)⟩
  have hsub : Q ⊆ inner := by
    intro τ hτ
    have h := hmem τ hτ
    exact ⟨by linarith [h.2.1], by linarith [h.1.1, h.2.2], h.1.2⟩
  have hvol : volume Q = ENNReal.ofReal (ε / 4) * ENNReal.ofReal (ε / 4) := by
    rw [hQ, Real.volume_pi_Ioo, Fin.prod_univ_two]
    congr 2
    · show 1 - (1 - ε / 4) = ε / 4
      ring
    · show 1 - ε / 4 - (1 - ε / 2) = ε / 4
      ring
  have hQm : MeasurableSet Q := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have h1 := setIntegral_ge_of_const_le (μ := volume) (s := Q) (c := 1 / (25 * ε ^ 2)) hQm
    (by rw [hvol]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    (fun τ hτ => le_crossSum hε hε1 (hmem τ hτ).2.1
      (by linarith [(hmem τ hτ).1.1, (hmem τ hτ).2.2]) (hmem τ hτ).1.2)
    ((integrableOn_crossSum hε).mono_set hsub)
  have h2 : ∫ τ in Q, crossSum (1 + ε) τ ≤ ∫ τ in inner, crossSum (1 + ε) τ :=
    setIntegral_mono_set (integrableOn_crossSum hε)
      ((ae_restrict_iff' measurableSet_inner).2 (Filter.Eventually.of_forall fun τ hτ =>
        crossSum_nonneg (by linarith) hτ.1 hτ.2.2 hτ.2.1))
      (Filter.Eventually.of_forall hsub)
  refine le_trans (le_of_eq ?_) (h1.trans h2)
  rw [Measure.real, hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  field_simp
  norm_num

/-- The coefficient of the diagram of two crossing chords in `Z(K, K_ε)`, for the round unknot
with the radial framing, is minus the integral of `crossSum` divided by `16 π²`. -/
theorem coefficient_cross {ε : ℝ} (hε : 0 < ε) :
    preliminaryFramedIntegral.coefficient radialRound ε 2 cross =
      ((-(1 / (16 * Real.pi ^ 2)) * ∫ τ in inner, crossSum (1 + ε) τ : ℝ) : ℂ) := by
  have hsub : inner ⊆ preliminaryFramedIntegral.levels radialRound ε 2 := by
    intro τ hτ
    rw [mem_levels_two hε]
    refine ⟨hτ.2.1, fun j => ?_⟩
    have hj : -1 < τ j ∧ τ j < 1 := by
      fin_cases j
      · exact ⟨hτ.1.trans hτ.2.1, hτ.2.2⟩
      · exact ⟨hτ.1, hτ.2.1.trans hτ.2.2⟩
    exact ⟨⟨by linarith [hj.1], by linarith [hj.2]⟩, hj.2.ne, hj.1.ne'⟩
  unfold preliminaryFramedIntegral.coefficient
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_levels hε) hsub]
  · rw [setIntegral_congr_fun measurableSet_inner fun τ hτ => finsum_pairing_eq hε fun j => by
      fin_cases j
      · exact ⟨hτ.1.trans hτ.2.1, hτ.2.2⟩
      · exact ⟨hτ.1, hτ.2.1.trans hτ.2.2⟩, integral_complex_ofReal]
    push_cast
    rw [inv_pow, mul_pow, mul_pow, Complex.I_sq]
    ring
  · rintro τ ⟨hτ, hτ'⟩
    rw [mem_levels_two hε] at hτ
    have hj : ∃ j, 1 < |τ j| := by
      by_contra hcon
      push Not at hcon
      refine hτ' ⟨?_, hτ.1, ?_⟩
      · exact lt_of_le_of_ne (abs_le.1 (hcon 1)).1 (hτ.2 1).2.2.symm
      · exact lt_of_le_of_ne (abs_le.1 (hcon 0)).2 (hτ.2 0).2.1
    obtain ⟨j, hj⟩ := hj
    refine finsum_mem_eq_zero_of_forall_eq_zero fun P hP => ?_
    exact absurd (hP.1 j) (not_isPair hj _)

/-- **The coefficient of two crossing chords does not tend to zero.** For the round unknot with the
radial framing it is a real number of at most `-1 / (6400 π²)`, for every distance `0 < ε ≤ 1`. -/
theorem re_coefficient_cross_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (preliminaryFramedIntegral.coefficient radialRound ε 2 cross).re ≤
      -(1 / (6400 * Real.pi ^ 2)) := by
  have h := le_integral_crossSum hε hε1
  have hpi := Real.pi_pos
  rw [coefficient_cross hε, Complex.ofReal_re]
  have h2 : 0 < 1 / (16 * Real.pi ^ 2) := by positivity
  have h3 : 1 / (6400 * Real.pi ^ 2) = 1 / (16 * Real.pi ^ 2) * (1 / 400) := by
    field_simp
    norm_num
  rw [h3]
  nlinarith

end FurtherNotions.Concentric
