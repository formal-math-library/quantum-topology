/-
The crossings of the two upper curves of the twisted surgery triangle with the lower circles.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.FractionalCrossings
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedFamilies

/-!
# The crossings of the twisted system with the lower circles

The levels of the lower circles keep away from the slots, so each is taken by a strand of the
first curve only in the zone of the turns, once, and there the second curve takes it on the strand
`m q` further on, once.  Besides the second curve takes a level of one period once in the descent
on each strand `0 ≤ j < m q`, that is for each residue `k` and each label `l` modulo `m`, on the
strand `k + q i` with `i = l + a`.  Between the windows the two curves cross at the same places
and residues.  So the crossings of the second curve are those of the first and one for each
crossing of the meridian, residue and label.

## Main definitions

* `KnotFloer.SurgeryFormula.CoreCrossing`: the crossings of the meridian.
* `KnotFloer.SurgeryFormula.turnHeight`, `descentHeight`: the heights of the crossings.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.twistCrossing`: the crossing of the second curve.

## Main results

* `KnotFloer.SurgeryFormula.IsTwistedSystem.twistCrossing_bijective`.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Real Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- The height of the zone of the turns at which the strand `j` of the first profile takes `x`. -/
def turnHeight (q : ℕ) (n : ℤ) (ε b x : ℝ) (j : ℤ) : ℝ :=
  open scoped Classical in
  if h : ∃ θ ∈ Ioo (5 / 8 : ℝ) (3 / 4), b + turnLevel q n ε j θ = x then h.choose else 0

/-- The height at which the descent takes the value `v`. -/
def descentHeight (m a : ℕ) (v : ℝ) : ℝ :=
  open scoped Classical in
  if h : ∃ θ ∈ Ioo (-(1 / 2) : ℝ) (1 / 2), twistDescent m a θ = v then h.choose else 0

/-- The crossings of the meridian with the lower circles. -/
@[reducible] def CoreCrossing {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ}
    (F : WindingFrame S (t + 1)) : Type :=
  {w : Circle // ∃ i, coreLevel F.s₀ w ∈ F.level F.μ i}

/-- The levels between the end slots of a strand are taken once in the zone of the turns. -/
theorem existsUnique_turnLevel {q : ℕ} {n : ℤ} {ε b x : ℝ} {j : ℤ}
    (hx : x - b ∈ uIoo (slotLevel q ε j) (slotLevel q ε (j - n))) :
    ∃! θ, θ ∈ Ioo (5 / 8 : ℝ) (3 / 4) ∧ b + turnLevel q n ε j θ = x := by
  have hne : slotLevel q ε j ≠ slotLevel q ε (j - n) := by
    intro e
    rw [e, uIoo, inf_idem, sup_idem, Ioo_self] at hx
    exact hx
  set A := slotLevel q ε j
  set B := slotLevel q ε (j - n)
  set f := smoothStep (5 / 8 : ℝ) (3 / 4) with hf
  have h5 : f (5 / 8) = 0 := smoothStep_of_le (by norm_num) le_rfl
  have h3 : f (3 / 4) = 1 := smoothStep_of_ge (by norm_num) le_rfl
  have hv : (A - (x - b)) / (A - B) ∈ Ioo (f (5 / 8)) (f (3 / 4)) := by
    rw [h5, h3]
    rcases lt_or_gt_of_ne hne with h | h
    · rw [uIoo_of_lt h] at hx
      refine ⟨div_pos_of_neg_of_neg (by linarith [hx.1]) (by linarith), ?_⟩
      rw [div_lt_one_of_neg (by linarith)]
      linarith [hx.2]
    · rw [uIoo_of_gt h] at hx
      refine ⟨div_pos (by linarith [hx.2]) (by linarith), ?_⟩
      rw [div_lt_one (by linarith)]
      linarith [hx.1]
  obtain ⟨θ, hθ, he⟩ := intermediate_value_Ioo (show (5 / 8 : ℝ) ≤ 3 / 4 by norm_num)
    (contDiff_smoothStep _ _).continuous.continuousOn hv
  have hAB : A - B ≠ 0 := sub_ne_zero.2 hne
  have heq : ∀ u, b + turnLevel q n ε j u = x ↔ f u = (A - (x - b)) / (A - B) := fun u => by
    rw [turnLevel, eq_div_iff hAB]
    constructor <;> intro h <;> linarith
  refine ⟨θ, ⟨hθ, (heq θ).2 he⟩, fun u hu => ?_⟩
  exact (strictMonoOn_of_deriv_pos (convex_Icc (5 / 8 : ℝ) (3 / 4))
    (contDiff_smoothStep _ _).continuous.continuousOn fun w hw => by
      rw [interior_Icc] at hw
      exact deriv_smoothStep_pos hw.1 hw.2).injOn (Ioo_subset_Icc_self hu.1)
    (Ioo_subset_Icc_self hθ) (((heq u).1 hu.2).trans he.symm)

/-- A value of a strand in the zone of the turns off the end slots is between them. -/
theorem mem_uIoo_of_turnLevel_eq {q : ℕ} {n : ℤ} {ε b x : ℝ} {j : ℤ} {θ : ℝ}
    (h : b + turnLevel q n ε j θ = x) (hj : x ≠ b + slotLevel q ε j)
    (hj' : x ≠ b + slotLevel q ε (j - n)) :
    x - b ∈ uIoo (slotLevel q ε j) (slotLevel q ε (j - n)) := by
  have hm := turnLevel_mem_uIcc (q := q) (n := n) (ε := ε) (j := j) (θ := θ)
  rw [show turnLevel q n ε j θ = x - b by linarith, mem_uIcc] at hm
  have h1 : x - b ≠ slotLevel q ε j := fun e => hj (by linarith)
  have h2 : x - b ≠ slotLevel q ε (j - n) := fun e => hj' (by linarith)
  rcases hm with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have := ha.lt_of_ne h1.symm
    have := hb.lt_of_ne h2
    rw [uIoo_of_lt (by linarith)]
    constructor <;> assumption
  · have := ha.lt_of_ne h2.symm
    have := hb.lt_of_ne h1
    rw [uIoo_of_gt (by linarith)]
    constructor <;> assumption

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube K} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → Y} {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ}
  {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ : ℝ} {γ δ : Circle → S}

namespace IsTwistedSystem

variable (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ)

include D

omit [RiemannSurface S] in
/-- Levels are off the translates of the slots by half turns. -/
theorem level_ne_slot {i : Fin (t + 1)} {x : ℝ} (hx : x ∈ F.level F.μ i) {d : ℝ}
    (hd : d ∈ Icc c 0) (j k : ℤ) : x ≠ b + d + slotLevel q ε j + k * π := by
  intro e
  obtain ⟨h1, h2⟩ := slotLevel_mem D.first.strands.pos D.width_pos j
  refine (D.first.gap.level i x hx (2 * (j / q) + k)).not_gt (abs_lt.2 ?_)
  push_cast
  constructor <;> linarith [D.radius_lt, D.lt_gap, D.first.gap.pos, hd.1, hd.2]

omit [RiemannSurface S] in
/-- A level of the period left of the radius of the longitude lies between the gaps. -/
theorem coreLevel_bounds {i : Fin (t + 1)} {w : Circle} (hx : coreLevel F.s₀ w ∈ F.level F.μ i) :
    F.s₀ - 2 * π + η ≤ coreLevel F.s₀ w ∧ coreLevel F.s₀ w ≤ F.s₀ - η := by
  obtain ⟨h1, h2⟩ := coreLevel_mem F.s₀ w
  have ha := D.first.gap.level i _ hx (-2)
  have hb := D.first.gap.level i _ hx 0
  push_cast at ha hb
  rw [abs_of_nonneg (by linarith)] at ha
  rw [abs_of_nonpos (by linarith)] at hb
  constructor <;> linarith

omit [RiemannSurface S] in
/-- The slots are those of the first curve translated by less than the distance to a level. -/
theorem translate_mem_uIoo {i : Fin (t + 1)} {x : ℝ} (hx : x ∈ F.level F.μ i) {j l : ℤ} :
    x - (b + c) ∈ uIoo (slotLevel q ε j) (slotLevel q ε l) ↔
      x - b ∈ uIoo (slotLevel q ε j) (slotLevel q ε l) := by
  have hoff : ∀ j, (slotLevel q ε j < x - (b + c) ↔ slotLevel q ε j < x - b) ∧
      (x - (b + c) < slotLevel q ε j ↔ x - b < slotLevel q ε j) := fun j => by
    have hc := D.neg
    have key : ¬ (x ∈ Icc (b + c + slotLevel q ε j) (b + slotLevel q ε j)) := fun h =>
      D.level_ne_slot hx (d := x - b - slotLevel q ε j)
        ⟨by linarith [h.1], by linarith [h.2]⟩ j 0 (by push_cast; ring)
    simp only [mem_Icc, not_and_or, not_le] at key
    rcases key with h | h <;> constructor <;> constructor <;> intro <;> linarith
  simp only [uIoo, mem_Ioo, inf_lt_iff, lt_sup_iff, (hoff j).1, (hoff j).2, (hoff l).1, (hoff l).2]

omit [RiemannSurface S] in
/-- A strand takes a level off the slots in the zone of the turns only, between its end slots. -/
theorem turn_cases {i : Fin (t + 1)} {x : ℝ} (hx : x ∈ F.level F.μ i) {d : ℝ} (hd : d ∈ Icc c 0)
    {j : ℤ} {θ : ℝ} (h : b + d + turnLevel q n ε j θ = x) :
    θ ∈ Ioo (5 / 8 : ℝ) (3 / 4) ∧
      x - (b + d) ∈ uIoo (slotLevel q ε j) (slotLevel q ε (j - n)) := by
  have h0 : ∀ (j k : ℤ), x ≠ b + d + slotLevel q ε j + k * π := D.level_ne_slot hx hd
  exact ⟨mem_Ioo_of_turnLevel_eq h0 h, mem_uIoo_of_turnLevel_eq h (by simpa using h0 j 0)
    (by simpa using h0 (j - n) 0)⟩

omit [RiemannSurface S] in
/-- The value of the descent on the strand `j` over a level of the period is inside its range
exactly for `0 ≤ j < m q`. -/
theorem descent_mem_iff {i : Fin (t + 1)} {w : Circle} (hx : coreLevel F.s₀ w ∈ F.level F.μ i)
    (j : ℤ) :
    b + c + slotLevel q ε j - coreLevel F.s₀ w ∈ Ioo 0 ((m : ℝ) * (2 * π)) ↔
      0 ≤ j ∧ j < m * q := by
  obtain ⟨h1, h2⟩ := D.coreLevel_bounds hx
  obtain ⟨s1, s2⟩ := slotLevel_mem D.first.strands.pos D.width_pos j
  have hη := D.first.gap.pos
  have hq : (0 : ℤ) < q := by exact_mod_cast D.first.strands.pos
  have hr := D.radius_lt
  have hg := D.lt_gap
  have hn := D.neg
  constructor
  · intro h
    have ha : (-1 : ℝ) < (j / q : ℤ) := by nlinarith [h.1, Real.pi_pos]
    have hb : ((j / q : ℤ) : ℝ) < m := by nlinarith [h.2, Real.pi_pos]
    have ha' : -1 < j / (q : ℤ) := by exact_mod_cast ha
    have hb' : j / (q : ℤ) < m := by exact_mod_cast hb
    exact ⟨by by_contra hj; have := Int.ediv_neg_of_neg_of_pos (not_le.1 hj) hq; omega,
      (Int.ediv_lt_iff_lt_mul hq).1 hb'⟩
  · intro h
    have ha : 0 ≤ j / (q : ℤ) := Int.ediv_nonneg h.1 hq.le
    have hb : j / (q : ℤ) + 1 ≤ m := by
      have := (Int.ediv_lt_iff_lt_mul hq).2 h.2
      omega
    have ha' : (0 : ℝ) ≤ (j / q : ℤ) := by exact_mod_cast ha
    have hb' : ((j / q : ℤ) : ℝ) + 1 ≤ m := by exact_mod_cast hb
    constructor <;> nlinarith [Real.pi_pos]

omit [RiemannSurface S] in
/-- The height in the zone of the turns. -/
theorem turnHeight_spec {i : Fin (t + 1)} {x : ℝ} (hx : x ∈ F.level F.μ i) {j : ℤ}
    (h : x - b ∈ uIoo (slotLevel q ε j) (slotLevel q ε (j - n))) :
    turnHeight q n ε (b + c) x j ∈ Ioo (5 / 8 : ℝ) (3 / 4) ∧
      twistLevel q n m a ε (b + c) (j + m * q) (turnHeight q n ε (b + c) x j) = x := by
  have he := (existsUnique_turnLevel ((D.translate_mem_uIoo hx).2 h)).exists
  rw [turnHeight, dif_pos he]
  obtain ⟨h1, h2⟩ := he.choose_spec
  refine ⟨h1, ?_⟩
  rw [twistLevel_of_ge D.first.strands.pos (by linarith [h1.1]), add_sub_cancel_right]
  exact h2

omit [RiemannSurface S] in
/-- The height in the descent. -/
theorem descentHeight_spec {i : Fin (t + 1)} {w : Circle} (hx : coreLevel F.s₀ w ∈ F.level F.μ i)
    {j : ℤ} (h : 0 ≤ j ∧ j < m * q) :
    descentHeight m a (b + c + slotLevel q ε j - coreLevel F.s₀ w) ∈
        Ioo (-(1 / 2) : ℝ) (1 / 2) ∧
      twistLevel q n m a ε (b + c) j
        (descentHeight m a (b + c + slotLevel q ε j - coreLevel F.s₀ w)) = coreLevel F.s₀ w := by
  have he := (existsUnique_twistDescent D.turns_lt ((D.descent_mem_iff hx j).2 h) fun e =>
    D.level_ne_slot hx (d := c) ⟨le_rfl, D.neg.le⟩ j (-(2 * a + 1))
      (by push_cast; linarith)).exists
  rw [descentHeight, dif_pos he]
  obtain ⟨h1, h2⟩ := he.choose_spec
  refine ⟨h1, ?_⟩
  rw [twistLevel, turnLevel_of_le (by linarith [h1.2]), h2]
  ring

/-- The strand of the residue `k` and the label `l`. -/
def descentStrand {m : ℕ} (q a : ℕ) (k : Fin q) (l : ZMod m) : ℤ :=
  ((k : ℕ) : ℤ) + q * ((l + (a : ZMod m)).val : ℤ)

omit D in
/-- It is one of the first `m q`. -/
theorem descentStrand_mem {m : ℕ} [NeZero m] (k : Fin q) (l : ZMod m) :
    0 ≤ descentStrand q a k l ∧ descentStrand q a k l < m * q := by
  have h1 := k.2
  have h2 : (l + (a : ZMod m)).val + 1 ≤ m := (l + (a : ZMod m)).val_lt
  have h3 := Nat.mul_le_mul_left q h2
  refine ⟨by rw [descentStrand]; positivity, ?_⟩
  rw [descentStrand, mul_comm (m : ℤ)]
  have : ((k : ℕ) : ℤ) + q * ((l + (a : ZMod m)).val : ℤ) =
      (((k : ℕ) + q * (l + (a : ZMod m)).val : ℕ) : ℤ) := by push_cast; ring
  rw [this]
  have h4 : (k : ℕ) + q * (l + (a : ZMod m)).val < q * m := by
    rw [mul_add, mul_one] at h3
    omega
  exact_mod_cast h4

variable [NeZero m] {P : Type*}

/-- **The crossing of the second curve** of a crossing of the first, or of a crossing of the
meridian with a residue and a label. -/
def twistCrossing :
    Crossing F (fun j θ => b + turnLevel q n ε j θ) q P ⊕ (CoreCrossing F × Fin q) × ZMod m →
      Crossing F (twistLevel q n m a ε (b + c)) q P
  | .inl (.inl z) => .inl ⟨(z.1.1, z.1.2.1 + m * q,
      turnHeight q n ε (b + c) (coreLevel F.s₀ z.1.1) z.1.2.1), by
        obtain ⟨i, hi⟩ := z.2.2.1
        have h := D.turn_cases hi (d := 0) ⟨D.neg.le, le_rfl⟩ (j := z.1.2.1) (θ := z.1.2.2)
          (by simpa using z.2.2.2)
        obtain ⟨h1, h2⟩ := D.turnHeight_spec hi (by simpa using h.2)
        exact ⟨abs_lt.2 ⟨by linarith [h1.1], h1.2⟩, z.2.2.1, h2⟩⟩
  | .inl (.inr z) => .inr z
  | .inr z => .inl ⟨(z.1.1.1, descentStrand q a z.1.2 z.2, descentHeight m a
      (b + c + slotLevel q ε (descentStrand q a z.1.2 z.2) - coreLevel F.s₀ z.1.1.1)), by
        obtain ⟨i, hi⟩ := z.1.1.2
        obtain ⟨h1, h2⟩ := D.descentHeight_spec hi (descentStrand_mem z.1.2 z.2)
        exact ⟨abs_lt.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩, z.1.1.2, h2⟩⟩

omit [RiemannSurface S] in
/-- **The crossings of the second curve** are those of the first and of the meridian with a
residue and a label. -/
theorem twistCrossing_bijective : Bijective (D.twistCrossing (P := P)) := by
  have hq : (0 : ℤ) < q := by exact_mod_cast D.first.strands.pos
  constructor
  · rintro ((⟨⟨w, j, θ⟩, h⟩ | z) | ⟨⟨w, k⟩, l⟩) ((⟨⟨w', j', θ'⟩, h'⟩ | z') | ⟨⟨w', k'⟩, l'⟩) e
      <;> simp only [twistCrossing, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq, Subtype.mk.injEq,
        Prod.mk.injEq] at e
    · obtain ⟨rfl, hj, -⟩ := e
      obtain rfl : j = j' := by omega
      obtain ⟨i, hi⟩ := h.2.1
      have hl : b + turnLevel q n ε j θ = coreLevel F.s₀ w := h.2.2
      have hl' : b + turnLevel q n ε j θ' = coreLevel F.s₀ w := h'.2.2
      obtain ⟨h1, h2⟩ := D.turn_cases hi (d := 0) ⟨D.neg.le, le_rfl⟩ (by simpa using hl)
      obtain ⟨h3, -⟩ := D.turn_cases hi (d := 0) ⟨D.neg.le, le_rfl⟩ (by simpa using hl')
      obtain rfl := (existsUnique_turnLevel (x := coreLevel F.s₀ w)
        (by simpa using h2)).unique ⟨h1, hl⟩ ⟨h3, hl'⟩
      rfl
    · exfalso
      obtain ⟨rfl, hj, hθ⟩ := e
      obtain ⟨i, hi⟩ := h.2.1
      have hl : b + turnLevel q n ε j θ = coreLevel F.s₀ (w'.1) := h.2.2
      have h2 := (D.turn_cases hi (d := 0) ⟨D.neg.le, le_rfl⟩ (by simpa using hl)).2
      obtain ⟨h3, -⟩ := D.turnHeight_spec hi (by simpa using h2)
      obtain ⟨h4, -⟩ := D.descentHeight_spec hi (descentStrand_mem (a := a) k' l')
      rw [hθ] at h3
      linarith [h3.1, h4.2]
    · rw [e]
    · exfalso
      obtain ⟨rfl, hj, hθ⟩ := e
      obtain ⟨i, hi⟩ := h'.2.1
      have hl : b + turnLevel q n ε j' θ' = coreLevel F.s₀ (w.1) := h'.2.2
      have h2 := (D.turn_cases hi (d := 0) ⟨D.neg.le, le_rfl⟩ (by simpa using hl)).2
      obtain ⟨h3, -⟩ := D.turnHeight_spec hi (by simpa using h2)
      obtain ⟨h4, -⟩ := D.descentHeight_spec hi (descentStrand_mem (a := a) k l)
      rw [← hθ] at h3
      linarith [h3.1, h4.2]
    · obtain ⟨hw, hj, -⟩ := e
      obtain rfl : w = w' := Subtype.ext hw
      simp only [descentStrand] at hj
      have hk : ((k : ℕ) : ℤ) = (k' : ℕ) := by
        have := k.2
        have := k'.2
        exact sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd (m := (q : ℤ))
          ⟨((l' + (a : ZMod m)).val : ℤ) - (l + (a : ZMod m)).val, by linarith⟩
          (abs_lt.2 ⟨by omega, by omega⟩))
      obtain rfl : k = k' := Fin.ext (by exact_mod_cast hk)
      have hl : ((l + (a : ZMod m)).val : ℤ) = (l' + (a : ZMod m)).val :=
        mul_left_cancel₀ hq.ne' (by linarith)
      obtain rfl : l = l' := add_right_cancel (ZMod.val_injective m (by exact_mod_cast hl))
      rfl
  · rintro (⟨⟨w, j, θ⟩, hθ, hlev, hl⟩ | z)
    · obtain ⟨i, hi⟩ := hlev
      simp only at hl hi
      rcases (twistLevel_eq_iff (D.level_ne_slot hi (d := c) ⟨le_rfl, D.neg.le⟩)
        D.first.strands.pos).1 hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hjm : 0 ≤ j ∧ j < m * q := by
          refine (D.descent_mem_iff hi j).1 ?_
          rw [← h2]
          refine ⟨((twistDescent_of_le (m := m) (a := a) le_rfl).symm.le.trans
            (monotone_twistDescent D.turns_lt h1.1.le)).lt_of_ne fun e => ?_,
            ((monotone_twistDescent D.turns_lt h1.2.le).trans
              (twistDescent_of_ge (m := m) (a := a) le_rfl).le).lt_of_ne fun e => ?_⟩
          · exact D.level_ne_slot hi (d := c) ⟨le_rfl, D.neg.le⟩ j 0 (by push_cast; linarith)
          · exact D.level_ne_slot hi (d := c) ⟨le_rfl, D.neg.le⟩ j (-(2 * m : ℤ))
              (by push_cast; linarith)
        set k : Fin q := ⟨(j % q).toNat, by
          have := Int.emod_nonneg j hq.ne'
          have := Int.emod_lt_of_pos j hq
          omega⟩ with hk
        set l : ZMod m := ((j / q).toNat : ZMod m) - a with hld
        have hj : descentStrand q a k l = j := by
          have h0 := Int.emod_nonneg j hq.ne'
          have h3 : 0 ≤ j / (q : ℤ) := Int.ediv_nonneg hjm.1 hq.le
          have h4 : (j / (q : ℤ)).toNat < m := by
            have := (Int.ediv_lt_iff_lt_mul hq).2 hjm.2
            omega
          rw [descentStrand, hld, sub_add_cancel, ZMod.val_natCast_of_lt h4, hk,
            Int.toNat_of_nonneg h3]
          simp only [Int.toNat_of_nonneg h0]
          exact Int.emod_add_mul_ediv j q
        refine ⟨.inr ((⟨w, i, hi⟩, k), l), ?_⟩
        simp only [twistCrossing, hj, Sum.inl.injEq, Subtype.mk.injEq, Prod.mk.injEq, true_and]
        obtain ⟨h5, h6⟩ := D.descentHeight_spec hi hjm
        rw [twistLevel, turnLevel_of_le (by linarith [h5.2])] at h6
        have hmid : b + c + slotLevel q ε j - coreLevel F.s₀ w ≠ π * (2 * a + 1) := fun e =>
          D.level_ne_slot hi (d := c) ⟨le_rfl, D.neg.le⟩ j (-(2 * a + 1)) (by push_cast; linarith)
        exact (existsUnique_twistDescent D.turns_lt ((D.descent_mem_iff hi j).2 hjm) hmid).unique
          ⟨h5, by linarith⟩ ⟨h1, h2⟩
      · have h3 := (D.turn_cases hi (d := c) ⟨le_rfl, D.neg.le⟩ h2).2
        have h4 := (D.translate_mem_uIoo hi).1 h3
        obtain ⟨u, hu, hul⟩ := (existsUnique_turnLevel h4).exists
        refine ⟨.inl (.inl ⟨(w, j - m * q, u),
          abs_lt.2 ⟨by linarith [hu.1], hu.2⟩, ⟨i, hi⟩, hul⟩), ?_⟩
        simp only [twistCrossing, sub_add_cancel, Sum.inl.injEq, Subtype.mk.injEq, Prod.mk.injEq,
          true_and]
        obtain ⟨h5, h6⟩ := D.turnHeight_spec hi h4
        rw [twistLevel_of_ge D.first.strands.pos (by linarith [h5.1]), add_sub_cancel_right] at h6
        exact (existsUnique_turnLevel h3).unique ⟨h5, h6⟩ ⟨h1, h2⟩
    · exact ⟨.inl (.inr z), rfl⟩

end IsTwistedSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
