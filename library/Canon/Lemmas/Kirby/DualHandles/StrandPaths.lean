/-
Paths around a normal polygon with the strands and the square replaced.
-/
import Canon.Lemmas.Kirby.DualHandles.NormalData
import Canon.Lemmas.Kirby.DualHandles.RoundSquare

/-!
# Replacing the strands of a normal position

A path around an integer polygon in normal position passes each strand on one gap, at a height
proportional to the level `-1 ≤ σ ≤ 1`.  Replacing the strands by rising arcs inside the box, and
the square by a closed curve of the plane `z = 0` outside them, gives injective paths that advance
in some direction on every short interval.

## Main definitions

* `Kirby.DualHandles.InBox`, `Kirby.DualHandles.substitute`, `Kirby.DualHandles.StrandArcs`.

## Main results

* `Kirby.DualHandles.StrandGaps.injective_substitute`,
  `Kirby.DualHandles.StrandGaps.locDir_substitute`.
-/

open PolyLink Knot Real
open scoped InnerProductSpace

noncomputable section

namespace Kirby.DualHandles

/-- The open box `2/5 < ρ < 11/5`, `|z| < 4/5` around the circle. -/
def InBox (X : R3) : Prop :=
  4 / 25 < X 0 ^ 2 + X 1 ^ 2 ∧ X 0 ^ 2 + X 1 ^ 2 < 121 / 25 ∧ X 2 ^ 2 < 16 / 25

@[simp] theorem intPoint_zero (v : IntPoint) : intPoint v 0 = (v.1 : ℝ) / 1000000 := by
  simp [intPoint]

@[simp] theorem intPoint_one (v : IntPoint) : intPoint v 1 = (v.2.1 : ℝ) / 1000000 := by
  simp [intPoint]

@[simp] theorem intPoint_two (v : IntPoint) : intPoint v 2 = (v.2.2 : ℝ) / 1000000 := by
  simp [intPoint]

/-- The edges of the real polygon are those of the integer polygon. -/
theorem edgeList_map_intPoint (l : List IntPoint) :
    edgeList (l.map intPoint) = (intEdges l).map (Prod.map intPoint intPoint) := by
  rw [edgeList, intEdges, ← List.map_rotate, List.zip_map]

/-- An edge outside the box does not meet it. -/
theorem not_inBox_of_outsideBox {e : IntPoint × IntPoint} (he : OutsideBox e) {X : R3}
    (hX : X ∈ segment ℝ (intPoint e.1) (intPoint e.2)) : ¬InBox X := by
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := hX
  rintro ⟨h1, h2, h3⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, intPoint_zero, intPoint_one,
    intPoint_two] at h1 h2 h3
  set p : ℝ := (e.1.1 : ℝ) / 1000000 with hp
  set p' : ℝ := (e.1.2.1 : ℝ) / 1000000 with hp'
  set r : ℝ := (e.2.1 : ℝ) / 1000000 with hr
  set r' : ℝ := (e.2.2.1 : ℝ) / 1000000 with hr'
  have lin : ∀ {x y c : ℝ}, c ≤ x → c ≤ y → c ≤ u * x + v * y := fun hx hy => by
    have := add_le_add (mul_le_mul_of_nonneg_left hx hu) (mul_le_mul_of_nonneg_left hy hv)
    rw [← add_mul, huv, one_mul] at this
    exact this
  have lin' : ∀ {x y c : ℝ}, x ≤ c → y ≤ c → u * x + v * y ≤ c := fun hx hy => by
    have := add_le_add (mul_le_mul_of_nonneg_left hx hu) (mul_le_mul_of_nonneg_left hy hv)
    rw [← add_mul, huv, one_mul] at this
    exact this
  have cast_le : ∀ {m k : ℤ}, m ≤ k → (m : ℝ) / 1000000 ≤ (k : ℝ) / 1000000 := fun h =>
    div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)
  rcases he with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ |
    ⟨a, b⟩ | ⟨a, b⟩
  · have := lin (cast_le a) (cast_le b)
    push_cast at this
    nlinarith
  · have := lin' (cast_le a) (cast_le b)
    push_cast at this
    nlinarith
  · have a' : p ^ 2 + p' ^ 2 ≤ 4 / 25 := by
      rw [hp, hp', div_pow, div_pow, ← add_div, div_le_iff₀ (by norm_num)]
      norm_num
      exact_mod_cast a
    have b' : r ^ 2 + r' ^ 2 ≤ 4 / 25 := by
      rw [hr, hr', div_pow, div_pow, ← add_div, div_le_iff₀ (by norm_num)]
      norm_num
      exact_mod_cast b
    have key := lin' a' b'
    have e1 : u * (p ^ 2 + p' ^ 2) + v * (r ^ 2 + r' ^ 2) -
        ((u * p + v * r) ^ 2 + (u * p' + v * r') ^ 2) =
        u * v * ((p - r) ^ 2 + (p' - r') ^ 2) := by
      rw [← eq_sub_iff_add_eq'] at huv
      subst huv
      ring
    nlinarith [mul_nonneg (mul_nonneg hu hv) (add_nonneg (sq_nonneg (p - r)) (sq_nonneg (p' - r')))]
  · have := lin (cast_le a) (cast_le b)
    push_cast at this
    simp only [← hp, ← hr] at this
    nlinarith [mul_le_mul this this (by norm_num) (le_trans (by norm_num) this),
      sq_nonneg (u * p' + v * r')]
  · have := lin' (cast_le a) (cast_le b)
    push_cast at this
    simp only [← hp, ← hr] at this
    nlinarith [mul_le_mul (neg_le_neg this) (neg_le_neg this) (by norm_num)
        (le_trans (by norm_num) (neg_le_neg this)),
      sq_nonneg (u * p' + v * r')]
  · have := lin (cast_le a) (cast_le b)
    push_cast at this
    simp only [← hp', ← hr'] at this
    nlinarith [mul_le_mul this this (by norm_num) (le_trans (by norm_num) this),
      sq_nonneg (u * p + v * r)]
  · have := lin' (cast_le a) (cast_le b)
    push_cast at this
    simp only [← hp', ← hr'] at this
    nlinarith [mul_le_mul (neg_le_neg this) (neg_le_neg this) (by norm_num)
        (le_trans (by norm_num) (neg_le_neg this)),
      sq_nonneg (u * p + v * r)]
  · have := lin (cast_le a) (cast_le b)
    push_cast at this
    rw [add_div, add_div] at this
    simp only [← hp, ← hp', ← hr, ← hr'] at this
    nlinarith [mul_le_mul this this (by norm_num) (le_trans (by norm_num) this),
      sq_nonneg (u * p + v * r - (u * p' + v * r'))]
  · have := lin' (cast_le a) (cast_le b)
    push_cast at this
    rw [add_div, add_div] at this
    simp only [← hp, ← hp', ← hr, ← hr'] at this
    nlinarith [mul_le_mul (neg_le_neg this) (neg_le_neg this) (by norm_num)
        (le_trans (by norm_num) (neg_le_neg this)),
      sq_nonneg (u * p + v * r - (u * p' + v * r'))]
  · have := lin (cast_le a) (cast_le b)
    push_cast at this
    rw [sub_div, sub_div] at this
    simp only [← hp, ← hp', ← hr, ← hr'] at this
    nlinarith [mul_le_mul this this (by norm_num) (le_trans (by norm_num) this),
      sq_nonneg (u * p + v * r + (u * p' + v * r'))]
  · have := lin' (cast_le a) (cast_le b)
    push_cast at this
    rw [sub_div, sub_div] at this
    simp only [← hp, ← hp', ← hr, ← hr'] at this
    nlinarith [mul_le_mul (neg_le_neg this) (neg_le_neg this) (by norm_num)
        (le_trans (by norm_num) (neg_le_neg this)),
      sq_nonneg (u * p + v * r + (u * p' + v * r'))]

/-- The level of a parameter on the gap of a strand: from `-1` at the bottom to `1` at the top. -/
def strandLevel (up : Bool) (a b t : ℝ) : ℝ :=
  if up then 2 * ((t - a) / (b - a)) - 1 else 1 - 2 * ((t - a) / (b - a))

/-- The point of the vertical strand over `(x / 1000000, 0)` at level `σ`. -/
def vertPoint (x : ℤ) (σ : ℝ) : R3 := !₂[(x : ℝ) / 1000000, 0, 4 / 5 * σ]

variable {n : ℕ}

/-- The gaps of the strands: on each of them the path is the strand at its level. -/
structure StrandGaps (B : Fin (n + 1) → Set ℝ) (q : Fin (n + 1) → ℝ → R3)
    (strands : List (Strand n)) (a b : Strand n → ℝ) : Prop where
  /-- The strand is run through between two consecutive break points. -/
  isGap : ∀ s ∈ strands, IsGap (B s.comp.succ) (a s) (b s)
  /-- The path on the gap. -/
  apply_eq : ∀ s ∈ strands, ∀ t ∈ Set.Icc (a s) (b s),
    q s.comp.succ t = vertPoint s.x (strandLevel s.up (a s) (b s) t)
  /-- The strands are distinguished by component and gap. -/
  injective : ∀ s ∈ strands, ∀ s' ∈ strands, s.comp = s'.comp →
    (∃ m : ℤ, a s = a s' + m * (2 * π)) → s = s'

/-- The edge of a strand in `ℝ³`. -/
theorem intPoint_edge (s : Strand n) :
    intPoint s.edge.1 = vertPoint s.x (if s.up then -1 else 1) ∧
      intPoint s.edge.2 = vertPoint s.x (if s.up then 1 else -1) := by
  unfold Strand.edge
  constructor <;> split_ifs <;> refine PolyLink.ext3 ?_ ?_ ?_ <;>
    simp [intPoint, vertPoint] <;> norm_num

/-- A normal position has strand gaps. -/
theorem exists_strandGaps {u : Fin (n + 1) → List IntPoint} {strands : List (Strand n)}
    (hu : IsNormal u strands) {B : Fin (n + 1) → Set ℝ} {γ : ℝ} {q : Fin (n + 1) → ℝ → R3}
    (hq : Realises (realLink u) B γ q) : ∃ a b, StrandGaps B q strands a b := by
  have h : ∀ s : Strand n, ∃ a b, s ∈ strands → IsGap (B s.comp.succ) a b ∧
      q s.comp.succ a = intPoint s.edge.1 ∧ q s.comp.succ b = intPoint s.edge.2 := fun s => by
    by_cases hs : s ∈ strands
    · obtain ⟨a, b, hg, ha, hb⟩ := hq.edge_mem s.comp.succ
        (intPoint s.edge.1, intPoint s.edge.2) (by
          rw [realLink, edgeList_map_intPoint]
          exact List.mem_map_of_mem (hu.strand_mem s hs).2)
      exact ⟨a, b, fun _ => ⟨hg, ha, hb⟩⟩
    · exact ⟨0, 0, fun h => absurd h hs⟩
  choose a b hab using h
  refine ⟨a, b, fun s hs => (hab s hs).1, fun s hs t ht => ?_, fun s hs s' hs' hc hm => ?_⟩
  · obtain ⟨hg, ha, hb⟩ := hab s hs
    rw [hq.apply_of_gap hg ht.1 ht.2, ha, hb, (intPoint_edge s).1, (intPoint_edge s).2,
      strandLevel]
    refine PolyLink.ext3 ?_ ?_ ?_ <;> cases s.up <;> simp [vertPoint] <;> ring
  · obtain ⟨m, hm⟩ := hm
    obtain ⟨hg, ha, hb⟩ := hab s hs
    obtain ⟨hg', ha', hb'⟩ := hab s' hs'
    obtain ⟨c, x, up⟩ := s
    obtain ⟨c', x', up'⟩ := s'
    simp only at hc
    subst hc
    have h1 : q c.succ (a ⟨c, x, up⟩) = q c.succ (a ⟨c, x', up'⟩) := by
      rw [hm]
      exact (hq.periodic c.succ).int_mul m _
    simp only at ha ha'
    rw [ha, ha', (intPoint_edge _).1, (intPoint_edge _).1] at h1
    have hx : (x : ℝ) / 1000000 = x' / 1000000 := by
      simpa [vertPoint] using congrArg (fun p : R3 => p 0) h1
    have hz := congrArg (fun p : R3 => p 2) h1
    simp [vertPoint] at hz
    have hx' : x = x' := by exact_mod_cast (div_left_inj' (by norm_num : (1000000 : ℝ) ≠ 0)).1 hx
    subst hx'
    cases up <;> cases up' <;> simp at hz ⊢ <;> linarith

open scoped Classical in
/-- The paths with the strands replaced by the arcs `F` and the first component by `A`. -/
def substitute (q : Fin (n + 1) → ℝ → R3) (strands : List (Strand n)) (a b : Strand n → ℝ)
    (F : Strand n → ℝ → R3) (A : ℝ → R3) : Fin (n + 1) → ℝ → R3 :=
  Fin.cases A fun i t =>
    if h : ∃ s ∈ strands, s.comp = i ∧ toIcoMod Real.two_pi_pos (a s) t < b s then
      F h.choose (strandLevel h.choose.up (a h.choose) (b h.choose)
        (toIcoMod Real.two_pi_pos (a h.choose) t))
    else q i.succ t

/-- Arcs that may replace the strands: rising, equal to the strands near their ends, inside the
box and near the centre, with disjoint images. -/
structure StrandArcs (strands : List (Strand n)) (F : Strand n → ℝ → R3) : Prop where
  /-- The arcs are continuous. -/
  continuous : ∀ s ∈ strands, Continuous (F s)
  /-- Near the ends they are the strands. -/
  eq_vert : ∀ s ∈ strands, ∀ σ : ℝ, 3 / 4 ≤ |σ| → |σ| ≤ 1 → F s σ = vertPoint s.x σ
  /-- They rise. -/
  rate : ∀ s ∈ strands, ∃ m, 0 < m ∧ ∀ σ σ', -1 ≤ σ → σ ≤ σ' → σ' ≤ 1 →
    m * (σ' - σ) ≤ F s σ' 2 - F s σ 2
  /-- They stay between the cylinders. -/
  annulus : ∀ s ∈ strands, ∀ σ : ℝ, |σ| < 1 →
    4 / 25 < F s σ 0 ^ 2 + F s σ 1 ^ 2 ∧ F s σ 0 ^ 2 + F s σ 1 ^ 2 < 169 / 400
  /-- Different arcs are disjoint. -/
  disjoint : ∀ s ∈ strands, ∀ s' ∈ strands, ∀ σ σ' : ℝ, |σ| ≤ 1 → |σ'| ≤ 1 →
    F s σ = F s' σ' → s = s'

namespace StrandArcs

variable {strands : List (Strand n)} {F : Strand n → ℝ → R3}

/-- The interior of an arc lies in the box. -/
theorem inBox (hF : StrandArcs strands F) {s : Strand n} (hs : s ∈ strands) {σ : ℝ}
    (hσ : |σ| < 1) : InBox (F s σ) := by
  obtain ⟨h1, h2⟩ := hF.annulus s hs σ hσ
  obtain ⟨m, hm, hr⟩ := hF.rate s hs
  have hσ' := abs_lt.1 hσ
  have e1 := hr (-1) σ le_rfl hσ'.1.le hσ'.2.le
  have e2 := hr σ 1 hσ'.1.le hσ'.2.le le_rfl
  rw [hF.eq_vert s hs 1 (by norm_num) (by norm_num)] at e2
  rw [hF.eq_vert s hs (-1) (by norm_num) (by norm_num)] at e1
  simp [vertPoint] at e1 e2
  have f1 := mul_pos hm (by linarith : 0 < σ + 1)
  have f2 := mul_pos hm (by linarith : 0 < 1 - σ)
  exact ⟨h1, by linarith, by nlinarith⟩

end StrandArcs

/-- Levels lie between `-1` and `1`. -/
theorem abs_strandLevel_le {up : Bool} {a b t : ℝ} (hab : a < b) (ht : t ∈ Set.Icc a b) :
    |strandLevel up a b t| ≤ 1 := by
  have h0 : 0 ≤ (t - a) / (b - a) := div_nonneg (by linarith [ht.1]) (by linarith)
  have h1 : (t - a) / (b - a) ≤ 1 := (div_le_one (by linarith)).2 (by linarith [ht.2])
  unfold strandLevel
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

/-- Levels of interior parameters lie strictly between `-1` and `1`. -/
theorem abs_strandLevel_lt {up : Bool} {a b t : ℝ} (ht : t ∈ Set.Ioo a b) :
    |strandLevel up a b t| < 1 := by
  have hab : a < b := ht.1.trans ht.2
  have h0 : 0 < (t - a) / (b - a) := div_pos (by linarith [ht.1]) (by linarith)
  have h1 : (t - a) / (b - a) < 1 := (div_lt_one (by linarith)).2 (by linarith [ht.2])
  unfold strandLevel
  split_ifs <;> rw [abs_lt] <;> constructor <;> linarith

/-- The level is continuous. -/
theorem continuous_strandLevel (up : Bool) (a b : ℝ) : Continuous (strandLevel up a b) := by
  unfold strandLevel
  cases up <;> simp only [if_true, if_false, Bool.false_eq_true] <;> fun_prop

namespace StrandGaps

variable {u : Fin (n + 1) → List IntPoint} {strands : List (Strand n)} {a b : Strand n → ℝ}
  {B : Fin (n + 1) → Set ℝ} {γ : ℝ} {q : Fin (n + 1) → ℝ → R3} {F : Strand n → ℝ → R3}
  {A : ℝ → R3}

/-- The first component is replaced. -/
theorem substitute_zero : substitute q strands a b F A 0 = A := rfl

/-- On the gap of a strand the arc is run through. -/
theorem substitute_of_mem (hg : StrandGaps B q strands a b) (hq : Realises (realLink u) B γ q)
    (hF : StrandArcs strands F) {s : Strand n} (hs : s ∈ strands) {t : ℝ} (m : ℤ)
    (ht : t - m * (2 * π) ∈ Set.Icc (a s) (b s)) :
    substitute q strands a b F A s.comp.succ t =
      F s (strandLevel s.up (a s) (b s) (t - m * (2 * π))) := by
  have hgs := hg.isGap s hs
  have hB := hq.breaks s.comp.succ
  have hπ := Real.two_pi_pos
  -- a parameter in two gaps
  have key : ∀ s' ∈ strands, s'.comp = s.comp → ∀ m' : ℤ,
      t - m' * (2 * π) ∈ Set.Ico (a s') (b s') →
      (s' = s ∧ m' = m) ∨ t - m * (2 * π) = b s := by
    intro s' hs' hc m' ht'
    have hg' := hg.isGap s' hs'
    rw [hc] at hg'
    have hsh := hg'.shift hB (m' - m)
    push_cast at hsh
    have hmem : t - m * (2 * π) ∈
        Set.Icc (a s' + ((m' : ℝ) - m) * (2 * π)) (b s' + ((m' : ℝ) - m) * (2 * π)) :=
      ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
    rcases hgs.eq_or_eq hsh ht hmem with ⟨h1, h2⟩ | ⟨h1, -⟩ | ⟨-, h1⟩
    · have hss : s' = s := hg.injective s' hs' s hs hc ⟨-(m' - m), by push_cast; linarith⟩
      subst hss
      refine Or.inl ⟨rfl, ?_⟩
      have h3 : ((m' : ℝ) - m) * (2 * π) = 0 := by linarith
      have h4 : (m' : ℝ) = m := by linarith [(mul_eq_zero.1 h3).resolve_right hπ.ne']
      exact_mod_cast h4
    · exact Or.inr h1
    · linarith [ht'.2]
  show (if h : ∃ s' ∈ strands, s'.comp = s.comp ∧ toIcoMod Real.two_pi_pos (a s') t < b s' then
      F h.choose (strandLevel h.choose.up (a h.choose) (b h.choose)
        (toIcoMod Real.two_pi_pos (a h.choose) t)) else q s.comp.succ t) = _
  by_cases hb : t - m * (2 * π) = b s
  · -- at the upper end all agree with the path
    have hval : F s (strandLevel s.up (a s) (b s) (t - m * (2 * π))) = q s.comp.succ t := by
      have hl : |strandLevel s.up (a s) (b s) (b s)| = 1 := by
        have : (b s - a s) / (b s - a s) = 1 := div_self (sub_pos.2 hgs.2.2.1).ne'
        unfold strandLevel
        rw [this]
        split_ifs <;> norm_num
      rw [hb, hF.eq_vert s hs _ (by rw [hl]; norm_num) hl.le,
        ← hg.apply_eq s hs _ ⟨hgs.2.2.1.le, le_rfl⟩, ← hb]
      have := (hq.periodic s.comp.succ).int_mul m (t - m * (2 * π))
      rw [sub_add_cancel] at this
      exact this.symm
    rw [hval]
    split_ifs with h
    · obtain ⟨hs', hc, hlt⟩ := h.choose_spec
      set s' := h.choose
      obtain ⟨m', hm'⟩ : ∃ m' : ℤ, toIcoMod Real.two_pi_pos (a s') t = t - m' * (2 * π) :=
        ⟨toIcoDiv Real.two_pi_pos (a s') t, by rw [← zsmul_eq_mul, self_sub_toIcoDiv_zsmul]⟩
      have h0 := (toIcoMod_mem_Ico Real.two_pi_pos (a s') t).1
      rw [hm'] at h0 hlt ⊢
      rcases (h0.eq_or_lt) with h1 | h1
      · rw [← h1]
        have hl : |strandLevel s'.up (a s') (b s') (a s')| = 1 := by
          unfold strandLevel
          simp only [sub_self, zero_div, mul_zero]
          split_ifs <;> norm_num
        rw [hF.eq_vert s' hs' _ (by rw [hl]; norm_num) hl.le,
          ← hg.apply_eq s' hs' _ ⟨le_rfl, (hg.isGap s' hs').2.2.1.le⟩, h1, hc]
        have := (hq.periodic s.comp.succ).int_mul m' (t - m' * (2 * π))
        rw [sub_add_cancel] at this
        exact this.symm
      · have hg' := hg.isGap s' hs'
        rw [hc] at hg'
        have hmem : t - m' * (2 * π) ∈ B s.comp.succ := by
          have h2 := hB.add_int_mul_mem hgs.2.1 (m - m')
          push_cast at h2
          rwa [show b s + ((m : ℝ) - m') * (2 * π) = t - m' * (2 * π) by linarith] at h2
        exact (hg'.notMem hmem h1 hlt).elim
    · rfl
  · have hmod : toIcoMod Real.two_pi_pos (a s) t = t - m * (2 * π) := by
      rw [toIcoMod_eq_iff]
      refine ⟨⟨ht.1, ?_⟩, m, by rw [zsmul_eq_mul]; ring⟩
      linarith [lt_of_le_of_ne ht.2 hb, hgs.le_two_pi hB]
    have hex : ∃ s' ∈ strands, s'.comp = s.comp ∧ toIcoMod Real.two_pi_pos (a s') t < b s' :=
      ⟨s, hs, rfl, by rw [hmod]; exact lt_of_le_of_ne ht.2 hb⟩
    rw [dif_pos hex]
    obtain ⟨hs', hc, hlt⟩ := hex.choose_spec
    set s' := hex.choose
    have h0 := (toIcoMod_mem_Ico Real.two_pi_pos (a s') t).1
    rcases key s' hs' hc (toIcoDiv Real.two_pi_pos (a s') t)
        (by rw [← zsmul_eq_mul, self_sub_toIcoDiv_zsmul]; exact ⟨h0, hlt⟩) with ⟨h1, -⟩ | h1
    · rw [h1, hmod]
    · exact absurd h1 hb

/-- Outside the open gaps the path is kept. -/
theorem substitute_of_notMem (hg : StrandGaps B q strands a b) (hq : Realises (realLink u) B γ q)
    (hF : StrandArcs strands F) {i : Fin n} {t : ℝ}
    (ht : ∀ s ∈ strands, s.comp = i → ∀ m : ℤ, t - m * (2 * π) ∉ Set.Ioo (a s) (b s)) :
    substitute q strands a b F A i.succ t = q i.succ t := by
  show (if h : ∃ s' ∈ strands, s'.comp = i ∧ toIcoMod Real.two_pi_pos (a s') t < b s' then
      F h.choose (strandLevel h.choose.up (a h.choose) (b h.choose)
        (toIcoMod Real.two_pi_pos (a h.choose) t)) else q i.succ t) = _
  split_ifs with h
  · obtain ⟨hs', hc, hlt⟩ := h.choose_spec
    set s' := h.choose
    obtain ⟨m', hm'⟩ : ∃ m' : ℤ, toIcoMod Real.two_pi_pos (a s') t = t - m' * (2 * π) :=
      ⟨toIcoDiv Real.two_pi_pos (a s') t, by rw [← zsmul_eq_mul, self_sub_toIcoDiv_zsmul]⟩
    have h0 := (toIcoMod_mem_Ico Real.two_pi_pos (a s') t).1
    rw [hm'] at h0 hlt ⊢
    rcases h0.eq_or_lt with h1 | h1
    · rw [← h1]
      have hl : |strandLevel s'.up (a s') (b s') (a s')| = 1 := by
        unfold strandLevel
        simp only [sub_self, zero_div, mul_zero]
        split_ifs <;> norm_num
      rw [hF.eq_vert s' hs' _ (by rw [hl]; norm_num) hl.le,
        ← hg.apply_eq s' hs' _ ⟨le_rfl, (hg.isGap s' hs').2.2.1.le⟩, h1, hc]
      have := (hq.periodic i.succ).int_mul m' (t - m' * (2 * π))
      rw [sub_add_cancel] at this
      exact this.symm
    · exact absurd ⟨h1, hlt⟩ (ht s' hs' hc m')
  · rfl

/-- A parameter is in an open gap or keeps its point, which is then outside the box. -/
theorem mem_or_not_inBox (hu : IsNormal u strands) (hg : StrandGaps B q strands a b)
    (hq : Realises (realLink u) B γ q) (i : Fin n) (t : ℝ) :
    (∃ s ∈ strands, s.comp = i ∧ ∃ m : ℤ, t - m * (2 * π) ∈ Set.Ioo (a s) (b s)) ∨
      ((∀ s ∈ strands, s.comp = i → ∀ m : ℤ, t - m * (2 * π) ∉ Set.Ioo (a s) (b s)) ∧
        ¬InBox (q i.succ t)) := by
  by_cases h : ∃ s ∈ strands, s.comp = i ∧ ∃ m : ℤ, t - m * (2 * π) ∈ Set.Ioo (a s) (b s)
  · exact Or.inl h
  push Not at h
  refine Or.inr ⟨h, ?_⟩
  obtain ⟨c, d, hcd, h1, h2⟩ := (hq.breaks i.succ).exists_gap t
  have hm := hq.mem_edge i.succ c d hcd
  rw [realLink, edgeList_map_intPoint, List.mem_map] at hm
  obtain ⟨e, he, hee⟩ := hm
  obtain ⟨hc1, hd1⟩ := Prod.mk.inj hee
  have hseg : q i.succ t ∈ segment ℝ (intPoint e.1) (intPoint e.2) := by
    rw [hc1, hd1]
    exact PolyLink.mem_segment_iff.2 ⟨_, div_nonneg (sub_nonneg.2 h1) (sub_pos.2 hcd.2.2.1).le,
      (div_le_one (sub_pos.2 hcd.2.2.1)).2 (by linarith), hq.apply_of_gap hcd h1 h2.le⟩
  rcases hu.outside i e he with ⟨s, hs, rfl, rfl⟩ | hout
  · -- the gap is that of the strand
    have hgs := hg.isGap s hs
    have e2 : q s.comp.succ (a s) = q s.comp.succ c := by
      rw [hg.apply_eq s hs _ ⟨le_rfl, hgs.2.2.1.le⟩, ← hc1, (intPoint_edge s).1]
      unfold strandLevel
      simp
    obtain ⟨m, hm⟩ := hq.inj_breaks s.comp.succ (a s) c hgs.1 hcd.1 e2
    have hsh := hgs.shift (hq.breaks _) (-m)
    push_cast at hsh
    rw [show a s + -(m : ℝ) * (2 * π) = c by linarith] at hsh
    have hd2 := hsh.eq_of_left hcd
    have hta : t + m * (2 * π) = a s := by
      have := h s hs rfl (-m)
      push_cast at this
      by_contra hne
      refine this ⟨?_, by linarith⟩
      rcases h1.eq_or_lt with h3 | h3
      · exact absurd (by linarith) hne
      · linarith
    have hval : q s.comp.succ t = intPoint s.edge.1 := by
      rw [show t = c by linarith, hc1]
    rw [hval, (intPoint_edge s).1]
    rintro ⟨-, -, h3⟩
    simp [vertPoint] at h3
    norm_num at h3
  · exact not_inBox_of_outsideBox hout hseg

/-- **Replacing the strands gives an injective family.** -/
theorem injective_substitute (hu : IsNormal u strands) (hg : StrandGaps B q strands a b)
    (hq : Realises (realLink u) B γ q) (hP : (realLink u).Embedded)
    (hF : StrandArcs strands F)
    (hA : ∀ t, A t 2 = 0 ∧ 9 / 20 ≤ A t 0 ^ 2 + A t 1 ^ 2 ∧ A t 0 ^ 2 + A t 1 ^ 2 < 121 / 25)
    (hAinj : ∀ s t, A s = A t → ∃ k : ℤ, s - t = k * (2 * π)) :
    ∀ i j s t, substitute q strands a b F A i s = substitute q strands a b F A j t →
      i = j ∧ ∃ k : ℤ, s - t = k * (2 * π) := by
  -- a point of a component after the first is an arc point or an outside point
  have key : ∀ (i : Fin n) t,
      (∃ s ∈ strands, s.comp = i ∧ ∃ m : ℤ, t - m * (2 * π) ∈ Set.Ioo (a s) (b s) ∧
        substitute q strands a b F A i.succ t =
          F s (strandLevel s.up (a s) (b s) (t - m * (2 * π)))) ∨
      (substitute q strands a b F A i.succ t = q i.succ t ∧ ¬InBox (q i.succ t)) := by
    intro i t
    rcases hg.mem_or_not_inBox hu hq i t with ⟨s, hs, rfl, m, hm⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨s, hs, rfl, m, hm,
        hg.substitute_of_mem hq hF hs m ⟨hm.1.le, hm.2.le⟩⟩
    · exact Or.inr ⟨hg.substitute_of_notMem hq hF h1, h2⟩
  have hAbox : ∀ t, InBox (A t) := fun t => by
    obtain ⟨h1, h2, h3⟩ := hA t
    exact ⟨by linarith, h3, by rw [h1]; norm_num⟩
  have hAsucc : ∀ (t : ℝ) (j : Fin n) t',
      A t ≠ substitute q strands a b F A j.succ t' := by
    intro t j t' heq
    rcases key j t' with ⟨s, hs, -, m, hm, e⟩ | ⟨e, hout⟩
    · have h2 := (hF.annulus s hs _ (abs_strandLevel_lt (up := s.up) hm)).2
      rw [← e, ← heq] at h2
      linarith [(hA t).2.1]
    · rw [← e, ← heq] at hout
      exact hout (hAbox t)
  intro i j s t heq
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => exact ⟨rfl, hAinj s t heq⟩
    | succ j => exact absurd heq (hAsucc s j t)
  | succ i =>
    induction j using Fin.cases with
    | zero => exact absurd heq.symm (hAsucc t i s)
    | succ j =>
      rcases key i s with ⟨r, hr, rfl, m, hm, e⟩ | ⟨e, hout⟩ <;>
        rcases key j t with ⟨r', hr', rfl, m', hm', e'⟩ | ⟨e', hout'⟩
      · rw [e, e'] at heq
        have hl := abs_strandLevel_lt (up := r.up) hm
        have hl' := abs_strandLevel_lt (up := r'.up) hm'
        obtain rfl := hF.disjoint r hr r' hr' _ _ hl.le hl'.le heq
        obtain ⟨c, hc, hrate⟩ := hF.rate r hr
        have heq2 := congrArg (fun p : R3 => p 2) heq
        simp only at heq2
        have hl1 := abs_lt.1 hl
        have hl2 := abs_lt.1 hl'
        have hll : strandLevel r.up (a r) (b r) (s - m * (2 * π)) =
            strandLevel r.up (a r) (b r) (t - m' * (2 * π)) := by
          rcases le_total (strandLevel r.up (a r) (b r) (s - m * (2 * π)))
              (strandLevel r.up (a r) (b r) (t - m' * (2 * π))) with h | h
          · nlinarith [hrate _ _ hl1.1.le h hl2.2.le]
          · nlinarith [hrate _ _ hl2.1.le h hl1.2.le]
        refine ⟨rfl, m - m', ?_⟩
        have hd : b r - a r ≠ 0 := (sub_pos.2 (hg.isGap r hr).2.2.1).ne'
        unfold strandLevel at hll
        push_cast
        split_ifs at hll <;>
          (have h3 : (s - m * (2 * π) - a r) / (b r - a r) =
            (t - m' * (2 * π) - a r) / (b r - a r) := by linarith
           rw [div_left_inj' hd] at h3
           linarith)
      · rw [e, e'] at heq
        rw [← heq] at hout'
        exact absurd (hF.inBox hr (abs_strandLevel_lt hm)) hout'
      · rw [e, e'] at heq
        rw [heq] at hout
        exact absurd (hF.inBox hr' (abs_strandLevel_lt hm')) hout
      · rw [e, e'] at heq
        exact hq.injective hP i.succ j.succ s t heq

/-- The replaced paths are periodic. -/
theorem periodic_substitute (hq : Realises (realLink u) B γ q)
    (hA : Function.Periodic A (2 * π)) (i : Fin (n + 1)) :
    Function.Periodic (substitute q strands a b F A i) (2 * π) := by
  intro t
  induction i using Fin.cases with
  | zero => exact hA t
  | succ i =>
    simp only [substitute, Fin.cases_succ, toIcoMod_add_right, hq.periodic i.succ t]

/-- A parameter near a gap is in its closure or keeps its point, uniformly. -/
theorem exists_window (hg : StrandGaps B q strands a b) (hq : Realises (realLink u) B γ q)
    (hF : StrandArcs strands F) (i : Fin n) (s : ℝ) :
    (∀ t ∈ Set.Icc s (s + γ / 8), substitute q strands a b F A i.succ t = q i.succ t) ∨
      ∃ r ∈ strands, r.comp = i ∧ ∃ m : ℤ, a r ≤ s - m * (2 * π) ∧
        s + γ / 8 - m * (2 * π) ≤ b r := by
  by_cases h : ∃ r ∈ strands, r.comp = i ∧ ∃ m : ℤ, ∃ t ∈ Set.Icc s (s + γ / 8),
      t - m * (2 * π) ∈ Set.Icc (a r + (b r - a r) / 8) (b r - (b r - a r) / 8)
  · obtain ⟨r, hr, rfl, m, t, ht, htm⟩ := h
    have := (hg.isGap r hr).gap_le (hq.breaks _)
    exact Or.inr ⟨r, hr, rfl, m, by linarith [ht.1, ht.2, htm.1, htm.2],
      by linarith [ht.1, ht.2, htm.1, htm.2]⟩
  · push Not at h
    refine Or.inl fun t ht => ?_
    by_cases h' : ∀ r ∈ strands, r.comp = i → ∀ m : ℤ, t - m * (2 * π) ∉ Set.Ioo (a r) (b r)
    · exact hg.substitute_of_notMem hq hF h'
    · push Not at h'
      obtain ⟨r, hr, rfl, m, htm⟩ := h'
      have hI : t - m * (2 * π) ∈ Set.Icc (a r) (b r) := ⟨htm.1.le, htm.2.le⟩
      rw [hg.substitute_of_mem hq hF hr m hI, hF.eq_vert r hr _ ?_ (abs_strandLevel_le
        (hg.isGap r hr).2.2.1 hI), ← hg.apply_eq r hr _ hI]
      · have h3 := (hq.periodic r.comp.succ).int_mul m (t - m * (2 * π))
        rw [sub_add_cancel] at h3
        exact h3.symm
      · have hd : 0 < b r - a r := sub_pos.2 (hg.isGap r hr).2.2.1
        have hout := h r hr rfl m t ht
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hout
        unfold strandLevel
        rcases hout with h1 | h1
        · have : (t - m * (2 * π) - a r) / (b r - a r) < 1 / 8 := by
            rw [div_lt_iff₀ hd]; linarith
          split_ifs <;> rw [le_abs] <;> first | (left; linarith) | (right; linarith)
        · have : 7 / 8 < (t - m * (2 * π) - a r) / (b r - a r) := by
            rw [lt_div_iff₀ hd]; linarith
          split_ifs <;> rw [le_abs] <;> first | (left; linarith) | (right; linarith)

/-- **Replacing the strands gives locally directed paths.** -/
theorem locDir_substitute (hg : StrandGaps B q strands a b) (hq : Realises (realLink u) B γ q)
    (hP : (realLink u).Embedded) (hF : StrandArcs strands F) {δ : ℝ} (hA : LocDir A δ)
    (i : Fin (n + 1)) : LocDir (substitute q strands a b F A i) (min δ (γ / 8)) := by
  intro s
  induction i using Fin.cases with
  | zero =>
    obtain ⟨w, m, hm, h⟩ := hA s
    exact ⟨w, m, hm, h.mono le_rfl (by linarith [min_le_left δ (γ / 8)])⟩
  | succ i =>
    rcases hg.exists_window hq hF (A := A) i s with h | ⟨r, hr, rfl, m, h1, h2⟩
    · obtain ⟨w, c, hc, hw⟩ := (hq.pl i.succ).locDir (hq.pos i.succ) hq.lt_pi
        (fun x y e => (hq.injective hP i.succ i.succ x y e).2) s
      refine ⟨w, c, hc, fun x y hx hxy hy => ?_⟩
      have hy' : y ≤ s + γ / 8 := hy.trans (by linarith [min_le_right δ (γ / 8)])
      rw [h x ⟨hx, hxy.trans hy'⟩, h y ⟨hx.trans hxy, hy'⟩]
      exact hw x y hx hxy (by linarith [hq.pos i.succ])
    · obtain ⟨c, hc, hrate⟩ := hF.rate r hr
      have hd : 0 < b r - a r := sub_pos.2 (hg.isGap r hr).2.2.1
      refine ⟨EuclideanSpace.single 2 (if r.up then 1 else -1), 2 * c / (b r - a r), by positivity,
        fun x y hx hxy hy => ?_⟩
      have hy' : y ≤ s + γ / 8 := hy.trans (by linarith [min_le_right δ (γ / 8)])
      have Ix : x - m * (2 * π) ∈ Set.Icc (a r) (b r) := ⟨by linarith, by linarith⟩
      have Iy : y - m * (2 * π) ∈ Set.Icc (a r) (b r) := ⟨by linarith, by linarith⟩
      rw [hg.substitute_of_mem hq hF hr m Ix, hg.substitute_of_mem hq hF hr m Iy,
        EuclideanSpace.inner_single_right]
      have lx := abs_le.1 (abs_strandLevel_le (up := r.up) (hg.isGap r hr).2.2.1 Ix)
      have ly := abs_le.1 (abs_strandLevel_le (up := r.up) (hg.isGap r hr).2.2.1 Iy)
      have hu : 0 ≤ (y - x) / (b r - a r) := div_nonneg (by linarith) hd.le
      have e1 : (y - m * (2 * π) - a r) / (b r - a r) =
          (x - m * (2 * π) - a r) / (b r - a r) + (y - x) / (b r - a r) := by
        rw [← add_div]
        ring_nf
      have e2 : 2 * c / (b r - a r) * (y - x) = 2 * (c * ((y - x) / (b r - a r))) := by ring
      rw [e2]
      simp only [PiLp.sub_apply]
      unfold strandLevel at lx ly ⊢
      rcases Bool.eq_false_or_eq_true r.up with hup | hup <;>
        simp only [hup, if_true, Bool.false_eq_true, if_false] at lx ly ⊢
      · have h3 := hrate _ _ lx.1 (by linarith) ly.2
        rw [e1] at h3 ⊢
        simp only [starRingEnd_apply, star_trivial]
        linarith
      · have h3 := hrate _ _ ly.1 (by linarith) lx.2
        rw [e1] at h3 ⊢
        simp only [starRingEnd_apply, star_trivial]
        linarith

/-- The replaced paths are continuous. -/
theorem continuous_substitute (hg : StrandGaps B q strands a b)
    (hq : Realises (realLink u) B γ q) (hF : StrandArcs strands F) (hA : Continuous A)
    (i : Fin (n + 1)) : Continuous (substitute q strands a b F A i) := by
  induction i using Fin.cases with
  | zero => exact hA
  | succ i =>
    refine continuous_iff_continuousAt.2 fun t => ?_
    have hγ := hq.pos i.succ
    rcases hg.exists_window hq hF (A := A) i (t - γ / 16) with h | ⟨r, hr, rfl, m, h1, h2⟩
    · refine (hq.continuous i.succ).continuousAt.congr ?_
      filter_upwards [Icc_mem_nhds (by linarith : t - γ / 16 < t)
        (by linarith : t < t - γ / 16 + γ / 8)] with y hy using (h y hy).symm
    · refine ((hF.continuous r hr).comp ((continuous_strandLevel r.up (a r) (b r)).comp
        (continuous_sub_right ((m : ℝ) * (2 * π))))).continuousAt.congr ?_
      filter_upwards [Icc_mem_nhds (by linarith : t - γ / 16 < t)
        (by linarith : t < t - γ / 16 + γ / 8)] with y hy
      exact (hg.substitute_of_mem hq hF hr m ⟨by linarith [hy.1], by linarith [hy.2]⟩).symm

end StrandGaps

end Kirby.DualHandles
