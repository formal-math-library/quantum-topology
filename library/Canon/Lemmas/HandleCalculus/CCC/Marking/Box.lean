/-
The crossings of a curve in a box with at most two lines of the other colours.
-/
import Canon.Lemmas.HandleCalculus.CCC.Marking.Basic
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Int.Order.Units
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Boxes

In a box one curve crosses a horizontal line of a second colour, possibly several times, and
possibly a vertical line of the third colour once, the two lines having a corner in the box.
Outside the box the crossings form a fixed marking.  Then the parity of the number of crossings
with the horizontal line alone matters: two neighbours on one side of the vertical line cancel
by a bigon, and a crossing next to the vertical line changes its side by a triangle.

## Main definitions and results

* `HandleCalculus.Marking.Site`, `HandleCalculus.Marking.Site.insert`.
* `HandleCalculus.Marking.Site.related_insert`: only the parity matters.
-/

open Function Finset

noncomputable section

namespace HandleCalculus

namespace Marking

variable {I : Type*} {col : I → Fin 3} {X₀ : Type}

/-- An increasing map of the line into the interval from `l` to `r`. -/
def squash (l r t : ℝ) : ℝ :=
  l + (r - l) * (Real.arctan t / Real.pi + 1 / 2)

/-- It keeps and reflects the order. -/
theorem squash_lt_squash {l r : ℝ} (h : l < r) {s t : ℝ} :
    squash l r s < squash l r t ↔ s < t := by
  have : StrictMono (squash l r) := fun a b hab => by
    have h₁ : Real.arctan a < Real.arctan b := Real.arctan_strictMono hab
    have h₂ : Real.arctan a / Real.pi < Real.arctan b / Real.pi :=
      div_lt_div_of_pos_right h₁ Real.pi_pos
    unfold squash
    nlinarith
  exact this.lt_iff_lt

/-- Its values lie in the interval. -/
theorem squash_mem {l r : ℝ} (h : l < r) (t : ℝ) : l < squash l r t ∧ squash l r t < r := by
  have h₁ := div_lt_div_of_pos_right (Real.arctan_lt_pi_div_two t) Real.pi_pos
  have h₂ := div_lt_div_of_pos_right (Real.neg_pi_div_two_lt_arctan t) Real.pi_pos
  have h₃ : Real.pi / 2 / Real.pi = 1 / 2 := by field_simp
  rw [neg_div, h₃] at h₂
  rw [h₃] at h₁
  unfold squash
  constructor <;> nlinarith

variable (col X₀) in
/-- A box with the crossings outside: the curve `line 0` moves, `line 1` is the horizontal line
and, with a corner, `line 2` is the vertical one; on each of them the box is an interval of
positions free of crossings outside. -/
structure Site where
  /-- The crossings outside. -/
  outer : Marking col X₀
  /-- The colour of each role. -/
  colour : Fin 3 ≃ Fin 3
  /-- The three curves. -/
  line : Fin 3 → I
  /-- There is a corner. -/
  corner : Bool
  /-- The curves have the colours of their roles. -/
  col_line : ∀ k, (k = 2 → corner = true) → col (line k) = colour k
  /-- The start of the box on a curve. -/
  lo : Fin 3 → ℝ
  /-- The end of the box on a curve. -/
  hi : Fin 3 → ℝ
  /-- The box has room. -/
  lo_lt_hi : ∀ k, lo k < hi k
  /-- The crossings outside avoid the box. -/
  outer_avoid : ∀ x k, (k = 2 → corner = true) → outer.On x (line k) →
    outer.pos x (line k) ≤ lo k ∨ hi k ≤ outer.pos x (line k)

namespace Site

variable (S : Site col X₀) (σ ρ s : ℤˣ) (Z : Finset ℝ)

/-- The sign of a number of the form `±1`, as a real number. -/
def toReal (u : ℤˣ) : ℝ :=
  ((u : ℤ) : ℝ)

theorem toReal_pos_iff {u : ℤˣ} : 0 < toReal u ↔ u = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [toReal]

theorem toReal_ne_zero (u : ℤˣ) : toReal u ≠ 0 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [toReal]

theorem toReal_neg_iff {u : ℤˣ} : toReal u < 0 ↔ u = -1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [toReal]

/-- The side on which the curve is after its crossings with the horizontal line before `t`, if
it starts on the side `s`. -/
def side (t : ℝ) : ℤˣ :=
  s * (-1) ^ (Z.filter (· < t)).card

/-- The crossings in the box: those with the horizontal line and, with a corner, that with the
vertical line (`0`) and the corner itself (`1`). -/
abbrev Inner : Type :=
  {t : ℝ // t ∈ Z} ⊕ {_q : Fin 2 // S.corner = true}

/-- The role that a crossing in the box misses. -/
def innerMiss : S.Inner Z → Fin 3 :=
  Sum.elim (fun _ => 2) fun q => if q.1 = 0 then 1 else 0

/-- The positions of the crossings in the box in its coordinates, by role. -/
def innerPos : S.Inner Z → Fin 3 → ℝ :=
  Sum.elim (fun t => ![t.1, toReal σ * t.1, 0])
    fun q => if q.1 = 0 then ![0, 0, toReal (side s Z 0)] else ![0, 0, 0]

/-- The signs of the crossings in the box. -/
def innerSign : S.Inner Z → ℤˣ :=
  Sum.elim (fun t => ρ * side s Z t.1) fun q => if q.1 = 0 then -ρ * σ else ρ

theorem corner_of_role {z : S.Inner Z} {k : Fin 3} (hk : k ≠ S.innerMiss Z z) (h : k = 2) :
    S.corner = true := by
  rcases z with t | q
  · exact absurd h (by simpa [innerMiss] using hk)
  · exact q.2

/-- In each role the positions in the box are distinct. -/
theorem innerPos_inj (h0 : S.corner = true → (0 : ℝ) ∉ Z) {z w : S.Inner Z} {k : Fin 3}
    (hz : k ≠ S.innerMiss Z z) (hw : k ≠ S.innerMiss Z w)
    (h : S.innerPos σ s Z z k = S.innerPos σ s Z w k) : z = w := by
  have hne : ∀ t : {t : ℝ // t ∈ Z}, S.corner = true → t.1 ≠ 0 :=
    fun t hc h => h0 hc (h ▸ t.2)
  rcases z with t | ⟨q, hq⟩ <;> rcases w with t' | ⟨q', hq'⟩
  · fin_cases k <;> simp [innerMiss] at hz <;>
      simp [innerPos, toReal_ne_zero] at h <;> exact congrArg _ h
  · fin_cases q' <;> fin_cases k <;> simp [innerMiss] at hz hw <;>
      simp [innerPos, toReal_ne_zero] at h <;> exact absurd h (hne t hq')
  · fin_cases q <;> fin_cases k <;> simp [innerMiss] at hz hw <;>
      simp [innerPos, toReal_ne_zero] at h <;> exact (hne t' hq (by linarith)).elim
  · fin_cases q <;> fin_cases q' <;> fin_cases k <;> simp [innerMiss] at hz hw <;>
      simp [innerPos, toReal_ne_zero, (toReal_ne_zero _).symm] at h <;> rfl

/-- The role of a colour. -/
abbrev role (c : Fin 3) : Fin 3 :=
  S.colour.symm c

theorem role_ne {z : S.Inner Z} {c : Fin 3} (h : c ≠ S.colour (S.innerMiss Z z)) :
    S.role c ≠ S.innerMiss Z z := fun he => h (by rw [← he, role, Equiv.apply_symm_apply])

theorem role_eq_of_line {k k' : Fin 3} (hk : k = 2 → S.corner = true)
    (hk' : k' = 2 → S.corner = true) (h : S.line k = S.line k') : k = k' :=
  S.colour.injective (by rw [← S.col_line k hk, ← S.col_line k' hk', h])

/-- The crossings outside together with those in the box. -/
def insert (h0 : S.corner = true → (0 : ℝ) ∉ Z) : Marking col (X₀ ⊕ S.Inner Z) where
  miss := Sum.elim S.outer.miss fun z => S.colour (S.innerMiss Z z)
  curve := Sum.elim S.outer.curve fun _ c => S.line (S.role c)
  time := Sum.elim S.outer.time fun z c =>
    squash (S.lo (S.role c)) (S.hi (S.role c)) (S.innerPos σ s Z z (S.role c))
  sign := Sum.elim S.outer.sign (S.innerSign σ ρ s Z)
  col_curve x c hc := by
    rcases x with x | z
    · exact S.outer.col_curve x c hc
    · simp only [Sum.elim_inr] at hc ⊢
      rw [S.col_line _ (S.corner_of_role Z (S.role_ne Z hc)), Equiv.apply_symm_apply]
  time_inj := by
    have key : ∀ (x : X₀) (z : S.Inner Z) (c : Fin 3), c ≠ S.outer.miss x →
        c ≠ S.colour (S.innerMiss Z z) → S.outer.curve x c = S.line (S.role c) →
        S.outer.time x c ≠
          squash (S.lo (S.role c)) (S.hi (S.role c)) (S.innerPos σ s Z z (S.role c)) := by
      intro x z c hx hz hc he
      have hon : S.outer.On x (S.line (S.role c)) := hc ▸ Marking.on_curve hx
      have hm := squash_mem (S.lo_lt_hi (S.role c)) (S.innerPos σ s Z z (S.role c))
      rw [← he, ← Marking.pos_curve hx, hc] at hm
      rcases S.outer_avoid x _ (S.corner_of_role Z (S.role_ne Z hz)) hon with h | h <;> linarith
    rintro (x | z) (y | w) c hx hy hc ht <;> simp only [Sum.elim_inl, Sum.elim_inr] at hx hy hc ht
    · exact congrArg _ (S.outer.time_inj x y c hx hy hc ht)
    · exact absurd ht (key x w c hx hy hc)
    · exact absurd ht.symm (key y z c hy hx hc.symm)
    · refine congrArg _ (S.innerPos_inj σ s Z h0 (S.role_ne Z hx) (S.role_ne Z hy) ?_)
      rcases lt_trichotomy (S.innerPos σ s Z z (S.role c)) (S.innerPos σ s Z w (S.role c))
        with h | h | h
      · exact absurd ht ((squash_lt_squash (S.lo_lt_hi _)).2 h).ne
      · exact h
      · exact absurd ht.symm ((squash_lt_squash (S.lo_lt_hi _)).2 h).ne

variable {S σ ρ s Z} {h0 : S.corner = true → (0 : ℝ) ∉ Z}

theorem on_inr {z : S.Inner Z} {i : I} :
    (S.insert σ ρ s Z h0).On (.inr z) i ↔
      ∃ k, k ≠ S.innerMiss Z z ∧ i = S.line k := by
  constructor
  · rintro ⟨hc, hi⟩
    exact ⟨S.role (col i), S.role_ne Z hc, hi.symm⟩
  · rintro ⟨k, hk, rfl⟩
    have hcol := S.col_line k (S.corner_of_role Z hk)
    refine ⟨?_, ?_⟩
    · show col (S.line k) ≠ S.colour _
      rw [hcol]
      exact S.colour.injective.ne hk
    · show S.line (S.role (col (S.line k))) = S.line k
      rw [hcol, role, Equiv.symm_apply_apply]

theorem pos_inr {z : S.Inner Z} {k : Fin 3} (hk : k ≠ S.innerMiss Z z) :
    (S.insert σ ρ s Z h0).pos (.inr z) (S.line k) =
      squash (S.lo k) (S.hi k) (S.innerPos σ s Z z k) := by
  show squash _ _ _ = _
  rw [S.col_line k (S.corner_of_role Z hk), role, Equiv.symm_apply_apply]

/-- Crossings in the box are in the order of their coordinates. -/
theorem pos_inr_lt {z w : S.Inner Z} {k : Fin 3} (hz : k ≠ S.innerMiss Z z)
    (hw : k ≠ S.innerMiss Z w) :
    (S.insert σ ρ s Z h0).pos (.inr z) (S.line k) < (S.insert σ ρ s Z h0).pos (.inr w) (S.line k)
      ↔ S.innerPos σ s Z z k < S.innerPos σ s Z w k := by
  rw [pos_inr hz, pos_inr hw, squash_lt_squash (S.lo_lt_hi k)]

/-- The other crossings of a curve of the box avoid what lies between two crossings in it. -/
theorem adjacent_inr {z w : S.Inner Z} {k : Fin 3} (hz : k ≠ S.innerMiss Z z)
    (hw : k ≠ S.innerMiss Z w)
    (h : ∀ v : S.Inner Z, k ≠ S.innerMiss Z v →
      ¬(S.innerPos σ s Z z k < S.innerPos σ s Z v k ∧
        S.innerPos σ s Z v k < S.innerPos σ s Z w k) ∧
      ¬(S.innerPos σ s Z w k < S.innerPos σ s Z v k ∧
        S.innerPos σ s Z v k < S.innerPos σ s Z z k)) :
    (S.insert σ ρ s Z h0).Adjacent (.inr z) (.inr w) (S.line k) := by
  rintro (x | v) hon
  · rw [pos_inr hz, pos_inr hw]
    have hx : S.outer.On x (S.line k) := hon
    have hpos : (S.insert σ ρ s Z h0).pos (.inl x) (S.line k) = S.outer.pos x (S.line k) := rfl
    rw [hpos]
    obtain ⟨a₁, a₂⟩ := squash_mem (S.lo_lt_hi k) (S.innerPos σ s Z z k)
    obtain ⟨b₁, b₂⟩ := squash_mem (S.lo_lt_hi k) (S.innerPos σ s Z w k)
    rcases S.outer_avoid x k (S.corner_of_role Z hz) hx with h' | h' <;>
      constructor <;> rintro ⟨h₁, h₂⟩ <;> linarith
  · obtain ⟨k', hk', he⟩ := on_inr.1 hon
    obtain rfl := S.role_eq_of_line (S.corner_of_role Z hz) (S.corner_of_role Z hk') he
    rw [pos_inr_lt hz hk', pos_inr_lt hk' hw, pos_inr_lt hw hk', pos_inr_lt hk' hz]
    exact h v hk'

/-- Boxes with matched crossings, the same signs and the same orders are related. -/
theorem related_of_matching {Z' : Finset ℝ} {h0' : S.corner = true → (0 : ℝ) ∉ Z'}
    (e : {t : ℝ // t ∈ Z} ≃ {t : ℝ // t ∈ Z'})
    (hord : ∀ t t', t.1 < t'.1 → (e t).1 < (e t').1)
    (hside : ∀ t, side s Z' (e t).1 = side s Z t.1)
    (hcorner : S.corner = true → ∀ t, (t.1 < 0 ↔ (e t).1 < 0))
    (hf : S.corner = true → side s Z' 0 = side s Z 0) :
    (S.insert σ ρ s Z h0).Related (S.insert σ ρ s Z' h0') := by
  have hiff : ∀ t t', t.1 < t'.1 ↔ (e t).1 < (e t').1 := fun t t' =>
    ((show StrictMono fun u => (e u).1 from fun u v h => hord u v h).lt_iff_lt).symm
  let E : S.Inner Z ≃ S.Inner Z' := e.sumCongr (Equiv.refl _)
  have hmiss : ∀ z, S.innerMiss Z' (E z) = S.innerMiss Z z := by rintro (t | q) <;> rfl
  have hpos : ∀ z w k, k ≠ S.innerMiss Z z → k ≠ S.innerMiss Z w →
      S.innerPos σ s Z z k < S.innerPos σ s Z w k →
        S.innerPos σ s Z' (E z) k < S.innerPos σ s Z' (E w) k := by
    have hneg : ∀ t, S.corner = true → (0 < t.1 ↔ 0 < (e t).1) := fun t hc => by
      have h₁ : t.1 ≠ 0 := fun h => h0 hc (h ▸ t.2)
      have h₂ : (e t).1 ≠ 0 := fun h => h0' hc (h ▸ (e t).2)
      have := hcorner hc t
      constructor <;> intro hp
      · exact (lt_or_gt_of_ne h₂).resolve_left fun h => lt_asymm hp (this.2 h)
      · exact (lt_or_gt_of_ne h₁).resolve_left fun h => lt_asymm hp (this.1 h)
    have hscale : ∀ a b a' b' : ℝ, (a < b ↔ a' < b') → (b < a ↔ b' < a') →
        toReal σ * a < toReal σ * b → toReal σ * a' < toReal σ * b' := fun a b a' b' h₁ h₂ => by
      rcases Int.units_eq_one_or σ with rfl | rfl
      · simpa [toReal] using h₁.1
      · simpa [toReal] using h₂.1
    rintro (t | ⟨q, hq⟩) (t' | ⟨q', hq'⟩) k hz hw h
    · fin_cases k
      · exact hord t t' h
      · exact hscale _ _ _ _ (hiff t t') (hiff t' t) h
      · exact absurd rfl hz
    · fin_cases k <;> fin_cases q'
      · exact (hcorner hq' t).1 h
      · exact absurd rfl hw
      · exact absurd rfl hw
      · show toReal σ * (e t).1 < 0
        rw [← mul_zero (toReal σ)]
        exact hscale t.1 0 (e t).1 0 (hcorner hq' t) (hneg t hq')
          (by rw [mul_zero]; exact h)
      · exact absurd rfl hz
      · exact absurd rfl hz
    · fin_cases k <;> fin_cases q
      · exact (hneg t' hq).1 h
      · exact absurd rfl hz
      · exact absurd rfl hz
      · show 0 < toReal σ * (e t').1
        rw [← mul_zero (toReal σ)]
        exact hscale 0 t'.1 0 (e t').1 (hneg t' hq) (hcorner hq t')
          (by rw [mul_zero]; exact h)
      · exact absurd rfl hw
      · exact absurd rfl hw
    · fin_cases q <;> fin_cases q' <;> fin_cases k <;>
        simp [E, innerPos, innerMiss, hf hq] at hz hw h ⊢ <;> exact h
  refine .equiv ((Equiv.refl X₀).sumCongr E) ⟨?_, ?_, ?_, ?_⟩
  · rintro (x | z)
    · rfl
    · exact congrArg S.colour (hmiss z)
  · rintro (x | t | ⟨q, hq⟩)
    · rfl
    · exact congrArg (ρ * ·) (hside t)
    · rfl
  · rintro (x | z) c hc <;> rfl
  · rintro i (x | z) (y | w) hx hy hlt
    · exact hlt
    · obtain ⟨k, hk, rfl⟩ := on_inr.1 hy
      have hk' : k ≠ S.innerMiss Z' (E w) := (hmiss w).symm ▸ hk
      show S.outer.pos x (S.line k) < (S.insert σ ρ s Z' h0').pos (.inr (E w)) (S.line k)
      rw [pos_inr hk']
      rw [pos_inr hk] at hlt
      obtain ⟨a₁, a₂⟩ := squash_mem (S.lo_lt_hi k) (S.innerPos σ s Z w k)
      obtain ⟨b₁, b₂⟩ := squash_mem (S.lo_lt_hi k) (S.innerPos σ s Z' (E w) k)
      have hlt' : S.outer.pos x (S.line k) < squash (S.lo k) (S.hi k) (S.innerPos σ s Z w k) := hlt
      rcases S.outer_avoid x k (S.corner_of_role Z hk) hx with h' | h' <;> linarith
    · obtain ⟨k, hk, rfl⟩ := on_inr.1 hx
      have hk' : k ≠ S.innerMiss Z' (E z) := (hmiss z).symm ▸ hk
      show (S.insert σ ρ s Z' h0').pos (.inr (E z)) (S.line k) < S.outer.pos y (S.line k)
      rw [pos_inr hk']
      rw [pos_inr hk] at hlt
      obtain ⟨a₁, a₂⟩ := squash_mem (S.lo_lt_hi k) (S.innerPos σ s Z z k)
      obtain ⟨b₁, b₂⟩ := squash_mem (S.lo_lt_hi k) (S.innerPos σ s Z' (E z) k)
      have hlt' : squash (S.lo k) (S.hi k) (S.innerPos σ s Z z k) < S.outer.pos y (S.line k) := hlt
      rcases S.outer_avoid y k (S.corner_of_role Z hk) hy with h' | h' <;> linarith
    · obtain ⟨k, hk, rfl⟩ := on_inr.1 hx
      obtain ⟨k', hk', he⟩ := on_inr.1 hy
      obtain rfl := S.role_eq_of_line (S.corner_of_role Z hk) (S.corner_of_role Z hk') he
      rw [pos_inr_lt hk hk'] at hlt
      exact (pos_inr_lt (hmiss z ▸ hk) (hmiss w ▸ hk')).2 (hpos z w k hk hk' hlt)

theorem side_mul_pow (t : ℝ) (Z' : Finset ℝ) (n : ℕ)
    (h : (Z.filter (· < t)).card = (Z'.filter (· < t)).card + 2 * n) :
    side s Z t = side s Z' t := by
  simp [side, h, pow_add, pow_mul]

/-- Crossings in the box are on the two curves of their roles. -/
theorem curve_inr (z : S.Inner Z) (k : Fin 3) :
    (S.insert σ ρ s Z h0).curve (.inr z) (S.colour k) = S.line k :=
  congrArg S.line (S.colour.symm_apply_apply k)

/-- Two neighbours with the horizontal line on one side of the vertical one cancel. -/
theorem related_erase_pair {t t' : ℝ} (ht : t ∈ Z) (ht' : t' ∈ Z) (hlt : t < t')
    (hno : ∀ u ∈ Z, ¬(t < u ∧ u < t'))
    (hside : S.corner = true → (t' < 0 ∨ 0 < t))
    (h0' : S.corner = true → (0 : ℝ) ∉ (Z.erase t).erase t') :
    (S.insert σ ρ s Z h0).Related (S.insert σ ρ s ((Z.erase t).erase t') h0') := by
  classical
  set Z' := (Z.erase t).erase t' with hZ'
  set M := S.insert σ ρ s Z h0
  let x : X₀ ⊕ S.Inner Z := .inr (.inl ⟨t, ht⟩)
  let y : X₀ ⊕ S.Inner Z := .inr (.inl ⟨t', ht'⟩)
  have hfilter : Z.filter (· < t') = Insert.insert t (Z.filter (· < t)) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hu, hut⟩
      rcases lt_trichotomy u t with h | h | h
      · exact .inr ⟨hu, h⟩
      · exact .inl h
      · exact absurd ⟨h, hut⟩ (hno u hu)
    · rintro (rfl | ⟨hu, hut⟩)
      · exact ⟨ht, hlt⟩
      · exact ⟨hu, hut.trans hlt⟩
  have hbigon : M.IsBigon x y := by
    refine ⟨by simp [x, y, hlt.ne], rfl, fun c _ => rfl, ?_, fun c hc => ?_⟩
    · show ρ * side s Z t' = -(ρ * side s Z t)
      rw [side, side, hfilter, Finset.card_insert_of_notMem (by simp), pow_succ]
      simp
    · have hk : S.role c ≠ S.innerMiss Z (.inl ⟨t, ht⟩) := S.role_ne Z hc
      show M.Adjacent x y (S.line (S.role c))
      refine adjacent_inr hk hk fun v hv => ?_
      generalize S.role c = k at hk hv ⊢
      have hbetween : ∀ a, (∃ u ∈ Z, a = u) ∨ (a = 0 ∧ S.corner = true) →
          ¬(t < a ∧ a < t') := by
        rintro a (⟨u, hu, rfl⟩ | ⟨rfl, hc⟩) ⟨h₁, h₂⟩
        · exact hno a hu ⟨h₁, h₂⟩
        · rcases hside hc with h | h <;> linarith
      obtain ⟨a, ha, hva⟩ : ∃ a, ((∃ u ∈ Z, a = u) ∨ (a = 0 ∧ S.corner = true)) ∧
          S.innerPos σ s Z v k = ![a, toReal σ * a, 0] k := by
        rcases v with u | ⟨q, hq⟩
        · exact ⟨u.1, .inl ⟨u.1, u.2, rfl⟩, rfl⟩
        · refine ⟨0, .inr ⟨rfl, hq⟩, ?_⟩
          fin_cases q <;> fin_cases k <;> simp [innerMiss, innerPos] at hk hv ⊢
      have hbet := hbetween a ha
      rw [hva]
      fin_cases k
      · exact ⟨hbet, fun h => by simp [innerPos] at h; linarith⟩
      · simp only [innerPos, Sum.elim_inl]
        rcases Int.units_eq_one_or σ with rfl | rfl <;>
          simp [toReal] <;> constructor <;> intros <;> by_contra <;>
          exact hbet ⟨by linarith, by linarith⟩
      · exact absurd rfl hk
  refine (Related.bigon hbigon).trans (Related.symm ?_)
  have hmem : ∀ u : {u // u ∈ Z'}, u.1 ∈ Z ∧ u.1 ≠ t ∧ u.1 ≠ t' := fun u => by
    obtain ⟨h₁, h₂⟩ := Finset.mem_erase.1 u.2
    obtain ⟨h₂, h₃⟩ := Finset.mem_erase.1 h₂
    exact ⟨h₃, h₂, h₁⟩
  let ι : X₀ ⊕ S.Inner Z' → {z : X₀ ⊕ S.Inner Z // z ≠ x ∧ z ≠ y} := fun z =>
    ⟨z.map id (Sum.map (fun u => ⟨u.1, (hmem u).1⟩) id), by
      rcases z with z | u | q <;> simp [x, y]
      exact ⟨(hmem u).2.1, (hmem u).2.2⟩⟩
  have hι : Function.Bijective ι := by
    refine ⟨fun z w h => ?_, ?_⟩
    · have hinj : Function.Injective fun u : {u // u ∈ Z'} =>
          (⟨u.1, (hmem u).1⟩ : {u // u ∈ Z}) := fun u v h' =>
        Subtype.ext (congrArg (fun w : {u // u ∈ Z} => w.1) h')
      exact Sum.map_injective.2 ⟨Function.injective_id,
        Sum.map_injective.2 ⟨hinj, Function.injective_id⟩⟩ (congrArg Subtype.val h)
    · rintro ⟨z | u | q, h₁, h₂⟩
      · exact ⟨.inl z, rfl⟩
      · have h₁' : u.1 ≠ t := fun h => h₁ (by simp [x, ← h])
        have h₂' : u.1 ≠ t' := fun h => h₂ (by simp [y, ← h])
        exact ⟨.inr (.inl ⟨u.1, by simp [hZ', h₁', h₂', u.2]⟩), rfl⟩
      · exact ⟨.inr (.inr q), rfl⟩
  have hsides : ∀ a : ℝ, (a ≤ t ∨ t' ≤ a) → a ≠ t' → side s Z a = side s Z' a := by
    intro a ha hne
    rcases ha with ha | ha
    · refine side_mul_pow a Z' 0 (congrArg Finset.card ?_)
      ext u
      simp only [hZ', Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hu, hua⟩
        exact ⟨⟨by linarith, by linarith, hu⟩, hua⟩
      · tauto
    · have ha' : t' < a := lt_of_le_of_ne ha hne.symm
      refine side_mul_pow a Z' 1 ?_
      have : Z.filter (· < a) = Insert.insert t (Insert.insert t' (Z'.filter (· < a))) := by
        ext u
        simp only [hZ', Finset.mem_filter, Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hu, hua⟩
          by_cases h₁ : u = t
          · exact .inl h₁
          · by_cases h₂ : u = t'
            · exact .inr (.inl h₂)
            · exact .inr (.inr ⟨⟨h₂, h₁, hu⟩, hua⟩)
        · rintro (rfl | rfl | ⟨⟨-, -, hu⟩, hua⟩)
          · exact ⟨ht, hlt.trans ha'⟩
          · exact ⟨ht', ha'⟩
          · exact ⟨hu, hua⟩
      rw [this, Finset.card_insert_of_notMem (by simp [hlt.ne, hZ']),
        Finset.card_insert_of_notMem (by simp [hZ'])]
  have hzero : S.corner = true → side s Z 0 = side s Z' 0 := fun hc =>
    hsides 0 ((hside hc).elim (fun h => .inr h.le) fun h => .inl h.le) fun h =>
      h0 hc (h ▸ ht')
  have hz : ∀ u : {u // u ∈ Z'}, side s Z u.1 = side s Z' u.1 := fun u => by
    refine hsides u.1 ?_ (hmem u).2.2
    rcases le_or_gt u.1 t with h | h
    · exact .inl h
    · exact .inr (not_lt.1 fun h' => hno u.1 (hmem u).1 ⟨h, h'⟩)
  refine .equiv (Equiv.ofBijective ι hι) ⟨?_, ?_, ?_, ?_⟩
  · rintro (z | u | q) <;> rfl
  · rintro (z | u | ⟨q, hq⟩)
    · rfl
    · exact congrArg (ρ * ·) (hz u)
    · rfl
  · rintro (z | u | q) c hc <;> rfl
  · have hval : ∀ (z : S.Inner Z') (c : Fin 3),
        S.innerPos σ s Z (Sum.map (fun u => ⟨u.1, (hmem u).1⟩) id z) c =
          S.innerPos σ s Z' z c := by
      rintro (u | ⟨q, hq⟩) c
      · rfl
      · simp only [innerPos, Sum.map_inr, Sum.elim_inr, id, hzero hq]
    have hpos : ∀ z i, (M.comap Subtype.val Subtype.val_injective).pos (ι z) i =
        (S.insert σ ρ s Z' h0').pos z i := by
      rintro (z | z) i
      · rfl
      · exact congrArg (squash _ _) (hval z _)
    intro i z w _ _ hlt'
    show Marking.pos _ (ι z) i < Marking.pos _ (ι w) i
    rwa [hpos, hpos]

/-- A crossing with the horizontal line next to the vertical one changes its side. -/
theorem related_cross {t t' : ℝ} (hc : S.corner = true) (ht : t ∈ Z) (htn : t < 0)
    (hmax : ∀ u ∈ Z, u < 0 → u ≤ t) (htp : 0 < t') (hmin : ∀ u ∈ Z, 0 < u → t' < u)
    (h0' : S.corner = true → (0 : ℝ) ∉ Insert.insert t' (Z.erase t)) :
    (S.insert σ ρ s Z h0).Related (S.insert σ ρ s (Insert.insert t' (Z.erase t)) h0') := by
  classical
  set Z' := Insert.insert t' (Z.erase t) with hZ'
  set M := S.insert σ ρ s Z h0
  set M' := S.insert σ ρ s Z' h0'
  have hne0 : ∀ u ∈ Z, u ≠ 0 := fun u hu h => h0 hc (h ▸ hu)
  have ht'Z : t' ∉ Z := fun h => lt_irrefl _ (hmin t' h htp)
  let e : {u // u ∈ Z} → {u // u ∈ Z'} := fun u =>
    if h : u.1 = t then ⟨t', by simp [hZ']⟩ else ⟨u.1, by simp [hZ', h, u.2]⟩
  have he1 : ∀ u : {u // u ∈ Z}, u.1 = t → (e u).1 = t' := fun u h => by simp [e, h]
  have he2 : ∀ u : {u // u ∈ Z}, u.1 ≠ t → (e u).1 = u.1 := fun u h => by simp [e, h]
  have hebij : Function.Bijective e := by
    refine ⟨fun u v h => ?_, fun v => ?_⟩
    · by_cases h₁ : u.1 = t <;> by_cases h₂ : v.1 = t
      · exact Subtype.ext (h₁.trans h₂.symm)
      · exact absurd v.2 (by rw [← he2 v h₂, ← h, he1 u h₁]; exact ht'Z)
      · exact absurd u.2 (by rw [← he2 u h₁, h, he1 v h₂]; exact ht'Z)
      · exact Subtype.ext (by rw [← he2 u h₁, h, he2 v h₂])
    · obtain h | ⟨h₁, h₂⟩ : v.1 = t' ∨ v.1 ≠ t ∧ v.1 ∈ Z :=
        (Finset.mem_insert.1 v.2).imp id Finset.mem_erase.1
      · exact ⟨⟨t, ht⟩, Subtype.ext ((he1 _ rfl).trans h.symm)⟩
      · exact ⟨⟨v.1, h₂⟩, Subtype.ext (he2 _ h₁)⟩
  have hord : ∀ u v : {u // u ∈ Z}, u.1 < v.1 → (e u).1 < (e v).1 := fun u v huv => by
    by_cases h₁ : u.1 = t <;> by_cases h₂ : v.1 = t
    · linarith
    · rw [he1 u h₁, he2 v h₂]
      rcases lt_or_gt_of_ne (hne0 v.1 v.2) with h | h
      · linarith [hmax v.1 v.2 h]
      · exact hmin v.1 v.2 h
    · rw [he2 u h₁, he1 v h₂]
      linarith
    · rwa [he2 u h₁, he2 v h₂]
  have hfar : ∀ u : {u // u ∈ Z}, u.1 ≠ t →
      ((u.1 < 0 → u.1 < t) ∧ (0 < u.1 → t' < u.1)) := fun u hu =>
    ⟨fun h => (hmax u.1 u.2 h).lt_of_ne hu, hmin u.1 u.2⟩
  have hcount : ∀ u : {u // u ∈ Z}, (Z'.filter (· < (e u).1)).card =
      (Z.filter (· < u.1)).card := fun u => by
    let E := Equiv.ofBijective e hebij
    have hiff : ∀ v, v.1 < u.1 ↔ (e v).1 < (e u).1 := fun v =>
      ((show StrictMono fun w => (e w).1 from fun w x h => hord w x h).lt_iff_lt).symm
    refine (Finset.card_bij (fun v hv => (e ⟨v, (Finset.mem_filter.1 hv).1⟩).1) (fun v hv => ?_)
      (fun v hv w hw h => ?_) fun w hw => ?_).symm
    · exact Finset.mem_filter.2 ⟨(e _).2, (hiff _).1 (Finset.mem_filter.1 hv).2⟩
    · exact congrArg Subtype.val (hebij.1 (Subtype.ext h))
    · obtain ⟨v, hv⟩ := hebij.2 ⟨w, (Finset.mem_filter.1 hw).1⟩
      refine ⟨v.1, Finset.mem_filter.2 ⟨v.2, (hiff v).2 ?_⟩, congrArg Subtype.val hv⟩
      rw [hv]
      exact (Finset.mem_filter.1 hw).2
  have hflip : side s Z' 0 = -side s Z 0 := by
    have : Z.filter (· < 0) = Insert.insert t (Z'.filter (· < 0)) := by
      ext u
      simp only [hZ', Finset.mem_filter, Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro ⟨hu, hun⟩
        by_cases h : u = t
        · exact .inl h
        · exact .inr ⟨.inr ⟨h, hu⟩, hun⟩
      · rintro (rfl | ⟨rfl | ⟨-, hu⟩, hun⟩)
        · exact ⟨ht, htn⟩
        · linarith
        · exact ⟨hu, hun⟩
    rw [side, side, this, Finset.card_insert_of_notMem (by simp [hZ', (htn.trans htp).ne]),
      pow_succ]
    simp
  have hside0 : side s Z 0 = -side s Z t := by
    have : Z.filter (· < 0) = Insert.insert t (Z.filter (· < t)) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hu, hun⟩
        exact (hmax u hu hun).eq_or_lt.imp id fun h => ⟨hu, h⟩
      · rintro (rfl | ⟨hu, hut⟩)
        · exact ⟨ht, htn⟩
        · exact ⟨hu, hut.trans htn⟩
    rw [side, side, this, Finset.card_insert_of_notMem (by simp), pow_succ]
    simp
  let E : X₀ ⊕ S.Inner Z ≃ X₀ ⊕ S.Inner Z' :=
    (Equiv.refl X₀).sumCongr ((Equiv.ofBijective e hebij).sumCongr (Equiv.refl _))
  let zero : X₀ ⊕ S.Inner Z := .inr (.inl ⟨t, ht⟩)
  let g : X₀ ⊕ S.Inner Z := .inr (.inr ⟨0, hc⟩)
  let c0 : X₀ ⊕ S.Inner Z := .inr (.inr ⟨1, hc⟩)
  let p : Fin 3 → X₀ ⊕ S.Inner Z := fun c => ![c0, g, zero] (S.role c)
  have hp : ∀ k, p (S.colour k) = ![c0, g, zero] k := fun k =>
    congrArg ![c0, g, zero] (S.colour.symm_apply_apply k)
  obtain ⟨χ, hχ⟩ : ∃ χ : ℤˣ,
      (χ = 1 ∧ S.colour 1 = S.colour 0 + 1 ∧ S.colour 2 = S.colour 0 + 2) ∨
      (χ = -1 ∧ S.colour 1 = S.colour 0 + 2 ∧ S.colour 2 = S.colour 0 + 1) := by
    have h₁ : S.colour 1 ≠ S.colour 0 := S.colour.injective.ne (by decide)
    have h₂ : S.colour 2 ≠ S.colour 0 := S.colour.injective.ne (by decide)
    have h₃ : S.colour 1 ≠ S.colour 2 := S.colour.injective.ne (by decide)
    generalize S.colour 0 = a, S.colour 1 = b, S.colour 2 = c at h₁ h₂ h₃
    by_cases hb : b = a + 1
    · refine ⟨1, .inl ⟨rfl, hb, ?_⟩⟩
      revert h₁ h₂ h₃ hb
      revert a b c
      decide
    · refine ⟨-1, .inr ⟨rfl, ?_⟩⟩
      revert h₁ h₂ h₃ hb
      revert a b c
      decide
  -- the three pairs of corners with their positions and signs
  have hσ : toReal σ * t < 0 ↔ σ = 1 := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [toReal, htn, htn.le]
  have hσ' : 0 < toReal σ * t ↔ σ = -1 := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [toReal, htn, htn.le]
  have hpair : ∀ (c : Fin 3) (k m n : Fin 3), c = S.colour k → c + 1 = S.colour m →
      c + 2 = S.colour n →
      (M.time (p (c + 2)) c < M.time (p (c + 1)) c ↔
        M.time (![c0, g, zero] n) (S.colour k) < M.time (![c0, g, zero] m) (S.colour k)) :=
    fun c k m n h₁ h₂ h₃ => by rw [h₂, h₃, h₁, hp, hp]
  have htime : ∀ (z : S.Inner Z) (k : Fin 3),
      M.time (.inr z) (S.colour k) = squash (S.lo k) (S.hi k) (S.innerPos σ s Z z k) :=
    fun z k => by
      show squash _ _ _ = _
      rw [role, Equiv.symm_apply_apply]
  have htime' : ∀ (z : S.Inner Z') (k : Fin 3),
      M'.time (.inr z) (S.colour k) = squash (S.lo k) (S.hi k) (S.innerPos σ s Z' z k) :=
    fun z k => by
      show squash _ _ _ = _
      rw [role, Equiv.symm_apply_apply]
  have hlt : ∀ k a b, squash (S.lo k) (S.hi k) a < squash (S.lo k) (S.hi k) b ↔ a < b :=
    fun k _ _ => squash_lt_squash (S.lo_lt_hi k)
  -- orders on the three curves
  have o0 : M.time zero (S.colour 0) < M.time g (S.colour 0) := by
    rw [htime, htime, hlt]
    exact htn
  have o1 : (M.time zero (S.colour 1) < M.time c0 (S.colour 1) ↔ σ = 1) ∧
      (M.time c0 (S.colour 1) < M.time zero (S.colour 1) ↔ σ = -1) := by
    simp only [zero, c0, htime, hlt]
    exact ⟨hσ, hσ'⟩
  have o2 : (M.time c0 (S.colour 2) < M.time g (S.colour 2) ↔ side s Z t = -1) ∧
      (M.time g (S.colour 2) < M.time c0 (S.colour 2) ↔ side s Z t = 1) := by
    simp only [g, c0, htime, hlt]
    constructor
    · show 0 < toReal (side s Z 0) ↔ _
      rw [toReal_pos_iff, hside0, neg_eq_iff_eq_neg]
    · show toReal (side s Z 0) < 0 ↔ _
      rw [toReal_neg_iff, hside0, neg_inj]
  refine (Related.triangle (N := M'.comap E E.injective) p ⟨fun c => ?_, fun c => ?_, fun c => ?_,
    ⟨χ * ρ, fun c => ?_⟩, ?_, ?_, ?_, fun c => ?_, ?_⟩).trans
    (.equiv E ⟨fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ h => h⟩)
  · obtain ⟨k, rfl⟩ := S.colour.surjective c
    rw [hp]
    fin_cases k <;> rfl
  · have hcur : ∀ j, M.curve (p j) c = S.line (S.role c) := fun j => by
      obtain ⟨k, rfl⟩ := S.colour.surjective j
      rw [hp]
      fin_cases k <;> rfl
    rw [hcur, hcur]
  · obtain ⟨k, rfl⟩ := S.colour.surjective c
    obtain ⟨m, hm⟩ := S.colour.surjective (S.colour k + 1)
    obtain ⟨n, hn⟩ := S.colour.surjective (S.colour k + 2)
    obtain ⟨d1, d2, d3⟩ : S.colour k + 1 ≠ S.colour k ∧ S.colour k + 2 ≠ S.colour k ∧
        S.colour k + 1 ≠ S.colour k + 2 := by
      generalize S.colour k = a
      revert a
      decide
    have hmk : m ≠ k := fun h => d1 (by rw [← hm, h])
    have hnk : n ≠ k := fun h => d2 (by rw [← hn, h])
    have hmn : m ≠ n := fun h => d3 (by rw [← hm, ← hn, h])
    rw [← hm, ← hn, hp, hp]
    have key : ∀ (z w : S.Inner Z), k ≠ S.innerMiss Z z → k ≠ S.innerMiss Z w →
        (∀ v : S.Inner Z, k ≠ S.innerMiss Z v →
          ¬(S.innerPos σ s Z z k < S.innerPos σ s Z v k ∧
            S.innerPos σ s Z v k < S.innerPos σ s Z w k) ∧
          ¬(S.innerPos σ s Z w k < S.innerPos σ s Z v k ∧
            S.innerPos σ s Z v k < S.innerPos σ s Z z k)) →
        M.Adjacent (.inr z) (.inr w) (M.curve (.inr z) (S.colour k)) := fun z w hz hw h => by
      rw [curve_inr]
      exact adjacent_inr hz hw h
    have hzg : ∀ v : S.Inner Z, k ≠ S.innerMiss Z v → k ≠ 2 →
        ∃ a, S.innerPos σ s Z v k = ![a, toReal σ * a, 0] k ∧
          ¬(t < a ∧ a < 0) := by
      intro v hv hk2
      rcases v with u | ⟨q, hq⟩
      · exact ⟨u.1, rfl, fun ⟨h₁, h₂⟩ => (hmax u.1 u.2 h₂).not_gt h₁⟩
      · refine ⟨0, ?_, fun h => lt_irrefl _ h.2⟩
        fin_cases q <;> fin_cases k <;> simp [innerMiss, innerPos] at hv hk2 ⊢
    have hgp : ∀ v : S.Inner Z, 2 ≠ S.innerMiss Z v → v = .inr ⟨0, hc⟩ ∨ v = .inr ⟨1, hc⟩ := by
      rintro (u | ⟨q, hq⟩) hv
      · exact absurd rfl hv
      · fin_cases q <;> simp
    have hperm : ∀ k m n : Fin 3, m ≠ n → m ≠ k → n ≠ k →
        (k = 0 ∧ m = 1 ∧ n = 2 ∨ k = 0 ∧ m = 2 ∧ n = 1) ∨
          (k = 1 ∧ m = 0 ∧ n = 2 ∨ k = 1 ∧ m = 2 ∧ n = 0) ∨
          (k = 2 ∧ m = 0 ∧ n = 1 ∨ k = 2 ∧ m = 1 ∧ n = 0) := by decide
    rcases hperm k m n hmn hmk hnk with h' | h' | h'
    · obtain ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ := h'
      all_goals
        refine key _ _ (by simp [innerMiss]) (by simp [innerMiss]) fun v hv => ?_
        obtain ⟨a, hva, ha⟩ := hzg v hv (by decide)
        rw [hva]
        simp [innerPos]
        constructor <;> intros <;> by_contra <;>
          exact ha ⟨by linarith, by linarith⟩
    · obtain ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ := h'
      all_goals
        refine key _ _ (by simp [innerMiss]) (by simp [innerMiss]) fun v hv => ?_
        obtain ⟨a, hva, ha⟩ := hzg v hv (by decide)
        rw [hva]
        rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [innerPos, toReal] <;>
          constructor <;> intros <;> by_contra <;> exact ha ⟨by linarith, by linarith⟩
    · obtain ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ := h'
      all_goals
        refine key _ _ (by simp [innerMiss]) (by simp [innerMiss]) fun v hv => ?_
        rcases hgp v hv with rfl | rfl <;> simp [innerPos]
  · have hsig : ∀ k, M.sign (p (S.colour k)) = ![ρ, -ρ * σ, ρ * side s Z t] k := fun k => by
      rw [hp]
      fin_cases k <;> rfl
    obtain ⟨k, rfl⟩ := S.colour.surjective c
    rw [hsig]
    rcases hχ with ⟨rfl, h₁, h₂⟩ | ⟨rfl, h₁, h₂⟩ <;>
      generalize hca : S.colour 0 = a at h₁ h₂
    · obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := (by decide :
        ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) k
      · rw [hpair _ 0 1 2 rfl
          (by rw [hca, h₁]) (by rw [hca, h₂])]
        simpa using o0
      · rw [hpair _ 1 2 0 rfl
          (by simp only [Fin.isValue, h₁, h₂]; clear h₁ h₂ hca; revert a; decide)
          (by simp only [Fin.isValue, h₁, hca]; clear h₁ h₂ hca; revert a; decide)]
        simp only [Matrix.cons_val]
        rw [o1.2]
        rcases Int.units_eq_one_or σ with rfl | rfl <;>
          rcases Int.units_eq_one_or ρ with rfl | rfl <;> decide
      · rw [hpair _ 2 0 1 rfl
          (by simp only [Fin.isValue, hca, h₂]; clear h₁ h₂ hca; revert a; decide)
          (by simp only [Fin.isValue, h₁, h₂]; clear h₁ h₂ hca; revert a; decide)]
        simp only [Matrix.cons_val]
        rw [o2.2]
        rcases Int.units_eq_one_or (side s Z t) with h | h <;> rw [h] <;>
          rcases Int.units_eq_one_or ρ with rfl | rfl <;> decide
    · obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := (by decide :
        ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) k
      · rw [hpair _ 0 2 1 rfl
          (by rw [hca, h₂]) (by rw [hca, h₁])]
        simp only [Matrix.cons_val]
        refine iff_of_false (lt_asymm o0) ?_
        rcases Int.units_eq_one_or ρ with rfl | rfl <;> decide
      · rw [hpair _ 1 0 2 rfl
          (by simp only [Fin.isValue, hca, h₁]; clear h₁ h₂ hca; revert a; decide)
          (by simp only [Fin.isValue, h₁, h₂]; clear h₁ h₂ hca; revert a; decide)]
        simp only [Matrix.cons_val]
        rw [o1.1]
        rcases Int.units_eq_one_or σ with rfl | rfl <;>
          rcases Int.units_eq_one_or ρ with rfl | rfl <;> decide
      · rw [hpair _ 2 1 0 rfl
          (by simp only [Fin.isValue, h₁, h₂]; clear h₁ h₂ hca; revert a; decide)
          (by simp only [Fin.isValue, hca, h₂]; clear h₁ h₂ hca; revert a; decide)]
        simp only [Matrix.cons_val]
        rw [o2.1]
        rcases Int.units_eq_one_or (side s Z t) with h | h <;> rw [h] <;>
          rcases Int.units_eq_one_or ρ with rfl | rfl <;> decide
  · funext z
    rcases z with z | u | q <;> rfl
  · funext z
    rcases z with z | u | ⟨q, hq⟩
    · rfl
    · exact congrArg (ρ * ·) (by unfold side; exact congrArg (fun n => s * (-1) ^ n) (hcount u))
    · rfl
  · rintro (z | u | q) c _ <;> rfl
  · -- the corners change places
    obtain ⟨k, rfl⟩ := S.colour.surjective c
    obtain ⟨m, hm⟩ := S.colour.surjective (S.colour k + 1)
    obtain ⟨n, hn⟩ := S.colour.surjective (S.colour k + 2)
    have hmk : m ≠ k := fun h => by
      rw [h] at hm; revert hm; generalize S.colour k = a; revert a; decide
    have hnk : n ≠ k := fun h => by
      rw [h] at hn; revert hn; generalize S.colour k = a; revert a; decide
    have hmn : m ≠ n := fun h => by
      rw [h, hn] at hm; revert hm; generalize S.colour k = a; revert a; decide
    rw [← hm, ← hn, hp, hp]
    show M'.time (E _) _ < M'.time (E _) _ ↔ _
    have het : (e ⟨t, ht⟩).1 = t' := he1 _ rfl
    have hz0 : M'.time (E zero) (S.colour 0) = squash (S.lo 0) (S.hi 0) t' := by
      rw [← het]; exact htime' _ 0
    have hz1 : M'.time (E zero) (S.colour 1) = squash (S.lo 1) (S.hi 1) (toReal σ * t') := by
      rw [← het]; exact htime' _ 1
    have hg0 : M'.time (E g) (S.colour 0) = squash (S.lo 0) (S.hi 0) 0 := htime' _ 0
    have hc1 : M'.time (E c0) (S.colour 1) = squash (S.lo 1) (S.hi 1) 0 := htime' _ 1
    have hg2 : M'.time (E g) (S.colour 2) =
        squash (S.lo 2) (S.hi 2) (-toReal (side s Z 0)) := by
      rw [show -toReal (side s Z 0) = toReal (side s Z' 0) by simp [hflip, toReal]]
      exact htime' _ 2
    have hc2 : M'.time (E c0) (S.colour 2) = squash (S.lo 2) (S.hi 2) 0 := htime' _ 2
    have a0 : M.time zero (S.colour 0) = squash (S.lo 0) (S.hi 0) t := htime _ 0
    have a1 : M.time g (S.colour 0) = squash (S.lo 0) (S.hi 0) 0 := htime _ 0
    have b0 : M.time zero (S.colour 1) = squash (S.lo 1) (S.hi 1) (toReal σ * t) := htime _ 1
    have b1 : M.time c0 (S.colour 1) = squash (S.lo 1) (S.hi 1) 0 := htime _ 1
    have d0 : M.time g (S.colour 2) = squash (S.lo 2) (S.hi 2) (toReal (side s Z 0)) :=
      htime _ 2
    have d1 : M.time c0 (S.colour 2) = squash (S.lo 2) (S.hi 2) 0 := htime _ 2
    have hperm : ∀ k m n : Fin 3, m ≠ n → m ≠ k → n ≠ k →
        (k = 0 ∧ m = 1 ∧ n = 2 ∨ k = 0 ∧ m = 2 ∧ n = 1) ∨
          (k = 1 ∧ m = 0 ∧ n = 2 ∨ k = 1 ∧ m = 2 ∧ n = 0) ∨
          (k = 2 ∧ m = 0 ∧ n = 1 ∨ k = 2 ∧ m = 1 ∧ n = 0) := by decide
    rcases hperm k m n hmn hmk hnk with (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) |
      (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) | (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;>
      simp only [Matrix.cons_val, hz0, hz1, hg0, hc1, hg2, hc2, a0, a1, b0, b1, d0, d1, hlt]
    · exact iff_of_true htp htn
    · exact iff_of_false htp.le.not_gt htn.le.not_gt
    · rw [hσ]
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [toReal, htp, htp.le]
    · rw [hσ']
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [toReal, htp, htp.le]
    · constructor <;> intro h <;> linarith
    · constructor <;> intro h <;> linarith
  · -- all other orders
    intro i z w hz hw hlt' hnot
    show M'.pos (E z) i < M'.pos (E w) i
    rcases z with z | z <;> rcases w with w | w
    · exact hlt'
    · obtain ⟨k, hk, rfl⟩ := on_inr.1 hw
      have hk' : k ≠ S.innerMiss Z' ((Equiv.ofBijective e hebij).sumCongr (Equiv.refl _) w) := by
        rcases w with u | q <;> exact hk
      show S.outer.pos z (S.line k) < M'.pos (.inr _) (S.line k)
      rw [pos_inr hk']
      rw [pos_inr hk] at hlt'
      obtain ⟨a₁, a₂⟩ := squash_mem (S.lo_lt_hi k) (S.innerPos σ s Z w k)
      obtain ⟨b₁, b₂⟩ := squash_mem (S.lo_lt_hi k)
        (S.innerPos σ s Z' ((Equiv.ofBijective e hebij).sumCongr (Equiv.refl _) w) k)
      have hlt'' : S.outer.pos z (S.line k) <
        squash (S.lo k) (S.hi k) (S.innerPos σ s Z w k) := hlt'
      rcases S.outer_avoid z k (S.corner_of_role Z hk) hz with h' | h' <;> linarith
    · obtain ⟨k, hk, rfl⟩ := on_inr.1 hz
      have hk' : k ≠ S.innerMiss Z' ((Equiv.ofBijective e hebij).sumCongr (Equiv.refl _) z) := by
        rcases z with u | q <;> exact hk
      show M'.pos (.inr _) (S.line k) < S.outer.pos w (S.line k)
      rw [pos_inr hk']
      rw [pos_inr hk] at hlt'
      obtain ⟨a₁, a₂⟩ := squash_mem (S.lo_lt_hi k) (S.innerPos σ s Z z k)
      obtain ⟨b₁, b₂⟩ := squash_mem (S.lo_lt_hi k)
        (S.innerPos σ s Z' ((Equiv.ofBijective e hebij).sumCongr (Equiv.refl _) z) k)
      have hlt'' : squash (S.lo k) (S.hi k) (S.innerPos σ s Z z k) <
        S.outer.pos w (S.line k) := hlt'
      rcases S.outer_avoid w k (S.corner_of_role Z hk) hw with h' | h' <;> linarith
    · obtain ⟨k, hk, rfl⟩ := on_inr.1 hz
      obtain ⟨k', hk', he⟩ := on_inr.1 hw
      obtain rfl := S.role_eq_of_line (S.corner_of_role Z hk) (S.corner_of_role Z hk') he
      rw [pos_inr_lt hk hk'] at hlt'
      show M'.pos (.inr _) (S.line k) < M'.pos (.inr _) (S.line k)
      rw [pos_inr_lt (by rcases z with u | q <;> exact hk) (by rcases w with u | q <;> exact hk')]
      have hisp : ∀ v : S.Inner Z,
          (∀ u, v = .inl u → u.1 = t) → ∃ j, (Sum.inr v : X₀ ⊕ S.Inner Z) = p j := by
        rintro (u | ⟨q, hq⟩) h
        · exact ⟨S.colour 2, by rw [hp]; simp [zero, Subtype.ext_iff, h u rfl]⟩
        · fin_cases q
          · exact ⟨S.colour 1, by rw [hp]; rfl⟩
          · exact ⟨S.colour 0, by rw [hp]; rfl⟩
      rcases z with u | ⟨q, hq⟩ <;> rcases w with u' | ⟨q', hq'⟩
      · fin_cases k
        · exact hord u u' hlt'
        · show toReal σ * (e u).1 < toReal σ * (e u').1
          have h' : toReal σ * u.1 < toReal σ * u'.1 := hlt'
          rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [toReal] at h' ⊢
          · exact hord u u' h'
          · exact hord u' u h'
        · exact absurd rfl hk
      · have hu : u.1 ≠ t := fun h => hnot
          ⟨hisp (.inl u) fun v hv => (Sum.inl.inj hv) ▸ h,
            hisp (.inr ⟨q', hq'⟩) fun v hv => absurd hv Sum.inr_ne_inl⟩
        have heu : (e u).1 = u.1 := he2 u hu
        fin_cases k <;> fin_cases q' <;> simp [innerMiss] at hk hk' <;>
          simp [innerPos, heu] at hlt' ⊢ <;> exact hlt'
      · have hu : u'.1 ≠ t := fun h => hnot
          ⟨hisp (.inr ⟨q, hq⟩) fun v hv => absurd hv Sum.inr_ne_inl,
            hisp (.inl u') fun v hv => (Sum.inl.inj hv) ▸ h⟩
        have heu : (e u').1 = u'.1 := he2 u' hu
        fin_cases k <;> fin_cases q <;> simp [innerMiss] at hk hk' <;>
          simp [innerPos, heu] at hlt' ⊢ <;> exact hlt'
      · exact absurd ⟨hisp (.inr ⟨q, hq⟩) fun v hv => absurd hv Sum.inr_ne_inl,
          hisp (.inr ⟨q', hq'⟩) fun v hv => absurd hv Sum.inr_ne_inl⟩ hnot

/-- A box with any crossings is related to one with at most one crossing, on the positive side. -/
theorem exists_related_small (σ ρ s : ℤˣ) : ∀ (n : ℕ) (Z : Finset ℝ), Z.card = n →
    ∀ h0 : S.corner = true → (0 : ℝ) ∉ Z, ∃ (W : Finset ℝ) (hW : S.corner = true → (0 : ℝ) ∉ W),
      W.card = n % 2 ∧ (∀ w ∈ W, w = 1) ∧ (S.insert σ ρ s Z h0).Related (S.insert σ ρ s W hW) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro Z hn h0
    rcases Nat.lt_or_ge n 2 with h2 | h2
    · obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
      · obtain rfl := Finset.card_eq_zero.1 hn
        exact ⟨∅, by simp, rfl, by simp, Related.refl _⟩
      · obtain ⟨t, rfl⟩ := Finset.card_eq_one.1 hn
        -- first move the crossing to the positive side
        obtain ⟨t', ht', hrel⟩ : ∃ t', ∃ hh : S.corner = true → (0 : ℝ) ∉ ({t'} : Finset ℝ),
            (S.corner = true → 0 < t') ∧
              (S.insert σ ρ s {t} h0).Related (S.insert σ ρ s {t'} hh) := by
          by_cases hneg : S.corner = true ∧ t < 0
          · obtain ⟨hc, htn⟩ := hneg
            have he : Insert.insert (1 : ℝ) (({t} : Finset ℝ).erase t) = {1} := by simp
            have hh : S.corner = true →
                (0 : ℝ) ∉ Insert.insert (1 : ℝ) (({t} : Finset ℝ).erase t) := fun _ => by simp
            refine ⟨1, fun _ => by simp, fun _ => one_pos, ?_⟩
            have hcast : ∀ (Y : Finset ℝ) (hY : S.corner = true → (0 : ℝ) ∉ Y), Y = {1} →
                (S.insert σ ρ s {t} h0).Related (S.insert σ ρ s Y hY) →
                  (S.insert σ ρ s {t} h0).Related (S.insert σ ρ s {1} fun _ => by simp) := by
              rintro Y hY rfl h
              exact h
            have := related_cross (σ := σ) (ρ := ρ) (s := s) (h0 := h0) hc
              (Finset.mem_singleton_self t) htn (by simp) one_pos
              (by simp; intro h; linarith) hh
            exact hcast _ hh he this
          · refine ⟨t, h0, fun hc => ?_, Related.refl _⟩
            have : t ≠ 0 := fun h => h0 hc (by simp [h])
            exact (lt_or_gt_of_ne this).resolve_left fun h => hneg ⟨hc, h⟩
        refine ⟨{1}, fun _ => by simp, rfl, by simp, hrel.2.trans ?_⟩
        refine related_of_matching ⟨fun _ => ⟨1, by simp⟩, fun _ => ⟨t', by simp⟩,
          fun u => Subtype.ext (Finset.mem_singleton.1 u.2).symm,
          fun u => Subtype.ext (Finset.mem_singleton.1 u.2).symm⟩ (fun u v h => ?_) (fun u => ?_)
          (fun hc u => ?_) ?_
        · rw [Finset.mem_singleton.1 u.2, Finset.mem_singleton.1 v.2] at h
          exact absurd h (lt_irrefl _)
        · show side s {1} (1 : ℝ) = side s {t'} u.1
          rw [Finset.mem_singleton.1 u.2]
          simp [side, Finset.filter_singleton]
        · show u.1 < 0 ↔ (1 : ℝ) < 0
          rw [Finset.mem_singleton.1 u.2]
          exact iff_of_false (hrel.1 hc).not_gt (by norm_num)
        · intro hc
          simp [side, Finset.filter_singleton, (hrel.1 hc).not_gt]
          norm_num
    · have hne : Z.Nonempty := Finset.card_pos.1 (by omega)
      set a := Z.min' hne
      have ha : a ∈ Z := Z.min'_mem hne
      have hne' : (Z.erase a).Nonempty := Finset.card_pos.1 (by
        rw [Finset.card_erase_of_mem ha]; omega)
      set b := (Z.erase a).min' hne'
      obtain ⟨hba, hb⟩ : b ≠ a ∧ b ∈ Z := Finset.mem_erase.1 ((Z.erase a).min'_mem hne')
      have hab : a < b := (Z.min'_le b hb).lt_of_ne hba.symm
      have hnext : ∀ u ∈ Z, u ≠ a → b ≤ u := fun u hu h =>
        Finset.min'_le _ _ (Finset.mem_erase.2 ⟨h, hu⟩)
      have finish : ∀ (Y : Finset ℝ) (x y : ℝ), Y.card = n → x ∈ Y → y ∈ Y → x < y →
          (∀ u ∈ Y, ¬(x < u ∧ u < y)) → (S.corner = true → y < 0 ∨ 0 < x) →
          ∀ hY : S.corner = true → (0 : ℝ) ∉ Y,
          (S.insert σ ρ s Z h0).Related (S.insert σ ρ s Y hY) →
          ∃ (W : Finset ℝ) (hW : S.corner = true → (0 : ℝ) ∉ W), W.card = n % 2 ∧
            (∀ w ∈ W, w = 1) ∧ (S.insert σ ρ s Z h0).Related (S.insert σ ρ s W hW) := by
        intro Y x y hYn hx hy hxy hno hside hY hrel
        have hY' : S.corner = true → (0 : ℝ) ∉ (Y.erase x).erase y := fun hc h =>
          hY hc (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
        obtain ⟨W, hW, hWc, hW1, hWr⟩ := ih (n - 2) (by omega) ((Y.erase x).erase y) (by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hxy.ne', hy⟩),
            Finset.card_erase_of_mem hx]
          omega) hY'
        exact ⟨W, hW, by omega, hW1,
          hrel.trans ((related_erase_pair hx hy hxy hno hside hY').trans hWr)⟩
      have hnoab : ∀ u ∈ Z, ¬(a < u ∧ u < b) := fun u hu ⟨h₁, h₂⟩ =>
        (hnext u hu h₁.ne').not_gt h₂
      by_cases hsame : S.corner = true → b < 0 ∨ 0 < a
      · exact finish Z a b hn ha hb hab hnoab hsame h0 (Related.refl _)
      · push Not at hsame
        obtain ⟨hc, hb0, ha0⟩ := hsame
        have ha0' : a < 0 := ha0.lt_of_ne fun h => h0 hc (h ▸ ha)
        have hb0' : 0 < b := hb0.lt_of_ne fun h => h0 hc (h ▸ hb)
        have hY : S.corner = true → (0 : ℝ) ∉ Insert.insert (b / 2) (Z.erase a) := fun _ h => by
          rcases Finset.mem_insert.1 h with h | h
          · linarith
          · exact h0 hc (Finset.mem_of_mem_erase h)
        have hmax : ∀ u ∈ Z, u < 0 → u ≤ a := fun u hu h => not_lt.1 fun h' => by
          linarith [hnext u hu h'.ne']
        have hmin : ∀ u ∈ Z, 0 < u → b / 2 < u := fun u hu h => by
          linarith [hnext u hu (fun h' => by linarith)]
        refine finish (Insert.insert (b / 2) (Z.erase a)) (b / 2) b ?_
          (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem
            (Finset.mem_erase.2 ⟨hba, hb⟩)) (by linarith) ?_ (fun _ => .inr (by linarith)) hY
          (related_cross hc ha ha0' hmax (by linarith) hmin hY)
        · rw [Finset.card_insert_of_notMem fun h => ?_, Finset.card_erase_of_mem ha]
          · omega
          · linarith [hnext _ (Finset.mem_of_mem_erase h) (Finset.ne_of_mem_erase h)]
        · intro u hu
          rcases Finset.mem_insert.1 hu with rfl | hu
          · exact fun h => lt_irrefl _ h.1
          · exact fun h => by
              linarith [hnext u (Finset.mem_of_mem_erase hu) (Finset.ne_of_mem_erase hu), h.2]

/-- In a box only the parity of the number of crossings with the horizontal line matters. -/
theorem related_insert {Z' : Finset ℝ} {h0' : S.corner = true → (0 : ℝ) ∉ Z'}
    (h : Z.card % 2 = Z'.card % 2) :
    (S.insert σ ρ s Z h0).Related (S.insert σ ρ s Z' h0') := by
  obtain ⟨W, hW, hWc, hW1, hWr⟩ := exists_related_small σ ρ s Z.card Z rfl h0
  obtain ⟨W', hW', hWc', hW1', hWr'⟩ := exists_related_small σ ρ s Z'.card Z' rfl h0'
  have hWW : W = W' := by
    obtain h2 | h2 := Nat.mod_two_eq_zero_or_one Z.card
    · rw [Finset.card_eq_zero.1 (hWc.trans h2),
        Finset.card_eq_zero.1 (hWc'.trans (h.symm.trans h2))]
    · obtain ⟨w, rfl⟩ := Finset.card_eq_one.1 (hWc.trans h2)
      obtain ⟨w', rfl⟩ := Finset.card_eq_one.1 (hWc'.trans (h.symm.trans h2))
      rw [hW1 w (by simp), hW1' w' (by simp)]
  subst hWW
  exact hWr.trans hWr'.symm

end Site

end Marking

end HandleCalculus

end
