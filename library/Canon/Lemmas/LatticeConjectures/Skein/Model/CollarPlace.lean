/-
The places of the points of plaquette curves across a vertex chart.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Model.ThickGraph
import Canon.Lemmas.LatticeConjectures.WalkerWang.Integer.Chord
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith

/-!
# The places of the points across a vertex chart

`pointAcross` puts the points of a hexagon on a line in the reverse of their counterclockwise
order, so different points of a hexagon have different places and chords without crossings have
nested or separated spans.

## Main results

* `LatticeConjectures.Skein.ThickGraph.pointAcross_injective`: the places tell points apart.
* `LatticeConjectures.Skein.ThickGraph.exists_separation`: a positive distance keeps them apart.
* `LatticeConjectures.Skein.ThickGraph.chord_spans`: two chords have nested or separated spans.
-/

open CombinatorialMapB Set

noncomputable section

namespace LatticeConjectures.Skein.ThickGraph

universe u

variable {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*} {Γ : CombinatorialMapB D V E F}
  (G : ThickGraph Γ) {mid : E → Bool → ℕ} {corner : D → ℕ}

/-- The place of a leg from its position round the vertex. -/
theorem legPosition_eq_one_sub (base : V → D) (d : D) :
    legPosition Γ base d = 1 - (cutPosition Γ base d : ℝ) := by
  unfold legPosition cutPosition
  split_ifs <;> norm_num

/-- A point on a leg is less than an eighth away from the leg. -/
theorem abs_pointAcross_sub_lt {x : Γ.SidePoint mid corner} (hx : x.2.1 = false) :
    |G.pointAcross x - legPosition Γ G.base x.1| < 1 / 8 := by
  obtain ⟨d, c, top, i⟩ := x
  dsimp only at hx
  subst hx
  have hi : ((i : ℕ) : ℝ) + 1 ≤ (Γ.sidePoints mid corner d false top : ℕ) := by
    exact_mod_cast i.isLt
  have h₀ : (0 : ℝ) < ((i : ℕ) + 1) / ((Γ.sidePoints mid corner d false top : ℕ) + 1) := by
    positivity
  have h₁ : (((i : ℕ) : ℝ) + 1) / ((Γ.sidePoints mid corner d false top : ℕ) + 1) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  simp only [pointAcross, Bool.false_eq_true, if_false]
  rw [abs_lt]
  constructor <;> linarith

/-- A point on a corner lies between the legs beside the corner. -/
theorem pointAcross_corner_mem {x : Γ.SidePoint mid corner} (hx : x.2.1 = true) :
    G.pointAcross x - legPosition Γ G.base x.1 ∈ Ioo (-3 / 4 : ℝ) (-1 / 4) := by
  obtain ⟨d, c, top, i⟩ := x
  dsimp only at hx
  subst hx
  have hi : ((i : ℕ) : ℝ) + 1 ≤ (Γ.sidePoints mid corner d true top : ℕ) := by
    exact_mod_cast i.isLt
  have h₀ : (0 : ℝ) < ((i : ℕ) + 1) / ((Γ.sidePoints mid corner d true top : ℕ) + 1) := by
    positivity
  have h₁ : (((i : ℕ) : ℝ) + 1) / ((Γ.sidePoints mid corner d true top : ℕ) + 1) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  simp only [pointAcross, if_true]
  constructor <;> linarith

/-- Every point lies within the chart of its vertex. -/
theorem pointAcross_mem (x : Γ.SidePoint mid corner) :
    G.pointAcross x ∈ Ioo (-7 / 4 : ℝ) (9 / 8) := by
  have h := legPosition_mem (Γ := Γ) G.base x.1
  rcases Bool.eq_false_or_eq_true x.2.1 with hx | hx
  · have h' := G.pointAcross_corner_mem hx
    constructor <;> linarith [h.1, h.2, h'.1, h'.2]
  · have h' := abs_lt.1 (G.abs_pointAcross_sub_lt hx)
    constructor <;> linarith [h.1, h.2]

/-- The other side of a point of a leg has the same place, seen from the other end. -/
theorem pointAcross_joinPoint_mid {x : Γ.SidePoint mid corner} (hx : x.2.1 = false) :
    G.pointAcross (joinPoint x) - legPosition Γ G.base (Γ.flip x.1) =
      -(G.pointAcross x - legPosition Γ G.base x.1) := by
  obtain ⟨d, c, top, i⟩ := x
  dsimp only at hx
  subst hx
  have he : Γ.edge (Γ.flip d) = Γ.edge d := ((Γ.edge_eq_iff d (Γ.flip d)).2 (Or.inr rfl)).symm
  have hrev : ((i.rev : ℕ) : ℝ) + 1 = (Γ.sidePoints mid corner d false top : ℕ) - (i : ℕ) := by
    have h : (i.rev : ℕ) + 1 + (i : ℕ) = Γ.sidePoints mid corner d false top := by
      rw [Fin.val_rev]; have := i.isLt; omega
    have h' := congrArg (Nat.cast : ℕ → ℝ) h
    push_cast at h'
    linarith
  simp only [pointAcross, joinPoint, Bool.false_eq_true, if_false, Fin.val_cast]
  simp only [sidePoints, cond_false, he] at hrev ⊢
  rw [hrev]
  field_simp
  ring

/-- The other side of a point of a corner has the same place. -/
theorem pointAcross_joinPoint_corner {x : Γ.SidePoint mid corner} (hx : x.2.1 = true) :
    G.pointAcross (joinPoint x) = G.pointAcross x := by
  obtain ⟨d, c, top, i⟩ := x
  dsimp only at hx
  subst hx
  rfl

/-- A later point of a hexagon lies further left. -/
theorem pointAcross_lt_of_key_lt (hΓ : Γ.IsTrivalent) {x z : Γ.SidePoint mid corner}
    (hv : Γ.vert z.1 = Γ.vert x.1) (hs : z.2.2.1 = x.2.2.1)
    (h : hexagonKey Γ G.base x < hexagonKey Γ G.base z) : G.pointAcross z < G.pointAcross x := by
  simp only [hexagonKey, Prod.Lex.toLex_lt_toLex, Bool.lt_iff] at h
  rcases h with h | ⟨hc, h⟩
  · have h' : (cutPosition Γ G.base x.1 : ℝ) + 1 ≤ cutPosition Γ G.base z.1 := by exact_mod_cast h
    have hx := legPosition_eq_one_sub (Γ := Γ) G.base x.1
    have hz := legPosition_eq_one_sub (Γ := Γ) G.base z.1
    have bound : ∀ w : Γ.SidePoint mid corner,
        G.pointAcross w - legPosition Γ G.base w.1 ∈ Ioo (-3 / 4 : ℝ) (1 / 8) := by
      intro w
      rcases Bool.eq_false_or_eq_true w.2.1 with hw | hw
      · exact ⟨(G.pointAcross_corner_mem hw).1, by linarith [(G.pointAcross_corner_mem hw).2]⟩
      · have := abs_lt.1 (G.abs_pointAcross_sub_lt hw)
        constructor <;> linarith
    linarith [(bound x).1, (bound z).2]
  · have hd : z.1 = x.1 := (cutPosition_injective hΓ G.vert_base hv hc).symm
    rcases h with ⟨hx, hz⟩ | ⟨hk, hi⟩
    · have h₁ := abs_lt.1 (G.abs_pointAcross_sub_lt hx)
      have h₂ := G.pointAcross_corner_mem hz
      rw [hd] at h₂
      linarith [h₂.2]
    · obtain ⟨d, c, top, i⟩ := x
      obtain ⟨d', c', top', i'⟩ := z
      dsimp only at hd hk hi hs ⊢
      subst hd
      obtain rfl : c' = c := hk.symm
      obtain rfl : top' = top := hs
      have hlt : (((i : ℕ) : ℝ) + 1) / ((Γ.sidePoints mid corner d' c' top' : ℕ) + 1) <
          (((i' : ℕ) : ℝ) + 1) / ((Γ.sidePoints mid corner d' c' top' : ℕ) + 1) := by
        gcongr
      cases c' <;> simp only [pointAcross, Bool.false_eq_true, if_false, if_true] <;> linarith

/-- Points of one hexagon in one place are equal. -/
theorem pointAcross_injective (hΓ : Γ.IsTrivalent) {x z : Γ.SidePoint mid corner}
    (hv : Γ.vert z.1 = Γ.vert x.1) (hs : z.2.2.1 = x.2.2.1)
    (h : G.pointAcross x = G.pointAcross z) : x = z := by
  rcases lt_trichotomy (hexagonKey Γ G.base x) (hexagonKey Γ G.base z) with h' | h' | h'
  · exact absurd h (G.pointAcross_lt_of_key_lt hΓ hv hs h').ne'
  · exact hexagonKey_injective hΓ G.vert_base hv hs h'
  · exact absurd h (G.pointAcross_lt_of_key_lt hΓ hv.symm hs.symm h').ne

/-- The order of the places is the reverse of that of the keys. -/
theorem pointAcross_lt_iff (hΓ : Γ.IsTrivalent) {x z : Γ.SidePoint mid corner}
    (hv : Γ.vert z.1 = Γ.vert x.1) (hs : z.2.2.1 = x.2.2.1) :
    G.pointAcross z < G.pointAcross x ↔ hexagonKey Γ G.base x < hexagonKey Γ G.base z := by
  refine ⟨fun h => ?_, G.pointAcross_lt_of_key_lt hΓ hv hs⟩
  rcases lt_trichotomy (hexagonKey Γ G.base x) (hexagonKey Γ G.base z) with h' | h' | h'
  · exact h'
  · rw [hexagonKey_injective hΓ G.vert_base hv hs h'] at h
    exact absurd h (lt_irrefl _)
  · exact absurd (G.pointAcross_lt_of_key_lt hΓ hv.symm hs.symm h') h.not_gt

/-- A positive distance keeps different points of a hexagon, and corners and legs, apart. -/
theorem exists_separation (hΓ : Γ.IsTrivalent) :
    ∃ g : ℝ, 0 < g ∧ g ≤ 1 / 8 ∧
      (∀ x z : Γ.SidePoint mid corner, Γ.vert z.1 = Γ.vert x.1 → z.2.2.1 = x.2.2.1 → x ≠ z →
        g ≤ |G.pointAcross x - G.pointAcross z|) ∧
      (∀ (x : Γ.SidePoint mid corner) (d : D), x.2.1 = true → Γ.vert d = Γ.vert x.1 →
        1 / 4 + g ≤ |G.pointAcross x - legPosition Γ G.base d|) ∧
      ∀ x : Γ.SidePoint mid corner, x.2.1 = false →
        |G.pointAcross x - legPosition Γ G.base x.1| + g ≤ 1 / 4 := by
  have hsmall : ∀ {a b : ℝ}, a < b → ∀ᶠ g in nhdsWithin (0 : ℝ) (Ioi 0), a + g ≤ b := fun hab => by
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (sub_pos.2 hab))] with g hg
    linarith
  have h₁ : ∀ᶠ g in nhdsWithin (0 : ℝ) (Ioi 0), ∀ x z : Γ.SidePoint mid corner,
      Γ.vert z.1 = Γ.vert x.1 → z.2.2.1 = x.2.2.1 → x ≠ z →
        g ≤ |G.pointAcross x - G.pointAcross z| := by
    refine Filter.eventually_all.2 fun x => Filter.eventually_all.2 fun z => ?_
    by_cases hxz : Γ.vert z.1 = Γ.vert x.1 ∧ z.2.2.1 = x.2.2.1 ∧ x ≠ z
    · obtain ⟨hv, hs, hne⟩ := hxz
      filter_upwards [hsmall (abs_pos.2 (sub_ne_zero.2 fun h =>
        hne (G.pointAcross_injective hΓ hv hs h)))] with g hg _ _ _
      linarith
    · exact Filter.Eventually.of_forall fun g hv hs hne => absurd ⟨hv, hs, hne⟩ hxz
  have h₂ : ∀ᶠ g in nhdsWithin (0 : ℝ) (Ioi 0), ∀ (x : Γ.SidePoint mid corner) (d : D),
      x.2.1 = true → Γ.vert d = Γ.vert x.1 →
        1 / 4 + g ≤ |G.pointAcross x - legPosition Γ G.base d| := by
    refine Filter.eventually_all.2 fun x => Filter.eventually_all.2 fun d => ?_
    by_cases hxd : x.2.1 = true ∧ Γ.vert d = Γ.vert x.1
    · obtain ⟨hx, -⟩ := hxd
      have key : (1 / 4 : ℝ) < |G.pointAcross x - legPosition Γ G.base d| := by
        have h := G.pointAcross_corner_mem hx
        rw [legPosition_eq_one_sub] at h ⊢
        rcases lt_trichotomy (cutPosition Γ G.base d) (cutPosition Γ G.base x.1) with e | e | e
        · have e' : (cutPosition Γ G.base d : ℝ) + 1 ≤ cutPosition Γ G.base x.1 := by
            exact_mod_cast e
          rw [lt_abs]; right; linarith [h.2]
        · rw [e, lt_abs]; right; linarith [h.2]
        · have e' : (cutPosition Γ G.base x.1 : ℝ) + 1 ≤ cutPosition Γ G.base d := by
            exact_mod_cast e
          rw [lt_abs]; left; linarith [h.1]
      filter_upwards [hsmall key] with g hg _ _
      exact hg
    · exact Filter.Eventually.of_forall fun g hx hd => absurd ⟨hx, hd⟩ hxd
  have h₃ : ∀ᶠ g in nhdsWithin (0 : ℝ) (Ioi 0), g ≤ 1 / 8 := by
    filter_upwards [hsmall (show (0 : ℝ) < 1 / 8 by norm_num)] with g hg
    linarith
  obtain ⟨g, hg₁, hg₂, hg₃, hg₀⟩ := (h₁.and (h₂.and (h₃.and self_mem_nhdsWithin))).exists
  exact ⟨g, hg₀, hg₃, hg₁, hg₂, fun x hx => by linarith [G.abs_pointAcross_sub_lt hx]⟩

/-- A half difference, turned round. -/
private theorem abs_div_two_sub_comm (a b : ℝ) : |(a - b) / 2| = |(b - a) / 2| := by
  rw [abs_div, abs_sub_comm, ← abs_div]

/-- Two spans, neither separating the ends of the other and all four ends a distance `g` apart,
are nested or separated by that distance. -/
private theorem spans_of_not_separated {a b c d g : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (d₁ : g ≤ |a - c|)
    (d₂ : g ≤ |b - c|) (d₃ : g ≤ |a - d|) (d₄ : g ≤ |b - d|)
    (h : (a < c ∧ c < b) ↔ (a < d ∧ d < b)) :
    |(b - a) / 2| + |(d - c) / 2| + g ≤ |(a + b) / 2 - (c + d) / 2| ∨
      |(a + b) / 2 - (c + d) / 2| + |(b - a) / 2| ≤ |(d - c) / 2| - g ∨
      |(a + b) / 2 - (c + d) / 2| + |(d - c) / 2| ≤ |(b - a) / 2| - g := by
  rw [abs_of_nonneg (show 0 ≤ (b - a) / 2 by linarith),
    abs_of_nonneg (show 0 ≤ (d - c) / 2 by linarith)]
  by_cases hc : a < c ∧ c < b
  · obtain ⟨hd₁, hd₂⟩ := h.1 hc
    rw [abs_of_neg (sub_neg.2 hc.1)] at d₁
    rw [abs_of_pos (sub_pos.2 hd₂)] at d₄
    right; right
    have : |(a + b) / 2 - (c + d) / 2| ≤ (b - a) / 2 - g - (d - c) / 2 := by
      rw [abs_le]; constructor <;> linarith
    linarith
  · have hd : ¬(a < d ∧ d < b) := fun e => hc (h.2 e)
    rw [not_and_or, not_lt, not_lt] at hc hd
    rcases hc with hc | hc <;> rcases hd with hd | hd
    · rw [abs_of_nonneg (sub_nonneg.2 hd)] at d₃
      left
      linarith [le_abs_self ((a + b) / 2 - (c + d) / 2)]
    · rw [abs_of_nonneg (sub_nonneg.2 hc)] at d₁
      rw [abs_of_nonpos (sub_nonpos.2 hd)] at d₄
      right; left
      have : |(a + b) / 2 - (c + d) / 2| ≤ (d - c) / 2 - g - (b - a) / 2 := by
        rw [abs_le]; constructor <;> linarith
      linarith
    · rw [abs_of_nonneg (sub_nonneg.2 hd)] at d₃
      rw [abs_of_nonpos (sub_nonpos.2 hc)] at d₂
      left
      linarith [le_abs_self ((a + b) / 2 - (c + d) / 2)]
    · rw [abs_of_nonpos (sub_nonpos.2 hc)] at d₂
      left
      linarith [neg_le_abs ((a + b) / 2 - (c + d) / 2)]

variable {P : Type*} (L : PlaquetteCurves Γ P)

/-- Two chords of one hexagon have nested or separated spans. -/
theorem chord_spans {g : ℝ}
    (hg : ∀ x z : Γ.SidePoint L.mid L.corner, Γ.vert z.1 = Γ.vert x.1 → z.2.2.1 = x.2.2.1 →
      x ≠ z → g ≤ |G.pointAcross x - G.pointAcross z|)
    {x z : Γ.SidePoint L.mid L.corner} (hv : Γ.vert z.1 = Γ.vert x.1) (hs : z.2.2.1 = x.2.2.1)
    (h : z ≠ x) (h' : z ≠ L.chord x) :
    let m := (G.pointAcross x + G.pointAcross (L.chord x)) / 2
    let R := (G.pointAcross (L.chord x) - G.pointAcross x) / 2
    let m' := (G.pointAcross z + G.pointAcross (L.chord z)) / 2
    let R' := (G.pointAcross (L.chord z) - G.pointAcross z) / 2
    |R| + |R'| + g ≤ |m - m'| ∨ |m - m'| + |R| ≤ |R'| - g ∨ |m - m'| + |R'| ≤ |R| - g := by
  have hvx := L.chord_vert x
  have hsx := L.chord_sheet x
  have hvz := (L.chord_vert z).trans hv
  have hsz := (L.chord_sheet z).trans hs
  have k : L.chord z ≠ x := fun e => h' (by rw [← e, L.chord_chord])
  have k' : L.chord z ≠ L.chord x := fun e => h (L.chord.injective e)
  set a := G.pointAcross x with ha
  set b := G.pointAcross (L.chord x) with hb
  set c := G.pointAcross z with hc
  set d := G.pointAcross (L.chord z) with hd
  have d₁ : g ≤ |a - c| := hg x z hv hs h.symm
  have d₂ : g ≤ |b - c| := hg _ z (hv.trans hvx.symm) (hs.trans hsx.symm) h'.symm
  have d₃ : g ≤ |a - d| := hg x _ hvz hsz k.symm
  have d₄ : g ≤ |b - d| := hg _ _ (hvz.trans hvx.symm) (hsz.trans hsx.symm) k'.symm
  -- the keys turn the condition on the chords into one on the places
  have key : ∀ w : Γ.SidePoint L.mid L.corner, Γ.vert w.1 = Γ.vert x.1 → w.2.2.1 = x.2.2.1 →
      w ≠ x → w ≠ L.chord x →
      (arcPosition x w < arcPosition x (L.chord x) ↔
        ((min a b < G.pointAcross w ∧ G.pointAcross w < max a b) ↔ b < a)) := by
    intro w hw hw' hwx hwy
    have i₁ := G.pointAcross_lt_iff L.trivalent hw hw'
    have i₂ := G.pointAcross_lt_iff L.trivalent (hvx.trans hw.symm) (hsx.trans hw'.symm)
    have i₃ := G.pointAcross_lt_iff L.trivalent hvx hsx
    have n₁ : G.pointAcross w ≠ a := fun e => hwx (G.pointAcross_injective L.trivalent hw.symm
      hw'.symm e)
    have n₂ : G.pointAcross w ≠ b := fun e => hwy (G.pointAcross_injective L.trivalent
      (hvx.trans hw.symm) (hsx.trans hw'.symm) e)
    have hab : a ≠ b := fun e => L.chord_ne x (G.pointAcross_injective L.trivalent hvx hsx e).symm
    rw [arcPosition_lt_iff_hexagonKey L.trivalent G.vert_base hvx hw hsx hw' hwx hwy (L.chord_ne x)]
    rcases lt_or_gt_of_ne hab with e | e
    · rw [if_neg (fun e' => (i₃.2 e').not_gt e), ← i₁, ← i₂, iff_false_right e.not_gt,
        min_eq_left e.le, max_eq_right e.le, not_and_or, not_lt, not_lt]
      exact ⟨Or.imp le_of_lt le_of_lt, Or.imp (fun h => h.lt_of_ne n₁)
        (fun h => h.lt_of_ne n₂.symm)⟩
    · rw [if_pos (i₃.1 e), ← i₁, ← i₂, iff_true_right e, min_eq_right e.le, max_eq_left e.le,
        and_comm]
  have hiff : (min a b < c ∧ c < max a b) ↔ (min a b < d ∧ d < max a b) := by
    have e : ((min a b < c ∧ c < max a b) ↔ b < a) ↔ ((min a b < d ∧ d < max a b) ↔ b < a) := by
      rw [hc, hd, ← key z hv hs h h', ← key _ hvz hsz k k']
      exact ⟨L.noncrossing x z hv hs h, fun e => by
        have := L.noncrossing x (L.chord z) hvz hsz k e
        rwa [L.chord_chord] at this⟩
    tauto
  clear key
  intro m R m' R'
  simp only [m, R, m', R']
  rcases le_total a b with hab | hab <;> rcases le_total c d with hcd | hcd
  · exact spans_of_not_separated hab hcd d₁ d₂ d₃ d₄ (by
      rwa [min_eq_left hab, max_eq_right hab] at hiff)
  · have := spans_of_not_separated hab hcd d₃ d₄ d₁ d₂ (by
      rw [min_eq_left hab, max_eq_right hab] at hiff; exact hiff.symm)
    rwa [abs_div_two_sub_comm c d, add_comm d c] at this
  · have := spans_of_not_separated hab hcd d₂ d₁ d₄ d₃ (by
      rwa [min_eq_right hab, max_eq_left hab] at hiff)
    rwa [abs_div_two_sub_comm a b, add_comm b a] at this
  · have := spans_of_not_separated hab hcd d₄ d₃ d₂ d₁ (by
      rw [min_eq_right hab, max_eq_left hab] at hiff; exact hiff.symm)
    rwa [abs_div_two_sub_comm a b, abs_div_two_sub_comm c d, add_comm b a, add_comm d c] at this

end LatticeConjectures.Skein.ThickGraph
