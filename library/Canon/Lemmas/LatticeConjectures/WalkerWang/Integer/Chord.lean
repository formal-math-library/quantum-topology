import Canon.Lemmas.LatticeConjectures.WalkerWang.Integer.PointPotential
import Canon.LatticeConjectures.PlaquetteCurves
import Mathlib.Tactic.LinearCombination

/-!
# Chords in the hexagons of a vertex

The points on the sides of a hexagon are ordered from the chosen dart of its vertex. Two chords of
one sheet that do not cross have crossing number zero, so the kernel that compares the order of
two points in one sheet and puts the bottom sheet first sums to zero against two fluxes over
different chords and gives minus one on each chord with itself.

## Main definitions

* `LatticeConjectures.crossingNumber`: the crossing number of two chords.
* `LatticeConjectures.hexagonKey`: the position of a point on the boundary of its hexagon.
* `LatticeConjectures.chordKernel`: the order of two points, read as a kernel.

## Main results

* `LatticeConjectures.crossingNumber_eq_zero_of_arc`: chords that do not interleave.
* `LatticeConjectures.chordKernel_chord`, `LatticeConjectures.chordKernel_self`: the four terms
  of two chords.
* `LatticeConjectures.two_mul_sum_chordKernel`: the sum of the kernel against two fluxes.
-/

namespace LatticeConjectures

open CombinatorialMapB

section Order

variable {K : Type*} [LinearOrder K]

/-- One if `a` is before `b`, zero otherwise. -/
def before (a b : K) : ℤ :=
  if a < b then 1 else 0

/-- The crossing number of the chord from `a` to `a'` with the chord from `b` to `b'`: the ends
of the second, counted `+1` for the last and `-1` for the first, before `a'` less those before
`a`. -/
def crossingNumber (a a' b b' : K) : ℤ :=
  before b' a' - before b a' - before b' a + before b a

/-- The crossing number vanishes when one end of the second chord lies between the ends of the
first exactly when the other does. -/
theorem crossingNumber_eq_zero_of_between {a a' b b' : K} (hb : b ≠ a ∧ b ≠ a')
    (hb' : b' ≠ a ∧ b' ≠ a')
    (h : (min a a' < b ∧ b < max a a') ↔ (min a a' < b' ∧ b' < max a a')) :
    crossingNumber a a' b b' = 0 := by
  have key : ∀ c : K, c ≠ a → c ≠ a' → before c a' - before c a =
      if min a a' < c ∧ c < max a a' then (if a < a' then 1 else -1) else 0 := by
    intro c hca hca'
    unfold before
    rcases lt_or_gt_of_ne hca with h₁ | h₁ <;> rcases lt_or_gt_of_ne hca' with h₂ | h₂
    · simp [h₁, h₂, h₁.not_gt, h₂.not_gt]
    · simp [h₁, h₂, h₁.not_gt, h₂.not_gt, (h₂.trans h₁).not_gt]
    · simp [h₁, h₂, h₁.not_gt, h₂.not_gt, h₁.trans h₂]
    · simp [h₁, h₂, h₁.not_gt, h₂.not_gt]
  have e : crossingNumber a a' b b' =
      (before b' a' - before b' a) - (before b a' - before b a) := by
    simp only [crossingNumber]; ring
  rw [e, key b hb.1 hb.2, key b' hb'.1 hb'.2, if_congr h rfl rfl, sub_self]

end Order

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D]
  (Γ : CombinatorialMapB D V E F) (r : V → D) {mid : E → Bool → ℕ} {corner : D → ℕ}

/-- The position of a point on the boundary of its hexagon, counterclockwise from the middle of
the chosen dart of its vertex. -/
def hexagonKey (x : Γ.SidePoint mid corner) : ℕ ×ₗ (Bool ×ₗ ℕ) :=
  toLex (cutPosition Γ r x.1, toLex (x.2.1, (x.2.2.2 : ℕ)))

/-- The kernel of two points at one vertex: the bottom sheet comes first, and in one sheet the
points are compared counterclockwise in the top sheet and clockwise in the bottom one. -/
def chordKernel (a b : Γ.SidePoint mid corner) : ℤ :=
  if a.2.2.1 then
    if b.2.2.1 then before (hexagonKey Γ r a) (hexagonKey Γ r b) else 0
  else
    if b.2.2.1 then 1 else before (hexagonKey Γ r b) (hexagonKey Γ r a)

variable {Γ r}

/-- Two darts of one vertex with the same position are equal. -/
theorem cutPosition_injective (hΓ : Γ.IsTrivalent) (hr : ∀ v, Γ.vert (r v) = v) {d d' : D}
    (hv : Γ.vert d' = Γ.vert d) (h : cutPosition Γ r d = cutPosition Γ r d') : d = d' := by
  have hd : Γ.vert d = Γ.vert (r (Γ.vert d)) := (hr _).symm
  have hd' : Γ.vert d' = Γ.vert (r (Γ.vert d)) := hv.trans hd
  simp only [cutPosition, hv] at h
  generalize r (Γ.vert d) = a at h hd hd'
  rcases hΓ.eq_or_eq_or_eq_of_vert_eq hd with rfl | rfl | rfl <;>
    rcases hΓ.eq_or_eq_or_eq_of_vert_eq hd' with rfl | rfl | rfl <;>
    first | rfl | (exfalso; simp [hΓ.rot_ne, hΓ.rot_rot_ne] at h)

/-- In one hexagon a point is determined by its key. -/
theorem hexagonKey_injective (hΓ : Γ.IsTrivalent) (hr : ∀ v, Γ.vert (r v) = v)
    {x z : Γ.SidePoint mid corner} (hv : Γ.vert z.1 = Γ.vert x.1) (hs : z.2.2.1 = x.2.2.1)
    (h : hexagonKey Γ r x = hexagonKey Γ r z) : x = z := by
  simp only [hexagonKey, toLex_inj, Prod.mk.injEq] at h
  obtain ⟨h₁, h₂, h₃⟩ := h
  have hd := cutPosition_injective hΓ hr hv h₁
  obtain ⟨dx, cx, tx, ix⟩ := x
  obtain ⟨dz, cz, tz, iz⟩ := z
  dsimp only at hd h₂ h₃ hs ⊢
  subst hd h₂ hs
  rw [Fin.ext h₃]

/-- The legs passed between two points, from their numbers of turns. -/
theorem legsPassed_eq_cutPosition (hΓ : Γ.IsTrivalent) (hr : ∀ v, Γ.vert (r v) = v)
    {x y : Γ.SidePoint mid corner} (hv : Γ.vert y.1 = Γ.vert x.1) :
    legsPassed x y = if cutPosition Γ r x.1 = cutPosition Γ r y.1 then
      (if toLex (y.2.1, (y.2.2.2 : ℕ)) < toLex (x.2.1, (x.2.2.2 : ℕ)) then 3 else 0)
      else (cutPosition Γ r y.1 + 3 - cutPosition Γ r x.1) % 3 := by
  obtain ⟨dx, cx, tx, ix⟩ := x
  obtain ⟨dy, cy, ty, iy⟩ := y
  dsimp only at hv
  have hx : Γ.vert dx = Γ.vert (r (Γ.vert dx)) := (hr _).symm
  have hy : Γ.vert dy = Γ.vert (r (Γ.vert dx)) := hv.trans hx
  simp only [legsPassed, cutPosition, hv]
  generalize r (Γ.vert dx) = a at hx hy ⊢
  rcases hΓ.eq_or_eq_or_eq_of_vert_eq hx with rfl | rfl | rfl <;>
    rcases hΓ.eq_or_eq_or_eq_of_vert_eq hy with rfl | rfl | rfl <;>
    simp [hΓ.rot_ne, hΓ.rot_rot_ne, (hΓ.rot_ne _).symm, (hΓ.rot_rot_ne _).symm, hΓ.rot_rot_rot]

/-- Between two points counterclockwise, in one sheet, in terms of the keys. -/
theorem arcPosition_lt_iff_hexagonKey (hΓ : Γ.IsTrivalent) (hr : ∀ v, Γ.vert (r v) = v)
    {x w z : Γ.SidePoint mid corner} (hw : Γ.vert w.1 = Γ.vert x.1)
    (hz : Γ.vert z.1 = Γ.vert x.1) (sw : w.2.2.1 = x.2.2.1) (sz : z.2.2.1 = x.2.2.1)
    (nx : z ≠ x) (nw : z ≠ w) (hne : w ≠ x) :
    arcPosition x z < arcPosition x w ↔
      if hexagonKey Γ r x < hexagonKey Γ r w then
        hexagonKey Γ r x < hexagonKey Γ r z ∧ hexagonKey Γ r z < hexagonKey Γ r w
      else hexagonKey Γ r x < hexagonKey Γ r z ∨ hexagonKey Γ r z < hexagonKey Γ r w := by
  simp only [arcPosition, legsPassed_eq_cutPosition hΓ hr hz,
    legsPassed_eq_cutPosition hΓ hr hw, hexagonKey]
  have dz' := fun h => cutPosition_injective hΓ hr hz h
  have dw' := fun h => cutPosition_injective hΓ hr hw h
  have dzw := fun h => cutPosition_injective hΓ hr (hw.trans hz.symm) h
  obtain ⟨dx, cx, tx, ix⟩ := x
  obtain ⟨dw, cw, tw, iw⟩ := w
  obtain ⟨dz, cz, tz, iz⟩ := z
  dsimp only at hw hz sw sz dz' dw' dzw
  subst sw sz
  have l₁ := cutPosition_lt Γ r dx
  have l₂ := cutPosition_lt Γ r dw
  have l₃ := cutPosition_lt Γ r dz
  by_cases e₁ : dx = dz <;> by_cases e₂ : dx = dw <;> by_cases e₃ : dz = dw <;>
    (try subst e₁) <;> (try subst e₂) <;> (try subst e₃) <;> (try contradiction)
  all_goals
    try have := mt dz' e₁
    try have := mt dw' e₂
    try have := mt dzw e₃
    cases cx <;> cases cw <;> cases cz <;> grind [Prod.Lex.toLex_lt_toLex, Bool.lt_iff]

/-- Two chords of one sheet of which neither separates the ends of the other have crossing
number zero. -/
theorem crossingNumber_eq_zero_of_arc (hΓ : Γ.IsTrivalent) (hr : ∀ v, Γ.vert (r v) = v)
    {x x' z z' : Γ.SidePoint mid corner} (hx' : Γ.vert x'.1 = Γ.vert x.1)
    (hz : Γ.vert z.1 = Γ.vert x.1) (hz' : Γ.vert z'.1 = Γ.vert x.1) (sx : x'.2.2.1 = x.2.2.1)
    (sz : z.2.2.1 = x.2.2.1) (sz' : z'.2.2.1 = x.2.2.1) (hxx : x' ≠ x) (nz : z ≠ x ∧ z ≠ x')
    (nz' : z' ≠ x ∧ z' ≠ x')
    (h : arcPosition x z < arcPosition x x' ↔ arcPosition x z' < arcPosition x x') :
    crossingNumber (hexagonKey Γ r x) (hexagonKey Γ r x') (hexagonKey Γ r z) (hexagonKey Γ r z')
      = 0 := by
  have ne : ∀ {u v : Γ.SidePoint mid corner}, Γ.vert v.1 = Γ.vert u.1 → v.2.2.1 = u.2.2.1 →
      u ≠ v → hexagonKey Γ r u ≠ hexagonKey Γ r v :=
    fun hv hs hn e => hn (hexagonKey_injective hΓ hr hv hs e)
  have z₁ := ne hz.symm sz.symm nz.1
  have z₂ := ne (hx'.trans hz.symm) (sx.trans sz.symm) nz.2
  have z₁' := ne hz'.symm sz'.symm nz'.1
  have z₂' := ne (hx'.trans hz'.symm) (sx.trans sz'.symm) nz'.2
  rw [arcPosition_lt_iff_hexagonKey hΓ hr hx' hz sx sz nz.1 nz.2 hxx,
    arcPosition_lt_iff_hexagonKey hΓ hr hx' hz' sx sz' nz'.1 nz'.2 hxx] at h
  refine crossingNumber_eq_zero_of_between ⟨z₁, z₂⟩ ⟨z₁', z₂'⟩ ?_
  rcases lt_or_gt_of_ne (ne hx' sx hxx.symm) with hlt | hlt
  · simpa [hlt, hlt.le] using h
  · rw [if_neg hlt.not_gt, if_neg hlt.not_gt, ← not_iff_not] at h
    simp only [not_or, not_lt] at h
    rw [min_eq_right hlt.le, max_eq_left hlt.le]
    exact ⟨fun ⟨p, q⟩ => ((fun ⟨p', q'⟩ => ⟨q'.lt_of_ne z₂'.symm, p'.lt_of_ne z₁'⟩)
        (h.1 ⟨q.le, p.le⟩)),
      fun ⟨p, q⟩ => ((fun ⟨p', q'⟩ => ⟨q'.lt_of_ne z₂.symm, p'.lt_of_ne z₁⟩)
        (h.2 ⟨q.le, p.le⟩))⟩

variable {P : Type*} (L : PlaquetteCurves Γ P)

/-- The four terms of the kernel from two different chords cancel. -/
theorem chordKernel_chord (hr : ∀ v, Γ.vert (r v) = v) {a b : Γ.SidePoint L.mid L.corner}
    (hv : Γ.vert b.1 = Γ.vert a.1) (h : b ≠ a) (h' : b ≠ L.chord a) :
    chordKernel Γ r a b - chordKernel Γ r (L.chord a) b - chordKernel Γ r a (L.chord b) +
      chordKernel Γ r (L.chord a) (L.chord b) = 0 := by
  simp only [chordKernel, L.chord_sheet]
  by_cases hs : b.2.2.1 = a.2.2.1
  · have nb : L.chord b ≠ a := fun e => h' (by rw [← e, L.chord_chord])
    have nb' : L.chord b ≠ L.chord a := fun e => h (L.chord.injective e)
    have hc : L.chord b ≠ a ∧ L.chord b ≠ L.chord a := ⟨nb, nb'⟩
    have hiff : arcPosition a b < arcPosition a (L.chord a) ↔
        arcPosition a (L.chord b) < arcPosition a (L.chord a) :=
      ⟨L.noncrossing a b hv hs h, fun e => by
        have := L.noncrossing a (L.chord b) ((L.chord_vert b).trans hv)
          ((L.chord_sheet b).trans hs) nb e
        rwa [L.chord_chord] at this⟩
    have h₀ := crossingNumber_eq_zero_of_arc L.trivalent hr (L.chord_vert a) hv
      ((L.chord_vert b).trans hv) (L.chord_sheet a) hs ((L.chord_sheet b).trans hs) (L.chord_ne a)
      ⟨h, h'⟩ hc hiff
    have flip : ∀ p q : Γ.SidePoint L.mid L.corner, Γ.vert q.1 = Γ.vert p.1 →
        q.2.2.1 = p.2.2.1 → p ≠ q →
        before (hexagonKey Γ r p) (hexagonKey Γ r q) =
          1 - before (hexagonKey Γ r q) (hexagonKey Γ r p) := by
      intro p q hv' hs' hne
      have hk := fun e => hne (hexagonKey_injective L.trivalent hr hv' hs' e)
      unfold before
      rcases lt_or_gt_of_ne hk with hlt | hlt <;> simp [hlt, hlt.not_gt]
    simp only [crossingNumber] at h₀
    rw [hs]
    cases ha : a.2.2.1
    · simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    · have f₁ := flip a b hv hs h.symm
      have f₂ := flip (L.chord a) b (hv.trans (L.chord_vert a).symm)
        (hs.trans (L.chord_sheet a).symm) h'.symm
      have f₃ := flip a (L.chord b) ((L.chord_vert b).trans hv) ((L.chord_sheet b).trans hs)
        nb.symm
      have f₄ := flip (L.chord a) (L.chord b)
        (((L.chord_vert b).trans hv).trans (L.chord_vert a).symm)
        (((L.chord_sheet b).trans hs).trans (L.chord_sheet a).symm) nb'.symm
      simp only [↓reduceIte]
      omega
  · cases ha : a.2.2.1 <;> cases hb : b.2.2.1 <;> simp [ha, hb] at hs ⊢

/-- The four terms of the kernel from a chord and itself give minus one. -/
theorem chordKernel_self (hr : ∀ v, Γ.vert (r v) = v) (a : Γ.SidePoint L.mid L.corner) :
    chordKernel Γ r a a - chordKernel Γ r (L.chord a) a - chordKernel Γ r a (L.chord a) +
      chordKernel Γ r (L.chord a) (L.chord a) = -1 := by
  have hk : hexagonKey Γ r a ≠ hexagonKey Γ r (L.chord a) := fun e =>
    L.chord_ne a (hexagonKey_injective L.trivalent hr (L.chord_vert a) (L.chord_sheet a) e).symm
  simp only [chordKernel, L.chord_sheet]
  rcases lt_or_gt_of_ne hk with hlt | hlt <;> cases a.2.2.1 <;>
    simp [before, hlt, hlt.not_gt]

/-- Against two fluxes that change sign along the chords, twice the sum of the kernel over the
pairs of points at one vertex is minus the sum of the products of the fluxes. -/
theorem two_mul_sum_chordKernel [DecidableEq V] (hr : ∀ v, Γ.vert (r v) = v)
    (u w : Γ.SidePoint L.mid L.corner → ℤ) (hu : ∀ x, u (L.chord x) = -u x)
    (hw : ∀ x, w (L.chord x) = -w x) :
    2 * ∑ a, ∑ b : Γ.SidePoint L.mid L.corner,
        (if Γ.vert b.1 = Γ.vert a.1 then chordKernel Γ r a b * (u a * w b) else 0) =
      -∑ a, u a * w a := by
  set S := ∑ a, ∑ b : Γ.SidePoint L.mid L.corner,
    (if Γ.vert b.1 = Γ.vert a.1 then chordKernel Γ r a b * (u a * w b) else 0) with hS
  let K : Γ.SidePoint L.mid L.corner → Γ.SidePoint L.mid L.corner → ℤ := fun a b =>
    if Γ.vert b.1 = Γ.vert a.1 then chordKernel Γ r a b * (u a * w b) else 0
  have e₁ : ∑ a, ∑ b, K (L.chord a) b = S := Fintype.sum_equiv L.chord _ _ fun _ => rfl
  have e₂ : ∀ a, ∑ b, K a (L.chord b) = ∑ b, K a b :=
    fun a => Fintype.sum_equiv L.chord _ _ fun _ => rfl
  have e₄ : ∑ a, ∑ b, (K a b + K (L.chord a) b + K a (L.chord b) +
      K (L.chord a) (L.chord b)) = 4 * S := by
    simp only [Finset.sum_add_distrib, e₂, e₁]
    simp only [K, ← hS]
    ring
  have e₅ : ∀ a, ∑ b, (K a b + K (L.chord a) b + K a (L.chord b) +
      K (L.chord a) (L.chord b)) = -(2 * (u a * w a)) := by
    intro a
    rw [← Finset.sum_subset (Finset.subset_univ {a, L.chord a}),
      Finset.sum_pair (L.chord_ne a).symm]
    · have h₁ := chordKernel_self L hr a
      simp only [K, L.chord_chord, L.chord_vert, hu, hw, ↓reduceIte]
      linear_combination (2 * (u a * w a)) * h₁
    · intro b _ hb
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
      simp only [K, L.chord_vert, hu, hw]
      by_cases hv : Γ.vert b.1 = Γ.vert a.1
      · simp only [hv, ↓reduceIte]
        linear_combination (u a * w b) * chordKernel_chord L hr hv hb.1 hb.2
      · simp [hv]
  rw [Finset.sum_congr rfl fun a _ => e₅ a, Finset.sum_neg_distrib, ← Finset.mul_sum] at e₄
  omega

end LatticeConjectures
