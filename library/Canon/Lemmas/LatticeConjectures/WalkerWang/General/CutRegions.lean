/-
One region for each chord and one for each hexagon.
-/
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.CutArc
import Canon.Lemmas.CombinatorialMap.EdgeWord
import Mathlib.Order.Circular

/-!
# The inner regions of the chords

Choose a gap in every hexagon. Of the two ends of a chord exactly one has the chosen gap outside
the chord; the region just after this end is the inner region of the chord. Distinct chords have
distinct inner regions, and none of them is the region of a chosen gap.

## Main definitions

* `LatticeConjectures.IsInnerEnd`: the end after which the inner region of a chord begins.
* `LatticeConjectures.regionGap`: a gap for each chosen gap and each inner end.

## Main results

* `LatticeConjectures.isInside_iff_cyclic`: being inside a chord as a cyclic order of positions.
* `LatticeConjectures.isInnerEnd_chord_iff`: one inner end for each chord.
* `LatticeConjectures.regionGap_injective`: these gaps are in distinct regions.
-/

namespace LatticeConjectures

open CombinatorialMapB

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} (L : PlaquetteCurves Γ P)

/-- Three values follow each other in the circular order that `LT.toSBtw` makes of an order. -/
abbrev CyclicOrdered {α : Type*} [LT α] (a b c : α) : Prop :=
  @SBtw.sbtw α (LT.toSBtw α) a b c

/-- The position of a place on a side of a hexagon, from the middle of the edge of `r`: the gaps
have the even numbers on their side and the points the odd ones. -/
def placeKey (Γ : CombinatorialMapB D V E F) (r d : D) (c : Bool) (n : ℕ) : ℕ ×ₗ (Bool ×ₗ ℕ) :=
  toLex (if d = r then 0 else if Γ.rot r = d then 1 else 2, toLex (c, n))

/-- The position of a point from the middle of the edge of `r`. -/
def pointKey (r : D) (x : Γ.SidePoint L.mid L.corner) : ℕ ×ₗ (Bool ×ₗ ℕ) :=
  placeKey Γ r x.1 x.2.1 (2 * x.2.2.2 + 1)

/-- The position of a gap from the middle of the edge of `r`. -/
def gapKey (r : D) (g : L.Gap) : ℕ ×ₗ (Bool ×ₗ ℕ) :=
  placeKey Γ r g.1 g.2.1 (2 * g.2.2.2)

/-- A gap is inside a chord when it follows the start and precedes the end, cyclically. -/
theorem isInside_iff_cyclic (r : D) (x : Γ.SidePoint L.mid L.corner) (g : L.Gap)
    (hx : Γ.vert x.1 = Γ.vert r) (hg : Γ.vert g.1 = Γ.vert x.1) (ht : g.2.2.1 = x.2.2.1) :
    IsInside L x g ↔
      CyclicOrdered (pointKey L r x) (gapKey L r g) (pointKey L r (L.chord x)) := by
  have hΓ := L.trivalent
  have hy : Γ.vert (L.chord x).1 = Γ.vert r := (L.chord_vert x).trans hx
  have hyt := L.chord_sheet x
  have hne := L.chord_ne x
  unfold IsInside
  simp only [hg, ht, true_and]
  revert hy hyt hne
  generalize L.chord x = y
  intro hy hyt hne
  obtain ⟨dx, cx, tx, ix⟩ := x
  obtain ⟨dy, cy, ty, iy⟩ := y
  obtain ⟨dg, cg, tg, ig⟩ := g
  dsimp only at hx hy hg hyt ht
  subst ht
  subst hyt
  have hxy : dx = dy → cx = cy → (ix : ℕ) = iy → False := by
    intro e₁ e₂ e₃
    subst e₁ e₂
    exact hne (by rw [Fin.ext e₃])
  rw [← not_lt]
  unfold gapArc arcPosition legsPassed CyclicOrdered SBtw.sbtw LT.toSBtw pointKey gapKey placeKey
  dsimp only
  simp only [Prod.Lex.toLex_lt_toLex, Bool.lt_iff]
  clear hne
  generalize (ix : ℕ) = a, (iy : ℕ) = b, (ig : ℕ) = e at hxy ⊢
  have h1 := hΓ.rot_ne r
  have h2 := hΓ.rot_rot_ne r
  have h3 := hΓ.rot_rot_ne_rot r
  rcases hΓ.eq_or_eq_or_eq_of_vert_eq hx with e1 | e1 | e1 <;>
    rcases hΓ.eq_or_eq_or_eq_of_vert_eq hy with e2 | e2 | e2 <;>
    rcases hΓ.eq_or_eq_or_eq_of_vert_eq (hg.trans hx) with e3 | e3 | e3 <;>
    subst e1 e2 e3 <;> cases cx <;> cases cy <;> cases cg <;>
    simp [h1, h2, h3, Ne.symm h1, Ne.symm h2, Ne.symm h3, hΓ.rot_rot_rot] at hxy ⊢ <;>
    grind

/-- The places of a hexagon are told apart by their positions. -/
theorem eq_of_placeKey_eq (hΓ : Γ.IsTrivalent) {r d d' : D} {c c' : Bool} {n n' : ℕ}
    (hd : Γ.vert d = Γ.vert r) (hd' : Γ.vert d' = Γ.vert r)
    (h : placeKey Γ r d c n = placeKey Γ r d' c' n') : d = d' ∧ c = c' ∧ n = n' := by
  simp only [placeKey, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
  obtain ⟨hl, hc, hn⟩ := h
  refine ⟨?_, hc, hn⟩
  have h1 := hΓ.rot_ne r
  have h2 := hΓ.rot_rot_ne r
  have h3 := hΓ.rot_rot_ne_rot r
  rcases hΓ.eq_or_eq_or_eq_of_vert_eq hd with e | e | e <;>
    rcases hΓ.eq_or_eq_or_eq_of_vert_eq hd' with e' | e' | e' <;> subst e e' <;>
    simp [h1, h2, Ne.symm h3] at hl ⊢

/-- Points of one hexagon with one position are equal. -/
theorem eq_of_pointKey_eq {r : D} {z w : Γ.SidePoint L.mid L.corner} (hz : Γ.vert z.1 = Γ.vert r)
    (hw : Γ.vert w.1 = Γ.vert r) (ht : z.2.2.1 = w.2.2.1)
    (h : pointKey L r z = pointKey L r w) : z = w := by
  obtain ⟨h1, h2, h3⟩ := eq_of_placeKey_eq L.trivalent hz hw h
  refine eq_of_arcPosition_eq L (x := z) rfl (hw.trans hz.symm) ht ?_
  have h4 : (z.2.2.2 : ℕ) = w.2.2.2 := by omega
  simp only [arcPosition, legsPassed, ← h1, ← h2, ← h4]

omit [DecidableEq D] [Fintype D] in
/-- An odd number is on the same side of an even number and of its odd successor. -/
theorem lex_lt_even_iff {s s' : ℕ} {c c' : Bool} {i i' : ℕ}
    (h : ¬(s = s' ∧ c = c' ∧ i = i')) :
    ((toLex (s', toLex (c', 2 * i' + 1)) : ℕ ×ₗ (Bool ×ₗ ℕ)) < toLex (s, toLex (c, 2 * i)) ↔
        (toLex (s', toLex (c', 2 * i' + 1)) : ℕ ×ₗ (Bool ×ₗ ℕ)) < toLex (s, toLex (c, 2 * i + 1))) ∧
      ((toLex (s, toLex (c, 2 * i)) : ℕ ×ₗ (Bool ×ₗ ℕ)) < toLex (s', toLex (c', 2 * i' + 1)) ↔
        (toLex (s, toLex (c, 2 * i + 1)) : ℕ ×ₗ (Bool ×ₗ ℕ)) <
          toLex (s', toLex (c', 2 * i' + 1))) := by
  simp only [key_lt_iff]
  cases c <;> cases c' <;> simp at h ⊢ <;> omega

/-- Another point before the end of a chord follows its start and precedes its end, cyclically. -/
theorem cyclic_of_isInside_gapAfter {r : D} {x z : Γ.SidePoint L.mid L.corner}
    (hr : Γ.vert x.1 = Γ.vert r) (hzx : z ≠ x) (h : IsInside L x (gapAfter L z)) :
    CyclicOrdered (pointKey L r x) (pointKey L r z) (pointKey L r (L.chord x)) := by
  obtain ⟨hv, ht, hz⟩ := (isInside_gapAfter L x z).1 h
  have hbef : IsInside L x (gapBefore L z) :=
    (isInside_gapBefore L x z).2 ⟨hv, ht, hzx, (hz.resolve_left hzx).le⟩
  have hzy : z ≠ L.chord x := fun e => (hz.resolve_left hzx).ne (by rw [e])
  rw [isInside_iff_cyclic L r x _ hr hv ht] at hbef
  have hside : ∀ w : Γ.SidePoint L.mid L.corner, Γ.vert w.1 = Γ.vert r → w.2.2.1 = z.2.2.1 →
      z ≠ w → (pointKey L r w < gapKey L r (gapBefore L z) ↔ pointKey L r w < pointKey L r z) ∧
        (gapKey L r (gapBefore L z) < pointKey L r w ↔ pointKey L r z < pointKey L r w) := by
    intro w hw hwt hne
    refine lex_lt_even_iff fun e => hne (eq_of_pointKey_eq L (hv.trans hr) hw hwt.symm ?_)
    unfold pointKey placeKey
    have e1 : (if z.1 = r then 0 else if Γ.rot r = z.1 then 1 else 2 : ℕ) =
        if w.1 = r then 0 else if Γ.rot r = w.1 then 1 else 2 := e.1
    have e2 : z.2.1 = w.2.1 := e.2.1
    have e3 : (z.2.2.2 : ℕ) = w.2.2.2 := e.2.2
    simp only [e1, e2, e3]
  have hx' := hside x hr ht.symm hzx
  have hy' := hside _ ((L.chord_vert x).trans hr) ((L.chord_sheet x).trans ht.symm) hzy
  unfold CyclicOrdered SBtw.sbtw LT.toSBtw at hbef ⊢
  simp only [hx'.1, hy'.2] at hbef
  exact hbef

variable (base : V → Bool → L.Gap) (hbase : ∀ v t, Γ.vert (base v t).1 = v ∧ (base v t).2.2.1 = t)

/-- The end of a chord after which its inner region begins: the chosen gap is outside. -/
def IsInnerEnd (x : Γ.SidePoint L.mid L.corner) : Prop :=
  ¬ IsInside L x (base (Γ.vert x.1) x.2.2.1)

/-- The chosen gap of each hexagon and the gap after each inner end. -/
def regionGap : (V × Bool) ⊕ {x // IsInnerEnd L base x} → L.Gap :=
  Sum.elim (fun k => base k.1 k.2) fun x => gapAfter L x.1

include hbase

/-- Exactly one end of a chord is inner. -/
theorem isInnerEnd_chord_iff (x : Γ.SidePoint L.mid L.corner) :
    IsInnerEnd L base (L.chord x) ↔ ¬ IsInnerEnd L base x := by
  obtain ⟨hv, ht⟩ := hbase (Γ.vert x.1) x.2.2.1
  unfold IsInnerEnd
  rw [L.chord_vert, L.chord_sheet, isInside_iff_cyclic L x.1 x _ rfl hv ht,
    isInside_iff_cyclic L x.1 (L.chord x) _ (L.chord_vert x) (hv.trans (L.chord_vert x).symm)
      (ht.trans (L.chord_sheet x).symm), L.chord_chord, not_not]
  have hxy : pointKey L x.1 x ≠ pointKey L x.1 (L.chord x) := fun h => by
    obtain ⟨h1, h2, h3⟩ := eq_of_placeKey_eq L.trivalent rfl (L.chord_vert x) h
    refine L.chord_ne x (eq_of_arcPosition_eq L (x := x) (L.chord_vert x) rfl (L.chord_sheet x) ?_)
    have h4 : (x.2.2.2 : ℕ) = (L.chord x).2.2.2 := by omega
    simp only [arcPosition, legsPassed, ← h1, ← h2, ← h4]
  have hg : ∀ z : Γ.SidePoint L.mid L.corner, Γ.vert z.1 = Γ.vert x.1 →
      pointKey L x.1 z ≠ gapKey L x.1 (base (Γ.vert x.1) x.2.2.1) := fun z hz h => by
    obtain ⟨-, -, h3⟩ := eq_of_placeKey_eq L.trivalent hz hv h
    omega
  have hgx := hg x rfl
  have hgy := hg (L.chord x) (L.chord_vert x)
  revert hxy hgx hgy
  unfold CyclicOrdered SBtw.sbtw LT.toSBtw
  generalize pointKey L x.1 x = a, pointKey L x.1 (L.chord x) = b,
    gapKey L x.1 (base (Γ.vert x.1) x.2.2.1) = c
  intro hab hac hbc
  rcases lt_or_gt_of_ne hab with h | h <;> rcases lt_or_gt_of_ne hac with h' | h' <;>
    rcases lt_or_gt_of_ne hbc with h'' | h'' <;>
    simp [h, h', h'', h.not_gt, h'.not_gt, h''.not_gt]

/-- Points that differ have different inner regions, and none of them is a chosen one. -/
theorem regionGap_injective :
    Function.Injective fun k => (Quotient.mk (Equiv.Perm.SameCycle.setoid (cutTurn L))
      (regionGap L base k)) := by
  have hins : ∀ {g g' : L.Gap}, (Quotient.mk (Equiv.Perm.SameCycle.setoid (cutTurn L)) g) =
      Quotient.mk _ g' → ∀ x, (IsInside L x g ↔ IsInside L x g') := fun h x =>
    iff_of_eq (apply_eq_of_sameCycle (g := fun a => IsInside L x a)
      (fun a => propext (isInside_cutTurn L x a)) (Quotient.exact h))
  have hhex : ∀ {g g' : L.Gap}, (Quotient.mk (Equiv.Perm.SameCycle.setoid (cutTurn L)) g) =
      Quotient.mk _ g' → Γ.vert g.1 = Γ.vert g'.1 ∧ g.2.2.1 = g'.2.2.1 := fun h =>
    ⟨apply_eq_of_sameCycle (g := fun a : L.Gap => Γ.vert a.1) (vert_cutTurn L) (Quotient.exact h),
      apply_eq_of_sameCycle (g := fun a : L.Gap => a.2.2.1) (sheet_cutTurn L) (Quotient.exact h)⟩
  have hself : ∀ x, IsInside L x (gapAfter L x) := fun x =>
    (isInside_gapAfter L x x).2 ⟨rfl, rfl, Or.inl rfl⟩
  have hmix : ∀ (k : V × Bool) (x : {x // IsInnerEnd L base x}),
      (Quotient.mk (Equiv.Perm.SameCycle.setoid (cutTurn L)) (base k.1 k.2)) ≠
        Quotient.mk _ (gapAfter L x.1) := fun k x h => by
    obtain ⟨h1, h2⟩ := hhex h
    rw [(hbase k.1 k.2).1] at h1
    rw [(hbase k.1 k.2).2] at h2
    refine x.2 ?_
    have h3 := (hins h x.1).2 (hself x.1)
    rw [h1, h2] at h3
    exact h3
  rintro (⟨v, t⟩ | ⟨x, hx⟩) (⟨v', t'⟩ | ⟨x', hx'⟩) h <;>
    simp only [regionGap, Sum.elim_inl, Sum.elim_inr] at h
  · obtain ⟨h1, h2⟩ := hhex h
    simp only [hbase] at h1 h2
    rw [h1, h2]
  · exact absurd h (hmix (v, t) ⟨x', hx'⟩)
  · exact absurd h.symm (hmix (v', t') ⟨x, hx⟩)
  · by_contra hne
    have hxx : x' ≠ x := fun e => hne (by subst e; rfl)
    obtain ⟨hv, hst⟩ := hhex h
    change Γ.vert x.1 = Γ.vert x'.1 at hv
    change x.2.2.1 = x'.2.2.1 at hst
    have h1 : IsInside L x (gapAfter L x') := (hins h x).1 (hself x)
    have h2 : IsInside L x' (gapAfter L x) := (hins h.symm x').1 (hself x')
    have hpos := ((isInside_gapAfter L x x').1 h1).2.2.resolve_left hxx
    have hy' : IsInside L x (gapAfter L (L.chord x')) :=
      (isInside_gapAfter L x _).2 ⟨(L.chord_vert x').trans hv.symm,
        (L.chord_sheet x').trans hst.symm,
        Or.inr (L.noncrossing x x' hv.symm hst.symm hxx hpos)⟩
    have hy'x : L.chord x' ≠ x := fun e => by
      refine absurd hx ?_
      rw [← e, isInnerEnd_chord_iff L base hbase]
      exact not_not.2 hx'
    have a1 := cyclic_of_isInside_gapAfter L (r := x.1) rfl hxx h1
    have a2 := cyclic_of_isInside_gapAfter L (r := x.1) hv.symm (Ne.symm hxx) h2
    have a3 := cyclic_of_isInside_gapAfter L (r := x.1) rfl hy'x hy'
    obtain ⟨hb, hbt⟩ := hbase (Γ.vert x.1) x.2.2.1
    unfold IsInnerEnd at hx hx'
    rw [← hv, ← hst, isInside_iff_cyclic L x.1 x' _ hv.symm (hb.trans hv) (hbt.trans hst)] at hx'
    rw [isInside_iff_cyclic L x.1 x _ rfl hb hbt] at hx
    have hg : ∀ z : Γ.SidePoint L.mid L.corner, Γ.vert z.1 = Γ.vert x.1 →
        pointKey L x.1 z ≠ gapKey L x.1 (base (Γ.vert x.1) x.2.2.1) := fun z hz e => by
      obtain ⟨-, -, h3⟩ := eq_of_placeKey_eq L.trivalent hz hb e
      omega
    have g1 := hg x rfl
    have g2 := hg _ (L.chord_vert x)
    have g3 := hg x' hv.symm
    have g4 := hg _ ((L.chord_vert x').trans hv.symm)
    revert a1 a2 a3 hx hx' g1 g2 g3 g4
    unfold CyclicOrdered SBtw.sbtw LT.toSBtw
    generalize pointKey L x.1 x = a, pointKey L x.1 (L.chord x) = b,
      pointKey L x.1 x' = a', pointKey L x.1 (L.chord x') = b',
      gapKey L x.1 (base (Γ.vert x.1) x.2.2.1) = g
    intros
    grind

end LatticeConjectures
