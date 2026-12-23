/-
Plaquette curves with one more curve.
-/
import Canon.Lemmas.LatticeConjectures.Modular.LoopVisits
import Canon.Lemmas.LatticeConjectures.PlaquetteCurves.OfSystem
import Canon.Lemmas.FurtherTheorems.WalkerWang.GapLoop
import Canon.Lemmas.FurtherTheorems.WalkerWang.OrderedSystem
import Canon.Lemmas.FurtherNotions.WalkerWangBoundary.CutRegions

/-!
# Adding a curve

A closed path across the gaps between plaquette curves can be added to them as a further curve.

## Main definitions

* `FurtherTheorems.WalkerWang.GapLoop.system`: the curves together with the path.

## Main results

* `FurtherTheorems.WalkerWang.exists_isInside`: a chord separates different regions of a hexagon.
-/

open CombinatorialMapB Equiv Function LatticeConjectures LatticeConjectures.PlaquetteCurves

namespace FurtherTheorems.WalkerWang

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} {L : PlaquetteCurves Γ P}

/-- Different regions of a hexagon are on different sides of some chord. -/
theorem exists_isInside {g h : L.Gap} (hv : Γ.vert h.1 = Γ.vert g.1) (ht : h.2.2.1 = g.2.2.1)
    (hgh : ¬ (cutTurn L).SameCycle g h) : ∃ x, IsInside L x g ∧ ¬ IsInside L x h := by
  classical
  have : Finite V := Finite.of_surjective Γ.vert Γ.vert_surjective
  let base : V → Bool → L.Gap := fun v t =>
    if v = Γ.vert h.1 ∧ t = h.2.2.1 then h else ⟨surjInv Γ.vert_surjective v, false, t, 0⟩
  have hbase : ∀ v t, Γ.vert (base v t).1 = v ∧ (base v t).2.2.1 = t := fun v t => by
    by_cases h' : v = Γ.vert h.1 ∧ t = h.2.2.1
    · rw [show base v t = h from if_pos h']
      exact ⟨h'.1.symm, h'.2.symm⟩
    · rw [show base v t = ⟨surjInv Γ.vert_surjective v, false, t, 0⟩ from if_neg h']
      exact ⟨surjInv_eq Γ.vert_surjective v, rfl⟩
  obtain ⟨k, hk⟩ := (FurtherNotions.WalkerWang.bijective_regionGap L base hbase).2 (Quotient.mk _ g)
  replace hk : (cutTurn L).SameCycle (regionGap L base k) g := Quotient.exact hk
  have hkv := apply_eq_of_sameCycle (g := fun a : L.Gap => Γ.vert a.1) (vert_cutTurn L) hk
  have hkt := apply_eq_of_sameCycle (g := fun a : L.Gap => a.2.2.1) (sheet_cutTurn L) hk
  obtain ⟨v, t⟩ | ⟨x, hx⟩ := k
  · change Γ.vert (base v t).1 = _ at hkv
    change (base v t).2.2.1 = _ at hkt
    rw [(hbase v t).1] at hkv
    rw [(hbase v t).2] at hkt
    refine absurd hk.symm ?_
    rw [show regionGap L base (Sum.inl (v, t)) = h from
      if_pos ⟨hkv.trans hv.symm, hkt.trans ht.symm⟩]
    exact hgh
  · refine ⟨x, (apply_eq_of_sameCycle (g := IsInside L x)
      (fun a => propext (isInside_cutTurn L x a)) hk).mp
        ((isInside_gapAfter L x x).2 ⟨rfl, rfl, Or.inl rfl⟩), ?_⟩
    rwa [IsInnerEnd, show base (Γ.vert x.1) x.2.2.1 = h from
      if_pos ⟨hkv.trans hv.symm, hkt.trans ht.symm⟩] at hx

section Order

variable {α : Type*} [LinearOrder α] {a a' b b' x x' : α}

/-- A chord with both ends of another one on one side does not separate them. -/
theorem cyclicOrdered_of_iff (h : CyclicOrdered x a x' ↔ CyclicOrdered x a' x') (hx : a' ≠ x')
    (ha : CyclicOrdered a x a') : CyclicOrdered a x' a' := by
  unfold CyclicOrdered SBtw.sbtw LT.toSBtw at *
  grind

/-- Chords on different sides of a third one do not cross. -/
theorem cyclicOrdered_of_separated (ha : CyclicOrdered x a x') (ha' : CyclicOrdered x a' x')
    (hb : ¬ CyclicOrdered x b x') (hb' : ¬ CyclicOrdered x b' x') (h : CyclicOrdered a b a') :
    CyclicOrdered a b' a' := by
  unfold CyclicOrdered SBtw.sbtw LT.toSBtw at *
  grind

end Order

/-- The way round a hexagon from a place to others, as a cyclic order. -/
theorem arc_lt_arc_iff (hΓ : Γ.IsTrivalent) {Y : Type*} {side : Y → D × Bool × Bool}
    {number : Y → ℕ} {y z w : Y} (hz : Γ.vert (side z).1 = Γ.vert (side y).1)
    (hw : Γ.vert (side w).1 = Γ.vert (side y).1)
    (hzy : ¬ ((side z).1 = (side y).1 ∧ (side z).2.1 = (side y).2.1 ∧ number z = number y))
    (hwy : ¬ ((side w).1 = (side y).1 ∧ (side w).2.1 = (side y).2.1 ∧ number w = number y)) :
    arc Γ side (fun y => (number y : ℤ)) y z < arc Γ side (fun y => (number y : ℤ)) y w ↔
      CyclicOrdered (placeKey Γ (side y).1 (side y).1 (side y).2.1 (number y))
        (placeKey Γ (side y).1 (side z).1 (side z).2.1 (number z))
        (placeKey Γ (side y).1 (side w).1 (side w).2.1 (number w)) := by
  suffices ∀ (a b c : D × Bool × Bool) (k l m : ℕ), Γ.vert b.1 = Γ.vert a.1 →
      Γ.vert c.1 = Γ.vert a.1 → ¬ (b.1 = a.1 ∧ b.2.1 = a.2.1 ∧ l = k) →
      ¬ (c.1 = a.1 ∧ c.2.1 = a.2.1 ∧ m = k) →
      (arc Γ Prod.fst Prod.snd (a, (k : ℤ)) (b, (l : ℤ)) <
          arc Γ Prod.fst Prod.snd (a, (k : ℤ)) (c, (m : ℤ)) ↔
        CyclicOrdered (placeKey Γ a.1 a.1 a.2.1 k) (placeKey Γ a.1 b.1 b.2.1 l)
          (placeKey Γ a.1 c.1 c.2.1 m)) from
    this _ _ _ _ _ _ hz hw hzy hwy
  rintro ⟨dy, cy, ty⟩ ⟨dz, cz, tz⟩ ⟨dw, cw, tw⟩ ny nz nw hz hw hzy hwy
  unfold arc CyclicOrdered SBtw.sbtw LT.toSBtw placeKey
  dsimp only at *
  simp only [Prod.Lex.toLex_lt_toLex, Bool.lt_iff]
  have h1 := hΓ.rot_ne dy
  have h2 := hΓ.rot_rot_ne dy
  have h3 := hΓ.rot_rot_ne_rot dy
  rcases hΓ.eq_or_eq_or_eq_of_vert_eq hz with e1 | e1 | e1 <;>
    rcases hΓ.eq_or_eq_or_eq_of_vert_eq hw with e2 | e2 | e2 <;>
    subst e1 e2 <;> cases cy <;> cases cz <;> cases cw <;>
    simp [h1, h2, Ne.symm h1, Ne.symm h2, Ne.symm h3] at hzy hwy ⊢ <;>
    grind

namespace GapLoop

variable {n : ℕ} (c : GapLoop L n)

/-- A gap that the path crosses, seen from the region that it leaves or enters. -/
def place (k : Fin (n + 1) × Bool) : L.Gap :=
  if k.2 then L.joinGap (c.gap k.1) else c.gap k.1

/-- The path crosses no gap twice. -/
theorem place_injective : Injective c.place := by
  have h : ∀ i j, c.gap i ≠ L.joinGap (c.gap j) := fun i j h => by
    have h' := c.sameCycle j
    rw [← h] at h'
    exact c.ne j (c.eq_of_sameCycle h' ▸ h)
  rintro ⟨i, _ | _⟩ ⟨j, _ | _⟩ hij
  · exact congrArg (·, false) (c.eq_of_sameCycle (by
      rw [show c.gap i = c.gap j from hij]))
  · exact absurd hij (h i j)
  · exact absurd hij.symm (h j i)
  · exact congrArg (·, true) (c.eq_of_sameCycle (by
      rw [(joinGapPerm L).injective (show joinGapPerm L (c.gap i) = joinGapPerm L (c.gap j) from
        hij)]))

/-- On the other side of a gap that the path crosses. -/
theorem place_not (i : Fin (n + 1)) (b : Bool) : c.place (i, !b) = L.joinGap (c.place (i, b)) := by
  cases b
  · rfl
  · exact (joinGap_joinGap L _).symm

/-- Where the path leaves a region that it enters, and the other way round. -/
def turn (k : Fin (n + 1) × Bool) : Fin (n + 1) × Bool :=
  if k.2 then (k.1 + 1, false) else (k.1 - 1, true)

/-- It does so in the same region. -/
theorem sameCycle_turn : ∀ k, (cutTurn L).SameCycle (c.place k) (c.place (turn k))
  | (i, true) => c.sameCycle i
  | (i, false) => by
    have h := c.sameCycle (i - 1)
    rw [sub_add_cancel] at h
    exact h.symm

/-- The side of a point of the curves or of the path. -/
def side : Γ.SidePoint L.mid L.corner ⊕ Fin (n + 1) × Bool → D × Bool × Bool :=
  Sum.elim (fun x => (x.1, x.2.1, x.2.2.1)) fun k =>
    ((c.place k).1, (c.place k).2.1, (c.place k).2.2.1)

/-- The number of the place of a point on its side. -/
def number : Γ.SidePoint L.mid L.corner ⊕ Fin (n + 1) × Bool → ℕ :=
  Sum.elim (fun x => 2 * x.2.2.2 + 1) fun k => 2 * (c.place k).2.2.2

/-- The same point from the other side. -/
def join : Γ.SidePoint L.mid L.corner ⊕ Fin (n + 1) × Bool →
    Γ.SidePoint L.mid L.corner ⊕ Fin (n + 1) × Bool :=
  Sum.map joinPoint fun k => (k.1, !k.2)

/-- The other end of a chord. -/
def chord : Γ.SidePoint L.mid L.corner ⊕ Fin (n + 1) × Bool →
    Γ.SidePoint L.mid L.corner ⊕ Fin (n + 1) × Bool :=
  Sum.map L.chord turn

/-- The side and the number of a point, seen from the other side. -/
theorem side_join (y : Γ.SidePoint L.mid L.corner ⊕ Fin (n + 1) × Bool) :
    (c.side (join y) = bif (c.side y).2.1 then ((c.side y).1, true, !(c.side y).2.2)
      else (Γ.flip (c.side y).1, false, (c.side y).2.2)) ∧
    (c.number (join y) = bif (c.side y).2.1 then c.number y else
      2 * Γ.sidePoints L.mid L.corner (c.side y).1 (c.side y).2.1 (c.side y).2.2 - c.number y) ∧
    c.number y ≤ 2 * Γ.sidePoints L.mid L.corner (c.side y).1 (c.side y).2.1 (c.side y).2.2 := by
  obtain x | ⟨i, b⟩ := y
  · obtain ⟨d, _ | _, t, j⟩ := x
    · have hj : (j : ℕ) < L.mid (Γ.edge d) t := j.isLt
      refine ⟨rfl, ?_, ?_⟩
      · simp only [join, side, number, joinPoint, Sum.map_inl, Sum.elim_inl, Fin.val_cast,
          Fin.val_rev, cond_false]
        omega
      · simp only [side, number, Sum.elim_inl, cond_false]
        omega
    · have hj : (j : ℕ) < L.corner d := j.isLt
      refine ⟨rfl, rfl, ?_⟩
      simp only [side, number, Sum.elim_inl, cond_true]
      omega
  · have h := c.place_not i b
    simp only [join, side, number, Sum.map_inr, Sum.elim_inr]
    revert h
    generalize c.place (i, !b) = g', c.place (i, b) = g
    rintro rfl
    obtain ⟨d, _ | _, t, j⟩ := g
    · have hj : (j : ℕ) < L.mid (Γ.edge d) t + 1 := j.isLt
      refine ⟨rfl, ?_, ?_⟩
      · simp only [joinGap, Fin.val_cast, Fin.val_rev, cond_false]
        omega
      · simp only [cond_false]
        omega
    · have hj : (j : ℕ) < L.corner d + 1 := j.isLt
      refine ⟨rfl, rfl, ?_⟩
      simp only [cond_true]
      omega

/-- A point is determined by its side and its number. -/
theorem eq_of_number_eq : ∀ {y z : Γ.SidePoint L.mid L.corner ⊕ Fin (n + 1) × Bool},
    c.side y = c.side z → c.number y = c.number z → y = z
  | Sum.inl x, Sum.inl x', h, h' => by
    refine congrArg Sum.inl (FusionTheory.FusionVertex.sidePoint_ext (congrArg Prod.fst h)
      (congrArg (fun a => a.2.1) h) (congrArg (fun a => a.2.2) h) ?_)
    simpa [number] using h'
  | Sum.inl x, Sum.inr k, _, h' => by
    simp only [number, Sum.elim_inl, Sum.elim_inr] at h'
    omega
  | Sum.inr k, Sum.inl x, _, h' => by
    simp only [number, Sum.elim_inl, Sum.elim_inr] at h'
    omega
  | Sum.inr k, Sum.inr k', h, h' => by
    refine congrArg Sum.inr (c.place_injective ?_)
    simp only [side, number, Sum.elim_inr] at h h'
    revert h h'
    generalize c.place k = g, c.place k' = g'
    obtain ⟨d, s, t, j⟩ := g
    obtain ⟨d', s', t', j'⟩ := g'
    intro h h'
    obtain ⟨rfl, rfl, rfl⟩ : d = d' ∧ s = s' ∧ t = t' := by simpa using h
    obtain rfl : j = j' := Fin.ext (by simpa using h')
    rfl

/-- The ends of a chord are in one hexagon. -/
theorem side_chord (y : Γ.SidePoint L.mid L.corner ⊕ Fin (n + 1) × Bool) :
    Γ.vert (c.side (chord y)).1 = Γ.vert (c.side y).1 ∧
      (c.side (chord y)).2.2 = (c.side y).2.2 := by
  obtain x | k := y
  · exact ⟨L.chord_vert x, L.chord_sheet x⟩
  · exact ⟨(apply_eq_of_sameCycle (g := fun a : L.Gap => Γ.vert a.1) (vert_cutTurn L)
        (c.sameCycle_turn k)).symm,
      (apply_eq_of_sameCycle (g := fun a : L.Gap => a.2.2.1) (sheet_cutTurn L)
        (c.sameCycle_turn k)).symm⟩

/-- The other end of the other end of a chord. -/
theorem chord_chord (y : Γ.SidePoint L.mid L.corner ⊕ Fin (n + 1) × Bool) :
    chord (chord y) = y := by
  obtain x | ⟨i, _ | _⟩ := y <;> simp [chord, turn, L.chord_chord]

/-- The ends of a chord differ. -/
theorem chord_ne (y : Γ.SidePoint L.mid L.corner ⊕ Fin (n + 1) × Bool) : chord y ≠ y := by
  obtain x | ⟨i, _ | _⟩ := y <;> simp [chord, turn, L.chord_ne]

/-- The way round a hexagon between points of the old curves is the old one. -/
theorem arc_inl_lt_iff (x z w : Γ.SidePoint L.mid L.corner) :
    arc Γ c.side (fun y => (c.number y : ℤ)) (Sum.inl x) (Sum.inl z) <
      arc Γ c.side (fun y => (c.number y : ℤ)) (Sum.inl x) (Sum.inl w) ↔
        arcPosition x z < arcPosition x w := by
  have h : ∀ z, arc Γ c.side (fun y => (c.number y : ℤ)) (Sum.inl x) (Sum.inl z) =
      toLex (legsPassed x z, toLex (z.2.1, ((2 * z.2.2.2 + 1 : ℕ) : ℤ))) := fun z =>
    congrArg (fun m => toLex (m, _)) <| if_ctx_congr Iff.rfl (fun _ => if_congr (by
      simp [side, number, Prod.Lex.toLex_lt_toLex]) rfl rfl) fun _ => rfl
  rw [h, h, arcPosition, arcPosition]
  simp [Prod.Lex.toLex_lt_toLex]

/-- The path meets each region in one chord. -/
theorem eq_or_eq_turn {k k' : Fin (n + 1) × Bool}
    (h : (cutTurn L).SameCycle (c.place k) (c.place k')) : k' = k ∨ k' = turn k := by
  obtain ⟨i, _ | _⟩ := k <;> obtain ⟨j, _ | _⟩ := k'
  · exact Or.inl (congrArg (·, false) (c.eq_of_sameCycle h).symm)
  · refine Or.inr (Prod.ext ?_ rfl)
    exact eq_sub_of_add_eq (c.eq_of_sameCycle (h.trans (c.sameCycle j))).symm
  · exact Or.inr (Prod.ext (c.eq_of_sameCycle (h.symm.trans (c.sameCycle i))) rfl)
  · refine Or.inl (congrArg (·, true) (add_right_cancel (b := 1) ?_))
    exact (c.eq_of_sameCycle ((c.sameCycle i).symm.trans (h.trans (c.sameCycle j)))).symm

/-- The chords do not cross. -/
theorem noncrossing {y z : Γ.SidePoint L.mid L.corner ⊕ Fin (n + 1) × Bool}
    (hv : Γ.vert (c.side z).1 = Γ.vert (c.side y).1) (ht : (c.side z).2.2 = (c.side y).2.2)
    (hne : z ≠ y) (h : arc Γ c.side (fun y => (c.number y : ℤ)) y z <
      arc Γ c.side (fun y => (c.number y : ℤ)) y (chord y)) :
    arc Γ c.side (fun y => (c.number y : ℤ)) y (chord z) <
      arc Γ c.side (fun y => (c.number y : ℤ)) y (chord y) := by
  have hzy : chord z ≠ y := fun e => h.ne (by rw [← e, chord_chord])
  obtain ⟨hyv, hyt⟩ := c.side_chord y
  obtain ⟨hzv, hzt⟩ := c.side_chord z
  have hout : ∀ {z}, (c.side z).2.2 = (c.side y).2.2 → z ≠ y → ¬ ((c.side z).1 = (c.side y).1 ∧
      (c.side z).2.1 = (c.side y).2.1 ∧ c.number z = c.number y) := fun ht hne h =>
    hne (c.eq_of_number_eq (Prod.ext h.1 (Prod.ext h.2.1 ht)) h.2.2)
  have hregion : ∀ x k, IsInside L x (c.place (turn k)) ↔ IsInside L x (c.place k) := fun x k =>
    (iff_of_eq (apply_eq_of_sameCycle (g := IsInside L x)
      (fun a => propext (isInside_cutTurn L x a)) (c.sameCycle_turn k))).symm
  have hkey : ∀ {r : D} {x : Γ.SidePoint L.mid L.corner} {g : L.Gap}, Γ.vert x.1 = Γ.vert r →
      Γ.vert g.1 = Γ.vert r → gapKey L r g ≠ pointKey L r x := fun hx hg e => by
    have := (eq_of_placeKey_eq L.trivalent hg hx e).2.2
    omega
  by_cases hinl : ∃ x x', y = Sum.inl x ∧ z = Sum.inl x'
  · obtain ⟨x, x', rfl, rfl⟩ := hinl
    exact (c.arc_inl_lt_iff x _ _).2 (L.noncrossing x x' hv ht (fun e => hne (e ▸ rfl))
      ((c.arc_inl_lt_iff x _ _).1 h))
  rw [arc_lt_arc_iff L.trivalent hv hyv (hout ht hne) (hout hyt (chord_ne y))] at h
  rw [arc_lt_arc_iff L.trivalent (hzv.trans hv) hyv (hout (hzt.trans ht) hzy)
    (hout hyt (chord_ne y))]
  obtain x | k := y
  · obtain x' | k := z
    · exact absurd ⟨x, x', rfl, rfl⟩ hinl
    · exact (isInside_iff_cyclic L x.1 x _ rfl (hzv.trans hv) (hzt.trans ht)).1
        ((hregion x k).2 ((isInside_iff_cyclic L x.1 x _ rfl hv ht).2 h))
  · obtain x | k' := z
    · refine cyclicOrdered_of_iff ?_ (hkey ((L.chord_vert x).trans hv) hyv) h
      exact (isInside_iff_cyclic L (c.place k).1 x _ hv hv.symm ht.symm).symm.trans
        ((hregion x k).symm.trans (isInside_iff_cyclic L (c.place k).1 x _ hv (hyv.trans hv.symm)
          (hyt.trans ht.symm)))
    · obtain ⟨x, hx, hx'⟩ := exists_isInside (g := c.place k) (h := c.place k') hv ht fun e => by
        rcases c.eq_or_eq_turn e with rfl | rfl
        · exact hne rfl
        · exact hzy (chord_chord (Sum.inr k))
      have hxv := hx.1
      have hxt := hx.2.1
      have key : ∀ g : L.Gap, Γ.vert g.1 = Γ.vert (c.place k).1 → g.2.2.1 = (c.place k).2.2.1 →
          (IsInside L x g ↔ CyclicOrdered (pointKey L (c.place k).1 x)
            (gapKey L (c.place k).1 g) (pointKey L (c.place k).1 (L.chord x))) := fun g h₁ h₂ =>
        isInside_iff_cyclic L (c.place k).1 x g hxv.symm (h₁.trans hxv) (h₂.trans hxt)
      exact cyclicOrdered_of_separated ((key _ rfl rfl).1 hx)
        ((key _ hyv hyt).1 ((hregion x k).2 hx)) (fun e => hx' ((key _ hv ht).2 e))
        (fun e => hx' ((hregion x k').1 ((key _ (hzv.trans hv) (hzt.trans ht)).2 e))) h

/-- Where the curves and the path start. -/
def start (p : Option P) : Γ.SidePoint L.mid L.corner ⊕ Fin (n + 1) × Bool :=
  p.elim (Sum.inr (Fin.last n, true)) fun p => Sum.inl (L.start p)

/-- The path is followed from gap to gap. -/
theorem iterate_start_none (m : ℕ) : (fun y => join (chord y))^[m] (start (L := L) none) =
    Sum.inr ((· + 1)^[m] (Fin.last n), true) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iterate_succ_apply', ih, iterate_succ_apply']
    rfl

/-- The old curves are followed as before. -/
theorem iterate_start_some (p : P) (m : ℕ) :
    (fun y => join (chord y))^[m] (start (L := L) (n := n) (some p)) =
      Sum.inl (L.next^[m] (L.start p)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iterate_succ_apply', ih, iterate_succ_apply']
    rfl

/-- The path passes all its points. -/
theorem exists_iterate_start (k : Fin (n + 1) × Bool) :
    ∃ m, (fun y => join (chord y))^[m] (start (L := L) none) = Sum.inr k ∨
      (fun y => join (chord y))^[m] (start (L := L) none) = chord (Sum.inr k) := by
  have h : ∀ i : Fin (n + 1), ∃ m : ℕ, (· + 1)^[m] (Fin.last n) = i := fun i => by
    induction i using Fin.induction with
    | zero => exact ⟨1, Fin.last_add_one n⟩
    | succ i ih =>
      obtain ⟨m, hm⟩ := ih
      exact ⟨m + 1, by rw [iterate_succ_apply', hm, Fin.coeSucc_eq_succ]⟩
  obtain ⟨i, _ | _⟩ := k
  · obtain ⟨m, hm⟩ := h (i - 1)
    exact ⟨m, Or.inr (by rw [iterate_start_none, hm]; rfl)⟩
  · obtain ⟨m, hm⟩ := h i
    exact ⟨m, Or.inl (by rw [iterate_start_none, hm])⟩

/-- **The curves together with the path**, if no curve runs along an edge twice and the last gap of
the path is on the middle of an edge. -/
def system (hL : ∀ p, ∀ x ∈ L.loop p, ∀ y ∈ L.loop p, x.2.1 = false → y.2.1 = false →
      Γ.edge x.1 = Γ.edge y.1 → x = y) (hc : (c.gap (Fin.last n)).2.1 = false) :
    OrderedSystem Γ (Γ.SidePoint L.mid L.corner ⊕ Fin (n + 1) × Bool) (Option P) where
  trivalent := L.trivalent
  side := c.side
  height y := c.number y
  join := join
  chord := chord
  start := start
  ext h h' := c.eq_of_number_eq h (by exact_mod_cast h')
  join_join y := by
    obtain x | ⟨i, b⟩ := y
    · exact congrArg Sum.inl (joinPoint_joinPoint x)
    · simp [join]
  side_join y := (c.side_join y).1
  height_join {y z} h h' := by
    obtain ⟨-, hy, hy'⟩ := c.side_join y
    obtain ⟨-, hz, hz'⟩ := c.side_join z
    rw [← h] at hz hz'
    rw [hy, hz]
    revert hy' hz'
    generalize Γ.sidePoints L.mid L.corner (c.side y).1 (c.side y).2.1 (c.side y).2.2 = N
    cases (c.side y).2.1
    · simp only [cond_false]
      omega
    · exact fun _ _ => h'
  chord_chord := chord_chord
  chord_ne := chord_ne
  chord_vert y := (c.side_chord y).1
  chord_sheet y := (c.side_chord y).2
  noncrossing y z := c.noncrossing
  start_mid p := by
    obtain _ | p := p
    · exact (joinGap_side _).1.trans hc
    · exact L.start_mid p
  once p m m' h₁ h₂ h₃ := by
    obtain _ | p := p
    · rw [iterate_start_none] at h₁ h₂ h₃ ⊢
      rw [iterate_start_none] at h₃ ⊢
      exact congrArg (fun i => Sum.inr (i, true)) (c.once ((joinGap_side _).1.symm.trans h₁)
        ((joinGap_side _).1.symm.trans h₂)
        ((joinGap_side _).2.symm.trans (h₃.trans (joinGap_side _).2)))
    · rw [iterate_start_some] at h₁ h₂ h₃ ⊢
      rw [iterate_start_some] at h₃ ⊢
      exact congrArg Sum.inl (hL p _ (L.mem_loop_iff_iterate.2 ⟨m, rfl⟩) _
        (L.mem_loop_iff_iterate.2 ⟨m', rfl⟩) h₁ h₂ h₃)
  cover y := by
    obtain x | k := y
    · obtain ⟨p, ⟨m, hm⟩, hp⟩ := L.cover x
      refine ⟨some p, ⟨m, ?_⟩, ?_⟩
      · rw [iterate_start_some]
        exact hm.imp (congrArg Sum.inl) (congrArg Sum.inl)
      · rintro (_ | q) ⟨m', h⟩
        · rw [iterate_start_none] at h
          rcases h with h | h <;> cases h
        · rw [iterate_start_some] at h
          exact congrArg some (hp q ⟨m', h.imp (fun h => Sum.inl_injective h)
            fun h => Sum.inl_injective h⟩)
    · refine ⟨none, exists_iterate_start k, ?_⟩
      rintro (_ | q) ⟨m', h⟩
      · rfl
      · rw [iterate_start_some] at h
        rcases h with h | h <;> cases h

end GapLoop

end FurtherTheorems.WalkerWang
