/-
Weights on the curves that are the jumps of functions on the pieces of the cut surface.
-/
import Canon.Lemmas.LatticeConjectures.WalkerWang.Surface.Cycles
import Canon.Lemmas.LatticeConjectures.WalkerWang.Surface.LocalPotential

/-!
# Functions on the pieces and their jumps

The curves cut the boundary surface of the thickened graph into pieces, the classes of adjacent
gaps. A function on the pieces jumps at every point; seen with opposite signs on the two sheets
the jumps form a weight that changes sign along chords and across sides. The weights that arise
are those whose chain on the graph is zero and whose crossings with the edges, read from a local
potential in the top sheet, are a coboundary. The functions without jump are constant on
components, so such weights are `|G|^(C - c)` in number, with `C` pieces and `c` components.

## Main definitions

* `LatticeConjectures.sheetJump`: a weight with its sign changed in the bottom sheet.
* `LatticeConjectures.crossing`: the change of a function on gaps across the middle of an edge.
* `LatticeConjectures.pieceJump`: the weight of a function on pieces.

## Main results

* `LatticeConjectures.forall_adjacent_iff`: local potentials that cross no edge are the functions
  on the pieces.
* `LatticeConjectures.exists_pieceJump_eq_iff`: the weights that are jumps.
* `LatticeConjectures.card_range_pieceJump_mul`: their number.
-/

namespace LatticeConjectures

open CombinatorialMapB

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} (L : PlaquetteCurves Γ P) {G : Type*} [AddCommGroup G]

/-- The weight with its sign changed in the bottom sheet, seen from which the curves run the other
way round. -/
def sheetJump (s : Γ.SidePoint L.mid L.corner → G) (x : Γ.SidePoint L.mid L.corner) : G :=
  if x.2.2.1 then s x else -s x

/-- The change of a function on gaps across the middle of the edge of a dart, at the first gap of
the top sheet. -/
def crossing (f : L.Gap → G) (d : D) : G :=
  f (L.joinGap ⟨d, false, true, 0⟩) - f ⟨d, false, true, 0⟩

variable {L}

/-- Changing the sign in the bottom sheet twice changes nothing. -/
theorem sheetJump_sheetJump (s : Γ.SidePoint L.mid L.corner → G) :
    sheetJump L (sheetJump L s) = s := by
  funext x
  simp only [sheetJump]
  split_ifs <;> simp

/-- The sheet jump stays odd along chords. -/
theorem sheetJump_chord {s : Γ.SidePoint L.mid L.corner → G} (hs : ∀ x, s (L.chord x) = -s x)
    (x : Γ.SidePoint L.mid L.corner) : sheetJump L s (L.chord x) = -sheetJump L s x := by
  simp only [sheetJump, L.chord_sheet, hs]
  split_ifs <;> rfl

/-- The sheet jump is the same on both sheets of a corner. -/
theorem sheetJump_corner {s : Γ.SidePoint L.mid L.corner → G} (hs : ∀ x, s (joinPoint x) = -s x)
    (d : D) (i : Fin (Γ.sidePoints L.mid L.corner d true false)) :
    sheetJump L s ⟨d, true, false, i⟩ = sheetJump L s ⟨d, true, true, i⟩ :=
  (hs ⟨d, true, false, i⟩).symm

/-- Across the middle of an edge the sheet jump changes sign. -/
theorem sheetJump_joinPoint_mid {s : Γ.SidePoint L.mid L.corner → G}
    (hs : ∀ x, s (joinPoint x) = -s x) {x : Γ.SidePoint L.mid L.corner} (hx : x.2.1 = false) :
    sheetJump L s (joinPoint x) = -sheetJump L s x := by
  obtain ⟨d, c, top, i⟩ := x
  obtain rfl : c = false := hx
  have h := hs ⟨d, false, top, i⟩
  cases top
  · change -s (joinPoint ⟨d, false, false, i⟩) = _
    rw [h]
    rfl
  · exact h

namespace IsLocalPotential

variable {q : Γ.SidePoint L.mid L.corner → G} {f g : L.Gap → G}

/-- A constant at each vertex may be added to a local potential. -/
theorem add_vert (hf : IsLocalPotential L q f) (c : V → G) :
    IsLocalPotential L q fun a => f a + c (Γ.vert a.1) where
  jump x := by
    show f (gapAfter L x) + c _ = f (gapBefore L x) + c _ + q x
    rw [hf.jump]
    simp only [gapAfter, gapBefore]
    abel
  turn_mid d top := by rw [hf.turn_mid]
  turn_corner d top := by rw [hf.turn_corner, Γ.vert_rot_apply]
  across d := by rw [hf.across]

/-- The difference of two local potentials of one jump is constant at each vertex. -/
theorem exists_eq_add_vert (hf : IsLocalPotential L q f) (hg : IsLocalPotential L q g) :
    ∃ c : V → G, ∀ a, g a = f a + c (Γ.vert a.1) := by
  have hh : IsLocalPotential L (0 : Γ.SidePoint L.mid L.corner → G) (g - f) :=
    { jump := fun x => by simp only [Pi.sub_apply, hg.jump, hf.jump, Pi.zero_apply]; abel
      turn_mid := fun d top => by simp only [Pi.sub_apply, hg.turn_mid, hf.turn_mid]
      turn_corner := fun d top => by simp only [Pi.sub_apply, hg.turn_corner, hf.turn_corner]
      across := fun d => by simp only [Pi.sub_apply, hg.across, hf.across] }
  have side : ∀ d c top i, (g - f) ⟨d, c, top, i⟩ = (g - f) ⟨d, c, top, 0⟩ := fun d c top i => by
    rw [hh.apply_eq_add_sum]
    simp [sideSum]
  have top0 : ∀ d c top, (g - f) ⟨d, c, top, 0⟩ = (g - f) ⟨d, false, true, 0⟩ := by
    have hb := fun d => hh.apply_bottom (fun _ _ => rfl) d
    intro d c top
    cases c <;> cases top
    · exact hb d
    · rfl
    · rw [← hh.turn_mid, side, hb]
    · rw [← hh.turn_mid, side]
  have hrot : ∀ d, (g - f) ⟨Γ.rot d, false, true, 0⟩ = (g - f) ⟨d, false, true, 0⟩ := fun d => by
    rw [hh.apply_rot]
    simp
  have hconst : ∀ d d', Γ.vert d = Γ.vert d' →
      (g - f) ⟨d', false, true, 0⟩ = (g - f) ⟨d, false, true, 0⟩ := fun d d' h => by
    rcases L.trivalent.eq_or_eq_or_eq_of_vert_eq h.symm with rfl | rfl | rfl
    · rfl
    · exact hrot d
    · rw [hrot, hrot]
  refine ⟨fun v => (g - f) ⟨Function.surjInv Γ.vert_surjective v, false, true, 0⟩, ?_⟩
  rintro ⟨d, c, top, i⟩
  have h : (g - f) ⟨d, c, top, i⟩ =
      (g - f) ⟨Function.surjInv Γ.vert_surjective (Γ.vert d), false, true, 0⟩ := by
    rw [side, top0, hconst _ d (Function.surjInv_eq Γ.vert_surjective _)]
  dsimp only
  rw [← h, Pi.sub_apply, add_sub_cancel]

end IsLocalPotential

/-- A vertex constant changes the crossing by its difference along the edge. -/
theorem crossing_add_vert (f : L.Gap → G) (c : V → G) (d : D) :
    crossing L (fun a => f a + c (Γ.vert a.1)) d =
      crossing L f d + (c (Γ.vert (Γ.flip d)) - c (Γ.vert d)) := by
  simp only [crossing, joinGap_mid_zero]
  abel

variable {s : Γ.SidePoint L.mid L.corner → G}

/-- For a signed weight, the functions equal on adjacent gaps that have its jumps are the local
potentials that cross no edge. -/
theorem forall_adjacent_iff (hc : ∀ x, s (L.chord x) = -s x) (hj : ∀ x, s (joinPoint x) = -s x)
    (f : L.Gap → G) :
    ((∀ a b, L.AreAdjacent a b → f a = f b) ∧
        ∀ x, f (gapAfter L x) = f (gapBefore L x) + sheetJump L s x) ↔
      IsLocalPotential L (sheetJump L s) f ∧ ∀ d, crossing L f d = 0 := by
  constructor
  · rintro ⟨had, hjump⟩
    refine ⟨⟨hjump, fun d top => had _ _ (Or.inr (Or.inl ⟨d, top, rfl, rfl⟩)),
      fun d top => had _ _ (Or.inr (Or.inr (Or.inl ⟨d, top, rfl, rfl⟩))),
      fun d => had _ _ (Or.inl rfl)⟩, fun d => sub_eq_zero.2 (had _ _ (Or.inl rfl)).symm⟩
  · rintro ⟨hf, hcr⟩
    have hmid : ∀ d top i, f (L.joinGap ⟨d, false, top, i⟩) = f ⟨d, false, top, i⟩ := by
      intro d top i
      induction i using Fin.induction with
      | zero =>
        cases top
        · rw [joinGap_mid_zero, hf.turn_mid, hf.across, ← hf.turn_mid, ← joinGap_mid_zero,
            hf.apply_bottom (sheetJump_corner hj)]
          exact sub_eq_zero.1 (hcr d)
        · exact sub_eq_zero.1 (hcr d)
      | succ i ih =>
        have h1 := hf.jump ⟨d, false, top, i⟩
        have h2 := hf.jump (joinPoint ⟨d, false, top, i⟩)
        rw [← (joinGap_gapBefore L ⟨d, false, top, i⟩).trans (if_neg Bool.false_ne_true),
          ← (joinGap_gapAfter L ⟨d, false, top, i⟩).trans (if_neg Bool.false_ne_true),
          sheetJump_joinPoint_mid hj rfl] at h2
        change f (L.joinGap ⟨d, false, top, i.castSucc⟩) =
          f (L.joinGap ⟨d, false, top, i.succ⟩) + -sheetJump L s ⟨d, false, top, i⟩ at h2
        change f ⟨d, false, top, i.succ⟩ =
          f ⟨d, false, top, i.castSucc⟩ + sheetJump L s ⟨d, false, top, i⟩ at h1
        rw [h1, ← ih, h2]
        abel
    have hcor : ∀ d top (i : Fin (L.corner d + 1)),
        f (⟨d, true, !top, i⟩ : L.Gap) = f (⟨d, true, top, i⟩ : L.Gap) := by
      intro d top i
      have h : f (⟨d, true, false, i⟩ : L.Gap) = f (⟨d, true, true, i⟩ : L.Gap) := by
        rw [hf.apply_eq_add_sum d true false i, hf.apply_eq_add_sum d true true i, hf.across]
        refine congrArg (f (⟨d, true, true, 0⟩ : L.Gap) + ·) ?_
        exact Finset.sum_congr rfl fun j _ => by rw [sheetJump_corner hj]
      cases top
      · exact h.symm
      · exact h
    refine ⟨fun a b hab => ?_, hf.jump⟩
    rcases hab with rfl | ⟨d, top, rfl, rfl⟩ | ⟨d, top, rfl, rfl⟩ | ⟨x, rfl, rfl⟩
    · obtain ⟨d, c, top, i⟩ := a
      cases c
      · exact (hmid d top i).symm
      · exact (hcor d top i).symm
    · exact hf.turn_mid d top
    · exact hf.turn_corner d top
    · exact hf.chord (sheetJump_chord hc) x

variable (L)

/-- The weight of a function on the pieces: its jumps, with their signs changed in the bottom
sheet. -/
def pieceJump : (Quot L.AreAdjacent → G) →+ (Γ.SidePoint L.mid L.corner → G) :=
  AddMonoidHom.mk'
    (fun φ => sheetJump L fun x =>
      φ (Quot.mk _ (gapAfter L x)) - φ (Quot.mk _ (gapBefore L x)))
    fun φ ψ => by
      funext x
      simp only [sheetJump, Pi.add_apply]
      split_ifs <;> abel

variable {L}

/-- The pieces beside a point satisfy the jump equation of their weight. -/
theorem pieceJump_spec (φ : Quot L.AreAdjacent → G) (x : Γ.SidePoint L.mid L.corner) :
    φ (Quot.mk _ (gapAfter L x)) =
      φ (Quot.mk _ (gapBefore L x)) + sheetJump L (pieceJump L φ) x := by
  simp [pieceJump, sheetJump_sheetJump]

/-- The weight of a function on the pieces changes sign along chords. -/
theorem pieceJump_chord (φ : Quot L.AreAdjacent → G) (x : Γ.SidePoint L.mid L.corner) :
    pieceJump L φ (L.chord x) = -pieceJump L φ x := by
  have h1 : Quot.mk L.AreAdjacent (gapAfter L x) = Quot.mk _ (gapBefore L (L.chord x)) :=
    Quot.sound (Or.inr (Or.inr (Or.inr ⟨x, rfl, rfl⟩)))
  have h2 : Quot.mk L.AreAdjacent (gapAfter L (L.chord x)) = Quot.mk _ (gapBefore L x) :=
    Quot.sound (Or.inr (Or.inr (Or.inr ⟨L.chord x, rfl, by rw [L.chord_chord]; rfl⟩)))
  simp only [pieceJump, AddMonoidHom.mk'_apply, sheetJump, L.chord_sheet, h1, h2]
  split_ifs <;> abel

/-- The weight of a function on the pieces changes sign across sides. -/
theorem pieceJump_joinPoint (φ : Quot L.AreAdjacent → G) (x : Γ.SidePoint L.mid L.corner) :
    pieceJump L φ (joinPoint x) = -pieceJump L φ x := by
  obtain ⟨d, c, top, i⟩ := x
  cases c
  · have h1 : Quot.mk L.AreAdjacent (gapAfter L (joinPoint ⟨d, false, top, i⟩)) =
        Quot.mk _ (gapBefore L ⟨d, false, top, i⟩) := by
      rw [← (joinGap_gapBefore L ⟨d, false, top, i⟩).trans (if_neg Bool.false_ne_true)]
      exact (Quot.sound (show L.AreAdjacent _ _ from Or.inl rfl)).symm
    have h2 : Quot.mk L.AreAdjacent (gapBefore L (joinPoint ⟨d, false, top, i⟩)) =
        Quot.mk _ (gapAfter L ⟨d, false, top, i⟩) := by
      rw [← (joinGap_gapAfter L ⟨d, false, top, i⟩).trans (if_neg Bool.false_ne_true)]
      exact (Quot.sound (show L.AreAdjacent _ _ from Or.inl rfl)).symm
    simp only [pieceJump, AddMonoidHom.mk'_apply, sheetJump, h1, h2]
    cases top <;> simp [joinPoint]
  · have h1 : Quot.mk L.AreAdjacent (gapAfter L (joinPoint ⟨d, true, top, i⟩)) =
        Quot.mk _ (gapAfter L ⟨d, true, top, i⟩) :=
      (Quot.sound (show L.AreAdjacent (gapAfter L ⟨d, true, top, i⟩) _ from Or.inl rfl)).symm
    have h2 : Quot.mk L.AreAdjacent (gapBefore L (joinPoint ⟨d, true, top, i⟩)) =
        Quot.mk _ (gapBefore L ⟨d, true, top, i⟩) :=
      (Quot.sound (show L.AreAdjacent (gapBefore L ⟨d, true, top, i⟩) _ from Or.inl rfl)).symm
    simp only [pieceJump, AddMonoidHom.mk'_apply, sheetJump, h1, h2]
    cases top <;> simp [joinPoint]

variable (L) in
/-- A signed weight is the jump of a function on the pieces exactly when its chain is zero and
the crossing of a local potential of it is the difference of a potential on the vertices. -/
theorem exists_pieceJump_eq_iff (hc : ∀ x, s (L.chord x) = -s x)
    (hj : ∀ x, s (joinPoint x) = -s x) :
    (∃ φ, pieceJump L φ = s) ↔
      (∀ d, ∑ top, ∑ i, s ⟨d, false, top, i⟩ = 0) ∧
        ∀ f, IsLocalPotential L (sheetJump L s) f →
          ∃ c : V → G, ∀ d, crossing L f d = c (Γ.vert (Γ.flip d)) - c (Γ.vert d) := by
  constructor
  · rintro ⟨φ, rfl⟩
    have h := (forall_adjacent_iff hc hj fun a => φ (Quot.mk _ a)).1
      ⟨fun a b hab => congrArg φ (Quot.sound hab), pieceJump_spec φ⟩
    refine ⟨fun d => ?_, fun f hf => ?_⟩
    · have := h.1.sum_mid_eq (sheetJump_corner hj) d
      simp only [sheetJump, if_true, Bool.false_eq_true, if_false, Finset.sum_neg_distrib] at this
      rw [Fintype.sum_bool, ← this, neg_add_cancel]
    · obtain ⟨c, hcf⟩ := h.1.exists_eq_add_vert hf
      refine ⟨c, fun d => ?_⟩
      rw [show f = fun a => φ (Quot.mk _ a) + c (Γ.vert a.1) from funext hcf, crossing_add_vert,
        h.2, zero_add]
  · rintro ⟨hchain, hcross⟩
    obtain ⟨f, hf⟩ := exists_isLocalPotential (L := L) (sheetJump_chord hc) (sheetJump_corner hj)
      fun d => by
        have := hchain d
        rw [Fintype.sum_bool] at this
        simp only [sheetJump, if_true, Bool.false_eq_true, if_false, Finset.sum_neg_distrib]
        rw [neg_eq_iff_add_eq_zero, add_comm]
        exact this
    obtain ⟨c, hcf⟩ := hcross f hf
    have h : ∀ d, crossing L (fun a => f a + -c (Γ.vert a.1)) d = 0 := fun d => by
      rw [crossing_add_vert f (fun v => -c v), hcf]
      abel
    have hadj := (forall_adjacent_iff hc hj _).2 ⟨hf.add_vert fun v => -c v, h⟩
    refine ⟨Quot.lift _ hadj.1, ?_⟩
    conv_rhs => rw [← sheetJump_sheetJump s]
    refine congrArg (sheetJump L) (funext fun y => ?_)
    exact sub_eq_iff_eq_add'.2 (hadj.2 y)

/-- A function on the pieces without jump is a function on the vertices that is constant along
edges, read at the vertex of a gap. -/
theorem pieceJump_eq_zero_iff (φ : Quot L.AreAdjacent → G) :
    pieceJump L φ = 0 ↔ ∃ c : V → G, (∀ d, c (Γ.vert (Γ.flip d)) = c (Γ.vert d)) ∧
      ∀ a, φ (Quot.mk _ a) = c (Γ.vert a.1) := by
  constructor
  · intro h0
    have h := (forall_adjacent_iff (L := L) (s := (0 : Γ.SidePoint L.mid L.corner → G))
      (fun _ => neg_zero.symm) (fun _ => neg_zero.symm) fun a => φ (Quot.mk _ a)).1
      ⟨fun a b hab => congrArg φ (Quot.sound hab), fun x => h0 ▸ pieceJump_spec φ x⟩
    have hz : IsLocalPotential L (sheetJump L (0 : Γ.SidePoint L.mid L.corner → G))
        (fun _ => (0 : G)) := by
      constructor <;> intros <;> simp [sheetJump]
    obtain ⟨c, hc⟩ := hz.exists_eq_add_vert h.1
    refine ⟨c, fun d => ?_, fun a => by rw [hc, zero_add]⟩
    have := h.2 d
    rw [show (fun a => φ (Quot.mk _ a)) = fun a => (fun _ => (0 : G)) a + c (Γ.vert a.1) from
      funext hc, crossing_add_vert] at this
    simpa [crossing, sub_eq_zero] using this
  · rintro ⟨c, -, hc⟩
    funext x
    simp [pieceJump, sheetJump, hc, gapAfter, gapBefore]

variable (L) in
/-- The weights that are jumps of functions on the pieces, times `|G|^c`, are `|G|^C` in number. -/
theorem card_range_pieceJump_mul [Finite V] :
    Nat.card (pieceJump L (G := G)).range * Nat.card G ^ Nat.card (Flows.Component Γ) =
      Nat.card G ^ Nat.card (Quot L.AreAdjacent) := by
  have hker : Nat.card (pieceJump L (G := G)).ker =
      Nat.card G ^ Nat.card (Flows.Component Γ) := by
    rw [← Flows.card_locallyConstant Γ (G := G)]
    have hwd : ∀ c : V → G, (∀ d, c (Γ.vert (Γ.flip d)) = c (Γ.vert d)) →
        ∀ a b : L.Gap, L.AreAdjacent a b → c (Γ.vert a.1) = c (Γ.vert b.1) := by
      rintro c hc a b (rfl | ⟨d, top, rfl, rfl⟩ | ⟨d, top, rfl, rfl⟩ | ⟨x, rfl, rfl⟩)
      · obtain ⟨d, _ | _, top, i⟩ := a
        · exact (hc d).symm
        · rfl
      · rfl
      · exact congrArg c (Γ.vert_rot_apply d).symm
      · exact congrArg c (L.chord_vert x).symm
    refine (Nat.card_congr (Equiv.ofBijective
      (fun c : {c : V → G // ∀ d, c (Γ.vert (Γ.flip d)) = c (Γ.vert d)} =>
        (⟨Quot.lift (fun a : L.Gap => c.1 (Γ.vert a.1)) (hwd c.1 c.2),
          AddMonoidHom.mem_ker.2 ((pieceJump_eq_zero_iff _).2 ⟨c.1, c.2, fun _ => rfl⟩)⟩ :
          (pieceJump L (G := G)).ker)) ⟨?_, ?_⟩)).symm
    · intro c c' h
      refine Subtype.ext (funext fun v => ?_)
      obtain ⟨d, rfl⟩ := Γ.vert_surjective v
      exact congrFun (Subtype.ext_iff.1 h) (Quot.mk _ ⟨d, false, true, 0⟩)
    · rintro ⟨φ, hφ⟩
      obtain ⟨c, hc1, hc2⟩ := (pieceJump_eq_zero_iff φ).1 hφ
      exact ⟨⟨c, hc1⟩, Subtype.ext (funext fun q => Quot.inductionOn q fun a => (hc2 a).symm)⟩
  have h := (pieceJump L (G := G)).ker.card_mul_index
  rw [AddSubgroup.index_ker, hker] at h
  conv_rhs => rw [← Nat.card_fun, ← h, mul_comm]

end LatticeConjectures
