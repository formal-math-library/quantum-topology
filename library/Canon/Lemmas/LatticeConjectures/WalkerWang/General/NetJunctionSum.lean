/-
The sum over the junctions of the curves between the pieces.
-/
import Canon.Lemmas.LatticeConjectures.Modular.CycleSum
import Canon.Lemmas.LatticeConjectures.Modular.HexagonWord
import Canon.Lemmas.LatticeConjectures.Modular.Planar
import Canon.Lemmas.LatticeConjectures.Modular.StateSum

/-!
# The junctions along the curves

For a labelling of the pieces every point of a curve has junctions between the labels beside it,
read in both sheets from the gap after the point to the gap before it, with dual labels in the
bottom sheet. Partners have the same junction, seen from the other side, along chords and middles.
At a corner the bottom junction meets the top one through a matrix `u` that is unitary and is
conjugate at the flipped junctions. Summed over the junctions this gives for each curve the number
of junctions between its two sides.

## Main definitions

* `LatticeConjectures.Modular.sheetLabel`: the label of a piece seen in a sheet.
* `LatticeConjectures.Modular.entryJunctions`, `LatticeConjectures.Modular.junctionOf`: the
  junctions, given at the entries.

## Main results

* `LatticeConjectures.Modular.sum_entryJunctions_eq`: the sum over the junctions.
-/

namespace LatticeConjectures.Modular

open CombinatorialMapB
open scoped ComplexConjugate

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} (L : PlaquetteCurves Γ P)

/-- The points at which curves enter a hexagon. -/
abbrev EntryPoint : Type u :=
  {x : Γ.SidePoint L.mid L.corner // (sideFace L x).2 = true}

/-- A curve enters at an entry. -/
theorem entersAt_entry (x : EntryPoint L) :
    EntersAt L.chord joinPoint L.start (sideFace L x.1).1 x.1 := by
  simpa [sideFace] using x.2

/-- Entries are where some curve enters. -/
theorem sideFace_of_entersAt {p : P} {x : Γ.SidePoint L.mid L.corner}
    (h : EntersAt L.chord joinPoint L.start p x) : sideFace L x = (p, true) := by
  obtain rfl := eq_pointCurve (Or.inl h)
  simp [sideFace, h]

/-- The other end of the chord of an entry is the other side of the curve. -/
theorem sideFace_chord_entry (x : EntryPoint L) :
    sideFace L (L.chord x.1) = ((sideFace L x.1).1, false) := by
  have h := entersAt_entry L x
  have hc : pointCurve L (L.chord x.1) = (sideFace L x.1).1 := pointCurve_chord x.1
  refine Prod.ext hc ?_
  simp only [sideFace, decide_eq_false_iff_not]
  exact L.isCurveFamily.not_entersAt_chord h

/-- Where no curve enters, one enters at the other end of the chord. -/
theorem sideFace_chord_of_not_entry {x : Γ.SidePoint L.mid L.corner}
    (h : ¬(sideFace L x).2 = true) : (sideFace L (L.chord x)).2 = true := by
  rw [sideFace_of_entersAt L ((entersAt_pointCurve x).resolve_left (by simpa [sideFace] using h))]

/-- After an entry comes an entry. -/
theorem sideFace_next (x : Γ.SidePoint L.mid L.corner) :
    sideFace L (joinPoint (L.chord x)) = sideFace L x := by
  conv_rhs => rw [← L.chord_chord x, ← joinPoint_joinPoint (L.chord x)]
  exact (sideFace_chord_join L _).symm

/-- Going on along the curves, on the entries. -/
noncomputable def nextEntryPerm : Equiv.Perm (EntryPoint L) :=
  Equiv.Perm.subtypePerm
    (L.chord.trans (Function.Involutive.toPerm _ L.isCurveFamily.involutive_join))
    fun x => by
      change (sideFace L (joinPoint (L.chord x))).2 = true ↔ (sideFace L x).2 = true
      rw [sideFace_next]

/-- Going on. -/
theorem nextEntryPerm_apply (x : EntryPoint L) :
    (nextEntryPerm L x).1 = joinPoint (L.chord x.1) :=
  rfl

/-- The starts of the curves as entries. -/
noncomputable def startEntry (p : P) : EntryPoint L :=
  ⟨L.start p, by rw [sideFace_of_entersAt L (IsCurveFamily.entersAt_start p)]⟩

/-- Every entry is reached from the start of its curve. -/
theorem exists_iterate_nextEntryPerm (x : EntryPoint L) :
    ∃ n : ℕ, (nextEntryPerm L)^[n] (startEntry L (sideFace L x.1).1) = x := by
  obtain ⟨n, hn⟩ := entersAt_entry L x
  refine ⟨n, Subtype.ext (Eq.trans ?_ hn)⟩
  clear hn
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', nextEntryPerm_apply, ih]
    rfl

/-! ### The gaps beside an entry -/

section Sides

variable [Fintype V] [Fintype E] [Fintype P]

/-- In the top sheet an entry has its own side before it and the other after it. -/
theorem gapPiece_entry_top (hL : L.IsCellulation) (x : EntryPoint L) (ht : x.1.2.2.1 = true) :
    gapPiece L (gapBefore L x.1) = sidePiece L ((sideFace L x.1).1, true) ∧
      gapPiece L (gapAfter L x.1) = sidePiece L ((sideFace L x.1).1, false) := by
  constructor
  · have h := gapPiece_sideGap L hL x.1
    rw [sideGap, if_pos ht] at h
    rw [h, show sideFace L x.1 = ((sideFace L x.1).1, true) from Prod.ext rfl x.2]
  · have h := gapPiece_sideGap L hL (L.chord x.1)
    rw [sideGap, if_pos ((L.chord_sheet x.1).trans ht), sideFace_chord_entry] at h
    rw [gapPiece_gapAfter, h]

/-- In the bottom sheet an entry has its own side after it and the other before it. -/
theorem gapPiece_entry_bottom (hL : L.IsCellulation) (x : EntryPoint L)
    (ht : x.1.2.2.1 = false) :
    gapPiece L (gapAfter L x.1) = sidePiece L ((sideFace L x.1).1, true) ∧
      gapPiece L (gapBefore L x.1) = sidePiece L ((sideFace L x.1).1, false) := by
  constructor
  · have h := gapPiece_sideGap L hL x.1
    rw [sideGap, if_neg (ne_true_of_eq_false ht)] at h
    rw [h, show sideFace L x.1 = ((sideFace L x.1).1, true) from Prod.ext rfl x.2]
  · have h := gapPiece_sideGap L hL (L.chord x.1)
    rw [sideGap, if_neg (ne_true_of_eq_false ((L.chord_sheet x.1).trans ht)),
      sideFace_chord_entry] at h
    rw [← h, gapPiece_gapAfter, L.chord_chord]

end Sides

/-! ### Junctions -/

variable {M : Type u} [Fintype M] [DecidableEq M] (T : FusionTheory M)

/-- The label of a gap in a sheet: dual in the bottom one. -/
def sheetLabel (top : Bool) (a : M) : M :=
  bif top then a else T.dual a

variable (σ : P → M) (m : Quot L.AreAdjacent → M)

/-- A point carries a junction from the gap after it to the gap before it. -/
abbrev PointStep (x : Γ.SidePoint L.mid L.corner) :=
  Step T (pointLabel L σ x) (sheetLabel T x.2.2.1 (m (gapPiece L (gapAfter L x))))
    (sheetLabel T x.2.2.1 (m (gapPiece L (gapBefore L x))))

/-- A junction at every entry. -/
abbrev entryJunctions :=
  ∀ x : EntryPoint L, PointStep L T σ m x.1

variable {L T σ m}

/-- The junction of a state at a point. -/
noncomputable def stepJunction {x : Γ.SidePoint L.mid L.corner} (φ : PointStep L T σ m x) :
    Junction T :=
  ⟨_, _, _, φ⟩

/-- The junctions at all points from those at the entries. -/
noncomputable def junctionOf (K : entryJunctions L T σ m) (x : Γ.SidePoint L.mid L.corner) :
    Junction T :=
  if h : (sideFace L x).2 = true then stepJunction (K ⟨x, h⟩)
  else Junction.flip (stepJunction (K ⟨L.chord x, sideFace_chord_of_not_entry L h⟩))

/-- At an entry the junction is the given one. -/
theorem junctionOf_entry (K : entryJunctions L T σ m) (x : EntryPoint L) :
    junctionOf K x.1 = stepJunction (K x) := by
  rw [junctionOf, dif_pos x.2]

/-- At the other end of a chord it is the flipped one. -/
theorem junctionOf_chord_entry (K : entryJunctions L T σ m) (x : EntryPoint L) :
    junctionOf K (L.chord x.1) = Junction.flip (stepJunction (K x)) := by
  rw [junctionOf, dif_neg (by rw [sideFace_chord_entry]; simp)]
  have : (⟨L.chord (L.chord x.1), sideFace_chord_of_not_entry L
      (by rw [sideFace_chord_entry]; simp)⟩ : EntryPoint L) = x :=
    Subtype.ext (L.chord_chord x.1)
  rw [this]

variable (u : Junction T → Junction T → ℂ)

/-- The weight with which a curve passes from one hexagon into the next: `u` at a corner, the
bottom junction first, and the same junction seen from the other side at a middle. -/
noncomputable def passWeight (K : entryJunctions L T σ m) (x : EntryPoint L) : ℂ :=
  if (L.chord x.1).2.1 then
    if x.1.2.2.1 then u (junctionOf K (joinPoint (L.chord x.1))) (junctionOf K (L.chord x.1))
    else u (junctionOf K (L.chord x.1)) (junctionOf K (joinPoint (L.chord x.1)))
  else if junctionOf K (joinPoint (L.chord x.1)) = Junction.flip (junctionOf K (L.chord x.1))
    then 1 else 0

/-- Junctions at a point are equal when the states are. -/
theorem stepJunction_injective {x : Γ.SidePoint L.mid L.corner} :
    Function.Injective (stepJunction : PointStep L T σ m x → Junction T) := fun φ ψ h => by
  simpa [stepJunction] using h

variable (σ) in
/-- The reference junctions of a curve: those at an entry in the top sheet. -/
abbrev CurveStep (m : Quot L.AreAdjacent → M) (p : P) :=
  Step T (σ p, false) (m (sidePiece L (p, false))) (m (sidePiece L (p, true)))

/-- A reference junction. -/
def curveJunction {p : P} (r : CurveStep (T := T) σ m p) : Junction T :=
  ⟨_, _, _, r⟩

/-- Reference junctions are equal when the states are. -/
theorem curveJunction_injective {p : P} :
    Function.Injective (curveJunction : CurveStep (T := T) (L := L) σ m p → Junction T) :=
  fun r r' h => by simpa [curveJunction] using h

/-- Steps of equal type give the same junctions. -/
theorem sum_junction_congr {q q' : M × Bool} {g g' h h' : M} (hq : q = q') (hg : g = g')
    (hh : h = h') (f : Junction T → ℂ) :
    ∑ φ : Step T q g h, f ⟨q, g, h, φ⟩ = ∑ φ : Step T q' g' h', f ⟨q', g', h', φ⟩ := by
  subst hq hg hh
  rfl

omit [Fintype M] [DecidableEq M] in
/-- An entry has the label of its curve, arriving. -/
theorem pointLabel_entry (x : EntryPoint L) :
    pointLabel L σ x.1 = (σ (sideFace L x.1).1, false) := by
  refine Prod.ext rfl ?_
  simp only [pointLabel, isExit, decide_eq_false_iff_not]
  exact L.isCurveFamily.not_entersAt_chord (entersAt_entry L x)

/-- The states of an entry in the top sheet are the reference junctions. -/
theorem exists_curveJunction [Fintype V] [Fintype E] [Fintype P] (hL : L.IsCellulation)
    (x : EntryPoint L) (ht : x.1.2.2.1 = true)
    (φ : PointStep L T σ m x.1) :
    ∃ r : CurveStep σ m (sideFace L x.1).1, curveJunction r = stepJunction φ := by
  obtain ⟨h1, h2⟩ := gapPiece_entry_top L hL x ht
  have key : ∀ {q q' : M × Bool} {g g' h h' : M} (_ : q = q') (_ : g = g') (_ : h = h')
      (φ : Step T q g h), ∃ r : Step T q' g' h', (⟨q', g', h', r⟩ : Junction T) = ⟨q, g, h, φ⟩ := by
    rintro q q' g g' h h' rfl rfl rfl φ
    exact ⟨φ, rfl⟩
  exact key (pointLabel_entry x) (by simp [sheetLabel, ht, h2]) (by simp [sheetLabel, ht, h1]) φ

open Classical in
variable (σ m) in
/-- The change of basis of the states at an entry into the reference junctions of a curve. -/
noncomputable def entryBasis (x : EntryPoint L) (p : P) (k : PointStep L T σ m x.1)
    (r : CurveStep (T := T) σ m p) : ℂ :=
  if x.1.2.2.1 then (if stepJunction k = curveJunction r then 1 else 0)
  else conj (u (stepJunction k) (Junction.flip (curveJunction r)))

open Classical in
/-- **The sum over the junctions of the curves.** For each curve the number of junctions between
its two sides. -/
theorem sum_entryJunctions_eq [Fintype V] [Fintype E] [Fintype P] (hL : L.IsCellulation)
    (hflip : ∀ (q : M × Bool) (g k : M) (b : Step T q (T.dual g) (T.dual k))
      (t : Step T (opposite q) g k),
      u (Junction.flip ⟨q, _, _, b⟩) (Junction.flip ⟨opposite q, _, _, t⟩) =
        conj (u ⟨q, _, _, b⟩ ⟨opposite q, _, _, t⟩))
    (hcol : ∀ (q : M × Bool) (g k : M) (t t' : Step T (opposite q) g k),
      ∑ b : Step T q (T.dual g) (T.dual k),
        u ⟨q, _, _, b⟩ ⟨opposite q, _, _, t⟩ * conj (u ⟨q, _, _, b⟩ ⟨opposite q, _, _, t'⟩) =
          if t = t' then 1 else 0)
    (hrow : ∀ (q : M × Bool) (g k : M) (b b' : Step T q (T.dual g) (T.dual k)),
      ∑ t : Step T (opposite q) g k,
        u ⟨q, _, _, b⟩ ⟨opposite q, _, _, t⟩ * conj (u ⟨q, _, _, b'⟩ ⟨opposite q, _, _, t⟩) =
          if b = b' then 1 else 0) :
    ∑ K : entryJunctions L T σ m, ∏ x, passWeight u K x =
      ∏ p, (Fintype.card (T.V (σ p) (m (sidePiece L (p, false)))
        (m (sidePiece L (p, true)))) : ℂ) := by
  refine Eq.trans ?_ (sum_prod_telescope (nextEntryPerm L) (fun x => (sideFace L x.1).1)
    (fun x => congrArg Prod.fst ((congrArg (sideFace L) (nextEntryPerm_apply L x)).trans
      (sideFace_next L x.1)))
    (startEntry L) (fun p => by
      simp [startEntry, sideFace_of_entersAt L (IsCurveFamily.entersAt_start p)])
    (exists_iterate_nextEntryPerm L) (entryBasis (L := L) σ m u) ?_)
  · refine Finset.sum_congr rfl fun K _ => Finset.prod_congr rfl fun x _ => ?_
    set p := (sideFace L x.1).1
    set y := nextEntryPerm L x
    have hyv : y.1 = joinPoint (L.chord x.1) := rfl
    have hp : (sideFace L y.1).1 = p := congrArg Prod.fst (sideFace_next L x.1)
    have hsheet : y.1.2.2.1 =
        bif (L.chord x.1).2.1 then !x.1.2.2.1 else x.1.2.2.1 := by
      rw [hyv, ← L.chord_sheet x.1]
      generalize L.chord x.1 = z
      obtain ⟨d, c, t, i⟩ := z
      cases c <;> rfl
    rw [passWeight, ← hyv, junctionOf_entry, junctionOf_chord_entry, Junction.flip_flip]
    rcases Bool.eq_false_or_eq_true x.1.2.2.1 with ht | ht
    · -- from the top sheet
      obtain ⟨r₀, hr₀⟩ := exists_curveJunction hL x ht (K x)
      rw [Finset.sum_eq_single r₀ (fun r _ hne => by
        rw [entryBasis, if_pos ht, if_neg, zero_mul]
        exact fun e => hne (curveJunction_injective (e.symm.trans hr₀.symm))) (by simp)]
      simp only [entryBasis, ht, if_true, hr₀, one_mul]
      rcases Bool.eq_false_or_eq_true (L.chord x.1).2.1 with hc | hc
      · simp [hc, ht, hsheet]
      · have hy : y.1.2.2.1 = true := by rw [hsheet, hc, ht]; rfl
        simp [hc, hy, apply_ite conj]
    · -- from the bottom sheet
      obtain ⟨h1, h2⟩ := gapPiece_entry_bottom L hL x ht
      rcases Bool.eq_false_or_eq_true (L.chord x.1).2.1 with hc | hc
      · -- up through a corner
        have hy : y.1.2.2.1 = true := by rw [hsheet, hc, ht]; rfl
        obtain ⟨r₀, hr₀⟩ : ∃ r : CurveStep σ m p, curveJunction r = stepJunction (K y) := by
          have := exists_curveJunction hL y hy (K y)
          rwa [hp] at this
        rw [Finset.sum_eq_single r₀ (fun r _ hne => by
          have hne' : stepJunction (K y) ≠ curveJunction r :=
            fun e => hne (curveJunction_injective (e.symm.trans hr₀.symm))
          simp [entryBasis, hy, hne']) (by simp)]
        simp only [entryBasis, hy, ht, hc, hr₀, if_true, if_false, Bool.false_eq_true, map_one,
          mul_one]
        have key : ∀ (q : M × Bool) (ga gb g k : M) (b : Step T q ga gb)
            (t : Step T (opposite q) g k), ga = T.dual g → gb = T.dual k →
            u (Junction.flip ⟨q, ga, gb, b⟩) (Junction.flip ⟨opposite q, g, k, t⟩) =
              conj (u ⟨q, ga, gb, b⟩ ⟨opposite q, g, k, t⟩) := by
          intro q ga gb g k b t e e'
          subst e e'
          exact hflip q g k b t
        obtain ⟨ψ, hψ⟩ : ∃ ψ : Step T (opposite (pointLabel L σ x.1))
            (m (sidePiece L (p, true))) (m (sidePiece L (p, false))),
            (⟨_, _, _, ψ⟩ : Junction T) = Junction.flip (stepJunction (K y)) := by
          rw [← hr₀, pointLabel_entry x]
          exact ⟨stepFlip r₀, rfl⟩
        rw [← hψ]
        refine Eq.trans ?_ (key _ _ _ _ _ (K x) ψ (by simp [sheetLabel, ht, h1, p])
          (by simp [sheetLabel, ht, h2, p]))
        congr 1
        exact (Junction.flip_flip _).symm.trans (congrArg Junction.flip hψ.symm)
      · -- along the bottom sheet
        have hy : y.1.2.2.1 = false := by rw [hsheet, hc, ht]; rfl
        obtain ⟨h3, h4⟩ := gapPiece_entry_bottom L hL y hy
        rw [hp] at h3 h4
        have key : ∀ (q qa qb : M × Bool) (A B ga gb ga' gb' : M) (b : Step T qa ga gb)
            (b' : Step T qb ga' gb'), qa = q → qb = q → ga = T.dual A → gb = T.dual B →
            ga' = T.dual A → gb' = T.dual B →
            ∑ r : Step T q B A, conj (u ⟨qa, ga, gb, b⟩ (Junction.flip ⟨q, B, A, r⟩)) *
                conj (conj (u ⟨qb, ga', gb', b'⟩ (Junction.flip ⟨q, B, A, r⟩))) =
              if (⟨qb, ga', gb', b'⟩ : Junction T) = ⟨qa, ga, gb, b⟩ then 1 else 0 := by
          intro q qa qb A B ga gb ga' gb' b b' eq₁ eq₂ e₁ e₂ e₃ e₄
          subst eq₁ eq₂ e₁ e₂ e₃ e₄
          simp only [Complex.conj_conj]
          refine ((Fintype.sum_equiv stepFlip _ _ fun r => ?_).trans (hrow _ A B b' b)).trans ?_
          · exact mul_comm _ _
          · exact if_congr ⟨fun e => by rw [e], fun e => by simpa using e⟩ rfl rfl
        simp only [entryBasis, hy, ht, hc, if_false, Bool.false_eq_true]
        rw [eq_comm]
        refine key _ _ _ _ _ _ _ _ _ (K x) (K y) (pointLabel_entry x) ?_ ?_ ?_ ?_ ?_
        · exact (pointLabel_entry y).trans (by rw [hp])
        all_goals simp [sheetLabel, ht, hy, h1, h2, h3, h4, p]
  · intro x r r'
    rcases Bool.eq_false_or_eq_true x.1.2.2.1 with ht | ht
    · obtain ⟨h1, h2⟩ := gapPiece_entry_top L hL x ht
      simp only [entryBasis, ht, if_true, apply_ite conj, map_one, map_zero]
      refine (sum_junction_congr (q' := (σ (sideFace L x.1).1, false))
        (g' := m (sidePiece L ((sideFace L x.1).1, false)))
        (h' := m (sidePiece L ((sideFace L x.1).1, true))) (pointLabel_entry x)
        (by simp [sheetLabel, ht, h2]) (by simp [sheetLabel, ht, h1])
        fun J => (if J = curveJunction r then (1 : ℂ) else 0) *
          (if J = curveJunction r' then 1 else 0)).trans ?_
      simp [curveJunction, eq_comm]
    · obtain ⟨h1, h2⟩ := gapPiece_entry_bottom L hL x ht
      simp only [entryBasis, ht, if_false, Bool.false_eq_true, Complex.conj_conj]
      refine (sum_junction_congr (q' := (σ (sideFace L x.1).1, false))
        (g' := T.dual (m (sidePiece L ((sideFace L x.1).1, true))))
        (h' := T.dual (m (sidePiece L ((sideFace L x.1).1, false)))) (pointLabel_entry x)
        (by simp [sheetLabel, ht, h1]) (by simp [sheetLabel, ht, h2])
        fun J => conj (u J (Junction.flip (curveJunction r))) *
          u J (Junction.flip (curveJunction r'))).trans ?_
      refine ((Finset.sum_congr rfl fun b _ => mul_comm _ _).trans
        (hcol (σ (sideFace L x.1).1, false) _ _ (stepFlip r') (stepFlip r))).trans ?_
      exact if_congr ⟨fun e => (stepFlip.injective e).symm, fun e => by rw [e]⟩ rfl rfl

end LatticeConjectures.Modular
