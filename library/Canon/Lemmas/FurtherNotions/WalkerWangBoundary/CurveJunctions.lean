/-
The sum over the junctions of any plaquette curves between the pieces.
-/
import Canon.Lemmas.FurtherNotions.WalkerWangBoundary.PieceWeight

/-!
# The junctions along the curves

The pieces beside an entry of a curve are those on its two sides, so the sum over the junctions of
the curves gives for each curve the number of junctions between its two sides, for any plaquette
curves.

## Main results

* `FurtherNotions.WalkerWang.gapPiece_entry_top`, `FurtherNotions.WalkerWang.gapPiece_entry_bottom`: the
  pieces beside an entry.
* `FurtherNotions.WalkerWang.sum_entryJunctions_eq`: the sum over the junctions.
-/

namespace FurtherNotions.WalkerWang

open CombinatorialMapB LatticeConjectures LatticeConjectures.Modular
open scoped ComplexConjugate

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} (L : PlaquetteCurves Γ P)

/-- In the top sheet an entry has its own side before it and the other after it. -/
theorem gapPiece_entry_top (x : EntryPoint L) (ht : x.1.2.2.1 = true) :
    gapPiece L (gapBefore L x.1) = sidePiece L ((sideFace L x.1).1, true) ∧
      gapPiece L (gapAfter L x.1) = sidePiece L ((sideFace L x.1).1, false) := by
  constructor
  · have h := gapPiece_sideGap L x.1
    rw [sideGap, if_pos ht] at h
    rw [h, show sideFace L x.1 = ((sideFace L x.1).1, true) from Prod.ext rfl x.2]
  · have h := gapPiece_sideGap L (L.chord x.1)
    rw [sideGap, if_pos ((L.chord_sheet x.1).trans ht), sideFace_chord_entry] at h
    rw [gapPiece_gapAfter, h]

/-- In the bottom sheet an entry has its own side after it and the other before it. -/
theorem gapPiece_entry_bottom (x : EntryPoint L) (ht : x.1.2.2.1 = false) :
    gapPiece L (gapAfter L x.1) = sidePiece L ((sideFace L x.1).1, true) ∧
      gapPiece L (gapBefore L x.1) = sidePiece L ((sideFace L x.1).1, false) := by
  constructor
  · have h := gapPiece_sideGap L x.1
    rw [sideGap, if_neg (ne_true_of_eq_false ht)] at h
    rw [h, show sideFace L x.1 = ((sideFace L x.1).1, true) from Prod.ext rfl x.2]
  · have h := gapPiece_sideGap L (L.chord x.1)
    rw [sideGap, if_neg (ne_true_of_eq_false ((L.chord_sheet x.1).trans ht)),
      sideFace_chord_entry] at h
    rw [← h, gapPiece_gapAfter, L.chord_chord]

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {L} {σ : P → M}
  {m : Quot L.AreAdjacent → M}

/-- The states of an entry in the top sheet are the reference junctions. -/
theorem exists_curveJunction (x : EntryPoint L) (ht : x.1.2.2.1 = true)
    (φ : PointStep L T σ m x.1) :
    ∃ r : CurveStep σ m (sideFace L x.1).1, curveJunction r = stepJunction φ := by
  obtain ⟨h1, h2⟩ := gapPiece_entry_top L x ht
  have key : ∀ {q q' : M × Bool} {g g' h h' : M} (_ : q = q') (_ : g = g') (_ : h = h')
      (φ : Step T q g h), ∃ r : Step T q' g' h', (⟨q', g', h', r⟩ : Junction T) = ⟨q, g, h, φ⟩ := by
    rintro q q' g g' h h' rfl rfl rfl φ
    exact ⟨φ, rfl⟩
  exact key (pointLabel_entry x) (by simp [sheetLabel, ht, h2]) (by simp [sheetLabel, ht, h1]) φ

open Classical in
/-- **The sum over the junctions of the curves.** For each curve the number of junctions between
its two sides. -/
theorem sum_entryJunctions_eq [Fintype P] (u : Junction T → Junction T → ℂ)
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
      obtain ⟨r₀, hr₀⟩ := exists_curveJunction x ht (K x)
      rw [Finset.sum_eq_single r₀ (fun r _ hne => by
        rw [entryBasis, if_pos ht, if_neg, zero_mul]
        exact fun e => hne (curveJunction_injective (e.symm.trans hr₀.symm))) (by simp)]
      simp only [entryBasis, ht, if_true, hr₀, one_mul]
      rcases Bool.eq_false_or_eq_true (L.chord x.1).2.1 with hc | hc
      · simp [hc, ht, hsheet]
      · have hy : y.1.2.2.1 = true := by rw [hsheet, hc, ht]; rfl
        simp [hc, hy, apply_ite conj]
    · -- from the bottom sheet
      obtain ⟨h1, h2⟩ := gapPiece_entry_bottom L x ht
      rcases Bool.eq_false_or_eq_true (L.chord x.1).2.1 with hc | hc
      · -- up through a corner
        have hy : y.1.2.2.1 = true := by rw [hsheet, hc, ht]; rfl
        obtain ⟨r₀, hr₀⟩ : ∃ r : CurveStep σ m p, curveJunction r = stepJunction (K y) := by
          have := exists_curveJunction y hy (K y)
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
        obtain ⟨h3, h4⟩ := gapPiece_entry_bottom L y hy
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
    · obtain ⟨h1, h2⟩ := gapPiece_entry_top L x ht
      simp only [entryBasis, ht, if_true, apply_ite conj, map_one, map_zero]
      refine (sum_junction_congr (q' := (σ (sideFace L x.1).1, false))
        (g' := m (sidePiece L ((sideFace L x.1).1, false)))
        (h' := m (sidePiece L ((sideFace L x.1).1, true))) (pointLabel_entry x)
        (by simp [sheetLabel, ht, h2]) (by simp [sheetLabel, ht, h1])
        fun J => (if J = curveJunction r then (1 : ℂ) else 0) *
          (if J = curveJunction r' then 1 else 0)).trans ?_
      simp [curveJunction, eq_comm]
    · obtain ⟨h1, h2⟩ := gapPiece_entry_bottom L x ht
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

end FurtherNotions.WalkerWang
