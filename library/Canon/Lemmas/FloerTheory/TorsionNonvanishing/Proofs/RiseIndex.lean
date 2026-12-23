/-
The risen generators of a winding over the generators with the dual circle in place.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Generators
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.ThetaTriple
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Rise

/-!
# Risen generators and those of the dual circle

Off the circle of the index `j` the windings of `A` and of `A - j` have the same crossings.  A
crossing of the dual circle of `j` is at the angle of a radius of the near part, and at each level
of turns of the rising piece the wound circle has one crossing on this radius.  So the generators
of `A` risen at `j` are those of `A - j` with a level.

## Main definitions

* `FloerTheory.TorsionNonvanishing.WindFrame.IsRiseOf`: an index of `A` rises from one of `A - j`.

## Main results

* `FloerTheory.TorsionNonvanishing.WindFrame.exists_isRiseOf`: each rises to each level.
* `FloerTheory.TorsionNonvanishing.WindFrame.exists_isRiseOf_of_wound`: crossings on the rising piece.
* `FloerTheory.TorsionNonvanishing.WindFrame.IsSmallTranslate.isRisenAt_iff_exists_isRiseOf`: and
  these are the risen generators.
-/

open scoped Manifold ContDiff Topology Real
open Set Function HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Surgery

noncomputable section

namespace FloerTheory.TorsionNonvanishing.WindFrame

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {d k : ℕ} (F : WindFrame X d k)
  {A : Finset (Fin k)} {n : ℤ} {h : Fin d → ℝ → ℝ} {j : Fin k}

/-- The index `c` of `A` rises from the index `c'` of `A - j` at the angle `x` to the level `l`:
they agree off the circle of `j`, where the straight crossing is replaced by the risen one. -/
def IsRiseOf (j : Fin k) (c : F.GeneratorIndex A n) (c' : F.GeneratorIndex (A.erase j) n)
    (x : ℝ) (l : ℤ) : Prop :=
  c.1.1 = c'.1.1 ∧ (∀ q, q ≠ F.idx j → c.1.2 q = c'.1.2 q) ∧
    c.1.2 (F.idx j) = .wound j .rise x l ∧ c'.1.2 (F.idx j) = .straight x

/-- Taking an index out keeps the crossings of the other circles. -/
theorem crossings_erase {q : Fin d} (hq : q ≠ F.idx j) (a : Fin d) :
    F.crossings (A.erase j) n q a = F.crossings A n q a := by
  have hlev : F.straightLevel (A.erase j) q a = F.straightLevel A q a := by
    by_cases hr : q ∈ range F.idx
    · obtain ⟨i, rfl⟩ := hr
      have hij : i ≠ j := fun e => hq (e ▸ rfl)
      simp [straightLevel, F.idx.injective.extend_apply, Finset.mem_erase, hij]
    · simp only [straightLevel]
      rw [extend_apply' _ _ _ hr, extend_apply' _ _ _ hr]
  ext (s | ⟨i, P, x, l⟩)
  · simp [crossings, hlev]
  · simp only [crossings, mem_ofPred_eq]
    constructor
    · rintro ⟨hi, rest⟩
      exact ⟨Finset.mem_of_mem_erase hi, rest⟩
    · rintro ⟨hi, rfl, rest⟩
      exact ⟨Finset.mem_erase.2 ⟨fun e => hq (e ▸ rfl), hi⟩, rfl, rest⟩

/-- And their points. -/
theorem crossingPoint_erase {q : Fin d} (hq : q ≠ F.idx j) (c : Crossing k) :
    F.crossingPoint (A.erase j) n h q c = F.crossingPoint A n h q c := by
  cases c with
  | straight s => simp only [crossingPoint, F.windBand_erase A n hq]
  | wound i P x l => rfl

/-- And their circles. -/
theorem family_erase {q : Fin d} (hq : q ≠ F.idx j) :
    F.family (A.erase j) n h q = F.family A n h q := by
  rw [family, family, F.windBand_erase A n hq]

/-- A crossing of the circle in place of the wound one is straight, at the angle of a radius. -/
theorem exists_straight_of_erase (c' : F.GeneratorIndex (A.erase j) n) :
    ∃ x, c'.1.2 (F.idx j) = .straight x ∧ x ∈ Ico 0 (2 * π) ∧
      x ∈ F.nearLevel j (c'.1.1 (F.idx j)) := by
  have h := c'.2 (F.idx j)
  cases hc : c'.1.2 (F.idx j) with
  | straight x =>
    rw [hc] at h
    exact ⟨x, rfl, h.1, by
      simpa [straightLevel, F.idx.injective.extend_apply] using h.2⟩
  | wound i P x l =>
    rw [hc] at h
    exact absurd (F.idx.injective h.2.1 ▸ h.1) (Finset.notMem_erase j A)

/-- **Each index of `A - j` rises to each level.** -/
theorem exists_isRiseOf (hj : j ∈ A) (c' : F.GeneratorIndex (A.erase j) n) {l : ℤ}
    (hl : l ∈ Piece.rise.levels n) :
    ∃ (c : F.GeneratorIndex A n) (x : ℝ), F.IsRiseOf j c c' x l := by
  classical
  obtain ⟨x, hx, hxI, hxa⟩ := F.exists_straight_of_erase c'
  refine ⟨⟨(c'.1.1, update c'.1.2 (F.idx j) (.wound j .rise x l)), fun q => ?_⟩, x, rfl,
    fun q hq => update_of_ne hq _ _, update_self _ _ _, hx⟩
  show update c'.1.2 (F.idx j) (Crossing.wound j .rise x l) q ∈ F.crossings A n q (c'.1.1 q)
  rcases eq_or_ne q (F.idx j) with rfl | hq
  · rw [update_self]
    exact ⟨hj, rfl, hxI, by simpa [pieceLevel] using hxa, hl⟩
  · rw [update_of_ne hq, ← F.crossings_erase hq]
    exact c'.2 q

/-- **An index with a crossing on the rising piece of `j` is a rise.** -/
theorem exists_isRiseOf_of_wound {c : F.GeneratorIndex A n} {x : ℝ} {l : ℤ}
    (hc : c.1.2 (F.idx j) = .wound j .rise x l) :
    ∃ c' : F.GeneratorIndex (A.erase j) n, F.IsRiseOf j c c' x l := by
  classical
  obtain ⟨-, -, hx, hxP, -⟩ := hc ▸ c.2 (F.idx j)
  refine ⟨⟨(c.1.1, update c.1.2 (F.idx j) (.straight x)), fun q => ?_⟩, rfl,
    fun q hq => (update_of_ne hq _ _).symm, hc, update_self _ _ _⟩
  show update c.1.2 (F.idx j) (Crossing.straight x) q ∈ F.crossings (A.erase j) n q (c.1.1 q)
  rcases eq_or_ne q (F.idx j) with rfl | hq
  · rw [update_self]
    refine ⟨hx, ?_⟩
    simpa [straightLevel, F.idx.injective.extend_apply, pieceLevel] using hxP
  · rw [update_of_ne hq, F.crossings_erase hq]
    exact c.2 q

/-- The level of a rise is among those of the piece, the angle in the first period on a radius. -/
theorem IsRiseOf.mem {c : F.GeneratorIndex A n} {c' : F.GeneratorIndex (A.erase j) n} {x : ℝ}
    {l : ℤ} (hc : F.IsRiseOf j c c' x l) :
    x ∈ Ico 0 (2 * π) ∧ x ∈ F.nearLevel j (c.1.1 (F.idx j)) ∧ l ∈ Piece.rise.levels n := by
  obtain ⟨-, -, hw, -⟩ := hc
  obtain ⟨-, -, hx, hxP, hl⟩ := hw ▸ c.2 (F.idx j)
  exact ⟨hx, by simpa [pieceLevel] using hxP, hl⟩

/-- Two rises of one index to one level are equal. -/
theorem IsRiseOf.eq {c e : F.GeneratorIndex A n} {c' : F.GeneratorIndex (A.erase j) n} {x y : ℝ}
    {l : ℤ} (hc : F.IsRiseOf j c c' x l) (he : F.IsRiseOf j e c' y l) : c = e := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hc
  obtain ⟨g₁, g₂, g₃, g₄⟩ := he
  obtain rfl : x = y := by
    have := h₄.symm.trans g₄
    cases this
    rfl
  refine Subtype.ext (Prod.ext (h₁.trans g₁.symm) (funext fun q => ?_))
  rcases eq_or_ne q (F.idx j) with rfl | hq
  · rw [h₃, g₃]
  · rw [h₂ q hq, g₂ q hq]

variable {F} [RiemannSurface X]

/-- **The risen generators are the rises.** -/
theorem IsSmallTranslate.isRisenAt_iff_exists_isRiseOf (hh : F.IsSmallTranslate n h) (hj : j ∈ A)
    (c : F.GeneratorIndex A n) :
    F.IsRisenAt n h j (SymmetricProductSpace.mk fun q => F.crossingPoint A n h q (c.1.2 q)) ↔
      ∃ c' x l, F.IsRiseOf j c c' x l := by
  classical
  constructor
  · rintro ⟨v, hv, t, ht, p, hp⟩
    obtain ⟨e, he⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 hv.symm
    have hpe : F.dual j (F.windAngle n h j t, t) =
        F.crossingPoint A n h (e p) (c.1.2 (e p)) := hp.symm.trans (congrFun he p)
    have ht1 : |t| < 1 := _root_.abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hpt : ∃ u, F.family A n h (e p) u = F.dual j (F.windAngle n h j t, t) :=
      hpe ▸ ((hh.bijOn_crossingPoint A _ _).mapsTo (c.2 (e p))).1
    obtain ⟨u, hu⟩ := hpt
    have hidx : e p = F.idx j :=
      F.eq_idx_of_windBand_eq_dual (q := (_, t)) (hh.abs_lt (e p) _) ht1 hu
    rw [hidx] at hpe
    have hc := c.2 (F.idx j)
    cases hcj : c.1.2 (F.idx j) with
    | straight s =>
      rw [hcj] at hpe hc
      obtain ⟨-, hs⟩ := hc
      rw [F.straightLevel_idx_of_mem hj] at hs
      obtain ⟨q, hq, hqe⟩ := F.level_middle j _ s hs _ (hh.abs_lt (F.idx j) s)
      rw [crossingPoint, F.windBand_eq_band_of_mem_level hj hs (hh.abs_lt _ _), hqe] at hpe
      have := ((F.isBand_dual j).injective _ q ht1 (hq.trans (by norm_num)) hpe).1
      simp only at this
      rw [← this] at hq
      linarith [(_root_.abs_lt.1 hq).1, ht.2]
    | wound i P x l =>
      rw [hcj] at hpe hc
      obtain ⟨-, hi, hx, hxP, hl⟩ := hc
      obtain rfl := F.idx.injective hi
      obtain ⟨htP, -⟩ := hh.crossingHeight_spec hx hxP hl
      have := ((F.isBand_dual i).injective _ _ ht1
        ((Piece.abs_lt_of_mem_Icc (Ioo_subset_Icc_self htP)).trans (by norm_num)) hpe).1
      simp only at this
      rw [← this] at htP
      obtain rfl : P = .rise := by
        obtain ⟨h₁, h₂⟩ := htP
        cases P <;> simp only [Piece.lo, Piece.hi] at h₁ h₂ <;>
          first
          | rfl
          | linarith [ht.1, ht.2]
      obtain ⟨c', hc'⟩ := F.exists_isRiseOf_of_wound hcj
      exact ⟨c', x, l, hc'⟩
  · rintro ⟨c', x, l, hc⟩
    obtain ⟨hx, hxP, hl⟩ := IsRiseOf.mem F hc
    obtain ⟨ht, hσ⟩ := hh.crossingHeight_spec (P := .rise) hx
      (by simpa [pieceLevel] using hxP) hl
    refine ⟨_, rfl, _, Ioo_subset_Icc_self ht, F.idx j, ?_⟩
    rw [hc.2.2.1, crossingPoint, hσ, (F.isBand_dual j).periodic_int]

end FloerTheory.TorsionNonvanishing.WindFrame

end
