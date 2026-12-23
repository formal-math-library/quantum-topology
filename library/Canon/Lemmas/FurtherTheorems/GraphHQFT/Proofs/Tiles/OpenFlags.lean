/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Tiles.Pattern
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Tiles.Pieces
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.CollarSystem.FlagSigns

/-!
# Opening slits in the triangles of a flag complex

Every triangle of a flag complex is cut into pieces, and the slits of some triangles are opened.
The pieces are glued along their edges but for the sides of the open slits.

## Main definitions

* `FurtherTheorems.GraphHQFT.slitTri`, `slitMate`: the pieces and their gluing.

## Main results

* `FurtherTheorems.GraphHQFT.eqvGen_of_slitTri_eq`: nothing else is identified.
-/

open Set
open Relation (EqvGen)
open FieldTheoryResults.Orbifold (FlagComplex)

noncomputable section

namespace FurtherTheorems.GraphHQFT

/-- A step across an edge, from the weights at its ends. -/
theorem glueStep_of_eq {T : Type} {mate : T × Fin 3 → Option (T × Fin 3)} {t t' : T} {k k' : Fin 3}
    (h : mate (t, k) = some (t', k')) {y y' : stdSimplex ℝ (Fin 3)} (hk : y k = 0) (hk' : y' k' = 0)
    (h₀ : y (k.succAbove 0) = y' (k'.succAbove 0)) (h₁ : y (k.succAbove 1) = y' (k'.succAbove 1)) :
    GlueStep mate (t, y) (t', y') := by
  obtain ⟨q, rfl⟩ := stdSimplex.exists_map_succAbove_eq k y hk
  refine ⟨k, k', q, h, rfl, stdSimplex.ext (funext fun i => ?_)⟩
  rcases Fin.eq_self_or_eq_succAbove k' i with rfl | ⟨l, rfl⟩
  · exact hk'.trans (stdSimplex.map_succAbove_apply_self _ q).symm
  · have e : ∀ l, stdSimplex.map k.succAbove q (k.succAbove l) =
        stdSimplex.map k'.succAbove q (k'.succAbove l) := fun l =>
      (stdSimplex.map_succAbove_apply k q l).trans (stdSimplex.map_succAbove_apply k' q l).symm
    fin_cases l
    exacts [h₀.symm.trans (e 0), h₁.symm.trans (e 1)]

variable {S : BordismB.ClosedOrientedManifold 2} {F : Type} (K : FlagComplex S.carrier F)
  (χ : F → Bool)

/-- The pieces of the triangles, with the slits of those in `χ` opened. -/
def slitTri (a : F × Piece) : C(stdSimplex ℝ (Fin 3), S.carrier) :=
  (K.tri a.1).comp (piecePlace (χ a.1) a.2)

/-- The edge glued to an edge, none for a side of an open slit. -/
def slitMate : (F × Piece) × Fin 3 → Option ((F × Piece) × Fin 3)
  | ((f, none), k) => some (![((f, some (false, true)), 1), ((f, some (true, true)), 1),
      ((K.adj 2 f, none), 2)] k)
  | ((f, some (b, false)), k) => some (![((f, some (!b, false)), 0), ((f, some (b, true)), 2),
      ((K.adj (farCorner b) f, some (b, false)), 2)] k)
  | ((f, some (b, true)), k) => ![bif χ f then none else some ((f, some (!b, true)), 0),
      some ((f, none), farCorner b), some ((f, some (b, false)), 1)] k

/-- The signs of the pieces, from those of the triangles. -/
def slitPositive (o : F → Bool) : F × Piece → Bool
  | (f, none) => o f
  | (f, some (b, _)) => o f == !b

theorem slitMate_symm (a b : (F × Piece) × Fin 3) (h : slitMate K χ a = some b) :
    slitMate K χ b = some a := by
  obtain ⟨⟨f, - | ⟨c, - | -⟩⟩, k⟩ := a <;> fin_cases k
  all_goals simp only [slitMate] at h
  on_goal 7 =>
    cases hf : χ f <;> simp [hf] at h
    subst h
    simp [slitMate, hf]
  all_goals obtain rfl := Option.some.inj h
  on_goal 7 => cases c <;> rfl
  all_goals simp [slitMate, K.adj_adj, farCorner]

theorem slitMate_ne (h : ∀ j f, K.adj j f ≠ f) (a : (F × Piece) × Fin 3) :
    slitMate K χ a ≠ some a := by
  obtain ⟨⟨f, - | ⟨c, - | -⟩⟩, k⟩ := a <;> fin_cases k
  on_goal 7 => cases hf : χ f <;> simp [slitMate, hf]
  all_goals simp [slitMate, h]

theorem slitMate_eq_none {a : (F × Piece) × Fin 3} :
    slitMate K χ a = none ↔ ∃ f b, χ f = true ∧ a = ((f, some (b, true)), 0) := by
  obtain ⟨⟨f, - | ⟨c, - | -⟩⟩, k⟩ := a <;> fin_cases k
  on_goal 7 => cases hf : χ f <;> simp [slitMate, hf]
  all_goals simp [slitMate]

theorem slitPositive_direction {o : F → Bool} (ho : ∀ j f, o (K.adj j f) = !o f)
    (a b : (F × Piece) × Fin 3) (h : slitMate K χ a = some b) :
    (slitPositive o a.1 == decide (a.2 = 1)) = !(slitPositive o b.1 == decide (b.2 = 1)) := by
  obtain ⟨⟨f, - | ⟨c, - | -⟩⟩, k⟩ := a <;> fin_cases k
  all_goals simp only [slitMate] at h
  on_goal 7 =>
    cases hf : χ f <;> simp [hf] at h
    subst h
    cases c <;> cases hf : o f <;> simp [slitPositive, hf]
  all_goals obtain rfl := Option.some.inj h
  all_goals cases hf : o f
  all_goals simp [slitPositive, hf, ho, farCorner]
  all_goals cases c <;> simp

/-- Equal points of the pieces of one triangle are identified by the gluing. -/
theorem eqvGen_of_piecePlace_eq {f : F} {p p' : Piece} {y y' : stdSimplex ℝ (Fin 3)}
    (h : piecePlace (χ f) p y = piecePlace (χ f) p' y') :
    EqvGen (GlueStep (slitMate K χ)) ((f, p), y) ((f, p'), y') := by
  -- points on one side of the slit
  have side : ∀ {b : Bool} {y y' : stdSimplex ℝ (Fin 3)},
      piecePlace (χ f) (some (b, false)) y = piecePlace (χ f) (some (b, true)) y' →
      GlueStep (slitMate K χ) ((f, some (b, false)), y) ((f, some (b, true)), y') := by
    intro b y y' h
    obtain ⟨h₁, h₂⟩ := eq_of_piecePlace_eq h
    simp only [pieceFar, pieceHeight, cond_true, cond_false] at h₁ h₂
    have hs := sum_three y
    have hs' := sum_three y'
    have h₃ := stdSimplex.zero_le y 1
    have h₄ := stdSimplex.zero_le y' 2
    exact glueStep_of_eq (k := 1) (k' := 2) rfl (by linarith) (by linarith)
      (by show y 0 = y' 0; linarith) (by show y 2 = y' 1; linarith)
  -- the piece at the side of the corners `0` and `1`
  have base : ∀ {b : Bool} {y y' : stdSimplex ℝ (Fin 3)},
      piecePlace (χ f) (some (b, true)) y = piecePlace (χ f) none y' →
      GlueStep (slitMate K χ) ((f, some (b, true)), y) ((f, none), y') := by
    intro b y y' h
    obtain ⟨h₁, h₂⟩ := eq_of_piecePlace_eq_none h
    simp only [pieceFar, pieceHeight, cond_true] at h₁ h₂
    have hs := sum_three y
    have hs' := sum_three y'
    have h₃ := stdSimplex.zero_le y 1
    have h₄ := stdSimplex.zero_le y' (farCorner b)
    refine glueStep_of_eq (k := 1) (k' := farCorner b) rfl (by linarith) (by linarith) ?_ ?_
    · cases b
      · show y 0 = y' 1
        change y 1 / 3 + 4 * y 2 / 9 = y' 0 + 4 * y' 2 / 9 at h₁
        change 0 ≤ y' 0 at h₄
        linarith
      · show y 0 = y' 0
        change y 1 / 3 + 4 * y 2 / 9 = y' 1 + 4 * y' 2 / 9 at h₁
        change 0 ≤ y' 1 at h₄
        linarith
    · cases b <;> show y 2 = y' 2 <;> linarith
  -- the two sides of the segment from the slit to the corner `2`
  have top : ∀ {b : Bool} {y y' : stdSimplex ℝ (Fin 3)},
      piecePlace (χ f) (some (b, false)) y = piecePlace (χ f) (some (!b, false)) y' →
      GlueStep (slitMate K χ) ((f, some (b, false)), y) ((f, some (!b, false)), y') := by
    intro b y y' h
    obtain ⟨h₀, h₀', h₁, h₂, -⟩ := eq_zero_of_piecePlace_eq h
    simp only [pieceFar, pieceHeight, cond_false] at h₁ h₂
    exact glueStep_of_eq (mate := slitMate K χ) (k := 0) (k' := 0) rfl h₀ h₀'
      (by show y 1 = y' 1; linarith) (by show y 2 = y' 2; linarith)
  have same : ∀ {b c c' : Bool} {y y' : stdSimplex ℝ (Fin 3)},
      piecePlace (χ f) (some (b, c)) y = piecePlace (χ f) (some (b, c')) y' →
      EqvGen (GlueStep (slitMate K χ)) ((f, some (b, c)), y) ((f, some (b, c')), y') := by
    intro b c c' y y' h
    have key : c = c' → y = y' := by
      rintro rfl
      obtain ⟨h₁, h₂⟩ := eq_of_piecePlace_eq h
      have hs := sum_three y
      have hs' := sum_three y'
      refine stdSimplex.ext (funext fun i => ?_)
      cases c <;> simp only [pieceFar, pieceHeight, cond_true, cond_false] at h₁ h₂ <;>
        fin_cases i <;> simp <;> linarith
    cases c <;> cases c'
    · rw [key rfl]; exact .refl _
    · exact .rel _ _ (side h)
    · exact (EqvGen.rel _ _ (side h.symm)).symm
    · rw [key rfl]; exact .refl _
  have base' : ∀ {b c : Bool} {y y' : stdSimplex ℝ (Fin 3)},
      piecePlace (χ f) (some (b, c)) y = piecePlace (χ f) none y' →
      EqvGen (GlueStep (slitMate K χ)) ((f, some (b, c)), y) ((f, none), y') := by
    intro b c y y' h
    cases c
    · obtain ⟨h₁, h₂⟩ := eq_of_piecePlace_eq_none h
      simp only [pieceFar, pieceHeight, cond_false] at h₁ h₂
      have h₃ := stdSimplex.zero_le y 1
      have h₄ := stdSimplex.zero_le y 2
      have h₅ := stdSimplex.zero_le y' (farCorner b)
      have e : piecePlace (χ f) (some (b, false)) y =
          piecePlace (χ f) (some (b, true)) (stdSimplex.vertex 0) := by
        refine piecePlace_eq ?_ ?_ <;> simp [pieceFar, pieceHeight] <;> linarith
      exact (same e).trans _ _ _ (.rel _ _ (base (e.symm.trans h)))
    · exact .rel _ _ (base h)
  have cross : ∀ {b c c' : Bool} {y y' : stdSimplex ℝ (Fin 3)},
      piecePlace (χ f) (some (b, c)) y = piecePlace (χ f) (some (!b, c')) y' →
      EqvGen (GlueStep (slitMate K χ)) ((f, some (b, c)), y) ((f, some (!b, c')), y') := by
    intro b c c' y y' h
    obtain ⟨h₀, -, -, -, hχ⟩ := eq_zero_of_piecePlace_eq h
    have e := piecePlace_not (b := b) h₀ hχ
    refine EqvGen.trans _ ((f, some (!b, c)), y) _ ?_ (same (e.symm.trans h))
    cases c
    · exact .rel _ _ (top e)
    have hs := sum_three y
    have h₁ := stdSimplex.zero_le y 1
    have h₂ := stdSimplex.zero_le y 2
    cases hf : χ f
    · exact .rel _ _ (glueStep_of_eq (k := 0) (k' := 0) (by simp [slitMate, hf]) h₀ h₀ rfl rfl)
    rcases holeWidth_eq_zero_iff.1 (hχ hf) with ht | ht <;>
      simp only [pieceHeight, cond_true] at ht
    · have e₂ : ∀ b, piecePlace (χ f) (some (b, true)) y =
          piecePlace (χ f) none (stdSimplex.vertex 2) := fun b => by
        refine ext_farCorner b ?_ ?_
        · rw [piecePlace_far, squeeze_eq_one (hχ hf), piecePlace_none]
          cases b <;> simp [pieceFar, farCorner] <;> linarith
        · show y 1 / 3 + y 2 / 9 = (stdSimplex.vertex 2 : stdSimplex ℝ (Fin 3)) 2 / 9
          simp
          linarith
      exact (base' (e₂ b)).trans _ _ _ (base' (e₂ !b)).symm
    · have e₁ : ∀ b, piecePlace (χ f) (some (b, true)) y =
          piecePlace (χ f) (some (b, false)) (stdSimplex.vertex 2) := fun b => by
        refine piecePlace_eq ?_ ?_ <;> simp [pieceFar, pieceHeight] <;> linarith
      exact (same (e₁ b)).trans _ _ _ ((EqvGen.rel _ _
        (top ((e₁ b).symm.trans (e.trans (e₁ !b))))).trans _ _ _ (same (e₁ !b)).symm)
  rcases p with - | ⟨b, c⟩ <;> rcases p' with - | ⟨b', c'⟩
  · have h₀ : y 0 + 4 * y 2 / 9 = y' 0 + 4 * y' 2 / 9 :=
      congrArg (fun w : stdSimplex ℝ (Fin 3) => w 0) h
    have h₂ : y 2 / 9 = y' 2 / 9 := congrArg (fun w : stdSimplex ℝ (Fin 3) => w 2) h
    rw [ext_farCorner false (show y 0 = y' 0 by linarith) (by linarith)]
    exact .refl _
  · exact (base' h.symm).symm
  · exact base' h
  · rcases Bool.eq_or_eq_not b' b with rfl | rfl
    exacts [same h, cross h]

/-- Glued edges agree. -/
theorem slitTri_edge (a b : (F × Piece) × Fin 3) (h : slitMate K χ a = some b)
    (q : stdSimplex ℝ (Fin 2)) : slitTri K χ a.1 (stdSimplex.map a.2.succAbove q) =
      slitTri K χ b.1 (stdSimplex.map b.2.succAbove q) := by
  have e₀ : ∀ k : Fin 3, stdSimplex.map k.succAbove q k = 0 := fun k =>
    stdSimplex.map_succAbove_apply_self k q
  have e : ∀ (k : Fin 3) l, stdSimplex.map k.succAbove q (k.succAbove l) = q l := fun k l =>
    stdSimplex.map_succAbove_apply k q l
  have e01 : stdSimplex.map (Fin.succAbove (0 : Fin 3)) q 1 = q 0 := e 0 0
  have e02 : stdSimplex.map (Fin.succAbove (0 : Fin 3)) q 2 = q 1 := e 0 1
  have e10 : stdSimplex.map (Fin.succAbove (1 : Fin 3)) q 0 = q 0 := e 1 0
  have e12 : stdSimplex.map (Fin.succAbove (1 : Fin 3)) q 2 = q 1 := e 1 1
  have e20 : stdSimplex.map (Fin.succAbove (2 : Fin 3)) q 0 = q 0 := e 2 0
  have e21 : stdSimplex.map (Fin.succAbove (2 : Fin 3)) q 1 = q 1 := e 2 1
  have hq : q 0 + q 1 = 1 := (Fin.sum_univ_two _).symm.trans q.2.2
  have hq₀ := stdSimplex.zero_le q 0
  have hq₁ := stdSimplex.zero_le q 1
  have base : ∀ c b, piecePlace c none (stdSimplex.map (farCorner b).succAbove q) =
      piecePlace c (some (b, true)) (stdSimplex.map (Fin.succAbove 1) q) := fun c b => by
    have h₂ : stdSimplex.map (farCorner b).succAbove q 2 = q 1 := by cases b <;> exact e _ 1
    have ht : pieceHeight true (stdSimplex.map (Fin.succAbove (1 : Fin 3)) q) = q 1 / 9 := by
      simp only [pieceHeight, cond_true, e12, e₀]; ring
    refine ext_farCorner b ?_ ?_
    · rw [piecePlace_none, e₀, h₂, piecePlace_far, ht,
        squeeze_eq_one (holeWidth_eq_zero_iff.2 (.inl (by linarith)))]
      simp only [pieceFar, cond_true, e12, e₀]; ring
    · exact (congrArg (· / 9) h₂).trans ht.symm
  have side : ∀ c b, piecePlace c (some (b, false)) (stdSimplex.map (Fin.succAbove 1) q) =
      piecePlace c (some (b, true)) (stdSimplex.map (Fin.succAbove 2) q) := fun c b =>
    piecePlace_eq (by simp only [pieceFar, cond_true, cond_false, e12, e21, e₀]; ring)
      (by simp only [pieceHeight, cond_true, cond_false, e12, e21, e₀]; ring)
  obtain ⟨⟨f, - | ⟨c, - | -⟩⟩, k⟩ := a <;> fin_cases k
  all_goals simp only [slitMate] at h
  on_goal 7 =>
    cases hf : χ f <;> simp [hf] at h
    subst h
    refine congrArg (K.tri f) (piecePlace_not (e₀ 0) fun h' => ?_)
    rw [hf] at h'
    cases h'
  all_goals obtain rfl := Option.some.inj h
  · exact congrArg (K.tri f) (base (χ f) false)
  · exact congrArg (K.tri f) (base (χ f) true)
  · refine K.tri_eq_tri_iff.2 ⟨rfl, .rel _ _ ⟨2, ?_, rfl⟩⟩
    exact (congrArg (· / 9) (e₀ 2)).trans (zero_div 9)
  · refine congrArg (K.tri f) (piecePlace_not (e₀ 0) fun _ => holeWidth_eq_zero_iff.2 (.inr ?_))
    show 1 / 3 ≤ stdSimplex.map (Fin.succAbove (0 : Fin 3)) q 1 +
      stdSimplex.map (Fin.succAbove (0 : Fin 3)) q 2 / 3
    rw [e01, e02]
    linarith
  · exact congrArg (K.tri f) (side (χ f) c)
  · have hfar : ∀ d, piecePlace d (some (c, false)) (stdSimplex.map (Fin.succAbove 2) q)
        (farCorner c) = 0 := fun d => by
      rw [piecePlace_far]
      simp only [pieceFar, cond_false, e₀, zero_div, zero_mul]
    exact K.tri_eq_tri_iff.2 ⟨ext_farCorner c ((hfar _).trans (hfar _).symm) rfl,
      .rel _ _ ⟨farCorner c, hfar _, rfl⟩⟩
  · exact congrArg (K.tri f) (base (χ f) c).symm
  · exact congrArg (K.tri f) (side (χ f) c).symm

/-- A point on a side of a triangle lies on the side of a piece that is glued to the neighbour. -/
theorem exists_outer {j : Fin 3} {w : stdSimplex ℝ (Fin 3)} (hw : w j = 0) :
    ∃ (p : Piece) (e : stdSimplex ℝ (Fin 3)), e 2 = 0 ∧ (∀ c, piecePlace c p e = w) ∧
      ∀ f, slitMate K χ ((f, p), 2) = some ((K.adj j f, p), 2) := by
  have hs := sum_three w
  have hc : j = 2 ∨ ∃ b, j = farCorner b := by
    fin_cases j
    exacts [.inr ⟨false, rfl⟩, .inr ⟨true, rfl⟩, .inl rfl]
  rcases hc with rfl | ⟨b, rfl⟩
  · refine ⟨none, w, hw, fun c => ext_farCorner false ?_ ?_, fun f => rfl⟩
    · show w 0 + 4 * w 2 / 9 = w 0
      rw [hw]; ring
    · show w 2 / 9 = w 2
      rw [hw]; ring
  · have h₀ := stdSimplex.zero_le w (farCorner !b)
    have h₂ := stdSimplex.zero_le w 2
    have hb : w (farCorner !b) + w 2 = 1 := by
      cases b <;> simp only [farCorner, cond_true, cond_false, Bool.not_true, Bool.not_false]
        at hw ⊢ <;> linarith
    refine ⟨some (b, false), ⟨![w (farCorner !b), w 2, 0], fun i => ?_, ?_⟩, rfl, fun c => ?_,
      fun f => rfl⟩
    · fin_cases i <;> simp [h₀, h₂]
    · simpa [Fin.sum_univ_three] using hb
    · refine ext_farCorner b ((piecePlace_far _ _ _ _).trans ?_) ?_
      · show 0 / 3 * _ = _
        rw [hw]; ring
      · show w 2 + 0 / 3 = w 2
        ring

/-- **Nothing else is identified.** -/
theorem eqvGen_of_slitTri_eq (z z' : (F × Piece) × stdSimplex ℝ (Fin 3))
    (h : slitTri K χ z.1 z.2 = slitTri K χ z'.1 z'.2) : EqvGen (GlueStep (slitMate K χ)) z z' := by
  obtain ⟨⟨f, p⟩, y⟩ := z
  obtain ⟨⟨g, p'⟩, y'⟩ := z'
  obtain ⟨hw, hfg⟩ := K.tri_eq_tri_iff.1 h
  replace hw : piecePlace (χ f) p y = piecePlace (χ g) p' y' := hw
  by_cases hb : ∃ j, piecePlace (χ f) p y j = 0
  · have key : ∀ {w : stdSimplex ℝ (Fin 3)} {f g : F}, (∃ j, w j = 0) → EqvGen (K.Around w) f g →
        ∀ p y p' y', piecePlace (χ f) p y = w → piecePlace (χ g) p' y' = w →
          EqvGen (GlueStep (slitMate K χ)) ((f, p), y) ((g, p'), y') := by
      rintro w f g ⟨j₀, hj₀⟩ hfg
      induction hfg with
      | rel f g hfg =>
        obtain ⟨j, hj, rfl⟩ := hfg
        obtain ⟨q, e, he, heq, hm⟩ := exists_outer K χ hj
        exact fun p y p' y' h h' =>
          (eqvGen_of_piecePlace_eq K χ (h.trans (heq _).symm)).trans _ _ _
            ((EqvGen.rel _ _ (glueStep_of_eq (hm f) he he rfl rfl)).trans _ _ _
              (eqvGen_of_piecePlace_eq K χ ((heq _).trans h'.symm)))
      | refl f => exact fun p y p' y' h h' => eqvGen_of_piecePlace_eq K χ (h.trans h'.symm)
      | symm f g _ ih => exact fun p y p' y' h h' => (ih p' y' p y h' h).symm
      | trans f g k _ _ ih ih' =>
        obtain ⟨q, e, -, heq, -⟩ := exists_outer K χ hj₀
        exact fun p y p' y' h h' => (ih p y q e h (heq _)).trans _ _ _ (ih' q e p' y' (heq _) h')
    exact key hb hfg p y p' y' rfl hw.symm
  · obtain rfl : f = g := K.eq_of_tri_eq_interior (fun j hj => hb ⟨j, hj⟩) h
    exact eqvGen_of_piecePlace_eq K χ hw

/-- The pieces cover the space less the holes. -/
theorem iUnion_range_slitTri :
    ⋃ a, range (slitTri K χ a) = (⋃ f ∈ {f | χ f = true}, K.tri f '' hole)ᶜ := by
  refine Subset.antisymm (iUnion_subset ?_) fun x hx => ?_
  · rintro ⟨f, p⟩ _ ⟨y, rfl⟩ h
    obtain ⟨g, hg, w, hw, h⟩ := mem_iUnion₂.1 h
    obtain rfl := K.eq_of_tri_eq_interior (fun j => (pos_of_mem_hole hw j).ne') h
    obtain rfl := (K.tri_eq_tri_iff.1 h).1
    rw [show χ g = true from hg] at hw
    exact piecePlace_notMem_hole p y hw
  · obtain ⟨f, w, rfl⟩ := K.surjective x
    obtain ⟨p, y, h⟩ := exists_piecePlace_eq (χ := χ f) (w := w)
      fun hf hw => hx (mem_iUnion₂.2 ⟨f, hf, w, hw, rfl⟩)
    exact mem_iUnion.2 ⟨(f, p), y, congrArg (K.tri f) h⟩

end FurtherTheorems.GraphHQFT

end
