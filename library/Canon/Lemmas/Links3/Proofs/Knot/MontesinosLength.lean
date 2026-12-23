import Canon.Bridge.Proofs.Montesinos.RowCode
import Canon.Bridge.Proofs.Montesinos.TangleMontesinos
import Canon.Lemmas.SharedLemmasB.Proofs.KnotTypes
import Canon.Lemmas.SharedLemmasB.Proofs.PretzelKnot
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Diagram.RationalFraction

/-!
# Montesinos knots made of a given number of tangles

In the proofs a knot is a Montesinos knot made of `m` rational tangles when it is drawn by the
closed row of the tangles of `m` continued fractions with any signs, none of them of an integral or
infinite value (`Canon.Knot.IsMontesinosOfLength`).  The official Montesinos knot `M(e; r₁, …, rₘ)`
is drawn by the tangles of the fractions `rᵢ`, each from the continued fraction with entries of one
sign, and a band of `e` half twists (`Knot.IsMontesinos`).  A rational tangle depends only on its
fraction, and the band may be moved into a tangle.  So the first is the second for some integer `e`
and some list of `m` fractions.

## Main results

* `Published3.Links.MontesinosLength.represents_closedRow_iff`: the links drawn by a closed row
  depend on the values of its continued fractions alone.
* `Published3.Links.MontesinosLength.isMontesinosOfLength_iff`
-/

open Canon Canon.UnorientedWord
open scoped Manifold

namespace Published3.Links.MontesinosLength

/-- The continued fraction `l` has the value `x`. -/
def HasValue (x : ℚ) (l : List ℤ) : Prop :=
  Diagram.fraction l = (x.num, (x.den : ℤ)) ∨ Diagram.fraction l = (-x.num, -(x.den : ℤ))

/-- Every row of rational tangles is drawn by a row of tangle words of the values of their continued
fractions. -/
theorem exists_drawsTangle_row : ∀ {r : List ℚ} {ls : List (List ℤ)}, List.Forall₂ HasValue r ls →
    ∃ T A, IsRowOf r A ∧ DrawsTangle T A ∧
      T.IsIso ((ls.map Diagram.rationalTangle).foldr Diagram.tangleSum
        Diagram.zeroTangle).toUnoriented
  | _, _, .nil => ⟨_, _, isRowOf_nil, drawsTangle_zero,
      Diagram.isIso_rationalTangleAux_toUnoriented false []⟩
  | _, _, .cons h hs => by
    obtain ⟨T, A, hA, hT, hi⟩ := exists_drawsTangle_row hs
    obtain ⟨B, hB, hx⟩ := exists_drawsTangle_rationalTangle h
    exact ⟨_, _, IsRowOf.cons hx hA, hB.addWord hT,
      SharedLemmasB.PretzelKnots.isIso_sum (Diagram.isIso_rationalTangle_toUnoriented _) hi⟩

/-- When a word draws the code of a tangle diagram, the closure of the word draws the links that the
numerator closure of the diagram represents. -/
theorem represents_numerator_iff {U : UnorientedVirtualTangleDiagram 4} {T : TangleB.PD 2 2}
    {A : List UnorientedSlice} (hA : DrawsTangle U A) (hi : U.IsIso T.toUnoriented)
    (L : Canon.Link) :
    (Diagram.numerator T).toUnoriented.Represents L ↔ Draws (closeWord A) L := by
  have hi' := Diagram.isIso_numeratorClosure_toUnoriented hi
  constructor
  · intro hL
    obtain ⟨d, hd⟩ := exists_lift (isPath_closeWord hA.1)
    obtain ⟨E, hE, s, hs⟩ := hL.of_isIso (hi'.symm.trans (hA.isIso_linkDiagram d hd))
    obtain ⟨L', hL', hiso⟩ := exists_represents_of_isIso hs hE
    exact ⟨d, L', hd, hL', Canon.Link.IsIsotopicUnoriented.trans
      ⟨s, Canon.Link.isIsotopic_refl _⟩ hiso⟩
  · rintro ⟨d, L', hd, hL', hiso⟩
    exact ((UnorientedDiagram.Represents.of_linkDiagram hL'
      ((hA.isIso_linkDiagram d hd).symm.trans hi'))).of_isIsotopicUnoriented hiso.symm

/-- The closed row of rational tangles represents the links that the closed row of tangle words of
their values draws. -/
theorem represents_closedRow_iff {r : List ℚ} {ls : List (List ℤ)} (h : List.Forall₂ HasValue r ls)
    {A : List UnorientedSlice} (hA : IsRowOf r A) (L : Canon.Link) :
    (Diagram.closedRow ls).toUnoriented.Represents L ↔ Draws (closeWord A) L := by
  obtain ⟨T, B, hB, hT, hi⟩ := exists_drawsTangle_row h
  rw [(hA.same hB).closeWord.draws L]
  exact represents_numerator_iff hT hi L

/-- The continued fraction of a rational number has it as its value. -/
theorem hasValue_continuedFraction (x : ℚ) : HasValue x (Diagram.continuedFraction x) := by
  obtain ⟨ε, rfl | rfl, h⟩ := Diagram.fraction_continuedFraction_eq x
  · exact Or.inl (by simpa using h)
  · exact Or.inr (by simpa using h)

/-- The two recursions for the value of a continued fraction agree. -/
theorem continuedFractionPair_eq : ∀ l : List ℤ, continuedFractionPair l = Diagram.fraction l
  | [] => rfl
  | a :: l => by rw [continuedFractionPair, Diagram.fraction, continuedFractionPair_eq l]

/-- The values of continued fractions are not integers exactly when their denominators, in absolute
value, are at least `2`. -/
theorem HasValue.hasNonintegralValue_iff {x : ℚ} {l : List ℤ} (h : HasValue x l) :
    HasNonintegralValue l ↔ x.den ≠ 1 := by
  have : (Diagram.fraction l).2.natAbs = x.den := by rcases h with h | h <;> simp [h]
  have := x.den_pos
  rw [HasNonintegralValue, continuedFractionPair_eq]
  omega

/-- A continued fraction that is not infinite has a value. -/
theorem exists_hasValue {l : List ℤ} (h : HasNonintegralValue l) : ∃ x, HasValue x l := by
  rw [HasNonintegralValue, continuedFractionPair_eq] at h
  have hc : (Diagram.fraction l).1.natAbs.Coprime (Diagram.fraction l).2.natAbs :=
    Int.isCoprime_iff_gcd_eq_one.1 (Diagram.isCoprime_fraction l)
  rcases lt_or_ge 0 (Diagram.fraction l).2 with h0 | h0
  · refine ⟨(Diagram.fraction l).1 / (Diagram.fraction l).2, Or.inl (Prod.ext ?_ ?_)⟩
    · exact (Rat.num_div_eq_of_coprime h0 hc).symm
    · exact (Rat.den_div_eq_of_coprime h0 hc).symm
  · have h0' : 0 < -(Diagram.fraction l).2 := by omega
    refine ⟨(-(Diagram.fraction l).1 : ℤ) / (-(Diagram.fraction l).2 : ℤ), Or.inr (Prod.ext ?_ ?_)⟩
    · exact neg_eq_iff_eq_neg.1 (Rat.num_div_eq_of_coprime h0' (by simpa using hc)).symm
    · exact neg_eq_iff_eq_neg.1 (Rat.den_div_eq_of_coprime h0' (by simpa using hc)).symm

/-- A trivial tangle at the end of a closed row may be left out. -/
theorem same_closeWord_append_zero {r : List ℚ} {A B : List UnorientedSlice} (hA : IsRowOf r A)
    (hB : IsRowOf (r ++ [0]) B) : Same 0 (closeWord A) (closeWord B) := by
  obtain ⟨C, hC, hAC⟩ := hA.append (isRowOf_nil.cons isTangleOf_zero)
  have h := (Same.addWord (.refl _ _) (same_addWord_right_zero (isPath_platOf [])) hA.isPath
    (isPath_addWord (isPath_platOf []) (isPath_platOf []))).trans
      (same_addWord_right_zero hA.isPath)
  exact (h.symm.trans (hAC.trans (hC.same hB))).closeWord

/-- A closed row of rational tangles is a diagram of a knot, for some direction, exactly when the
closed row of tangle words of their values draws it. -/
theorem exists_isDiagramOfSphere_iff {r : List ℚ} {ls : List (List ℤ)}
    (h : List.Forall₂ HasValue r ls) {A : List UnorientedSlice} (hA : IsRowOf r A)
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    (∃ o, (Diagram.closedRow ls).IsDiagramOfSphere o K.toSphere) ↔
      Draws (closeWord A) K.toPeriodOne :=
  (exists_congr fun _ => Diagram.PD.isDiagramOfSphere_toSphere_iff).trans
    (Diagram.PD.exists_isDiagramOf_iff_represents.trans (represents_closedRow_iff h hA _))

/-- **Montesinos knots of length `m`.**  A knot in space is, in the proofs, a Montesinos knot made
of `m` rational tangles exactly when its image in the 3-sphere is the official Montesinos knot
`M(e; r₁, …, rₘ)` for some integer `e` and some `m` fractions. -/
theorem isMontesinosOfLength_iff (m : ℕ) (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    K.toPeriodOneKnot.IsMontesinosOfLength m ↔
      ∃ (e : ℤ) (r : List ℚ), r.length = m ∧ Knot.IsMontesinos K.toSphere e r := by
  have hrep (ls : List (List ℤ)) : (montesinosDiagram ls).Represents K.toPeriodOneKnot.1 ↔
      ∃ o, (Diagram.closedRow ls).IsDiagramOfSphere o K.toSphere := by
    have h := SharedLemmasB.PretzelKnots.isIso_closedRow ls
    exact Iff.symm <| (exists_congr fun _ => Diagram.PD.isDiagramOfSphere_toSphere_iff).trans <|
      Diagram.PD.exists_isDiagramOf_iff_represents.trans
        ⟨fun h' => h'.of_isIso h.symm, fun h' => h'.of_isIso h⟩
  have hcf (r : List ℚ) : List.Forall₂ HasValue r (r.map Diagram.continuedFraction) :=
    List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun x _ => hasValue_continuedFraction x)
  have hband (e : ℤ) (r : List ℚ) : List.Forall₂ HasValue (r ++ [(e : ℚ)])
      (r.map Diagram.continuedFraction ++ [[e]]) :=
    List.rel_append (hcf r) (.cons (Or.inl (by simp [Diagram.fraction])) .nil)
  constructor
  · rintro ⟨ts, rfl, hts, hK⟩
    obtain ⟨r, hr, hden⟩ : ∃ r, List.Forall₂ HasValue r ts ∧ ∀ x ∈ r, x.den ≠ 1 := by
      clear hK
      induction ts with
      | nil => exact ⟨[], .nil, by simp⟩
      | cons l ts ih =>
        obtain ⟨r, hr, hden⟩ := ih fun l' hl' => hts l' (List.mem_cons_of_mem _ hl')
        obtain ⟨x, hx⟩ := exists_hasValue (hts l List.mem_cons_self)
        exact ⟨x :: r, .cons hx hr, List.forall_mem_cons.2
          ⟨hx.hasNonintegralValue_iff.1 (hts l List.mem_cons_self), hden⟩⟩
    obtain ⟨-, A, hA, -⟩ := exists_drawsTangle_row hr
    obtain ⟨-, B, hB, -⟩ := exists_drawsTangle_row (hband 0 r)
    refine ⟨0, r, hr.length_eq, ?_, hden, ?_⟩
    · rintro rfl
      cases hr
      obtain ⟨o, ho⟩ := (hrep []).1 hK
      exact absurd ho.numComponents_eq (by decide)
    · refine (exists_isDiagramOfSphere_iff (hband 0 r) hB K).2 ?_
      exact ((same_closeWord_append_zero hA (by simpa using hB)).draws _).1
        ((exists_isDiagramOfSphere_iff hr hA K).1 ((hrep ts).1 hK))
  · rintro ⟨e, r, rfl, hne, hden, hK⟩
    obtain ⟨x, s, rfl⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨-, A, hA, -⟩ := exists_drawsTangle_row (hband e (x :: s))
    obtain ⟨-, B, hB, -⟩ := exists_drawsTangle_row (hcf ((x + e) :: s))
    obtain ⟨-, C, hC, -⟩ := exists_drawsTangle_row (hband 0 ((x + e) :: s))
    refine ⟨((x + e) :: s).map Diagram.continuedFraction, by simp, ?_, (hrep _).2 ?_⟩
    · rw [List.forall_mem_map]
      intro y hy
      refine (hasValue_continuedFraction y).hasNonintegralValue_iff.2 ?_
      rcases List.mem_cons.1 hy with rfl | hy
      · rw [Rat.add_intCast_den]
        exact hden x List.mem_cons_self
      · exact hden y (List.mem_cons_of_mem _ hy)
    · refine (exists_isDiagramOfSphere_iff (hcf _) hB K).2 ?_
      refine ((same_closeWord_append_zero hB (by simpa using hC)).draws _).2 ?_
      refine ((same_closeWord_rows hA hC ?_ (Or.inl ?_)).draws _).1
        ((exists_isDiagramOfSphere_iff (hband e _) hA K).1 hK)
      · simp only [List.sum_cons, Int.cast_zero]
        ring
      · simp [List.IsRotated.refl]

end Published3.Links.MontesinosLength
