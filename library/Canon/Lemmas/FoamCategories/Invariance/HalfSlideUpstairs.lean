/-
The half slide in the completed categories of 1-morphisms.
-/
import Canon.Lemmas.BarNatan.Cone
import Canon.Lemmas.FoamCategories.Invariance.HalfSlideTarget

/-!
# The half slide upstairs

Let `i`, `j` be neighbouring colours.  The string of `E_i^(a+q) F_i^(b+q)` with the strand `E_j`
on its right is homotopy equivalent to the cone of the crossing `E_j E_i ⟶ E_i E_j` beside the
string at the weight right of the strand, where that weight has `⟨h_i, λ⟩ ≤ 0`
(`FoamCat.SlideCase.nonempty_halfSlide_zero`), and to this cone moved by one degree otherwise
(`FoamCat.SlideCase.nonempty_halfSlide_pos`).

## Main results

* `FoamCat.SlideCase.nonempty_halfSlide_zero`, `FoamCat.SlideCase.nonempty_halfSlide_pos`.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits PresentedBicategory KacMoody
  Idempotents CochainComplex

noncomputable section

namespace FoamCat

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  [Fact (IsBubbleCompatible α h Q c)]
  {C : QuantumGroup.CartanDatum I} (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))
  (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))

/-- The grading shift of the blocks and the strand. -/
theorem divShift_twoBlock_strand {I : Type u} (C : QuantumGroup.CartanDatum I) (i j : I)
    (m b : ℕ) :
    divShift C (twoBlock 1 i m b ++ [((1 : ℤˣ), j, 1)]) =
      -((C.d i : ℤ) * (m.choose 2 : ℤ)) + -((C.d i : ℤ) * (b.choose 2 : ℤ)) := by
  simp [divShift, twoBlock]

namespace SlideCase

variable (S : SlideCase h Q C)

/-- The strand beside the string, as a complex. -/
abbrev strandString {a b : ℕ} (e : (a : ℤ) - b = S.l + 1 - S.r) :=
  letI := U.grading k α h Q c C hα hQ0 hQ
  ((karCompLeft (S.strandObj (c := c) (α := α) hα hQ0 hQ)
      (Shifted.mk (U.obj k α h Q c (S.target α)))).mapHomologicalComplex (ComplexShape.up ℤ)).obj
    (eString (c := c) hα hQ0 hQ S.i (S.coroot_inner hα e) (S.inner_add e))

/-- The shifts of the thick terms on the two sides. -/
theorem shift_lowW (hs : S.shift = C.d S.i) (q : ℕ) {m b : ℕ} (hm : m = S.l + q + 1)
    (hb : b = S.r + q) :
    divShift C (twoBlock 1 S.i m b ++ [((1 : ℤˣ), S.j, 1)]) + -((C.d S.i : ℤ) * q) =
      divShift C (slideWord .lowW S.i S.j (S.l + q) (S.r + q)) + S.shiftOf .lowW q := by
  subst hm hb
  rw [divShift_twoBlock_strand, divShift_slideWord,
    show S.shiftOf .lowW q = S.shift - (C.d S.i : ℤ) * (q + 1 : ℕ) from rfl, hs]
  simp only [SlideTerm.size]
  push_cast
  ring

/-- The same shifts after the term in front. -/
theorem shift_lowW_succ (hs : S.shift = 0) (q : ℕ) {m b : ℕ} (hm : m = S.l + q + 1)
    (hb : b = S.r + q) :
    divShift C (twoBlock 1 S.i m b ++ [((1 : ℤˣ), S.j, 1)]) + -((C.d S.i : ℤ) * (q + 1 : ℕ)) =
      divShift C (slideWord .lowW S.i S.j (S.l + q) (S.r + q)) + S.shiftOf .lowW q := by
  subst hm hb
  rw [divShift_twoBlock_strand, divShift_slideWord,
    show S.shiftOf .lowW q = S.shift - (C.d S.i : ℤ) * (q + 1 : ℕ) from rfl, hs]
  simp only [SlideTerm.size]
  ring

/-- The thick terms as words between the blocks. -/
theorem isStrandBetween_term (q : ℕ) {m b : ℕ} (hm : m = S.l + q + 1) (hb : b = S.r + q) :
    IsStrandBetween k α S.base S.i S.j (slideWord .lowW S.i S.j (S.l + q) (S.r + q)) m b := by
  subst hm hb
  exact isStrandBetween_lowW S.base S.i S.j _ _

include hQs in
/-- The differentials of the thick terms as cups between idempotents. -/
theorem op_diffHom_lowW_of_eq (q : ℕ) {m b : ℕ} (hm : m = S.l + q + 1) (hb : b = S.r + q) :
    divOp (S.diffHom (c := c) (α := α) hα hQ0 hQ hQs .lowW q) =
      opOf (uIdem k α h Q c _ S.base (S.target α) (S.add_wtDiv .lowW q)) *
        ((((c S.base S.i)⁻¹ : kˣ) : k) • rightCup k α _ S.base S.i S.j m b) *
        opOf (uIdem k α h Q c _ S.base (S.target α) (S.add_wtDiv .lowW (q + 1))) := by
  subst hm hb
  exact S.op_diffHom_lowW hα hQ0 hQ hQs q

section Zero

variable (hr : S.r = 0)

include hr in
/-- The exponents of the string left of the strand when `r = 0`. -/
theorem exponents_zero : ((S.l + 1 : ℕ) : ℤ) - (0 : ℕ) = S.l + 1 - S.r := by
  simp [hr]

include hQs in
/-- **The strand beside the string is the complex of thick terms** when `r = 0`. -/
theorem nonempty_strandString_iso_zero (hs : S.shift = C.d S.i) :
    Nonempty (S.strandString (c := c) hα hQ0 hQ (S.exponents_zero hr) ≅
      S.complex hα hQ0 hQ hQs .lowW) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  refine ⟨natComplexIso (S.isZero_zeroObj hα hQ0 hQ) _ _ _
    (fun n => Functor.map_isZero (karCompLeft _ _)
      (isZero_stringZero (c := c) hα hQ0 hQ (S.inner α) (S.target α)))
    (fun q => S.targetIso hα hQ0 hQ (S.exponents_zero hr) q
      (S.isStrandBetween_term q (Nat.succ_add S.l q) (by omega)) (S.add_wtDiv .lowW q)
      (S.shift_lowW hs q (Nat.succ_add S.l q) (by omega))) fun q => ?_⟩
  refine (S.targetIso_comm hα hQ0 hQ (S.exponents_zero hr) q _ _ _
    (S.isStrandBetween_term (q + 1) (Nat.succ_add S.l (q + 1)) (by omega))
    (S.add_wtDiv .lowW (q + 1))
    (S.shift_lowW hs (q + 1) (Nat.succ_add S.l (q + 1)) (by omega)) _
    (S.op_diffHom_lowW_of_eq hα hQ0 hQ hQs q (Nat.succ_add S.l q) (by omega))).trans ?_
  exact (congrArg (fun x => (karCompLeft _ _).map x ≫ _)
    (eString_d (c := c) hα hQ0 hQ (S.coroot_inner hα (S.exponents_zero hr))
      (S.inner_add (S.exponents_zero hr)) q).symm)

include hQs in
/-- **The half slide** when `r = 0`. -/
theorem nonempty_halfSlide_zero (hs : S.shift = C.d S.i) :
    Nonempty (HomotopyEquiv (S.strandString (c := c) hα hQ0 hQ (S.exponents_zero hr))
      (mappingCone (S.crossBeside (c := c) (α := α) hα hQ0 hQ))) := by
  obtain ⟨e⟩ := S.nonempty_strandString_iso_zero (c := c) hα hQ0 hQ hQs hr hs
  obtain ⟨e'⟩ := S.nonempty_crossCone_iso (c := c) (α := α) hα hQ0 hQ hQs
  exact ⟨(HomotopyEquiv.ofIso e).trans ((S.coneEquivLowW hα hQ0 hQ hQs hr).symm.trans
    (HomotopyEquiv.ofIso e'.symm))⟩

end Zero

section Pos

variable (hr : S.r ≠ 0)

include hr in
/-- The exponents of the string left of the strand when `r ≠ 0`. -/
theorem exponents_pos : ((0 : ℕ) : ℤ) - (S.r - 1 : ℕ) = S.l + 1 - S.r := by
  have := S.hlr
  omega

/-- The terms with the one in front. -/
abbrev frontTerm : ℕ → S.Hom (c := c) (α := α) hα hQ0 hQ :=
  consTerm (fun q => S.obj hα hQ0 hQ .lowW q) (S.frontObj hα hQ0 hQ hr)

/-- The differentials with the one in front. -/
abbrev frontDiff : ∀ q, S.frontTerm (c := c) (α := α) hα hQ0 hQ hr q ⟶
    S.frontTerm hα hQ0 hQ hr (q + 1) :=
  consDiff (S.diffHom hα hQ0 hQ hQs .lowW)
    (S.frontHom hα hQ0 hQ hr ≫ (S.homs hα hQ0 hQ hQs 0).low)

include hQs in
/-- The first of these differentials, then the next, is zero. -/
theorem frontHom_low_diffHom :
    (S.frontHom (c := c) (α := α) hα hQ0 hQ hr ≫ (S.homs hα hQ0 hQ hQs 0).low) ≫
      S.diffHom hα hQ0 hQ hQs .lowW 0 = 0 := by
  rw [Category.assoc, S.low_diffHom, ← Category.assoc, S.frontHom_diffHom, zero_comp]

include hQs in
/-- **The strand beside the string is the complex with the term in front** when `r ≠ 0`. -/
theorem nonempty_strandString_iso_pos (hs : S.shift = 0) :
    Nonempty (S.strandString (c := c) hα hQ0 hQ (S.exponents_pos hr) ≅
      natComplex (S.zeroObj hα hQ0 hQ) (S.frontDiff hα hQ0 hQ hQs hr)
        (consDiff_comp _ (S.diffHom_comp hα hQ0 hQ hQs .lowW) _
          (S.frontHom_low_diffHom hα hQ0 hQ hQs hr))) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  have hl : S.l = 0 := S.hlr.resolve_right hr
  have ht0 : divShift C (twoBlock 1 S.i (0 + 0) (S.r - 1 + 0) ++ [((1 : ℤˣ), S.j, 1)]) +
      -((C.d S.i : ℤ) * (0 : ℕ)) =
      divShift C (strandWord S.i S.j 0 (S.r - 1)) + (S.shift + (C.d S.i : ℤ) * S.l) := by
    rw [hs, hl]
    simp [divShift, twoBlock]
  refine ⟨natComplexIso (S.isZero_zeroObj hα hQ0 hQ) _ _ _
    (fun n => Functor.map_isZero (karCompLeft _ _)
      (isZero_stringZero (c := c) hα hQ0 hQ (S.inner α) (S.target α)))
    (fun q => match q with
      | 0 => S.targetIso hα hQ0 hQ (S.exponents_pos hr) 0
          (isStrandBetween_front S.base S.i S.j (S.r - 1))
          (S.isStringPair_front hr).add_wtDiv ht0
      | q + 1 => S.targetIso hα hQ0 hQ (S.exponents_pos hr) (q + 1)
          (S.isStrandBetween_term q (by omega) (by omega)) (S.add_wtDiv .lowW q)
          (S.shift_lowW_succ hs q (by omega) (by omega))) fun q => ?_⟩
  have hK := fun q => (congrArg (fun x => (karCompLeft (S.strandObj (c := c) (α := α) hα hQ0 hQ)
    (Shifted.mk (U.obj k α h Q c (S.target α)))).map x)
      (eString_d (c := c) hα hQ0 hQ (S.coroot_inner hα (S.exponents_pos hr))
        (S.inner_add (S.exponents_pos hr)) q).symm)
  cases q with
  | zero =>
    exact (S.targetIso_comm hα hQ0 hQ (S.exponents_pos hr) 0
      (isStrandBetween_front S.base S.i S.j (S.r - 1)) (S.isStringPair_front hr).add_wtDiv ht0
      (S.isStrandBetween_term 0 (by omega) (by omega)) (S.add_wtDiv .lowW 0)
      (S.shift_lowW_succ hs 0 (by omega) (by omega)) _
      (S.op_front_low hα hQ0 hQ hQs hr)).trans (congrArg (· ≫ _) (hK 0))
  | succ q =>
    exact (S.targetIso_comm hα hQ0 hQ (S.exponents_pos hr) (q + 1)
      (S.isStrandBetween_term q (by omega) (by omega)) (S.add_wtDiv .lowW q)
      (S.shift_lowW_succ hs q (by omega) (by omega))
      (S.isStrandBetween_term (q + 1) (by omega) (by omega)) (S.add_wtDiv .lowW (q + 1))
      (S.shift_lowW_succ hs (q + 1) (by omega) (by omega)) _
      (S.op_diffHom_lowW_of_eq hα hQ0 hQ hQs q (by omega) (by omega))).trans
        (congrArg (· ≫ _) (hK (q + 1)))

include hQs in
/-- The map of the term in front, then the thick crossing. -/
theorem frontEquiv_hom_low :
    letI := U.grading k α h Q c C hα hQ0 hQ
    (S.frontEquiv (c := c) (α := α) hα hQ0 hQ hQs hr).hom ≫
      (S.columnData hα hQ0 hQ hQs).low =
      natFromFirst (S.diffHom hα hQ0 hQ hQs .lowW) (S.diffHom_comp hα hQ0 hQ hQs .lowW)
        (S.frontHom hα hQ0 hQ hr ≫ (S.homs hα hQ0 hQ hQs 0).low)
        (S.frontHom_low_diffHom hα hQ0 hQ hQs hr) :=
  natFromFirst_comp_natMap (S.isZero_zeroObj (c := c) (α := α) hα hQ0 hQ) _
    (S.frontHom hα hQ0 hQ hr) (S.frontHom_diffHom hα hQ0 hQ hQs hr)
    (fun q => (S.homs hα hQ0 hQ hQs q).low) (S.low_diffHom hα hQ0 hQ hQs)

include hQs in
/-- **The half slide** when `r ≠ 0`. -/
theorem nonempty_halfSlide_pos (hs : S.shift = 0) :
    Nonempty (HomotopyEquiv (S.strandString (c := c) hα hQ0 hQ (S.exponents_pos hr))
      ((mappingCone (S.crossBeside (c := c) (α := α) hα hQ0 hQ))⟦(-1 : ℤ)⟧)) := by
  obtain ⟨e⟩ := S.nonempty_strandString_iso_pos (c := c) hα hQ0 hQ hQs hr hs
  refine (S.nonempty_crossCone_iso (c := c) (α := α) hα hQ0 hQ hQs).elim fun e' => ?_
  refine (S.nonempty_coneEquivFront (c := c) (α := α) hα hQ0 hQ hQs hr).elim fun e₁ => ?_
  refine (nonempty_coneFromFirst_iso (S.isZero_zeroObj (c := c) (α := α) hα hQ0 hQ)
    (S.diffHom hα hQ0 hQ hQs .lowW) (S.diffHom_comp hα hQ0 hQ hQs .lowW)
    (S.frontHom hα hQ0 hQ hr ≫ (S.homs hα hQ0 hQ hQs 0).low)
    (S.frontHom_low_diffHom hα hQ0 hQ hQs hr)).elim fun e₂ => ?_
  rw [S.frontEquiv_hom_low (c := c) (α := α) hα hQ0 hQ hQs hr] at e₁
  exact (CochainComplex.nonempty_homotopyEquiv_shift
    ⟨(HomotopyEquiv.ofIso e').trans (e₁.trans (HomotopyEquiv.ofIso e₂))⟩ (-1 : ℤ)).map fun e₃ =>
      (HomotopyEquiv.ofIso (e ≪≫ (shiftShiftNeg _ (1 : ℤ)).symm)).trans e₃.symm

end Pos

end SlideCase

end FoamCat

end
