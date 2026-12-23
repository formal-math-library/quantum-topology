/-
A string beside a strand as the complex at the end of a half slide.
-/
import Canon.Lemmas.FoamCategories.Invariance.HalfSlideColumns

/-!
# A string beside a strand

A term `E_i^(a+q) F_i^(b+q) E_j` of a string beside a strand is isomorphic, by the sideways
crossings, to the term of the collapsed half slide with the same blocks, and the isomorphisms can
be scaled so that they carry the differentials to each other
(`FoamCat.SlideCase.targetIso_comm`).

## Main definitions

* `FoamCat.SlideCase.strandObj`, `FoamCat.SlideCase.targetIso`.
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

section Congr

variable {hα hQ0 hQ} {w w' : List (ℤˣ × I × ℕ)} {lam mu : X}
  {hw : lam + QuantumGroup.Udot.wtDiv α w = mu} {hw' : lam + QuantumGroup.Udot.wtDiv α w' = mu}

/-- A morphism keeps its operator when the shifts are written in another way. -/
theorem exists_divOp_congr {t t₁ s s₁ : ℤ} (e : t = s) (e₁ : t₁ = s₁)
    (φ : U.divPowObj k α h Q c C hα hQ0 hQ w lam mu hw t ⟶
      U.divPowObj k α h Q c C hα hQ0 hQ w' lam mu hw' t₁) :
    ∃ f : U.divPowObj k α h Q c C hα hQ0 hQ w lam mu hw s ⟶
      U.divPowObj k α h Q c C hα hQ0 hQ w' lam mu hw' s₁, divOp f = divOp φ := by
  subst e e₁
  exact ⟨φ, rfl⟩

end Congr

/-- A word with the plain word and blocks of `E_i^(m) E_j F_i^(b)` at a weight. -/
structure IsStrandBetween (k : Type w) [CommRing k] {I : Type u} {X : Type v} [AddCommGroup X]
    (α : I → X) (base : X) (i j : I) (L : List (ℤˣ × I × ℕ)) (m b : ℕ) : Prop where
  /-- the plain word -/
  plain : plainWord L = List.replicate m (1, i) ++ (1, j) :: List.replicate b (-1, i)
  /-- the idempotent -/
  idem : (seqIdem k α base L [] : PreCell k (Letter I) (Gen I X (LeftGen I X))) =
    blockIdem k α base 1 i m [] ((1, j) :: List.replicate b (-1, i)) *
      blockIdem k α base (-1) i b (List.replicate m (1, i) ++ [(1, j)]) []

/-- The words `E_i^(p+1) E_j F_i^(s)`. -/
theorem isStrandBetween_lowW (base : X) (i j : I) (p s : ℕ) :
    IsStrandBetween k α base i j (slideWord .lowW i j p s) (p + 1) s := by
  refine ⟨?_, ?_⟩
  · simp [slideWord, SlideTerm.letters, plainWord]
  · simp [slideWord, SlideTerm.letters, plainWord, seqIdem, blockIdem_one]

/-- The words `E_j F_i^(b)` in front of a string. -/
theorem isStrandBetween_front (base : X) (i j : I) (b : ℕ) :
    IsStrandBetween k α base i j (strandWord i j 0 b) 0 b := by
  refine ⟨?_, ?_⟩
  · simp [strandWord, twoBlock, plainWord]
  · simp [twoBlock, plainWord, seqIdem, blockIdem, longCross, stairDots]

namespace SlideCase

variable (S : SlideCase h Q C)

variable (α) in
/-- The weight left of the strand on the right. -/
abbrev inner : X :=
  S.base + α S.j

include hα in
/-- The coroot left of the strand. -/
theorem coroot_inner {a b : ℕ} (e : (a : ℤ) - b = S.l + 1 - S.r) :
    h S.i (S.inner α) = (b : ℤ) - a := by
  rw [map_add, S.hbase, hα, S.cartan_ij]
  omega

/-- A string left of the strand leads to the weight on the left. -/
theorem inner_add {a b : ℕ} (e : (a : ℤ) - b = S.l + 1 - S.r) :
    S.inner α + ((a : ℤ) - b) • α S.i = S.target α := by
  rw [e, inner, target, add_assoc]

/-- The strand. -/
theorem add_wtDiv_strand :
    S.base + QuantumGroup.Udot.wtDiv α [((1 : ℤˣ), S.j, 1)] = S.inner α := by
  simp [inner, QuantumGroup.Udot.wtDiv]

/-- The strand on the right as an object. -/
abbrev strandObj :=
  U.divPowObj k α h Q c C hα hQ0 hQ [((1 : ℤˣ), S.j, 1)] S.base (S.inner α) S.add_wtDiv_strand 0

variable {a b : ℕ} (e : (a : ℤ) - b = S.l + 1 - S.r)

/-- The scalar of a term: the quotient of the bubble parameters on the two sides of the strand to
the power of the degree. -/
def termScale (c : X → I → kˣ) (α : I → X) (q : ℕ) : kˣ :=
  (c (S.inner α) S.i * (c S.base S.i)⁻¹) ^ q

variable (q : ℕ) {L : List (ℤˣ × I × ℕ)}
  (hL : IsStrandBetween k α S.base S.i S.j L (a + q) (b + q))
  (hwL : S.base + QuantumGroup.Udot.wtDiv α L = S.target α) {t : ℤ}
  (ht : divShift C (twoBlock 1 S.i (a + q) (b + q) ++ [((1 : ℤˣ), S.j, 1)]) +
    -((C.d S.i : ℤ) * q) = divShift C L + t)

/-- A term of the string beside the strand as the term with the strand between the blocks. -/
def targetIso :
    letI := U.grading k α h Q c C hα hQ0 hQ
    karComp (S.strandObj (c := c) (α := α) hα hQ0 hQ)
        (eStringObj (c := c) hα hQ0 hQ S.i (S.inner_add e) q) ≅
      U.divPowObj k α h Q c C hα hQ0 hQ L S.base (S.target α) hwL t :=
  letI := U.grading k α h Q c C hα hQ0 hQ
  divCompShiftIso hα hQ0 hQ S.add_wtDiv_strand (add_wtDiv_eString S.i (S.inner_add e) q)
      (zero_add (-((C.d S.i : ℤ) * q))) ≪≫
    (exists_sidewaysDivIso (c := c) hα hQ0 hQ S.hij hL.plain hL.idem
      (add_wtDiv_append S.add_wtDiv_strand (add_wtDiv_eString S.i (S.inner_add e) q)) hwL ht
      (S.termScale c α q)).choose

variable {L' : List (ℤˣ × I × ℕ)}
  (hL' : IsStrandBetween k α S.base S.i S.j L' (a + (q + 1)) (b + (q + 1)))
  (hwL' : S.base + QuantumGroup.Udot.wtDiv α L' = S.target α) {t' : ℤ}
  (ht' : divShift C (twoBlock 1 S.i (a + (q + 1)) (b + (q + 1)) ++ [((1 : ℤˣ), S.j, 1)]) +
    -((C.d S.i : ℤ) * (q + 1 : ℕ)) = divShift C L' + t')

/-- **The isomorphisms carry the cup between the blocks to the cup right of the strand with the
crossing.** -/
theorem targetIso_comm
    (d : U.divPowObj k α h Q c C hα hQ0 hQ L S.base (S.target α) hwL t ⟶
      U.divPowObj k α h Q c C hα hQ0 hQ L' S.base (S.target α) hwL' t')
    (hd : divOp d = opOf (uIdem k α h Q c L S.base (S.target α) hwL) *
      ((((c S.base S.i)⁻¹ : kˣ) : k) • rightCup k α _ S.base S.i S.j (a + q) (b + q)) *
        opOf (uIdem k α h Q c L' S.base (S.target α) hwL')) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    (S.targetIso (c := c) hα hQ0 hQ e q hL hwL ht).hom ≫ d =
      karCompMap (𝟙 (S.strandObj (c := c) (α := α) hα hQ0 hQ))
          (eStringHom (c := c) hα hQ0 hQ S.i (S.coroot_inner hα e) (S.inner_add e) q) ≫
        (S.targetIso (c := c) hα hQ0 hQ e (q + 1) hL' hwL' ht').hom := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  obtain ⟨f, hf⟩ := exists_divOp_congr (zero_add (-((C.d S.i : ℤ) * q)))
    (zero_add (-((C.d S.i : ℤ) * (q + 1 : ℕ))))
    (divCompMap hα hQ0 hQ S.add_wtDiv_strand (add_wtDiv_eString S.i (S.inner_add e) q)
      (t := (0 : ℤ)) (𝟙 (S.strandObj (c := c) (α := α) hα hQ0 hQ))
      (eStringHom (c := c) hα hQ0 hQ S.i (S.coroot_inner hα e) (S.inner_add e) q))
  have h₁ := divCompIso_comm (hW := S.add_wtDiv_strand) (hW₁ := S.add_wtDiv_strand)
    (hV := add_wtDiv_eString S.i (S.inner_add e) q)
    (hV₁ := add_wtDiv_eString S.i (S.inner_add e) (q + 1))
    (𝟙 (S.strandObj (c := c) (α := α) hα hQ0 hQ))
    (eStringHom (c := c) hα hQ0 hQ S.i (S.coroot_inner hα e) (S.inner_add e) q)
    (zero_add (-((C.d S.i : ℤ) * q))) (zero_add (-((C.d S.i : ℤ) * (q + 1 : ℕ)))) f hf.symm
  have hop := hf.trans (divOp_compRight (hW := S.add_wtDiv_strand) (t := (0 : ℤ)) _ _ _
    (op_eStringHom (c := c) hα hQ0 hQ S.i (S.coroot_inner hα e) (S.inner_add e) q))
  have hside : f ≫ (exists_sidewaysDivIso (c := c) hα hQ0 hQ S.hij hL'.plain hL'.idem
        (add_wtDiv_append S.add_wtDiv_strand (add_wtDiv_eString S.i (S.inner_add e) (q + 1))) hwL'
        ht' (S.termScale c α (q + 1))).choose.hom =
      (exists_sidewaysDivIso (c := c) hα hQ0 hQ S.hij hL.plain hL.idem
        (add_wtDiv_append S.add_wtDiv_strand (add_wtDiv_eString S.i (S.inner_add e) q)) hwL ht
        (S.termScale c α q)).choose.hom ≫ d := by
    refine sidewaysDiv_comp (c := c) hα hQ0 hQ S.hij hL.plain hL.idem _ hwL hL'.plain hL'.idem
      rfl rfl (s₁ := (((c (S.inner α) S.i)⁻¹ : kˣ) : k))
      (s₂ := (((c S.base S.i)⁻¹ : kˣ) : k))
      (x := ((S.termScale c α q : kˣ) : k)) (x' := ((S.termScale c α (q + 1) : kˣ) : k))
      ?_ ?_ hd (Exists.choose_spec (exists_sidewaysDivIso (c := c) hα hQ0 hQ S.hij hL.plain hL.idem
        _ hwL ht _)) (Exists.choose_spec (exists_sidewaysDivIso (c := c) hα hQ0 hQ S.hij hL'.plain
          hL'.idem _ hwL' ht' _))
    · rw [← Units.val_mul, ← Units.val_mul, termScale, termScale, pow_succ', mul_assoc,
        inv_mul_cancel_left, mul_comm]
    · refine hop.trans ?_
      refine congrArg (_ * · * _) (congrArg (_ • ·) ?_)
      rw [← P_mul_diagOp_leftCup (α := α) S.base S.i S.j (a + q) (b + q),
        plainWord_twoBlock_strand, cupDiagram,
        whisk_gen_of_eq (lam := S.base) (mu := S.inner α) _ _ _ _ _
          (by simp [act, inner, plainWord])]
      simp [plainWord, cupGen]
  refine Eq.trans ?_ ((congrArg (· ≫ _) h₁).trans (Category.assoc _ _ _))
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg (_ ≫ ·) hside.symm

end SlideCase

end FoamCat

end
