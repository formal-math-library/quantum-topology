/-
The composites of a string with two crossing strands as the sources of a half slide.
-/
import Canon.Lemmas.FoamCategories.Invariance.HalfSlideTerms

/-!
# The crossing beside a string

Beside the string `E_i^(l+q) F_i^(r+q) 1_λ` the crossing `E_j E_i ⟶ E_i E_j` is the crossing map
of the half slide (`FoamCat.SlideCase.nonempty_crossCone_iso`).

## Main definitions

* `FoamCat.karCompRightMap`, `FoamCat.SlideCase.crossBeside`.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits PresentedBicategory KacMoody
  Idempotents CochainComplex

noncomputable section

namespace FoamCat

section Whisker

variable {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)] [LocallyPreadditive B]
  {b c : B} {Q Q' : Karoubi (Mat_ (b ⟶ c))}

/-- A morphism of the right factor as a transformation of the composites with it. -/
def karCompRightMap (a : B) (η : Q ⟶ Q') : karCompRight a Q ⟶ karCompRight a Q' where
  app P := karCompMap (𝟙 P) η
  naturality _ _ f := by
    change karCompMap f (𝟙 Q) ≫ karCompMap (𝟙 _) η = karCompMap (𝟙 _) η ≫ karCompMap f (𝟙 Q')
    rw [← karCompMap_comp, ← karCompMap_comp, Category.id_comp, Category.comp_id,
      Category.id_comp, Category.comp_id]

end Whisker

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  [Fact (IsBubbleCompatible α h Q c)]
  {C : QuantumGroup.CartanDatum I} (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

section Square

variable {hα hQ0 hQ} {W W₁ V V₁ : List (ℤˣ × I × ℕ)} {lam mu nu : X}
  {hW : lam + QuantumGroup.Udot.wtDiv α W = mu} {hV : mu + QuantumGroup.Udot.wtDiv α V = nu}
  {t t' t₁ t₁' : ℤ}

variable (hα hQ0 hQ hW hV) in
/-- The composite of two products of divided powers, with the shift written in any way. -/
def divCompShiftIso {s : ℤ} (e : t + t' = s) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    karComp (U.divPowObj k α h Q c C hα hQ0 hQ W lam mu hW t)
        (U.divPowObj k α h Q c C hα hQ0 hQ V mu nu hV t') ≅
      U.divPowObj k α h Q c C hα hQ0 hQ (V ++ W) lam nu (add_wtDiv_append hW hV) s :=
  letI := U.grading k α h Q c C hα hQ0 hQ
  divCompIso hα hQ0 hQ hW hV t t' ≪≫ eqToIso (by rw [e])

/-- Two morphisms side by side in a square with their product, for any way to write the
shifts. -/
theorem divCompIso_comm {hW₁ : lam + QuantumGroup.Udot.wtDiv α W₁ = mu}
    {hV₁ : mu + QuantumGroup.Udot.wtDiv α V₁ = nu}
    (φ : U.divPowObj k α h Q c C hα hQ0 hQ W lam mu hW t ⟶
      U.divPowObj k α h Q c C hα hQ0 hQ W₁ lam mu hW₁ t₁)
    (ψ : U.divPowObj k α h Q c C hα hQ0 hQ V mu nu hV t' ⟶
      U.divPowObj k α h Q c C hα hQ0 hQ V₁ mu nu hV₁ t₁') {s s₁ : ℤ} (e : t + t' = s)
    (e₁ : t₁ + t₁' = s₁)
    (f : U.divPowObj k α h Q c C hα hQ0 hQ (V ++ W) lam nu (add_wtDiv_append hW hV) s ⟶
      U.divPowObj k α h Q c C hα hQ0 hQ (V₁ ++ W₁) lam nu (add_wtDiv_append hW₁ hV₁) s₁)
    (hf : divOp (divCompMap hα hQ0 hQ hW hV φ ψ) = divOp f) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    (divCompShiftIso hα hQ0 hQ hW hV e).hom ≫ f =
      karCompMap φ ψ ≫ (divCompShiftIso hα hQ0 hQ hW₁ hV₁ e₁).hom := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  subst e e₁
  simp only [divCompShiftIso, eqToIso_refl, Iso.trans_refl]
  rw [← divOp_injective hf, divCompMap]
  exact Iso.hom_inv_id_assoc _ _

end Square

variable {i : I} {lam mu : X} {a b : ℕ} (hab : h i lam = (b : ℤ) - a)
  (hmu : lam + ((a : ℤ) - b) • α i = mu)

/-- The differential of a string out of a degree `q ≥ 0`. -/
theorem eString_d (q : ℕ) :
    (eString (c := c) hα hQ0 hQ i hab hmu).d (q : ℤ) ((q + 1 : ℕ) : ℤ) =
      eStringHom hα hQ0 hQ i hab hmu q := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  exact CochainComplex.of_d _ _ _

namespace SlideCase

variable (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))
  (S : SlideCase h Q C)

variable (α) in
/-- The weight between the string and the two crossing strands. -/
abbrev upper : X :=
  S.base + ((S.l : ℤ) - S.r) • α S.i

/-- The two crossing strands lead to the weight on the left. -/
theorem add_wtDiv_pair :
    S.upper α + QuantumGroup.Udot.wtDiv α [((1 : ℤˣ), S.j, 1), (1, S.i, 1)] = S.target α := by
  simp [upper, target, QuantumGroup.Udot.wtDiv, sub_smul, add_smul]
  abel

/-- So do the two strands after crossing. -/
theorem add_wtDiv_pair' :
    S.upper α + QuantumGroup.Udot.wtDiv α [((1 : ℤˣ), S.i, 1), (1, S.j, 1)] = S.target α := by
  simp [upper, target, QuantumGroup.Udot.wtDiv, sub_smul, add_smul]
  abel

/-- The crossing of the two strands is a morphism. -/
theorem exists_crossPair :
    ∃ φ : U.divPowObj k α h Q c C hα hQ0 hQ [((1 : ℤˣ), S.j, 1), (1, S.i, 1)] (S.upper α)
          (S.target α) S.add_wtDiv_pair S.shift ⟶
        U.divPowObj k α h Q c C hα hQ0 hQ [((1 : ℤˣ), S.i, 1), (1, S.j, 1)] (S.upper α)
          (S.target α) S.add_wtDiv_pair' (S.shift - C.d S.i),
      divOp φ = opOf (uIdem k α h Q c _ (S.upper α) (S.target α) S.add_wtDiv_pair ≫
        ((1 : k) • cell (divHom _ (S.upper α) (S.target α) S.add_wtDiv_pair)
          (divHom _ (S.upper α) (S.target α) S.add_wtDiv_pair')
          (gen k α (S.upper α) [] (Gen.cross S.j S.i) [])
          (gen_cross_mem_cells (k := k) (α := α) (S.upper α) [] S.j S.i [])) ≫
        uIdem k α h Q c _ (S.upper α) (S.target α) S.add_wtDiv_pair') :=
  exists_cutDivMap (c := c) hα hQ0 hQ S.add_wtDiv_pair S.add_wtDiv_pair' _
    (n := (C.d S.i : ℤ))
    (mem_homogeneousPart_of_eq (ι_mem_homogeneousPart _)
      (by simp [Gen.cross, Gen.deg, S.cartan_ji, S.d_eq]))
    (by simp [divShift]) _

/-- The crossing of the two strands as a morphism. -/
def crossPair :=
  (S.exists_crossPair (c := c) (α := α) hα hQ0 hQ).choose

/-- The string on the right. -/
abbrev string :=
  eString (c := c) hα hQ0 hQ S.i (lam := S.base) (mu := S.upper α) (a := S.l) (b := S.r)
    S.hbase rfl

/-- The crossing beside the string, as a map of complexes. -/
def crossBeside :=
  letI := U.grading k α h Q c C hα hQ0 hQ
  (NatTrans.mapHomologicalComplex (karCompRightMap _ (S.crossPair (c := c) (α := α) hα hQ0 hQ))
    (ComplexShape.up ℤ)).app (S.string hα hQ0 hQ)

/-- The shifts of the sources before the crossing. -/
theorem shift_srcA (q : ℕ) : -((C.d S.i : ℤ) * q) + S.shift = S.shiftOf .srcA q :=
  neg_add_eq_sub _ _

/-- The shifts of the sources after the crossing. -/
theorem shift_srcB (q : ℕ) :
    -((C.d S.i : ℤ) * q) + (S.shift - C.d S.i) = S.shiftOf .srcB q := by
  show _ = S.shift - (C.d S.i : ℤ) * (q + 1 : ℕ)
  push_cast
  ring

attribute [local instance] fintypeWordOf

/-- A term of the string with the two strands. -/
def sourceIso (q : ℕ) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    karComp (eStringObj (c := c) hα hQ0 hQ S.i (lam := S.base) (mu := S.upper α) (a := S.l)
      (b := S.r) rfl q)
        (U.divPowObj k α h Q c C hα hQ0 hQ [((1 : ℤˣ), S.j, 1), (1, S.i, 1)] (S.upper α)
          (S.target α) S.add_wtDiv_pair S.shift) ≅ S.obj hα hQ0 hQ .srcA q :=
  divCompShiftIso hα hQ0 hQ (add_wtDiv_eString S.i rfl q) S.add_wtDiv_pair (S.shift_srcA q)

/-- A term of the string with the two strands after crossing. -/
def sourceIso' (q : ℕ) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    karComp (eStringObj (c := c) hα hQ0 hQ S.i (lam := S.base) (mu := S.upper α) (a := S.l)
      (b := S.r) rfl q)
        (U.divPowObj k α h Q c C hα hQ0 hQ [((1 : ℤˣ), S.i, 1), (1, S.j, 1)] (S.upper α)
          (S.target α) S.add_wtDiv_pair' (S.shift - C.d S.i)) ≅ S.obj hα hQ0 hQ .srcB q :=
  divCompShiftIso hα hQ0 hQ (add_wtDiv_eString S.i rfl q) S.add_wtDiv_pair' (S.shift_srcB q)

include hQs in
/-- The differential of the string beside the strands. -/
theorem sourceIso_comm (q : ℕ) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    (S.sourceIso (c := c) (α := α) hα hQ0 hQ q).hom ≫ S.diffHom hα hQ0 hQ hQs .srcA q =
      karCompMap (eStringHom (c := c) hα hQ0 hQ S.i S.hbase rfl q) (𝟙 _) ≫
        (S.sourceIso hα hQ0 hQ (q + 1)).hom := by
  have hc := (Fact.out : IsBubbleCompatible α h Q c).1
  have key := divCompIso_comm (hV := S.add_wtDiv_pair)
    (eStringHom (c := c) hα hQ0 hQ S.i S.hbase rfl q) (𝟙 _) (S.shift_srcA q) (S.shift_srcA (q + 1))
    (S.diffHom hα hQ0 hQ hQs .srcA q)
  refine key ?_
  refine (divOp_compLeft _ _ _ (op_eStringHom hα hQ0 hQ S.i S.hbase rfl q)).trans ?_
  refine Eq.trans ?_ (S.op_diffHom_cut hα hQ0 hQ hQs _ q).symm
  refine congrArg (_ * · * _) ?_
  simp [slideDiffDiagram, slideWord, SlideTerm.letters, SlideTerm.place, markedWord, plainWord,
    twoBlock, cupDiagram, cupGen, whisk_gen_of_eq, diagOp, List.replicate_succ,
    scalar_replicate_down S.base S.i (fun μ => hc μ S.i)]

include hQs in
/-- The differential of the string beside the crossed strands. -/
theorem sourceIso'_comm (q : ℕ) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    (S.sourceIso' (c := c) (α := α) hα hQ0 hQ q).hom ≫ S.diffHom hα hQ0 hQ hQs .srcB q =
      karCompMap (eStringHom (c := c) hα hQ0 hQ S.i S.hbase rfl q) (𝟙 _) ≫
        (S.sourceIso' hα hQ0 hQ (q + 1)).hom := by
  have hc := (Fact.out : IsBubbleCompatible α h Q c).1
  have key := divCompIso_comm (hV := S.add_wtDiv_pair')
    (eStringHom (c := c) hα hQ0 hQ S.i S.hbase rfl q) (𝟙 _) (S.shift_srcB q) (S.shift_srcB (q + 1))
    (S.diffHom hα hQ0 hQ hQs .srcB q)
  refine key ?_
  refine (divOp_compLeft _ _ _ (op_eStringHom hα hQ0 hQ S.i S.hbase rfl q)).trans ?_
  refine Eq.trans ?_ (S.op_diffHom_cut hα hQ0 hQ hQs _ q).symm
  refine congrArg (_ * · * _) ?_
  simp [slideDiffDiagram, slideWord, SlideTerm.letters, SlideTerm.place, markedWord, plainWord,
    twoBlock, cupDiagram, cupGen, whisk_gen_of_eq, diagOp, List.replicate_succ,
    scalar_replicate_down S.base S.i (fun μ => hc μ S.i)]

include hQs in
/-- The crossing beside a term is the crossing of the column. -/
theorem sourceIso_cross (q : ℕ) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    (S.sourceIso (c := c) (α := α) hα hQ0 hQ q).hom ≫ (S.homs hα hQ0 hQ hQs q).cross =
      karCompMap (𝟙 _) (S.crossPair (c := c) (α := α) hα hQ0 hQ) ≫
        (S.sourceIso' hα hQ0 hQ q).hom := by
  have key := divCompIso_comm (hV := S.add_wtDiv_pair) (hV₁ := S.add_wtDiv_pair')
    (hW := add_wtDiv_eString S.i rfl q) (hW₁ := add_wtDiv_eString S.i rfl q)
    (𝟙 _) (S.crossPair (c := c) (α := α) hα hQ0 hQ) (S.shift_srcA q) (S.shift_srcB q)
    (S.homs hα hQ0 hQ hQs q).cross
  refine key ?_
  refine (divOp_compRight _ _ _
    (S.exists_crossPair (c := c) (α := α) hα hQ0 hQ).choose_spec).trans ?_
  refine Eq.trans ?_ (S.op_cross_cut hα hQ0 hQ hQs q).symm
  refine congrArg (_ * · * _) ?_
  rw [one_smul, whisk_gen_of_eq (lam := S.base) _ _ _ _ _
    (by rw [wordAct_plainWord]; exact add_wtDiv_eString S.i rfl q)]
  simp [slideWord, SlideTerm.letters, plainWord, twoBlock]

include hQs in
/-- **The cone of the crossing beside the string is that of the crossing map of the slide.** -/
theorem nonempty_crossCone_iso :
    Nonempty (mappingCone (S.crossBeside (c := c) (α := α) hα hQ0 hQ) ≅
      mappingCone (S.crossMap hα hQ0 hQ hQs)) := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  refine ⟨coneIsoOfIso _ _
    (natComplexIso (S.isZero_zeroObj hα hQ0 hQ) _ _ _
      (fun n => Functor.map_isZero (karCompRight _ _)
        (isZero_stringZero (c := c) hα hQ0 hQ S.base (S.upper α)))
      (fun q => S.sourceIso hα hQ0 hQ q) fun q => ?_)
    (natComplexIso (S.isZero_zeroObj hα hQ0 hQ) _ _ _
      (fun n => Functor.map_isZero (karCompRight _ _)
        (isZero_stringZero (c := c) hα hQ0 hQ S.base (S.upper α)))
      (fun q => S.sourceIso' hα hQ0 hQ q) fun q => ?_) ?_⟩
  · exact (S.sourceIso_comm (c := c) hα hQ0 hQ hQs q).trans
      (congrArg (fun x => (karCompRight _ _).map x ≫ _)
        (eString_d (c := c) hα hQ0 hQ S.hbase rfl q).symm)
  · exact (S.sourceIso'_comm (c := c) hα hQ0 hQ hQs q).trans
      (congrArg (fun x => (karCompRight _ _).map x ≫ _)
        (eString_d (c := c) hα hQ0 hQ S.hbase rfl q).symm)
  · refine HomologicalComplex.hom_ext _ _ fun p => ?_
    cases p with
    | ofNat q => exact (S.sourceIso_cross (c := c) hα hQ0 hQ hQs q).symm
    | negSucc n =>
      exact (Functor.map_isZero (karCompRight _ _)
        (isZero_stringZero (c := c) hα hQ0 hQ S.base (S.upper α))).eq_of_src _ _

end SlideCase

end FoamCat

end
