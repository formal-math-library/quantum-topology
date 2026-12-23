/-
Cups and caps read their word only through the box.
-/
import Canon.FoamCategories.Webster.Cups
import Canon.Lemmas.KhovanovStudies.WebsterCupWord.BoxData

/-!
# Cups and caps along two words with the same box

The bimodule of a coevaluation is given by relations that read the word of the longest element
only through the labels of the box and its idempotent. So two words with the same box and the
same shift of the box give one bimodule, and then the same functors of cups and caps once the
two shifts of a cup agree. This applies when the sequences of the two words at the left label
differ only by entries without strands, as for the two reduced words of `𝔰𝔩₃` at `ω₁`.

The relations are written here once more with the box as a variable, which is what allows it to
be replaced; `KhovanovStudies.WebsterCupWord.setOf_isCapRelation` says that they are those of
`FoamCat.Webster.IsCapRelation`.

## Main results

* `KhovanovStudies.WebsterCupWord.setOf_isCapRelation`: the relations as a function of the box.
* `KhovanovStudies.WebsterCupWord.isCup_iff_of_boxData`,
  `KhovanovStudies.WebsterCupWord.isCap_iff_of_boxData`: equal boxes give the same functors.
* `KhovanovStudies.WebsterCupWord.isCup_iff_of_strandEntries`,
  `KhovanovStudies.WebsterCupWord.isCap_iff_of_strandEntries`: so do equal entries with strands.
-/

universe u v

open CategoryTheory Limits
open scoped TensorProduct

namespace KhovanovStudies.WebsterCupWord

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} {l : ℕ} {lamPlus : Fin (l + 2) → I → ℕ}
  {j : Fin (l + 1)} {ν g : Multiset I}

variable (Q) in
/-- The sum of the arrangements below a maximum with the labels `g` between the two red ends. -/
noncomputable abbrev idemBelow (x : CapPlace lamPlus j ν) (g : Multiset I) :
    TensorProductAlgebra Q lamPlus (ν + g) :=
  ∑ᶠ s : {s : StendhalTriple (capPair lamPlus j) g //
      (s.kappa 0 : ℕ) = 0 ∧ (s.kappa 1 : ℕ) = Multiset.card g},
    TensorProductAlgebra.idem Q lamPlus (insertTriple x s.1)

variable (Q) in
/-- The element that takes the generator to `a G z`, for the labels `g` of the cap. -/
noncomputable abbrev tensorBelow (g : Multiset I)
    (a : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν) (x : CapPlace lamPlus j ν)
    (z : TensorProductAlgebra Q lamPlus (ν + g)) :
    TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k] TensorProductAlgebra Q lamPlus (ν + g) :=
  (a * TensorProductAlgebra.idem Q _ x.triple) ⊗ₜ
    TensorProductAlgebra.flip Q lamPlus (idemBelow Q x g * z)

variable [Fact (IsParameterPolynomials C Q)]

variable (C Q D) in
/-- The left ideal killed in the module of a box with idempotent `e`. -/
noncomputable abbrev killedBy (lam mu : I → ℕ) (g : Multiset I)
    (e : TensorProductAlgebra Q ![lam, mu] g) :
    Submodule (TensorProductAlgebra Q ![lam, mu] g) (TensorProductAlgebra Q ![lam, mu] g) :=
  Submodule.span _ ({1 - e} ∪ {z | ∃ s : StendhalTriple ![lam, mu] g,
    (s.kappa 1 : ℕ) < Multiset.card g ∧ ∃ n, ∃ y ∈
      TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q ![lam, mu] g n,
      z = TensorProductAlgebra.idem Q ![lam, mu] s * y * e})

variable (C Q D lamPlus j) in
/-- The relations of the bimodule of a coevaluation for a box with labels and idempotent `B`. -/
def relationSet (B : Σ' g : Multiset I, TensorProductAlgebra Q (capPair lamPlus j) g)
    (ν : Multiset I) :
    Set (TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
      TensorProductAlgebra Q lamPlus (ν + B.1)) :=
  {z | z = 1 - ∑ᶠ x : CapPlace lamPlus j ν, tensorBelow Q B.1 1 x 1} ∪
  {z | ∃ (x : CapPlace lamPlus j ν)
      (v : FreeAlgebra k (StendhalAlgebra.Gen (capPair lamPlus j) B.1)),
    TensorProductAlgebra.flip Q (capPair lamPlus j)
        (TensorProductAlgebra.mk Q _ (StendhalAlgebra.mk Q _ v)) ∈
      killedBy C Q D (lamPlus j.castSucc) (lamPlus j.succ) B.1 B.2 ∧
    z = tensorBelow Q B.1 1 x (insertDiagram x v)} ∪
  {z | ∃ (x : CapPlace lamPlus j ν) (b : Fin (Multiset.card ν)),
    z = tensorBelow Q B.1 (TensorProductAlgebra.mk Q _ (StendhalAlgebra.dot Q _ b x.triple)) x 1 -
      tensorBelow Q B.1 1 x
        (dotAt Q lamPlus (outerPlace x B.1 b) * idemBelow Q x B.1)} ∪
  {z | ∃ (x y : CapPlace lamPlus j ν) (b : Fin (Multiset.card ν - 1))
      (h : x.triple.Adjacent b), y.triple = x.triple.swap b ∧ y.pos = x.pos ∧ x.SameSide b ∧
    z = tensorBelow Q B.1
        (TensorProductAlgebra.mk Q _ (StendhalAlgebra.cross Q _ b x.triple h)) x 1 -
      tensorBelow Q B.1 1 y
        (crossAt Q lamPlus (outerPlace x B.1 b) * idemBelow Q x B.1)} ∪
  {z | ∃ (x y : CapPlace lamPlus j ν) (m : Fin l) (h : x.triple.Step m y.triple),
    y.pos = x.pos ∧
    z = tensorBelow Q B.1 (TensorProductAlgebra.mk Q _ (StendhalAlgebra.up Q _ h)) x 1 -
      tensorBelow Q B.1 1 y (redAt Q lamPlus (gapSkip j m) * idemBelow Q x B.1)} ∪
  {z | ∃ (x y : CapPlace lamPlus j ν) (m : Fin l) (h : x.triple.Step m y.triple),
    y.pos = x.pos ∧
    z = tensorBelow Q B.1 (TensorProductAlgebra.mk Q _ (StendhalAlgebra.down Q _ h)) y 1 -
      tensorBelow Q B.1 1 x (redAt Q lamPlus (gapSkip j m) * idemBelow Q y B.1)} ∪
  {z | ∃ (x y : CapPlace lamPlus j ν) (b : Fin (Multiset.card ν))
      (v : FreeAlgebra k (StendhalAlgebra.Gen (capPair lamPlus j) B.1)),
    y.triple = x.triple ∧ y.Passes x b ∧
    z = tensorBelow Q B.1 1 x (insertDiagram x v * (redAt Q lamPlus j.castSucc *
          ((List.range (Multiset.card B.1)).map
            fun i => crossAt Q lamPlus (y.pos + i)).prod *
          redAt Q lamPlus j.succ * idemBelow Q y B.1)) -
      (B.1.map fun m => if m = x.triple.seq b then (-1 : k) else
        (Q (x.triple.seq b) m).coeff
          (Finsupp.single 0 (-C.cartan (x.triple.seq b) m).toNat)).prod •
        tensorBelow Q B.1 1 y (insertDiagram y v)} ∪
  {z | ∃ (x y : CapPlace lamPlus j ν) (b : Fin (Multiset.card ν))
      (v : FreeAlgebra k (StendhalAlgebra.Gen (capPair lamPlus j) B.1)),
    y.triple = x.triple ∧ x.Passes y b ∧
    z = tensorBelow Q B.1 1 x (insertDiagram x v * (redAt Q lamPlus j.succ *
          ((List.range (Multiset.card B.1)).reverse.map
            fun i => crossAt Q lamPlus (x.pos + i)).prod *
          redAt Q lamPlus j.castSucc * idemBelow Q y B.1)) -
      tensorBelow Q B.1 1 y (insertDiagram y v)}

variable (C Q lamPlus j) in
/-- The labels and the idempotent of the box of a cap, as a pair on the two red ends. -/
noncomputable abbrev capBox (w : List I) :
    Σ' g : Multiset I, TensorProductAlgebra Q (capPair lamPlus j) g :=
  boxData C Q w (lamPlus j.castSucc) (lamPlus j.succ)

omit [Fintype I] in
/-- The relations of a cap are those of its box. -/
theorem setOf_isCapRelation (w : List I) (ν : Multiset I) :
    {z | IsCapRelation C Q D w (lamPlus := lamPlus) (j := j) (ν := ν) z} =
      relationSet C Q D lamPlus j (capBox C Q lamPlus j w) ν := by
  ext z
  constructor
  · intro h
    cases h with
    | unit => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl rfl))))))
    | box x v hv =>
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨x, v, hv, rfl⟩))))))
    | dot x b => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨x, b, rfl⟩)))))
    | cross x y b h hy hpos hb =>
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨x, y, b, h, hy, hpos, hb, rfl⟩))))
    | up x y m h hpos => exact Or.inl (Or.inl (Or.inl (Or.inr ⟨x, y, m, h, hpos, rfl⟩)))
    | down x y m h hpos => exact Or.inl (Or.inl (Or.inr ⟨x, y, m, h, hpos, rfl⟩))
    | fromLeft x y b hy hp v => exact Or.inl (Or.inr ⟨x, y, b, v, hy, hp, rfl⟩)
    | fromRight x y b hy hp v => exact Or.inr ⟨x, y, b, v, hy, hp, rfl⟩
  · rintro (((((((rfl | ⟨x, v, hv, rfl⟩) | ⟨x, b, rfl⟩) | ⟨x, y, b, h, hy, hpos, hb, rfl⟩) |
      ⟨x, y, m, h, hpos, rfl⟩) | ⟨x, y, m, h, hpos, rfl⟩) | ⟨x, y, b, v, hy, hp, rfl⟩) |
      ⟨x, y, b, v, hy, hp, rfl⟩)
    · exact IsCapRelation.unit
    · exact IsCapRelation.box x v hv
    · exact IsCapRelation.dot x b
    · exact IsCapRelation.cross x y b h hy hpos hb
    · exact IsCapRelation.up x y m h hpos
    · exact IsCapRelation.down x y m h hpos
    · exact IsCapRelation.fromLeft x y b hy hp v
    · exact IsCapRelation.fromRight x y b hy hp v

variable (C Q lamPlus j) in
/-- The relations in every block, together with the labels of the cap. -/
noncomputable abbrev RelationData : Type (max u v) :=
  Σ' g : Multiset I, ∀ ν : Multiset I,
    Set (TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
      TensorProductAlgebra Q lamPlus (ν + g))

variable (C Q D lamPlus j) in
/-- The relations of a cap in every block. -/
noncomputable abbrev relationData (w : List I) : RelationData Q lamPlus j :=
  ⟨capContent C w lamPlus j,
    fun ν => {z | IsCapRelation C Q D w (lamPlus := lamPlus) (j := j) (ν := ν) z}⟩

omit [Fintype I] in
/-- Equal boxes give equal relations. -/
theorem relationData_congr {w w' : List I}
    (h : capBox C Q lamPlus j w = capBox C Q lamPlus j w') :
    relationData C Q D lamPlus j w = relationData C Q D lamPlus j w' := by
  let R : (Σ' g : Multiset I, TensorProductAlgebra Q (capPair lamPlus j) g) →
      RelationData Q lamPlus j :=
    fun B => ⟨B.1, relationSet C Q D lamPlus j B⟩
  have e : ∀ v : List I, relationData C Q D lamPlus j v = R (capBox C Q lamPlus j v) := fun v =>
    congrArg (PSigma.mk _) (funext (setOf_isCapRelation v))
  rw [e, e, h]

/-- The grading of `T^λ ⊗ T^{λ⁺}` for any labels of the cap. -/
noncomputable local instance gradedAlgebraBelow (g : Multiset I) :
    GradedAlgebra (sumGrading (grading C Q D (lamPlus ∘ gapSkip j) ν)
      (grading C Q D lamPlus (ν + g))) :=
  Submodule.tensorGrading.instGradedAlgebra (k := k) (grading C Q D (lamPlus ∘ gapSkip j) ν)
    (grading C Q D lamPlus (ν + g))

variable (C Q D) in
/-- The homogeneous parts of a set in `T^λ ⊗ T^{λ⁺}`. -/
abbrev components (S : RelationData Q lamPlus j) (ν : Multiset I) :
    Set (GradedModuleCatB.regular (sumGrading (grading C Q D (lamPlus ∘ gapSkip j) ν)
      (grading C Q D lamPlus (ν + S.1)))) :=
  {y | ∃ z, z ∈ S.2 ν ∧ ∃ n, y = GradedModule.component (GradedModuleCatB.regular
    (sumGrading (grading C Q D (lamPlus ∘ gapSkip j) ν)
      (grading C Q D lamPlus (ν + S.1)))).isInternal n z}

variable (C Q D) in
/-- The quotient by the homogeneous parts of given relations, shifted by `s`. -/
noncomputable abbrev quotientBimodule (S : RelationData Q lamPlus j) (s : ℤ) (ν : Multiset I) :
    GradedModuleCatB (sumGrading (grading C Q D (lamPlus ∘ gapSkip j) ν)
      (grading C Q D lamPlus (ν + S.1))) :=
  (GradedModuleCatB.quotObj _ (GradedModuleCatB.isHomogeneous_span
    (s := components C Q D S ν) (by
      rintro y ⟨z, -, n, rfl⟩
      exact ⟨n, GradedModule.component_mem _ n z⟩)))⟦s⟧

omit [Fintype I] in
/-- **Equal boxes give the same cups.** -/
theorem isCup_iff_of_boxData {w w' : List I}
    (h : capBox C Q lamPlus j w = capBox C Q lamPlus j w')
    (hs : boxShift C w (lamPlus j.castSucc) = boxShift C w' (lamPlus j.castSucc))
    (ha : KLR.CupCap.twoRho C w (lamPlus j.castSucc) =
      KLR.CupCap.twoRho C w' (lamPlus j.castSucc))
    (ht : twoRhoCheck C w (lamPlus j.castSucc) = twoRhoCheck C w' (lamPlus j.castSucc))
    (Φ : Cat C Q D (lamPlus ∘ gapSkip j) ⥤ Cat C Q D lamPlus) :
    IsCup C D Q w lamPlus j Φ ↔ IsCup C D Q w' lamPlus j Φ := by
  let P : RelationData Q lamPlus j → ℕ → ℕ → ℕ → Prop := fun S σ a t =>
    (∀ ν : Multiset I, ∃ K : ScaledDerivedCategory C Q D (lamPlus ∘ gapSkip j) ν ⥤
        ScaledDerivedCategory C Q D lamPlus (ν + S.1),
      IsDerivedTensor (bimoduleOfLeft (TensorProductAlgebra.flipHom Q lamPlus)
          (unop_flipHom_mem C Q D) (quotientBimodule C Q D S (-(D * σ : ℤ)) ν)) K ∧
        Nonempty (Φ ⋙ Pi.eval _ (ν + S.1) ≅ Pi.eval _ ν ⋙ K ⋙
          shift C Q D lamPlus (ν + S.1) (D * a) (-(t : ℤ)))) ∧
    ∀ μ : Multiset I, ¬S.1 ≤ μ →
      ∀ X : Cat C Q D (lamPlus ∘ gapSkip j), IsZero ((Φ.obj X) μ)
  have e : ∀ v : List I, IsCup C D Q v lamPlus j Φ = P (relationData C Q D lamPlus j v)
      (boxShift C v (lamPlus j.castSucc)) (KLR.CupCap.twoRho C v (lamPlus j.castSucc))
      (twoRhoCheck C v (lamPlus j.castSucc)) := fun _ => rfl
  rw [e, e, relationData_congr h, hs, ha, ht]

omit [Fintype I] in
/-- **Equal boxes give the same caps.** -/
theorem isCap_iff_of_boxData {w w' : List I}
    (h : capBox C Q lamPlus j w = capBox C Q lamPlus j w')
    (hs : boxShift C w (lamPlus j.castSucc) = boxShift C w' (lamPlus j.castSucc))
    (Φ : Cat C Q D lamPlus ⥤ Cat C Q D (lamPlus ∘ gapSkip j)) :
    IsCap C D Q w lamPlus j Φ ↔ IsCap C D Q w' lamPlus j Φ := by
  let P : RelationData Q lamPlus j → ℕ → Prop := fun S σ =>
    ∀ ν : Multiset I, ∃ K : ScaledDerivedCategory C Q D lamPlus (ν + S.1) ⥤
        ScaledDerivedCategory C Q D (lamPlus ∘ gapSkip j) ν,
      IsDerivedTensor (bimoduleOfLeftSwap (TensorProductAlgebra.flipHom Q (lamPlus ∘ gapSkip j))
          (unop_flipHom_mem C Q D) (quotientBimodule C Q D S (-(D * σ : ℤ)) ν)) K ∧
        Nonempty (Φ ⋙ Pi.eval _ ν ≅ Pi.eval _ (ν + S.1) ⋙ K)
  have e : ∀ v : List I, IsCap C D Q v lamPlus j Φ = P (relationData C Q D lamPlus j v)
      (boxShift C v (lamPlus j.castSucc)) := fun _ => rfl
  rw [e, e, relationData_congr h, hs]

variable {w w' : List I}
  (h : strandEntries (extremalSequence C w fun i => (lamPlus j.castSucc i : ℤ)) =
    strandEntries (extremalSequence C w' fun i => (lamPlus j.castSucc i : ℤ)))

include h

omit [Fintype I] in
/-- **Words whose sequences have the same entries with strands give the same cups.** -/
theorem isCup_iff_of_strandEntries (Φ : Cat C Q D (lamPlus ∘ gapSkip j) ⥤ Cat C Q D lamPlus) :
    IsCup C D Q w lamPlus j Φ ↔ IsCup C D Q w' lamPlus j Φ :=
  isCup_iff_of_boxData (boxData_congr _ h) (boxShift_congr h) (twoRho_congr h)
    (twoRhoCheck_congr h) Φ

omit [Fintype I] in
/-- **Words whose sequences have the same entries with strands give the same caps.** -/
theorem isCap_iff_of_strandEntries (Φ : Cat C Q D lamPlus ⥤ Cat C Q D (lamPlus ∘ gapSkip j)) :
    IsCap C D Q w lamPlus j Φ ↔ IsCap C D Q w' lamPlus j Φ :=
  isCap_iff_of_boxData (boxData_congr _ h) (boxShift_congr h) Φ

omit h

end KhovanovStudies.WebsterCupWord
