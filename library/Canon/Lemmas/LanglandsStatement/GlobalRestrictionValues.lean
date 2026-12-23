import Canon.LanglandsStatement.GlobalAutomorphicFamily
import Canon.Lemmas.LanglandsSpectral.TORI.Collapse.AutomorphicLift

/-!
# The restrictions of sheaves on the global spaces to colours and scalars

The module of the restriction of a sheaf to the colours, at a chain on discs over a colour, is that
of the sheaf at the same chain over the position of the colour; similarly for the scalars.

## Main results

* `LanglandsStatement.keepColours_value`: the modules of the restriction to the colours.
* `LanglandsStatement.keepScalars_value`: the modules of the restriction to the scalars.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement.HeckeActionOperad
open LanglandsSpectral (partAt localOperations localAlgebras)

noncomputable section

namespace LanglandsStatement

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}
  (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

section Chains

variable [CharZero k] {n : ℕ} {d : SimplexCategoryᵒᵖ}

/-- The chain of a point over a part. -/
abbrev chainAt (σ : ComposableArrows HeckeActionOperad.{u + 1} n)
    (w : (partPoints (globalOperations χ hχ) σ).obj d) (j : Fin (d.unop.len + 1)) :
    HeckeChain χ hχ :=
  ((globalAutomorphicPoints.toChains χ hχ).app _
    ((pullback.fst (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)).app _
      ((pullback.snd (nerveMap (SubOperation.toOperation σ)) (globalOperations χ hχ)).app _
        w))).obj j

/-- The chain on discs of a point over a part. -/
abbrev discChainAt (σ : ComposableArrows FactorisationOperad.{u + 1} n)
    (w : (partPoints (localOperations k H X) σ).obj d) (j : Fin (d.unop.len + 1)) :
    RootedChainPoint.{u, u + 1} k H X :=
  ((automorphicPoints.toChains k H X).app _
    ((pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k)).app _
      ((pullback.snd (nerveMap (SubOperation.toOperation σ)) (localOperations k H X)).app _
        w))).obj j

omit [CharZero k] in
/-- The chain of a point over a part has the operation of the part. -/
theorem operation_chainAt (σ : ComposableArrows HeckeActionOperad.{u + 1} n)
    (w : (partPoints (globalOperations χ hχ) σ).obj d) (j : Fin (d.unop.len + 1)) :
    ((HeckeChain.toBase χ hχ).obj (chainAt χ hχ σ w j)).1 =
      (SubOperation.toOperation σ).obj (partAt (globalOperations χ hχ) σ w j) := by
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := nerveMap (SubOperation.toOperation σ)) (g := globalOperations χ hχ)) d) w
  have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := reducedHeckeChains (k := k)) (g := nerveMap (HeckeChain.toBase χ hχ))) d)
      ((pullback.fst (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)).app _
        ((pullback.snd (nerveMap (SubOperation.toOperation σ)) (globalOperations χ hχ)).app _ w))
  exact (congrArg (fun z : ComposableArrows (HeckeOperationWithAlgebra k) _ => (z.obj j).1)
    h₂).symm.trans (congrArg (fun z : ComposableArrows HeckeOperation.{u} _ => z.obj j) h₁).symm

omit [CharZero k] in
/-- The chain on discs of a point over a part has the operation of the part. -/
theorem operation_discChainAt (σ : ComposableArrows FactorisationOperad.{u + 1} n)
    (w : (partPoints (localOperations k H X) σ).obj d) (j : Fin (d.unop.len + 1)) :
    (discChainAt σ w j).chain.operation =
      (SubOperation.toOperation σ).obj (partAt (localOperations k H X) σ w j) := by
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := nerveMap (SubOperation.toOperation σ)) (g := localOperations k H X)) d) w
  have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := reducedChains (k := k)) (g := nerveMap (RootedChainPoint.toBase k H X))) d)
      ((pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k)).app _
        ((pullback.snd (nerveMap (SubOperation.toOperation σ)) (localOperations k H X)).app _ w))
  exact (congrArg (fun z : ComposableArrows (OperationWithAlgebra k) _ => (z.obj j).1)
    h₂).symm.trans (congrArg (fun z : ComposableArrows FactorisationOperation.{u + 1} _ => z.obj j)
      h₁).symm

/-- **The restriction to the colours**: its modules at chains on discs over colours are those of the
sheaf at the same chains over the positions of the colours, on simplices of any dimension. -/
theorem keepColours_value (x : (globalAutomorphicFamily χ hχ : SSet.{u + 1}) _⦋n⦌)
    (w : (partPoints (localOperations k H X) (x.1.1 ⋙ algebraPart)).obj d) :
    ∃ w' : (partPoints (globalOperations χ hχ) x.1.1).obj d,
      (pullback.fst (nerveMap (SubOperation.toOperation x.1.1)) _).app _ w' =
        (pullback.fst (nerveMap (SubOperation.toOperation (x.1.1 ⋙ algebraPart))) _).app _ w ⋙
          SubOperation.keep algebraEmbedding x.1.1 ∧
      (∃ B : ComposableArrows (RootedColourChain.{u, u + 1} k H X) d.unop.len,
        B ⋙ RootedColourChain.toPoint k H X =
          (pullback.snd _ _ ≫ pullback.fst _ _ ≫ automorphicPoints.toChains k H X).app _ w ∧
        (pullback.snd _ _ ≫ pullback.fst _ _ ≫ globalAutomorphicPoints.toChains χ hχ).app _ w' =
          B ⋙ CategoryTheory.Sum.inl_ _ _ ⋙ Collage.inclRight) ∧
      (pullback.snd _ _ ≫ pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ)
        (toAnimated k)).app _ w' = (pullback.snd _ _ ≫ localAlgebras k H X).app _ w ∧
      ((globalAutomorphicFamily.keepColours χ hχ).app _ x).1.2.1.app _ w = x.1.2.1.app _ w' := by
  let K := partPoints.keep algebraEmbedding (keptColourDgPoints χ hχ)
    (keptColourDgPoints_operations χ hχ) x.1.1
  let j := pullback.lift (pullback.fst (nerveMap (KeptOperation.toKept algebraEmbedding.{u + 1})) _)
    (pullback.snd _ (localOperations k H X) ≫ pullback.fst _ _)
    (pullback.condition.trans (Category.assoc _ _ _).symm)
  have hK : K ≫ pullback.snd _ _ =
      partPoints.toKept algebraEmbedding x.1.1 ≫ keptColourDgPoints χ hχ :=
    partPoints.keep_snd _ _ _ _
  have h₁ : K ≫ pullback.snd _ _ ≫ pullback.fst _ _ ≫ globalAutomorphicPoints.toChains χ hχ =
      (partPoints.toKept algebraEmbedding x.1.1 ≫ j ≫ keptColourChains k H X) ≫
        nerveMap (CategoryTheory.Sum.inl_ _ _ ⋙ Collage.inclRight) := by
    have h₄ : keptColourDgPoints χ hχ ≫ pullback.fst _ _ =
        j ≫ globalAutomorphicPoints.keptColour χ hχ := pullback.lift_fst _ _ _
    have h₅ : globalAutomorphicPoints.keptColour χ hχ ≫ globalAutomorphicPoints.toChains χ hχ =
        keptColourChains k H X ≫ nerveMap (CategoryTheory.Sum.inl_ _ _ ⋙ Collage.inclRight) :=
      pullback.lift_snd _ _ _
    rw [reassoc_of% hK, reassoc_of% h₄, h₅]
    simp only [Category.assoc]
  have h₂ : (partPoints.toKept algebraEmbedding x.1.1 ≫ j) ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ pullback.fst _ _ := by
    rw [Category.assoc, pullback.lift_snd, partPoints.toKept, pullback.lift_snd_assoc]
  have h₃ : K ≫ pullback.snd _ _ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ localAlgebras k H X := by
    rw [reassoc_of% hK, keptColourDgPoints, pullback.lift_snd, partPoints.toKept,
      pullback.lift_snd_assoc]
  refine ⟨K.app _ w, ?_, ⟨(partPoints.toKept algebraEmbedding x.1.1 ≫ j ≫
    keptColourChains k H X).app _ w, ?_, ConcreteCategory.congr_hom (NatTrans.congr_app h₁ _) w⟩,
      ConcreteCategory.congr_hom (NatTrans.congr_app h₃ _) w, rfl⟩
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (partPoints.keep_fst algebraEmbedding
      (keptColourDgPoints χ hχ) (keptColourDgPoints_operations χ hχ) x.1.1) _) w
  · exact congrArg (fun z => (automorphicPoints.toChains k H X).app _ z)
      (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ _) w)

variable (k) in
/-- The operations of the dg points over scalar operations. -/
abbrev scalarOperations :
    dgPointsOver (snd (nerve (InfinityCat.Operation (𝟭 FinPtd.{u + 1}))) (animatedAlgebras k)) ⟶
      nerve (InfinityCat.Operation (𝟭 FinPtd.{u + 1})) :=
  pullback.fst _ _ ≫ fst _ _

variable (k) in
/-- The algebras of the dg points over scalar operations. -/
abbrev scalarAlgebras :
    dgPointsOver (snd (nerve (InfinityCat.Operation (𝟭 FinPtd.{u + 1}))) (animatedAlgebras k)) ⟶
      DGAlgebra k :=
  pullback.snd _ _

/-- **The restriction to the scalars**: its modules at algebras over scalars are those of the sheaf at
the algebras over the positions of the scalars, on simplices of any dimension. -/
theorem keepScalars_value (x : (globalAutomorphicFamily χ hχ : SSet.{u + 1}) _⦋n⦌)
    (w : (partPoints (scalarOperations k) (x.1.1 ⋙ scalarPart)).obj d) :
    ∃ w' : (partPoints (globalOperations χ hχ) x.1.1).obj d,
      (pullback.fst (nerveMap (SubOperation.toOperation x.1.1)) _).app _ w' =
        (pullback.fst (nerveMap (SubOperation.toOperation (x.1.1 ⋙ scalarPart))) _).app _ w ⋙
          SubOperation.keep scalarEmbedding x.1.1 ∧
      (pullback.snd _ _ ≫ pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ)
        (toAnimated k)).app _ w' = (pullback.snd _ _ ≫ scalarAlgebras k).app _ w ∧
      ((globalAutomorphicFamily.keepScalars χ hχ).app _ x).2.1.app _ w = x.1.2.1.app _ w' := by
  let K := partPoints.keep scalarEmbedding (keptScalarDgPoints χ hχ)
    (keptScalarDgPoints_operations χ hχ) x.1.1
  have hK : K ≫ pullback.snd _ _ =
      partPoints.toKept scalarEmbedding x.1.1 ≫ keptScalarDgPoints χ hχ :=
    partPoints.keep_snd _ _ _ _
  have h : K ≫ pullback.snd _ _ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ scalarAlgebras k := by
    rw [reassoc_of% hK, keptScalarDgPoints, pullback.lift_snd, partPoints.toKept,
      pullback.lift_snd_assoc]
  refine ⟨K.app _ w, ?_, ConcreteCategory.congr_hom (NatTrans.congr_app h _) w, rfl⟩
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (partPoints.keep_fst scalarEmbedding
    (keptScalarDgPoints χ hχ) (keptScalarDgPoints_operations χ hχ) x.1.1) _) w

end Chains

end LanglandsStatement

end
