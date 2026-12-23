import Canon.Lemmas.LanglandsTheory.HalfTwist.PartLoops
import Canon.Lemmas.LanglandsTheory.Hecke.ChainSigns
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.PartLoops

/-!
# The chains of signs at a colour as chains on discs

A point of the local spaces under an operation with a colour as output has the same chain as its
point of the global spaces.  So a loop of the one changes the sign of its single root exactly when
the chain of the other is the change of sign at the input of that root.

## Main results

* `LanglandsTheory.Hecke.colourSign_eq_id`: where no run has the marked input the sign is trivial.
* `LanglandsTheory.Hecke.exists_toChains_eq_colourSign`
* `LanglandsTheory.Hecke.isNegationLoop_of_toChains`
-/

universe u w

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement
  LanglandsStatement.HeckeActionOperad

noncomputable section

namespace LanglandsTheory.Hecke

/-- The image of an arrow. -/
theorem mk₁_comp {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {a b : C} (g : a ⟶ b) :
    ComposableArrows.mk₁ g ⋙ F = ComposableArrows.mk₁ (F.map g) :=
  ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- An arrow of chains over a colour, constant on operations, whose point is the change of sign at
a marked input, is that change of sign. -/
theorem eq_mk₁_colourNeg {m : ℕ} {τ : ComposableArrows (RootedColourChain.{u, u + 1} k H X) 1}
    {κ : ColourOperation.{u + 1}}
    (hop : τ ⋙ RootedColourChain.toOperation k H X = ComposableArrows.mk₁ (𝟙 κ))
    {A : RootedChainPoint.{u, u + 1} k H X}
    (hpt : τ ⋙ RootedColourChain.toPoint k H X = ComposableArrows.mk₁ (markNeg A m)) :
    τ = ComposableArrows.mk₁ (colourNeg (τ.obj 0) m) := by
  obtain ⟨B, B', g, rfl⟩ := ComposableArrows.mk₁_surjective τ
  have h₁ : B.operation = κ := CategoryTheory.Functor.congr_obj hop 0
  have h₂ : B'.operation = κ := CategoryTheory.Functor.congr_obj hop 1
  have h₃ : B.point = A := CategoryTheory.Functor.congr_obj hpt 0
  have h₄ : B'.point = A := CategoryTheory.Functor.congr_obj hpt 1
  obtain ⟨o, q, e⟩ := B
  obtain ⟨o', q', e'⟩ := B'
  dsimp only at h₁ h₂ h₃ h₄
  subst h₁ h₂ h₃ h₄
  refine congrArg ComposableArrows.mk₁ (RootedColourChain.Hom.ext' ?_ ?_)
  · exact (CategoryTheory.Functor.congr_hom hop (homOfLE (Fin.zero_le 1))).trans
      ((Category.id_comp _).trans (Category.comp_id _))
  · exact (CategoryTheory.Functor.congr_hom hpt (homOfLE (Fin.zero_le 1))).trans
      ((Category.id_comp _).trans (Category.comp_id _))

variable {L : StackLine (bunStack X (hopfGroup k H))}
  (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

/-- The chains on discs over colours among all chains. -/
abbrev colourChainInclusion : RootedColourChain.{u, u + 1} k H X ⥤ HeckeChain χ hχ :=
  CategoryTheory.Sum.inl_ (RootedColourChain.{u, u + 1} k H X) (ScalarPoint k) ⋙
    Collage.inclRight (P := partMaps χ hχ)

/-- Where no run over the output has the marked input the sign is trivial. -/
theorem colourSign_eq_id (m : ℕ) (c : HeckeChain χ hχ)
    (h : let ρ := ((HeckeChain.toBase χ hχ).obj c).1
      ∀ b, algebraEmbedding.toFun ρ.tgt b = ρ.root →
        ∀ a : Fin ρ.src.points.index.card, (a : ℕ) = m → ρ.hom.points.index a ≠ some b) :
    colourSign χ hχ m c = 𝟙 c := by
  rcases c with A | B | s
  · rfl
  · have hB : colourNeg B m = 𝟙 B := RootedColourChain.Hom.ext' rfl
      (markNeg_eq_id (not_hasMark_of_forall B fun a ha => h B.operation.root rfl a ha))
    exact (congrArg (colourChainInclusion χ hχ).map hB).trans ((colourChainInclusion χ hχ).map_id B)
  · rfl

variable (k H X) in
/-- The operation of a dg point of the local spaces. -/
abbrev localOperations [CharZero k] :
    dgPointsOver (automorphicPoints.toAlgebras k H X) ⟶ nerve FactorisationOperation.{u + 1} :=
  pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
    automorphicPoints.toOperation k H X

variable [CharZero k]

variable (k H X) in
/-- The dg points of the local spaces under operations with a colour as output. -/
abbrev keptLocalPoints : SSet.{u + 1} :=
  pullback (nerveMap (KeptOperation.toKept algebraEmbedding.{u + 1})) (localOperations k H X)

/-- The operation of such a point. -/
abbrev keptLocalPoints.operation : keptLocalPoints k H X ⟶ nerve ColourOperation.{u + 1} :=
  pullback.fst _ _

/-- The point of the local spaces. -/
abbrev keptLocalPoints.point :
    keptLocalPoints k H X ⟶ dgPointsOver (automorphicPoints.toAlgebras k H X) :=
  pullback.snd _ _

/-- The dg algebra of such a point. -/
abbrev keptLocalPoints.dgAlgebra : keptLocalPoints k H X ⟶ DGAlgebra k :=
  keptLocalPoints.point ≫ pullback.snd _ _

/-- The points of the local spaces under the operations with a colour as output. -/
abbrev keptPointsOverColours :
    keptLocalPoints k H X ⟶
      pullback (nerveMap (ColourOperation.toFactorisation.{u + 1}))
        (automorphicPoints.toOperation k H X) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.fst _ _)
    (pullback.condition.trans (Category.assoc _ _ _).symm)

variable {d : SimplexCategoryᵒᵖ} (z : (keptLocalPoints k H X).obj d)

/-- The global chains of a kept point. -/
theorem toChains_keptColourDgPoints :
    (globalAutomorphicPoints.toChains χ hχ).app d
        ((pullback.fst (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)).app d
          ((keptColourDgPoints χ hχ).app d z)) =
      ((keptColourChains k H X).app d (keptPointsOverColours.app d z) :
        ComposableArrows (RootedColourChain.{u, u + 1} k H X) _) ⋙ colourChainInclusion χ hχ := by
  refine (congrArg ((globalAutomorphicPoints.toChains χ hχ).app d)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (show keptColourDgPoints χ hχ ≫
      pullback.fst _ _ = keptPointsOverColours ≫ globalAutomorphicPoints.keptColour χ hχ from
        pullback.lift_fst _ _ _) d) z)).trans ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (show
    globalAutomorphicPoints.keptColour χ hχ ≫ globalAutomorphicPoints.toChains χ hχ =
      keptColourChains k H X ≫ nerveMap (colourChainInclusion χ hχ) from pullback.lift_snd _ _ _) d)
        (keptPointsOverColours.app d z)

/-- Their points are the local chains. -/
theorem keptColourChains_toPoint :
    ((keptColourChains k H X).app d (keptPointsOverColours.app d z) :
        ComposableArrows (RootedColourChain.{u, u + 1} k H X) _) ⋙
          RootedColourChain.toPoint k H X =
      (automorphicPoints.toChains k H X).app d
        ((pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k)).app d
          (keptLocalPoints.point.app d z)) :=
  congrArg ((automorphicPoints.toChains k H X).app d) (ConcreteCategory.congr_hom
    (NatTrans.congr_app (show keptPointsOverColours (k := k) (H := H) (X := X) ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ pullback.fst _ _ from pullback.lift_snd _ _ _) d) z)

/-- Their operations are those of the point. -/
theorem keptColourChains_toOperation :
    ((keptColourChains k H X).app d (keptPointsOverColours.app d z) :
        ComposableArrows (RootedColourChain.{u, u + 1} k H X) _) ⋙
          RootedColourChain.toOperation k H X =
      keptLocalPoints.operation.app d z :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (show keptPointsOverColours (k := k) (H := H)
    (X := X) ≫ pullback.fst _ _ = pullback.fst _ _ from pullback.lift_fst _ _ _) d) z

section Loops

variable (w : (keptLocalPoints k H X) _⦋1⦌)
  {κ : ColourOperation.{u + 1}}
  (hκ : keptLocalPoints.operation.app _ w = (nerve ColourOperation.{u + 1}).σ 0 (nerveEquiv.symm κ))
  {m : ℕ} (hm : ∀ a : Fin κ.src.points.index.card,
    κ.hom.points.index a = some κ.root → (a : ℕ) = m)

/-- With constant operation and algebra the point is constant on the base. -/
theorem eq_σ_δ_of_base {κ : ColourOperation.{u + 1}}
    (hR : keptLocalPoints.dgAlgebra.app _ w =
      (DGAlgebra k).σ 0 ((DGAlgebra k).δ 1 (keptLocalPoints.dgAlgebra.app _ w)))
    (hκ : keptLocalPoints.operation.app _ w = (nerve ColourOperation.{u + 1}).σ 0 (nerveEquiv.symm κ)) :
    let S := nerve FactorisationOperation.{u + 1} ⊗ animatedAlgebras k
    let z := (automorphicPoints k H X).hom.app _
      ((pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k)).app _
        (keptLocalPoints.point.app _ w))
    z = S.σ 0 (S.δ 1 z) := by
  intro S z
  have hop := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := nerveMap (KeptOperation.toKept algebraEmbedding.{u + 1}))
    (g := pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)) (op ⦋1⦌)) w
  have halg := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := automorphicPoints.toAlgebras k H X) (g := toAnimated k)) (op ⦋1⦌))
      (keptLocalPoints.point.app _ w)
  refine Prod.ext (eq_σ_δ_of_eq_σ (y := (nerveMap (KeptOperation.toKept algebraEmbedding.{u + 1})).app _
      (nerveEquiv.symm κ)) ?_)
    (eq_σ_δ_of_eq_σ (y := (toAnimated k).app _
      ((DGAlgebra k).δ 1 (keptLocalPoints.dgAlgebra.app _ w))) ?_)
  · exact hop.symm.trans ((congrArg ((nerveMap (KeptOperation.toKept
      algebraEmbedding.{u + 1})).app _) hκ).trans (SSet.σ_naturality_apply _ 0 _))
  · exact halg.trans ((congrArg ((toAnimated k).app _) hR).trans (SSet.σ_naturality_apply _ 0 _))

include hκ hm in
/-- A loop that changes the sign of the root has the sign at the marked input as chain. -/
theorem exists_toChains_eq_colourSign (h : IsNegationLoop (keptLocalPoints.point.app _ w)) :
    ∃ c₀ : HeckeChain χ hχ, (globalAutomorphicPoints.toChains χ hχ).app _
        ((pullback.fst (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)).app _
          ((keptColourDgPoints χ hχ).app _ w)) =
      ComposableArrows.mk₁ (colourSign χ hχ m c₀) := by
  obtain ⟨-, -, A, f, hf, hA⟩ := h
  let c' : ComposableArrows (RootedColourChain.{u, u + 1} k H X) 1 :=
    (keptColourChains k H X).app _ (keptPointsOverColours.app _ w)
  have hop : c' ⋙ RootedColourChain.toOperation k H X = ComposableArrows.mk₁ (𝟙 κ) :=
    (keptColourChains_toOperation w).trans (hκ.trans ((congrArg _ (ComposableArrows.ext₀ rfl)).trans
      (nerve.σ₀_mk₀_eq κ)))
  have hpt : c' ⋙ RootedColourChain.toPoint k H X = ComposableArrows.mk₁ f :=
    (keptColourChains_toPoint w).trans hA
  have hmark : ∀ D : RootSet A.chain.operation, HasMark D m := by
    have h₀ : (c'.obj 0).point = A := CategoryTheory.Functor.congr_obj hpt 0
    subst h₀
    refine hasMark_of_forall (c'.obj 0) ?_
    rw [show (c'.obj 0).operation = κ from CategoryTheory.Functor.congr_obj hop 0]
    exact hm
  rw [eq_markNeg_of_isNegation hf hmark] at hpt
  refine ⟨(colourChainInclusion χ hχ).obj (c'.obj 0), (toChains_keptColourDgPoints χ hχ w).trans ?_⟩
  exact (congrArg (fun τ : ComposableArrows _ 1 => τ ⋙ colourChainInclusion χ hχ)
    (eq_mk₁_colourNeg hop hpt)).trans (mk₁_comp _ _)

include hκ hm in
/-- A point under the identity of a colour of Hecke kind with constant algebra and the sign at
the colour as chain is a loop that changes the sign of the root. -/
theorem isNegationLoop_of_toChains (hid : ∃ (Y : HeckeActionOperad.{u + 1})
      (b : Fin Y.points.index.card), κ = ⟨Y, Y, 𝟙 Y, b⟩ ∧ (Y.points.colour b).isHecke = true)
    (hR : keptLocalPoints.dgAlgebra.app _ w =
      (DGAlgebra k).σ 0 ((DGAlgebra k).δ 1 (keptLocalPoints.dgAlgebra.app _ w)))
    (c₀ : HeckeChain χ hχ) (hc : (globalAutomorphicPoints.toChains χ hχ).app _
        ((pullback.fst (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)).app _
          ((keptColourDgPoints χ hχ).app _ w)) =
      ComposableArrows.mk₁ (colourSign χ hχ m c₀)) :
    IsNegationLoop (keptLocalPoints.point.app _ w) := by
  let c' : ComposableArrows (RootedColourChain.{u, u + 1} k H X) 1 :=
    (keptColourChains k H X).app _ (keptPointsOverColours.app _ w)
  have hJ := (toChains_keptColourDgPoints χ hχ w).symm.trans hc
  obtain rfl : (colourChainInclusion χ hχ).obj (c'.obj 0) = c₀ :=
    CategoryTheory.Functor.congr_obj hJ 0
  have : (colourChainInclusion χ hχ).Faithful := ⟨fun {_ _} f g e => congrArg ULift.down e⟩
  have hc' : c' = ComposableArrows.mk₁ (colourNeg (c'.obj 0) m) :=
    eq_mk₁_of_comp_eq (colourChainInclusion χ hχ)
      (fun _ _ e => Sum.inl.inj (Collage.right.inj e)) c' _ hJ _
      fun _ => ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine ⟨eq_σ_δ_of_base w hR hκ, hR, (c'.obj 0).point, markNeg (c'.obj 0).point m, ?_, ?_⟩
  · obtain ⟨Y, b, rfl, hb⟩ := hid
    have hop : (c'.obj 0).operation = ⟨Y, Y, 𝟙 Y, b⟩ :=
      CategoryTheory.Functor.congr_obj ((keptColourChains_toOperation w).trans hκ) 0
    have he : (c'.obj 0).point.chain.operation = ⟨Y.points, Y.points, 𝟙 Y.points, b⟩ :=
      (c'.obj 0).operation_eq.trans (congrArg ColourOperation.toFactorisation.obj hop)
    have : Subsingleton (RootSet (c'.obj 0).point.chain.operation) :=
      he ▸ subsingleton_rootSet_of_hom_eq_id Y.points b
    refine isNegation_markNeg (he ▸ nonempty_rootSet_of_hom_eq_id Y.points b hb)
      (hasMark_of_forall (c'.obj 0) ?_)
    rw [hop]
    exact hm
  · refine (keptColourChains_toPoint w).symm.trans ?_
    exact (congrArg (fun τ : ComposableArrows _ 1 => τ ⋙ RootedColourChain.toPoint k H X)
      hc').trans (mk₁_comp _ _)

end Loops

end LanglandsTheory.Hecke

end
