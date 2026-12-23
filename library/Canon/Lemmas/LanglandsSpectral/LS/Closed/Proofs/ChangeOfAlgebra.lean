import Canon.Lemmas.LanglandsSpectral.LS.Closed.Proofs.DeformationSquares

/-!
# Gluing of deformations along a change of algebra

Let `H` be a cylinder of augmentations over a square, between those of two squares of simplicial
modules over algebras `T` and `K`, that ends at a path `p` from `T` to `K`.  A pointed square of
prestacks along `p` then has families of deformations over the cylinder, which start at the
deformations over `T` by an equivalence and end at those over `K`; so components glued over `T`
end at components glued over `K`.

## Main definitions and results

* `LanglandsSpectral.stepSquare`: the families over the cylinder;
* `LanglandsSpectral.stepTo`: their values at an end;
* `LanglandsSpectral.exists_isGluedFrom_changeOfAlgebra`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat MonoidalCategory
open CartesianMonoidalCategory DerivedGeometry
open DerivedGeometry.CotangentSpacePoint (pointVertex)
open SSet (leftFibrations mapπ₀ π₀)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {S : SSet.{u + 1}}
  (p : (Δ[1] : SSet.{u + 1}) ⟶ animatedAlgebras k)
  (H : (Δ[1] : SSet.{u + 1}) ⊗ ((Δ[1] : SSet.{u + 1}) ⊗ S) ⟶ animatedAlgebras k)
  (hend : (Δ[1] : SSet.{u + 1}) ◁ intervalEnd 1 S ≫ H = fst _ _ ≫ p)

/-- The cylinders over the shapes. -/
def stepShapes : Over S ⥤ Over (animatedAlgebras k : SSet.{u + 1}) where
  obj j := Over.mk ((Δ[1] : SSet.{u + 1}) ◁ ((Δ[1] : SSet.{u + 1}) ◁ j.hom) ≫ H)
  map {j j'} m := Over.homMk ((Δ[1] : SSet.{u + 1}) ◁ ((Δ[1] : SSet.{u + 1}) ◁ m.left))
    (by
      simp only [Over.mk_hom, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Over.w])
  map_id j := Over.OverMorphism.ext (by simp)
  map_comp m m' := Over.OverMorphism.ext (by simp [MonoidalCategory.whiskerLeft_comp])

variable (S) in
/-- The ends of the cylinders. -/
def stepEnds : Over S ⥤ Over (animatedAlgebras k : SSet.{u + 1}) where
  obj j := Over.mk (fst (Δ[1] : SSet.{u + 1}) j.left ≫ p)
  map m := Over.homMk ((Δ[1] : SSet.{u + 1}) ◁ m.left) (whiskerLeft_fst_assoc _ _ _)
  map_id _ := Over.OverMorphism.ext (MonoidalCategory.whiskerLeft_id _ _)
  map_comp m m' := Over.OverMorphism.ext (MonoidalCategory.whiskerLeft_comp _ m.left m'.left)

/-- The end of the cylinders. -/
def stepEnd : stepEnds S p ⟶ stepShapes H where
  app j := Over.homMk ((Δ[1] : SSet.{u + 1}) ◁ intervalEnd 1 j.left) (by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ H)
      (show _ = (Δ[1] : SSet.{u + 1}) ◁ j.hom ≫ (Δ[1] : SSet.{u + 1}) ◁ intervalEnd 1 S by
        ext n x <;> rfl)).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hend).trans
      (whiskerLeft_fst_assoc _ _ _)))
  naturality j j' m := Over.OverMorphism.ext (by ext n x; rfl)

variable (S) in
/-- The ends go to the path. -/
def stepEndToPath : stepEnds S p ⟶ (Functor.const _).obj (Over.mk p) where
  app _ := Over.homMk (fst _ _) rfl
  naturality _ _ _ := Over.OverMorphism.ext
    ((whiskerLeft_fst _ _).trans (Category.comp_id _).symm)

/-- The ends of the cylinders are subobjects. -/
instance mono_stepEnd (j : Over S) : Mono ((stepEnd p H hend).app j).left :=
  show Mono ((Δ[1] : SSet.{u + 1}) ◁ intervalEnd 1 j.left) from
    mono_of_mono_fac (show (Δ[1] : SSet.{u + 1}) ◁ intervalEnd 1 j.left ≫
        (Δ[1] : SSet.{u + 1}) ◁ snd (Δ[1] : SSet.{u + 1}) j.left = 𝟙 _ from
      (MonoidalCategory.whiskerLeft_comp _ _ _).symm.trans
        ((congrArg ((Δ[1] : SSet.{u + 1}) ◁ ·) (lift_snd _ _)).trans
          (MonoidalCategory.whiskerLeft_id _ _)))

variable {L : CommAlgCat.{u} k} {i : Fin 2}
  (hp : SSet.const (X := Δ[0]) (SSet.stdSimplex.obj₀Equiv.symm i) ≫ p =
    SSet.const (constantPoint L))
  {e : S ⟶ (nerve (SimplicialObject (ModuleCat.{u} L)) : SSet.{u + 1})}
  (hH : intervalEnd i ((Δ[1] : SSet.{u + 1}) ⊗ S) ≫ H = augmentationFamily e)

/-- An end of the path. -/
def pathPoint : pointShape L ⟶ Over.mk p :=
  Over.homMk (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) hp

/-- The augmentations at an end of the cylinders. -/
def augmentedToStep : augmentedShapes e ⟶ stepShapes H where
  app j := Over.homMk (intervalEnd i ((Δ[1] : SSet.{u + 1}) ⊗ j.left)) (by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ H)
      (show _ = (Δ[1] : SSet.{u + 1}) ◁ j.hom ≫ intervalEnd i ((Δ[1] : SSet.{u + 1}) ⊗ S) by
        ext n x <;> rfl)).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hH).trans
      (whiskerLeft_augmentationFamily e j.hom)))
  naturality j j' m := Over.OverMorphism.ext (by ext n x; rfl)

/-- The ends at an end of the cylinders. -/
def endsToStep : shapeEnds L S ⟶ stepEnds S p where
  app j := Over.homMk (intervalEnd i j.left) (by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ p) (lift_fst _ _)).trans ?_)
    refine (SSet.const_comp _ _).trans ?_
    have h₀ := hp
    rw [SSet.const_comp] at h₀
    exact congrArg SSet.const (((SSet.yonedaEquiv_const _).symm.trans
      (congrArg SSet.yonedaEquiv h₀)).trans (SSet.yonedaEquiv_const _)))
  naturality j j' m := Over.OverMorphism.ext (by ext n x; rfl)

/-- The ends of cylinders are natural. -/
theorem intervalEnd_naturality (i : Fin 2) {T T' : SSet.{u + 1}} (f : T ⟶ T') :
    f ≫ intervalEnd i T' = intervalEnd i T ≫ (Δ[1] : SSet.{u + 1}) ◁ f :=
  CartesianMonoidalCategory.hom_ext _ _ (by simp [SSet.comp_const]) (by simp)

/-- The ends commute. -/
theorem shapeEnd_augmentedToStep :
    shapeEnd e ≫ augmentedToStep H hH = endsToStep p hp ≫ stepEnd p H hend := by
  ext j : 2
  exact Over.OverMorphism.ext (intervalEnd_naturality i (intervalEnd 1 j.left))

/-- The ends lie at the end of the path. -/
theorem endsToStep_stepEndToPath :
    endsToStep p hp ≫ stepEndToPath S p =
      shapeEndToPoint L S ≫ (Functor.const (Over S)).map (pathPoint p hp) := by
  ext j : 2
  exact Over.OverMorphism.ext ((lift_fst _ _).trans (SSet.comp_const _ _).symm)

section Square

variable {eS : (nerve (AsSmall.{u + 1} (WithInitial WalkingCospan)) : SSet.{u + 1}) ⟶
    (nerve (SimplicialObject (ModuleCat.{u} L)) : SSet.{u + 1})}
  (G : (Δ[1] : SSet.{u + 1}) ⊗ ((Δ[1] : SSet.{u + 1}) ⊗
    (nerve (AsSmall.{u + 1} (WithInitial WalkingCospan)) : SSet.{u + 1})) ⟶ animatedAlgebras k)
  (hGend : (Δ[1] : SSet.{u + 1}) ◁ intervalEnd 1 _ ≫ G = fst _ _ ≫ p)
  (hG : intervalEnd i _ ≫ G = augmentationFamily eS)
  {Y X U W : Prestack k} {a : Y.obj ⟶ X.obj} {c : Y.obj ⟶ U.obj} {f : X.obj ⟶ W.obj}
  {g : U.obj ⟶ W.obj} (h : a ≫ f = c ≫ g) (ε : Over.mk p ⟶ Y.obj)

include h in
/-- The square along the path commutes. -/
theorem underPath_square :
    (Under.homMk a rfl : Under.mk ε ⟶ Under.mk (ε ≫ a)) ≫
        (Under.homMk f (Category.assoc _ _ _) : _ ⟶ Under.mk (ε ≫ a ≫ f)) =
      (Under.homMk c rfl : Under.mk ε ⟶ Under.mk (ε ≫ c)) ≫
        (Under.homMk g ((Category.assoc _ _ _).trans (congrArg (ε ≫ ·) h.symm)) :
          _ ⟶ Under.mk (ε ≫ a ≫ f)) :=
  Under.UnderMorphism.ext h

/-- **The families of deformations over the cylinder.** -/
abbrev stepSquare : WithInitial WalkingCospan ⥤
    (Over (nerve (AsSmall.{u + 1} (WithInitial WalkingCospan)) : SSet.{u + 1}))ᵒᵖ ⥤
      SSet.{u + 1} :=
  gluingSquare (underPath_square p h ε) ⋙
    relativeSpaces (stepEnd p G hGend) (stepEndToPath _ p)

/-- The values at an end, at a corner. -/
def stepCornerToRelative : ∀ v : WithInitial WalkingCospan,
    (stepSquare p G hGend h ε).obj v ⟶
      (pointedSquare (mY := pathPoint p hp ≫ ε) h (Category.assoc _ _ _) (Category.assoc _ _ _)
          (mX := pathPoint p hp ≫ ε ≫ a) (mU := pathPoint p hp ≫ ε ≫ c)
          (mW := pathPoint p hp ≫ ε ≫ a ≫ f) (by simp) (by simp [h]) ⋙
        relativeSpaces (shapeEnd eS) (shapeEndToPoint L _)).obj v :=
  fun v => match v with
  | WithInitial.star => (relativeSpacesMap (stepEnd p G hGend) (stepEndToPath _ p)
      (augmentedToStep G hG) (endsToStep p hp) (pathPoint p hp)
      (shapeEnd_augmentedToStep p G hGend hp hG) (endsToStep_stepEndToPath p hp)).app (Under.mk ε)
  | WithInitial.of WalkingCospan.left => (relativeSpacesMap (stepEnd p G hGend)
      (stepEndToPath _ p) (augmentedToStep G hG) (endsToStep p hp) (pathPoint p hp)
      (shapeEnd_augmentedToStep p G hGend hp hG)
      (endsToStep_stepEndToPath p hp)).app (Under.mk (ε ≫ a))
  | WithInitial.of WalkingCospan.right => (relativeSpacesMap (stepEnd p G hGend)
      (stepEndToPath _ p) (augmentedToStep G hG) (endsToStep p hp) (pathPoint p hp)
      (shapeEnd_augmentedToStep p G hGend hp hG)
      (endsToStep_stepEndToPath p hp)).app (Under.mk (ε ≫ c))
  | WithInitial.of WalkingCospan.one => (relativeSpacesMap (stepEnd p G hGend)
      (stepEndToPath _ p) (augmentedToStep G hG) (endsToStep p hp) (pathPoint p hp)
      (shapeEnd_augmentedToStep p G hGend hp hG)
      (endsToStep_stepEndToPath p hp)).app (Under.mk (ε ≫ a ≫ f))

/-- The values at an end, as relative spaces. -/
def stepToRelative : stepSquare p G hGend h ε ⟶
    pointedSquare (mY := pathPoint p hp ≫ ε) h (Category.assoc _ _ _) (Category.assoc _ _ _)
        (mX := pathPoint p hp ≫ ε ≫ a) (mU := pathPoint p hp ≫ ε ≫ c)
        (mW := pathPoint p hp ≫ ε ≫ a ≫ f) (by simp) (by simp [h]) ⋙
      relativeSpaces (shapeEnd eS) (shapeEndToPoint L _) :=
  squareTransformation (stepCornerToRelative p hp G hGend hG h ε)
    ((relativeSpacesMap (stepEnd p G hGend) (stepEndToPath _ p) (augmentedToStep G hG)
      (endsToStep p hp) (pathPoint p hp) (shapeEnd_augmentedToStep p G hGend hp hG)
      (endsToStep_stepEndToPath p hp)).naturality _)
    ((relativeSpacesMap (stepEnd p G hGend) (stepEndToPath _ p) (augmentedToStep G hG)
      (endsToStep p hp) (pathPoint p hp) (shapeEnd_augmentedToStep p G hGend hp hG)
      (endsToStep_stepEndToPath p hp)).naturality _)
    ((relativeSpacesMap (stepEnd p G hGend) (stepEndToPath _ p) (augmentedToStep G hG)
      (endsToStep p hp) (pathPoint p hp) (shapeEnd_augmentedToStep p G hGend hp hG)
      (endsToStep_stepEndToPath p hp)).naturality _)
    ((relativeSpacesMap (stepEnd p G hGend) (stepEndToPath _ p) (augmentedToStep G hG)
      (endsToStep p hp) (pathPoint p hp) (shapeEnd_augmentedToStep p G hGend hp hG)
      (endsToStep_stepEndToPath p hp)).naturality _)

variable {σY : Y.points _⦋0⦌} {σX : X.points _⦋0⦌} {σU : U.points _⦋0⦌} {σW : W.points _⦋0⦌}
  (ha : a.left.app _ σY = σX) (hc : c.left.app _ σY = σU) (hf : f.left.app _ σX = σW)
  (hg : g.left.app _ σU = σW) (hσY : Y.proj.app _ σY = pointVertex L)
  (hσX : X.proj.app _ σX = pointVertex L) (hσU : U.proj.app _ σU = pointVertex L)
  (hσW : W.proj.app _ σW = pointVertex L)
  (hε : ε.left.app _ (SSet.stdSimplex.obj₀Equiv.symm i) = σY)

include hε in
/-- The point of the glued prestack at an end. -/
theorem pathPoint_comp_left : (pathPoint p hp ≫ ε).left = SSet.const σY := by
  rw [Over.comp_left, ← hε]
  exact SSet.const_comp _ _

include ha hε in
/-- The point of the first part at an end. -/
theorem pathPoint_comp_left_left : (pathPoint p hp ≫ ε ≫ a).left = SSet.const σX := by
  rw [← Category.assoc, Over.comp_left, pathPoint_comp_left p hp ε hε, SSet.const_comp, ha]

include ha hf hε in
/-- The point of the overlap at an end. -/
theorem pathPoint_comp_left_overlap :
    (pathPoint p hp ≫ ε ≫ a ≫ f).left = SSet.const σW := by
  rw [← Category.assoc ε, ← Category.assoc, Over.comp_left,
    pathPoint_comp_left_left p hp ε ha hε, SSet.const_comp, hf]

/-- **The values at an end of families over the cylinder.** -/
def stepTo : stepSquare p G hGend h ε ⟶ deformationsSquare L h ha hc hf hg ⋙ squareSpaces eS :=
  have := isIso_deformationsSquareToRelative (mY := pathPoint p hp ≫ ε)
    (mX := pathPoint p hp ≫ ε ≫ a) (mU := pathPoint p hp ≫ ε ≫ c)
    (mW := pathPoint p hp ≫ ε ≫ a ≫ f) h ha hc hf hg hσY hσX hσU hσW
    (pathPoint_comp_left p hp ε hε) (pathPoint_comp_left_left p hp ε ha hε)
    (pathPoint_comp_left_left p hp ε hc hε) (pathPoint_comp_left_overlap p hp ε ha hf hε)
    (Category.assoc _ _ _) (Category.assoc _ _ _) _ _ eS
  stepToRelative p hp G hGend hG h ε ≫ inv (deformationsSquareToRelative
    (mY := pathPoint p hp ≫ ε) (mX := pathPoint p hp ≫ ε ≫ a) (mU := pathPoint p hp ≫ ε ≫ c)
    (mW := pathPoint p hp ≫ ε ≫ a ≫ f) h ha hc hf hg hσY hσX hσU hσW
    (pathPoint_comp_left p hp ε hε) (pathPoint_comp_left_left p hp ε ha hε)
    (pathPoint_comp_left_left p hp ε hc hε) (pathPoint_comp_left_overlap p hp ε ha hf hε)
    (Category.assoc _ _ _) (Category.assoc _ _ _) _ _ eS)

end Square

section Change

variable {T K : CommAlgCat.{u} k}
  (hpT : SSet.const (X := Δ[0]) (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ p =
    SSet.const (constantPoint T))
  (hpK : SSet.const (X := Δ[0]) (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ p =
    SSet.const (constantPoint K))
  {eT : (nerve (AsSmall.{u + 1} (WithInitial WalkingCospan)) : SSet.{u + 1}) ⟶
    (nerve (SimplicialObject (ModuleCat.{u} T)) : SSet.{u + 1})}
  {eK : (nerve (AsSmall.{u + 1} (WithInitial WalkingCospan)) : SSet.{u + 1}) ⟶
    (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1})}
  (G : (Δ[1] : SSet.{u + 1}) ⊗ ((Δ[1] : SSet.{u + 1}) ⊗
    (nerve (AsSmall.{u + 1} (WithInitial WalkingCospan)) : SSet.{u + 1})) ⟶ animatedAlgebras k)
  (hGend : (Δ[1] : SSet.{u + 1}) ◁ intervalEnd 1 _ ≫ G = fst _ _ ≫ p)
  (hGT : intervalEnd 0 _ ≫ G = augmentationFamily eT)
  (hGK : intervalEnd 1 _ ≫ G = augmentationFamily eK)
  {Y X U W : Prestack k} {a : Y.obj ⟶ X.obj} {c : Y.obj ⟶ U.obj} {f : X.obj ⟶ W.obj}
  {g : U.obj ⟶ W.obj} (h : a ≫ f = c ≫ g) (ε : Over.mk p ⟶ Y.obj)

/-- The families over the cylinder form Kan complexes. -/
theorem kanComplex_stepSquare (v : WithInitial WalkingCospan)
    (j : (Over (nerve (AsSmall.{u + 1} (WithInitial WalkingCospan)) : SSet.{u + 1}))ᵒᵖ) :
    SSet.KanComplex (((stepSquare p G hGend h ε).obj v).obj j) := by
  rcases v with (_ | _ | _) | _
  · exact kanComplex_relativeSpaces _ _ (Z := Under.mk (ε ≫ a ≫ f)) W.property j
  · exact kanComplex_relativeSpaces _ _ (Z := Under.mk (ε ≫ a)) X.property j
  · exact kanComplex_relativeSpaces _ _ (Z := Under.mk (ε ≫ c)) U.property j
  · exact kanComplex_relativeSpaces _ _ (Z := Under.mk ε) Y.property j

/-- At the start the values are weak equivalences. -/
theorem isWeakEquivalence_relativeSpacesMap_start {Z : Prestack k} (εZ : Over.mk p ⟶ Z.obj)
    (j : (Over (nerve (AsSmall.{u + 1} (WithInitial WalkingCospan)) : SSet.{u + 1}))ᵒᵖ) :
    HigherCat.IsWeakEquivalence (((relativeSpacesMap (stepEnd p G hGend) (stepEndToPath _ p)
      (augmentedToStep G hGT) (endsToStep p hpT) (pathPoint p hpT)
      (shapeEnd_augmentedToStep p G hGend hpT hGT)
      (endsToStep_stepEndToPath p hpT)).app (Under.mk εZ)).app j) := by
  have hmono : ∀ (T' : SSet.{u + 1}), Mono (intervalEnd 0 T') := fun T' =>
    mono_of_mono_fac (lift_snd (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 T'))
  have : Mono ((augmentedToStep G hGT).app j.unop).left :=
    show Mono (intervalEnd 0 _) from hmono _
  have : Mono ((endsToStep p hpT).app j.unop).left := show Mono (intervalEnd 0 _) from hmono _
  exact isWeakEquivalence_relativeSpacesMap _ _ _ _ _ _ _ Z.property
    (Z.property.isWeakEquivalence_precomp ((augmentedToStep G hGT).app j.unop).left
      (leftAnodyne_intervalEnd_zero _) (Over.w ((augmentedToStep G hGT).app j.unop)))
    (Z.property.isWeakEquivalence_precomp ((endsToStep p hpT).app j.unop).left
      (leftAnodyne_intervalEnd_zero _) (Over.w ((endsToStep (S := nerve _) p hpT).app j.unop)))

variable {σY : Y.points _⦋0⦌} {σX : X.points _⦋0⦌} {σU : U.points _⦋0⦌} {σW : W.points _⦋0⦌}
  (ha : a.left.app _ σY = σX) (hc : c.left.app _ σY = σU) (hf : f.left.app _ σX = σW)
  (hg : g.left.app _ σU = σW) (hσY : Y.proj.app _ σY = pointVertex T)
  (hσX : X.proj.app _ σX = pointVertex T) (hσU : U.proj.app _ σU = pointVertex T)
  (hσW : W.proj.app _ σW = pointVertex T)
  (hεT : ε.left.app _ (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) = σY)
  {τY : Y.points _⦋0⦌} {τX : X.points _⦋0⦌} {τU : U.points _⦋0⦌} {τW : W.points _⦋0⦌}
  (ha' : a.left.app _ τY = τX) (hc' : c.left.app _ τY = τU) (hf' : f.left.app _ τX = τW)
  (hg' : g.left.app _ τU = τW) (hτY : Y.proj.app _ τY = pointVertex K)
  (hτX : X.proj.app _ τX = pointVertex K) (hτU : U.proj.app _ τU = pointVertex K)
  (hτW : W.proj.app _ τW = pointVertex K)
  (hεK : ε.left.app _ (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) = τY)

/-- **At the start the values are weak equivalences**, at every corner and shape. -/
theorem isWeakEquivalence_stepTo_start (v : WithInitial WalkingCospan)
    (j : (Over (nerve (AsSmall.{u + 1} (WithInitial WalkingCospan)) : SSet.{u + 1}))ᵒᵖ) :
    HigherCat.IsWeakEquivalence
      (((stepTo p hpT G hGend hGT h ε ha hc hf hg hσY hσX hσU hσW hεT).app v).app j) := by
  refine HigherCat.IsWeakEquivalence.comp ?_ (HigherCat.isWeakEquivalence_of_isIso _)
  rcases v with (_ | _ | _) | _
  · exact isWeakEquivalence_relativeSpacesMap_start p hpT G hGend hGT (ε ≫ a ≫ f) j
  · exact isWeakEquivalence_relativeSpacesMap_start p hpT G hGend hGT (ε ≫ a) j
  · exact isWeakEquivalence_relativeSpacesMap_start p hpT G hGend hGT (ε ≫ c) j
  · exact isWeakEquivalence_relativeSpacesMap_start p hpT G hGend hGT ε j

/-- **What is glued over `T` ends at what is glued over `K`.** -/
theorem exists_isGluedFrom_changeOfAlgebra
    {x : π₀ (((deformationsSquare T h ha hc hf hg ⋙ squareSpaces eT).obj overlapCorner).obj
      (op apexShape))}
    {z : π₀ (((deformationsSquare T h ha hc hf hg ⋙ squareSpaces eT).obj gluedCorner).obj
      (op endShape))}
    (hz : IsGluedFrom (deformationsSquare T h ha hc hf hg ⋙ squareSpaces eT) x z) :
    ∃ (xc : π₀ (((stepSquare p G hGend h ε).obj overlapCorner).obj (op apexShape)))
      (zc : π₀ (((stepSquare p G hGend h ε).obj gluedCorner).obj (op endShape))),
      mapπ₀ (((stepTo p hpT G hGend hGT h ε ha hc hf hg hσY hσX hσU hσW hεT).app
        overlapCorner).app (op apexShape)) xc = x ∧
      mapπ₀ (((stepTo p hpT G hGend hGT h ε ha hc hf hg hσY hσX hσU hσW hεT).app
        gluedCorner).app (op endShape)) zc = z ∧
      IsGluedFrom (deformationsSquare K h ha' hc' hf' hg' ⋙ squareSpaces eK)
        (mapπ₀ (((stepTo p hpK G hGend hGK h ε ha' hc' hf' hg' hτY hτX hτU hτW hεK).app
          overlapCorner).app (op apexShape)) xc)
        (mapπ₀ (((stepTo p hpK G hGend hGK h ε ha' hc' hf' hg' hτY hτX hτU hτW hεK).app
          gluedCorner).app (op endShape)) zc) := by
  let r := stepTo p hpT G hGend hGT h ε ha hc hf hg hσY hσX hσU hσW hεT
  have hr := isWeakEquivalence_stepTo_start p hpT G hGend hGT h ε ha hc hf hg hσY hσX hσU hσW hεT
  obtain ⟨xc, rfl⟩ := (hr overlapCorner (op apexShape)).bijective_mapπ₀.2 x
  obtain ⟨zc, rfl⟩ := (hr gluedCorner (op endShape)).bijective_mapπ₀.2 z
  refine ⟨xc, zc, rfl, rfl, IsGluedFrom.map _ (IsGluedFrom.of_map r hr
    (kanComplex_stepSquare p G hGend h ε) (fun v j => ?_) hz)⟩
  rcases v with (_ | _ | _) | _
  · exact kanComplex_squareSpaces eT (leftFibrations_deformationsOver hσW) j
  · exact kanComplex_squareSpaces eT (leftFibrations_deformationsOver hσX) j
  · exact kanComplex_squareSpaces eT (leftFibrations_deformationsOver hσU) j
  · exact kanComplex_squareSpaces eT (leftFibrations_deformationsOver hσY) j

end Change

end LanglandsSpectral

end
