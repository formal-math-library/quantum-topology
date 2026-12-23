import Canon.InfinityCat.FinPointedSmash
import Canon.Lemmas.InfinityCat.Operators.Monoidal
import Canon.Lemmas.InfinityCat.Operators.Operations
import Canon.Lemmas.StatementNotions.GammaReading

/-!
# Monoidal functors from diagrams over Segal's category to operations

For a diagram of categories over `Γ` with invertible Segal functors, let every object over `⟨m⟩`
have coCartesian operations to the values of a functor at its images over `⟨1⟩`.  Then the functor
is monoidal: the tensor product of two images is the value at the fold, as both are targets of
coCartesian operations with the same selection.

## Main definitions

* `InfinityCat.Operators.GammaOperations P F`: the operations.

## Main results

* `InfinityCat.Operators.GammaOperations.nonempty_monoidal`
-/

universe w v u v' u'

open CategoryTheory MonoidalCategory HigherCat HigherCat.SegalDiagram StatementNotions

noncomputable section

namespace InfinityCat.Operators

variable {E : Type u} [Category.{v} E] {Q : E ⥤ FinPtd.{w}}
  (P : SegalGamma ⥤ Cat.{v', u'})

/-- Operations from the objects of a diagram over `Γ` to the values of a functor at their images
over `⟨1⟩`. -/
structure GammaOperations (F : gammaLevel P 1 ⥤ Colour Q) where
  /-- The source of the operations of an object over `⟨m⟩`. -/
  source (m : ℕ) : gammaLevel P m ⥤ E
  /-- The points of the source. -/
  points {m : ℕ} (W : gammaLevel P m) :
    Q.obj ((source m).obj W) ⟶ FinPtd.ofGamma.{w}.obj (m : SegalGamma)
  /-- The operation to the image under `a`. -/
  op {m : ℕ} (a : @Quiver.Hom SegalGamma _ m (1 : ℕ)) (W : gammaLevel P m) :
    (source m).obj W ⟶ (F.obj ((gammaPr P a).obj W)).1
  isUniversalArrow_op {m : ℕ} (a : @Quiver.Hom SegalGamma _ m (1 : ℕ)) (W : gammaLevel P m) :
    IsUniversalArrow Q (op a W)
  selection_op {m : ℕ} (a : @Quiver.Hom SegalGamma _ m (1 : ℕ)) (W : gammaLevel P m) :
    selection (op a W) = points W ≫ FinPtd.ofGamma.{w}.map a
  op_naturality {m : ℕ} (a : @Quiver.Hom SegalGamma _ m (1 : ℕ)) {W W' : gammaLevel P m}
    (φ : W ⟶ W') :
    (source m).map φ ≫ op a W' = op a W ≫ (F.map ((gammaPr P a).map φ)).1
  /-- The source of an image. -/
  change {m k : ℕ} (f : @Quiver.Hom SegalGamma _ m k) (W : gammaLevel P m) :
    (source m).obj W ⟶ (source k).obj ((gammaPr P f).obj W)
  change_op {m k : ℕ} (f : @Quiver.Hom SegalGamma _ m k) (a : @Quiver.Hom SegalGamma _ k (1 : ℕ))
    {c : @Quiver.Hom SegalGamma _ m (1 : ℕ)} (h : f ≫ a = c) (W : gammaLevel P m) :
    change f W ≫ op a ((gammaPr P f).obj W) = op c W ≫ (F.map ((cmp f a h).hom.app W)).1

/-- Operations given by natural arrows to the values at the images. -/
def GammaOperations.ofChange {P : SegalGamma ⥤ Cat.{v', u'}} (source : ∀ m : ℕ, gammaLevel P m ⥤ E)
    (hs : source 1 ⋙ Q = (Functor.const _).obj (FinPtd.of.{w} 1))
    (change : ∀ {m k : ℕ} (f : @Quiver.Hom SegalGamma _ m k), source m ⟶ gammaPr P f ⋙ source k)
    (points : ∀ {m : ℕ} (W : gammaLevel P m),
      Q.obj ((source m).obj W) = FinPtd.ofGamma.{w}.obj (m : SegalGamma))
    (universal : ∀ {m : ℕ} (a : @Quiver.Hom SegalGamma _ m (1 : ℕ)) (W : gammaLevel P m),
      IsUniversalArrow Q ((change a).app W))
    (lift : ∀ {m : ℕ} (a : @Quiver.Hom SegalGamma _ m (1 : ℕ)) (W : gammaLevel P m),
      Q.IsHomLift (FinPtd.ofGamma.{w}.map a) ((change a).app W))
    (comp : ∀ {m k : ℕ} (f : @Quiver.Hom SegalGamma _ m k) (a : @Quiver.Hom SegalGamma _ k (1 : ℕ))
      (W : gammaLevel P m), (change f).app W ≫ (change a).app ((gammaPr P f).obj W) =
        (change (f ≫ a)).app W ≫ eqToHom (congrArg (source 1).obj
          (Functor.congr_obj (pr_comp f a rfl) W))) :
    GammaOperations P (Functor.Fiber.inducedFunctor hs : gammaLevel P 1 ⥤ Colour Q) where
  source := source
  points W := eqToHom (points W)
  op a W := (change a).app W
  isUniversalArrow_op a W := universal a W
  selection_op a W := selection_of_isHomLift _ (lift a W)
  op_naturality a _ _ φ := (change a).naturality φ
  change f W := (change f).app W
  change_op f a c h W := by
    subst h
    have e {x y : gammaLevel P 1} (h : x = y) :
        ((Functor.Fiber.inducedFunctor hs : gammaLevel P 1 ⥤ Colour Q).map (eqToHom h)).1 =
          eqToHom (congrArg (source 1).obj h) := by
      subst h
      exact (source 1).map_id x
    refine (comp f a W).trans (congrArg ((change (f ≫ a)).app W ≫ ·) ?_)
    exact ((congrArg (fun t => ((Functor.Fiber.inducedFunctor hs :
      gammaLevel P 1 ⥤ Colour Q).map t).1) (eqToHom_app (pr_comp f a rfl) W)).trans (e _)).symm

/-- The two parts of a decomposition are disjoint. -/
theorem disjoint_ofGamma {m : ℕ} {a b c : @Quiver.Hom SegalGamma _ m (1 : ℕ)}
    (s : GammaSplit a b c) :
    Disjoint (FinPtd.ofGamma.{w}.map a) (FinPtd.ofGamma.{w}.map b) := fun i =>
  (s.values (Fin.succ i)).imp (fun h => dif_pos h.1) fun h => dif_pos h.1

/-- A decomposed map is the union of its parts. -/
theorem union_ofGamma {m : ℕ} {a b c : @Quiver.Hom SegalGamma _ m (1 : ℕ)}
    (s : GammaSplit a b c) :
    union (FinPtd.ofGamma.{w}.map a) (FinPtd.ofGamma.{w}.map b) = FinPtd.ofGamma.{w}.map c := by
  have key : ∀ x y z : Fin 2, (x = 0 ∧ z = y ∨ y = 0 ∧ z = x) →
      (if h : x = 0 then none else some (x.pred h)).or
        (if h : y = 0 then none else some (y.pred h)) =
          if h : z = 0 then none else some (z.pred h) := by decide
  exact funext fun i => key _ _ _ (s.values (Fin.succ i))

namespace GammaOperations

variable {P} {F : gammaLevel P 1 ⥤ Colour Q} (O : GammaOperations P F)
  (hQ : IsOperatorCategory Q) {m : ℕ}
  {a b c : @Quiver.Hom SegalGamma _ m (1 : ℕ)}

/-- The operations of the two parts of a decomposition are disjoint. -/
theorem disjoint_op (s : GammaSplit a b c) (W : gammaLevel P m) :
    Disjoint (selection (O.op a W)) (selection (O.op b W)) := by
  rw [O.selection_op, O.selection_op]
  exact (disjoint_ofGamma s).comp _

/-- The combined operation of a decomposition. -/
def both (s : GammaSplit a b c) (W : gammaLevel P m) :
    (O.source m).obj W ⟶ (tensorColour hQ (F.obj ((gammaPr P a).obj W))
      (F.obj ((gammaPr P b).obj W))).1 :=
  combine hQ (O.op a W) (O.op b W) (O.disjoint_op s W)

/-- The combined operation is coCartesian. -/
theorem isUniversalArrow_both (s : GammaSplit a b c) (W : gammaLevel P m) :
    IsUniversalArrow Q (O.both hQ s W) :=
  isUniversalArrow_combine hQ _ (O.isUniversalArrow_op a W) (O.isUniversalArrow_op b W)

/-- The combined operation selects what the decomposed one does. -/
theorem selection_both (s : GammaSplit a b c) (W : gammaLevel P m) :
    selection (O.both hQ s W) = selection (O.op c W) := by
  refine (selection_combine hQ _ _ _).trans ((congrArg₂ union (O.selection_op a W)
    (O.selection_op b W)).trans ?_)
  exact (comp_union (O.points W) (FinPtd.ofGamma.map a) (FinPtd.ofGamma.map b)).symm.trans
    ((congrArg (O.points W ≫ ·) (union_ofGamma s)).trans (O.selection_op c W).symm)

/-- Morphisms between objects of the diagram act on combined operations. -/
theorem both_naturality (s : GammaSplit a b c) {W W' : gammaLevel P m} (φ : W ⟶ W') :
    O.both hQ s W ≫ (tensorMap hQ (F.map ((gammaPr P a).map φ)) (F.map ((gammaPr P b).map φ))).1 =
      (O.source m).map φ ≫ O.both hQ s W' :=
  (combine_tensorMap hQ _ _ _ _ _).trans ((combine_congr hQ (O.op_naturality a φ).symm
    (O.op_naturality b φ).symm _).trans (comp_combine hQ _ _ _ _).symm)

/-- No point of the source is selected by an operation from `⟨0⟩`. -/
theorem selection_op_zero (W : gammaLevel P 0) :
    selection (unitOp hQ ((O.source 0).obj W)) = selection (O.op gammaFromZero W) := by
  rw [selection_unitOp, O.selection_op]
  refine funext fun i => ?_
  change none = (O.points W i).bind _
  cases h : O.points W i with
  | none => rfl
  | some j => exact (Fin.elim0 (show Fin 0 from j))

/-- The tensor product of the two images of an object over `⟨2⟩` is the image of its fold. -/
def tensorComparison (W : gammaLevel P 2) :
    tensorColour hQ (F.obj ((gammaPr P (SegalGamma.segalMorphism 2 0)).obj W))
      (F.obj ((gammaPr P (SegalGamma.segalMorphism 2 1)).obj W)) ≅
        F.obj ((gammaPr P gammaFold).obj W) :=
  descIso (O.isUniversalArrow_both hQ split₂ W) (O.isUniversalArrow_op gammaFold W)
    (O.selection_both hQ split₂ W)

/-- The comparison takes the combined operation to that of the fold. -/
theorem both_tensorComparison (W : gammaLevel P 2) :
    O.both hQ split₂ W ≫ (O.tensorComparison hQ W).hom.1 = O.op gammaFold W :=
  fac_descIso

/-- The comparison of tensor products is natural. -/
theorem tensorComparison_naturality {W W' : gammaLevel P 2} (φ : W ⟶ W') :
    tensorMap hQ (F.map ((gammaPr P (SegalGamma.segalMorphism 2 0)).map φ))
        (F.map ((gammaPr P (SegalGamma.segalMorphism 2 1)).map φ)) ≫
      (O.tensorComparison hQ W').hom =
        (O.tensorComparison hQ W).hom ≫ F.map ((gammaPr P gammaFold).map φ) := by
  refine colourHom_ext (O.isUniversalArrow_both hQ split₂ W) ?_
  rw [colourHom_comp_val, colourHom_comp_val, ← Category.assoc, ← Category.assoc,
    O.both_naturality hQ split₂ φ, Category.assoc, O.both_tensorComparison,
    O.both_tensorComparison]
  exact O.op_naturality gammaFold φ

/-- The unit is the image of every object from `⟨0⟩`. -/
def unitComparison (W : gammaLevel P 0) : unitColour hQ ≅ F.obj ((gammaPr P gammaFromZero).obj W) :=
  descIso (isUniversalArrow_unitOp hQ ((O.source 0).obj W)) (O.isUniversalArrow_op gammaFromZero W)
    (O.selection_op_zero hQ W)

/-- The comparison of the unit takes the empty operation to that of the object. -/
theorem unitOp_unitComparison (W : gammaLevel P 0) :
    unitOp hQ ((O.source 0).obj W) ≫ (O.unitComparison hQ W).hom.1 = O.op gammaFromZero W :=
  fac_descIso

/-- The comparison of the unit is natural. -/
theorem unitComparison_naturality {W W' : gammaLevel P 0} (φ : W ⟶ W') :
    (O.unitComparison hQ W').hom =
      (O.unitComparison hQ W).hom ≫ F.map ((gammaPr P gammaFromZero).map φ) := by
  refine colourHom_ext (isUniversalArrow_unitOp hQ ((O.source 0).obj W)) ?_
  rw [colourHom_comp_val, ← Category.assoc, O.unitOp_unitComparison,
    ← comp_unitOp hQ ((O.source 0).map φ), Category.assoc, O.unitOp_unitComparison]
  exact O.op_naturality gammaFromZero φ

/-- A functor to the objects over `{*, 1}`, as one to their monoidal category. -/
abbrev toColours (F : gammaLevel P 1 ⥤ Colour Q) : gammaLevel P 1 ⥤ Colours hQ := F

/-- The comparisons of a functor with operations. -/
def reading : GammaReading P (toColours hQ F) where
  comp := NatIso.ofComponents (fun W => O.tensorComparison hQ W)
    fun φ => O.tensorComparison_naturality hQ φ
  unit := NatIso.ofComponents (fun W => O.unitComparison hQ W)
    fun φ => (Category.id_comp _).trans (O.unitComparison_naturality hQ φ)

/-- The comparison along a decomposition. -/
def splitHom (s : GammaSplit a b c) (W : gammaLevel P m) :
    tensorColour hQ (F.obj ((gammaPr P a).obj W)) (F.obj ((gammaPr P b).obj W)) ⟶
      F.obj ((gammaPr P c).obj W) :=
  ((O.reading hQ).split s W).hom

/-- **The comparison along a decomposition** takes the combined operation to the decomposed one. -/
theorem both_splitHom (s : GammaSplit a b c) (W : gammaLevel P m) :
    O.both hQ s W ≫ (O.splitHom hQ s W).1 = O.op c W := by
  have e₀ : O.splitHom hQ s W = tensorMap hQ (F.map ((cmp _ _ s.fst_eq).hom.app W))
      (F.map ((cmp _ _ s.snd_eq).hom.app W)) ≫
        (O.tensorComparison hQ ((gammaPr P s.map).obj W)).hom ≫
          F.map ((cmp _ _ s.fold_eq).inv.app W) := rfl
  have e₁ : O.both hQ s W ≫ (tensorMap hQ (F.map ((cmp _ _ s.fst_eq).hom.app W))
      (F.map ((cmp _ _ s.snd_eq).hom.app W))).1 =
        O.change s.map W ≫ O.both hQ split₂ ((gammaPr P s.map).obj W) :=
    (combine_tensorMap hQ _ _ _ _ _).trans ((combine_congr hQ (O.change_op _ _ s.fst_eq W).symm
      (O.change_op _ _ s.snd_eq W).symm _).trans (comp_combine hQ _ _ _ _).symm)
  have e₂ : F.map ((cmp _ _ s.fold_eq).hom.app W) ≫ F.map ((cmp _ _ s.fold_eq).inv.app W) = 𝟙 _ :=
    (F.map_comp _ _).symm.trans ((congrArg F.map ((cmp _ _ s.fold_eq).hom_inv_id_app W)).trans
      (F.map_id _))
  rw [e₀, colourHom_comp_val, colourHom_comp_val, ← Category.assoc, e₁, Category.assoc,
    ← Category.assoc (O.both hQ split₂ _), O.both_tensorComparison, ← Category.assoc,
    O.change_op _ _ s.fold_eq W, Category.assoc, ← colourHom_comp_val, e₂, colourHom_id_val,
    Category.comp_id]

/-- The comparison of the unit. -/
def baseHom (W : gammaLevel P m) :
    unitColour hQ ⟶ F.obj ((gammaPr P (gammaToZero m ≫ gammaFromZero)).obj W) :=
  ((O.reading hQ).base W).hom

/-- The comparison of the unit takes the operation that selects no point to the one of the map that
forgets all elements. -/
theorem unitOp_baseHom (W : gammaLevel P m) :
    unitOp hQ ((O.source m).obj W) ≫ (O.baseHom hQ W).1 =
      O.op (gammaToZero m ≫ gammaFromZero) W := by
  have e₀ : O.baseHom hQ W = (O.unitComparison hQ ((gammaPr P (gammaToZero m)).obj W)).hom ≫
      F.map ((cmp _ _ rfl).inv.app W) := rfl
  have e₂ : F.map ((cmp (gammaToZero m) gammaFromZero rfl).hom.app W) ≫
      F.map ((cmp _ _ rfl).inv.app W) = 𝟙 _ :=
    (F.map_comp _ _).symm.trans ((congrArg F.map ((cmp _ _ rfl).hom_inv_id_app W)).trans
      (F.map_id _))
  rw [e₀, colourHom_comp_val, ← comp_unitOp hQ (O.change (gammaToZero m) W), Category.assoc,
    ← Category.assoc (unitOp hQ _), O.unitOp_unitComparison, ← Category.assoc,
    O.change_op _ _ rfl W, Category.assoc, ← colourHom_comp_val, e₂, colourHom_id_val,
    Category.comp_id]

/-- The comparisons are associative. -/
theorem splitHom_assoc (W : gammaLevel P 3) :
    (assocIso hQ _ _ _).hom ≫ tensorMap hQ (𝟙 _) (O.splitHom hQ split₂₃ W) ≫
        O.splitHom hQ split₁₂₃' W =
      tensorMap hQ (O.splitHom hQ split₁₂ W) (𝟙 _) ≫ O.splitHom hQ split₁₂₃ W := by
  have H : Disjoint (selection (O.both hQ split₁₂ W))
      (selection (O.op (SegalGamma.segalMorphism 3 2) W)) := by
    rw [O.selection_both hQ split₁₂ W]
    exact O.disjoint_op split₁₂₃ W
  refine colourHom_ext (f := combine hQ (O.both hQ split₁₂ W) (O.op _ W) H)
    (isUniversalArrow_combine hQ _ (O.isUniversalArrow_both hQ split₁₂ W)
      (O.isUniversalArrow_op _ W)) ?_
  have l : combine hQ (O.both hQ split₁₂ W) (O.op _ W) H ≫
      (tensorMap hQ (O.splitHom hQ split₁₂ W) (𝟙 _)).1 = O.both hQ split₁₂₃ W :=
    (combine_tensorMap hQ _ _ _ _ _).trans (combine_congr hQ (O.both_splitHom hQ split₁₂ W)
      (Category.comp_id _) _)
  have r : combine hQ (O.both hQ split₁₂ W) (O.op _ W) H ≫ (assocIso hQ _ _ _).hom.1 ≫
      (tensorMap hQ (𝟙 _) (O.splitHom hQ split₂₃ W)).1 = O.both hQ split₁₂₃' W := by
    rw [← Category.assoc]
    refine (congrArg (· ≫ (tensorMap hQ (𝟙 _) (O.splitHom hQ split₂₃ W)).1) (combine_assocIso hQ
      (O.op _ W) (O.op _ W) (O.op _ W) (O.disjoint_op split₁₂ W) H)).trans ?_
    exact (combine_tensorMap hQ _ _ _ _ _).trans (combine_congr hQ (Category.comp_id _)
      (O.both_splitHom hQ split₂₃ W) _)
  rw [colourHom_comp_val, colourHom_comp_val, colourHom_comp_val, ← Category.assoc,
    ← Category.assoc, Category.assoc _ _ (tensorMap hQ _ _).1, r, O.both_splitHom,
    ← Category.assoc, l, O.both_splitHom]

/-- The comparisons are left unital. -/
theorem splitHom_left (W : gammaLevel P 1) :
    tensorMap hQ (O.baseHom hQ W) (𝟙 _) ≫
        O.splitHom hQ (GammaSplit.unitLeft (SegalGamma.segalMorphism 1 0)) W =
      (unitLeft hQ _).hom := by
  refine colourHom_ext (f := combine hQ (unitOp hQ ((O.source 1).obj W)) (O.op _ W)
    (disjoint_noPoint_selection hQ _)) (isUniversalArrow_combine hQ _ (isUniversalArrow_unitOp hQ _)
      (O.isUniversalArrow_op _ W)) ?_
  rw [colourHom_comp_val, ← Category.assoc, combine_unitLeft]
  refine Eq.trans (congrArg (· ≫ (O.splitHom hQ _ W).1) ((combine_tensorMap hQ _ _ _ _ _).trans
    (combine_congr hQ (O.unitOp_baseHom hQ W) (Category.comp_id _) _))) ?_
  exact O.both_splitHom hQ (GammaSplit.unitLeft (SegalGamma.segalMorphism 1 0)) W

/-- The comparisons are right unital. -/
theorem splitHom_right (W : gammaLevel P 1) :
    tensorMap hQ (𝟙 _) (O.baseHom hQ W) ≫
        O.splitHom hQ (GammaSplit.unitRight (SegalGamma.segalMorphism 1 0)) W =
      (unitRight hQ _).hom := by
  refine colourHom_ext (f := combine hQ (O.op _ W) (unitOp hQ ((O.source 1).obj W))
    (disjoint_selection_noPoint hQ _)) (isUniversalArrow_combine hQ _
      (O.isUniversalArrow_op _ W) (isUniversalArrow_unitOp hQ _)) ?_
  rw [colourHom_comp_val, ← Category.assoc, combine_unitRight]
  refine Eq.trans (congrArg (· ≫ (O.splitHom hQ _ W).1) ((combine_tensorMap hQ _ _ _ _ _).trans
    (combine_congr hQ (Category.comp_id _) (O.unitOp_baseHom hQ W) _))) ?_
  exact O.both_splitHom hQ (GammaSplit.unitRight (SegalGamma.segalMorphism 1 0)) W

include O in
/-- **A functor with operations is monoidal.** -/
theorem nonempty_monoidal (hP : SegalDiagram P) :
    letI := hP.monoidalCategory
    Nonempty (toColours hQ F).Monoidal :=
  (O.reading hQ).nonempty_monoidal hP (O.splitHom_assoc hQ) (O.splitHom_left hQ)
    (O.splitHom_right hQ)

end GammaOperations

end InfinityCat.Operators

end
