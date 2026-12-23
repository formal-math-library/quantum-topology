import Canon.HigherFusion.Condensation.Shape
import Canon.Lemmas.HigherFusion.Condensation.DiscreteTargets
import Canon.Lemmas.HigherFusion.Condensation.WalkingRetract

/-!
# The walking 1-condensation mapped into nerves

A map from the presentation of the walking 1-condensation into the nerve of a category with
discrete levels is a retraction: two arrows whose composite on the condensate is the identity.

## Main results

* `HigherFusion.exists_retract_of_natTrans`: such a map gives a retraction.
* `HigherFusion.toWalkingRetract`: the map into the nerve of the walking retract.
* `HigherFusion.IsShapeCondensate C x y`: some functor out of the presentation has ends `x`, `y`.
* `HigherFusion.isCondensate_nerve_iff`: in a nerve the condensates of `x` are its retracts.
-/

universe u

open CategoryTheory Limits Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion

variable {N : ℕ}

/-- Some homotopy coherent map out of the presentation of the walking condensation sends `X` into
the path component of `x` and `Y` into that of `y`. -/
def IsShapeCondensate (C : NUpleSimplicialSpace.{u} N) (x y : C.Obj) : Prop :=
  ∃ φ : (coherentNat (condensationPresentation.{u} N) C) _⦋0⦌,
    SSet.π₀.mk ((coherentNat.evalAt (op (zeroIndex N)) (condensationPresentationX N)).app (op ⦋0⦌)
        φ) =
        SSet.π₀.mk x ∧
      SSet.π₀.mk ((coherentNat.evalAt (op (zeroIndex N)) (condensationPresentationY N)).app (op ⦋0⦌)
          φ) =
        SSet.π₀.mk y

/-- The value at the generator of the map classified by a point is that point. -/
theorem generatorValue_desc {a : Fin N → SimplexCategory} {D : NUpleSimplicialSpace.{u} N}
    (c : (D.obj (op a)) _⦋0⦌) : generatorValue (representable.desc c) = c := by
  change (D.obj (op a)).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
    ((D.map (𝟙 a).op).app (op ⦋0⦌) c) = c
  rw [op_id, D.map_id, SimplexCategory.const_eq_id]
  simp

/-- A map out of a representable restricted along a morphism of multi-indices has the restricted
value at the generator. -/
theorem generatorValue_representableMap_comp {a b : Fin N → SimplexCategory}
    {D : NUpleSimplicialSpace.{u} N} (f : a ⟶ b) (g : representable.{u} b ⟶ D) :
    generatorValue (representableMap f ≫ g) = (D.map f.op).app (op ⦋0⦌) (generatorValue g) := by
  conv_lhs => rw [eq_desc_generatorValue g, representableMap_desc]
  exact generatorValue_desc _

/-- Maps out of a representable with the same value at the generator are equal. -/
theorem representable_hom_ext {a : Fin N → SimplexCategory} {D : NUpleSimplicialSpace.{u} N}
    {f g : representable.{u} a ⟶ D} (h : generatorValue f = generatorValue g) : f = g := by
  rw [eq_desc_generatorValue f, h, ← eq_desc_generatorValue g]

variable {C : Type u} [Category.{u} C]

/-- The two objects of the presentation at level `0` lie in one path component of each level of
its suspension. -/
theorem π₀_mk_suspendedPoint_eq :
    SSet.π₀.mk (suspendedPoint (generatorValue (condensationPresentationData.{u} 0).2.1)) =
      SSet.π₀.mk (suspendedPoint (generatorValue (condensationPresentationData.{u} 0).2.2)) := by
  have h : SSet.π₀.mk (X := (condensationPresentationData.{u} 0).1.obj (op (zeroIndex 0)))
      (generatorValue (condensationPresentationData.{u} 0).2.1) =
        SSet.π₀.mk (generatorValue (condensationPresentationData.{u} 0).2.2) := by
    change SSet.π₀.mk (generatorValue (representable.desc _)) =
      SSet.π₀.mk (generatorValue (representable.desc _))
    erw [generatorValue_desc, generatorValue_desc]
    refine SSet.π₀.sound (SSet.Edge.mk (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) ?_ ?_) <;>
      exact SSet.stdSimplex.objEquiv.injective (by decide)
  have h' := congrArg (SSet.mapπ₀ ((suspensionEdge (condensationPresentationData.{u} 0).1).app
    (op (zeroIndex 0)))) h
  erw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h'
  exact h'

/-- A map of the presentation into a nerve sends the long side of its triangle to the degenerate
edge at the first vertex. -/
theorem hom_loopTriangle_eq (φ : condensationPresentation.{u} 1 ⟶ discreteSpace.obj (nerve C)) :
    (nerve C).map (SimplexCategory.δ (1 : Fin 3)).op
        (show ComposableArrows C 2 from generatorValue (pushout.inl _ _ ≫ pushout.inl _ _ ≫ φ)) =
      (nerve C).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
        ((nerve C).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op
          (show ComposableArrows C 2 from
            generatorValue (pushout.inl _ _ ≫ pushout.inl _ _ ≫ φ))) := by
  let t : loopTriangle.{u} 0 ⟶ discreteSpace.obj (nerve C) := pushout.inl _ _ ≫ φ
  let u : ComposableArrows C 2 := generatorValue (pushout.inl _ _ ≫ t)
  have hy₀ := congrArg (fun f => generatorValue (f ≫ t)) (firstVertex_inl_loopTriangle 0).1
  simp only [Category.assoc] at hy₀
  rw [generatorValue_representableMap_comp] at hy₀
  let r : suspension.obj (condensationPresentationData.{u} 0).1 ⟶ discreteSpace.obj (nerve C) :=
    pushout.inr _ _ ≫ φ
  have hc : loopTrianglePair.{u} 0 ≫ t =
      suspendedPair (condensationPresentationData.{u} 0).2.1 (condensationPresentationData.{u}
          0).2.2 ≫ r := by
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun f => f ≫ φ) pushout.condition).trans (Category.assoc _ _ _))
  have h₁ := congrArg (fun f => generatorValue (pushout.inl _ _ ≫ f)) hc
  have h₂ := congrArg (fun f => generatorValue (pushout.inr _ _ ≫ f)) hc
  simp only [loopTrianglePair, suspendedPair, pushout.inl_desc_assoc, pushout.inr_desc_assoc,
    Category.assoc] at h₁ h₂
  rw [generatorValue_representableMap_comp] at h₁
  rw [generatorValue_representableMap_comp] at h₂
  have e₁ : ∀ q, generatorValue (suspendedArrow q ≫ r) =
      (r.app _).app (op ⦋0⦌) (suspendedPoint (generatorValue q)) := fun q =>
    congrArg ((r.app _).app (op ⦋0⦌)) (generatorValue_desc _)
  rw [e₁] at h₁ h₂
  have e₂ := congrArg (discreteHomEquiv (r.app (op (firstIndex 0 ⦋1⦌))))
    π₀_mk_suspendedPoint_eq.{u}
  erw [discreteHomEquiv_mk, discreteHomEquiv_mk] at e₂
  refine (h₁.trans (e₂.trans h₂.symm)).trans ?_
  exact congrArg ((nerve C).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op) hy₀.symm

/-- A map of the presentation of the walking 1-condensation into a nerve with discrete levels
gives a retraction of the values of `X` and `Y`. -/
theorem exists_retract_of_natTrans
    (φ : condensationPresentation.{u} 1 ⟶ discreteSpace.obj (nerve C)) :
    ∃ (X Y : C) (p : X ⟶ Y) (i : Y ⟶ X), i ≫ p = 𝟙 Y ∧
      objMap φ (condensationPresentationX 1) = nerveEquiv.symm X ∧
        objMap φ (condensationPresentationY 1) = nerveEquiv.symm Y := by
  let t : loopTriangle.{u} 0 ⟶ discreteSpace.obj (nerve C) := pushout.inl _ _ ≫ φ
  let u : ComposableArrows C 2 := generatorValue (pushout.inl _ _ ≫ t)
  have hv : ∀ v : Fin 3, generatorValue
      (representableMap (firstVertex 0 (a := ⦋2⦌) v) ≫ pushout.inl _ _ ≫ t) =
        (nerve C).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ v).op u := fun v =>
    generatorValue_representableMap_comp _ _
  have hy₀ := congrArg (fun f => generatorValue (f ≫ t)) (firstVertex_inl_loopTriangle 0).1
  have hy₂ := congrArg (fun f => generatorValue (f ≫ t)) (firstVertex_inl_loopTriangle 0).2
  simp only [Category.assoc] at hy₀ hy₂
  rw [hv] at hy₀ hy₂
  have h₀₂ : u.obj 0 = u.obj 2 :=
    congrArg (fun s : ComposableArrows C 0 => s.obj 0) (hy₀.trans hy₂.symm)
  have hh := hom_loopTriangle_eq φ
  refine ⟨u.obj 1, u.obj 0, u.map' 1 2 ≫ eqToHom h₀₂.symm, u.map' 0 1, ?_, ?_, ?_⟩
  · have h := Functor.congr_hom hh (homOfLE (by decide : (0 : Fin 2) ≤ 1))
    have h' : u.map' 0 2 = eqToHom h₀₂ := by
      refine h.trans ?_
      change eqToHom _ ≫ u.map (homOfLE (le_refl (0 : Fin 3))) ≫ eqToHom _ = _
      rw [Subsingleton.elim (homOfLE (le_refl (0 : Fin 3))) (𝟙 _), u.map_id, Category.id_comp]
      exact eqToHom_trans _ _
    rw [← Category.assoc, ← u.map'_comp 0 1 2, h', eqToHom_trans, eqToHom_refl]
  · refine Eq.trans ?_ (Eq.trans (hv 1) (ComposableArrows.ext₀ rfl))
    exact congrArg generatorValue (Category.assoc (representableMap (firstVertex 0 (a := ⦋2⦌) 1))
      (pushout.inl _ _) t)
  · exact hy₀.symm.trans (ComposableArrows.ext₀ rfl)

/-- The map with constant value `y` from an n-uple simplicial space. -/
def constMap {D : NUpleSimplicialSpace.{u} N} (y : D.Obj) (A : NUpleSimplicialSpace.{u} N) :
    A ⟶ D where
  app K := SSet.const ((D.map (toZero K.unop).op).app (op ⦋0⦌) y)
  naturality K K' f := by
    have h : toZero K'.unop = f.unop ≫ toZero K.unop := hom_zeroIndex_ext _ _
    rw [SSet.comp_const, SSet.const_comp, h, op_comp, D.map_comp]
    rfl

/-- The chain `small ⟶ big ⟶ small` of the walking retract. -/
def retractChain : ComposableArrows WalkingRetract.{u} 2 :=
  ComposableArrows.mk₂ WalkingRetract.incl WalkingRetract.proj

/-- The presentation of the walking 1-condensation maps to the nerve of the walking retract: `X`
goes to `big` and `Y` to `small`. -/
noncomputable def toWalkingRetract :
    condensationPresentation.{u} 1 ⟶ discreteSpace.obj (nerve WalkingRetract.{u}) :=
  pushout.desc
    (pushout.desc (representable.desc (show ((discreteSpace.obj (nerve WalkingRetract.{u})).obj
        (op (firstIndex 0 ⦋2⦌))) _⦋0⦌ from retractChain))
      (representable.desc (nerveEquiv.symm WalkingRetract.small)) (by
        refine coprod.hom_ext ?_ ?_ <;>
          simp only [coprod.inl_desc_assoc, coprod.inr_desc_assoc, Category.id_comp] <;>
          erw [representableMap_desc] <;>
          exact congrArg representable.desc (ComposableArrows.ext₀ rfl)))
    (constMap (nerveEquiv.symm WalkingRetract.small) _) (by
      refine pushout.hom_ext ?_ ?_ <;>
        simp only [loopTrianglePair, suspendedPair, pushout.inl_desc_assoc,
          pushout.inr_desc_assoc, Category.assoc, pushout.inl_desc, loopTriangleY,
          pushout.inr_desc]
      all_goals refine representable_hom_ext ?_
      all_goals erw [generatorValue_representableMap_comp, generatorValue_desc]
      all_goals exact ComposableArrows.ext₁ rfl rfl rfl)

/-- The image of `X` is `big`. -/
theorem objMap_toWalkingRetract_X :
    objMap toWalkingRetract.{u} (condensationPresentationX 1) = nerveEquiv.symm WalkingRetract.big
        := by
  change generatorValue ((loopTriangleX.{u} 0 ≫ pushout.inl _ _) ≫ toWalkingRetract.{u}) = _
  simp only [loopTriangleX, toWalkingRetract, Category.assoc]
  erw [pushout.inl_desc, pushout.inl_desc]
  erw [representableMap_desc, generatorValue_desc]
  exact ComposableArrows.ext₀ rfl

/-- The image of `Y` is `small`. -/
theorem objMap_toWalkingRetract_Y :
    objMap toWalkingRetract.{u} (condensationPresentationY 1) = nerveEquiv.symm WalkingRetract.small
        := by
  change generatorValue ((loopTriangleY.{u} 0 ≫ pushout.inl _ _) ≫ toWalkingRetract.{u}) = _
  simp only [loopTriangleY, toWalkingRetract, Category.assoc]
  erw [pushout.inl_desc, pushout.inr_desc]
  erw [generatorValue_desc]

/-- In the nerve of a category with discrete levels `y` is a condensate of `x` exactly when it is
a retract of `x`. -/
theorem isCondensate_nerve_iff (x y : C) :
    IsShapeCondensate (discreteSpace.obj (nerve C)) (nerveEquiv.symm x) (nerveEquiv.symm y) ↔
      ∃ (p : x ⟶ y) (i : y ⟶ x), i ≫ p = 𝟙 y := by
  constructor
  · rintro ⟨φ, hx, hy⟩
    obtain ⟨α, rfl⟩ := exists_natTrans_eq_of_discrete
      (V := (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ nerve C) φ
    obtain ⟨X, Y, p, i, w, hX, hY⟩ := exists_retract_of_natTrans α
    have inj : ∀ {a b : (discreteSpace.obj (nerve C)).Obj},
        SSet.π₀.mk a = SSet.π₀.mk b → a = b := fun h => by
      have := congrArg (discreteHomEquiv (𝟙 (discrete.obj ((nerve C) _⦋0⦌)))) h
      erw [discreteHomEquiv_mk, discreteHomEquiv_mk] at this
      exact this
    erw [coherentNat.evalAt_ofNatTrans] at hx hy
    obtain rfl : X = x := nerveEquiv.symm.injective (hX.symm.trans (inj hx))
    obtain rfl : Y = y := nerveEquiv.symm.injective (hY.symm.trans (inj hy))
    exact ⟨p, i, w⟩
  · rintro ⟨p, i, w⟩
    let α := toWalkingRetract.{u} ≫ discreteSpace.map (nerveMap (WalkingRetract.desc p i w))
    refine ⟨coherentNat.ofNatTrans α, ?_, ?_⟩ <;> erw [coherentNat.evalAt_ofNatTrans]
    · refine congrArg SSet.π₀.mk ((congrArg (objMap (discreteSpace.map
        (nerveMap (WalkingRetract.desc p i w)))) objMap_toWalkingRetract_X).trans ?_)
      exact ComposableArrows.ext₀ rfl
    · refine congrArg SSet.π₀.mk ((congrArg (objMap (discreteSpace.map
        (nerveMap (WalkingRetract.desc p i w)))) objMap_toWalkingRetract_Y).trans ?_)
      exact ComposableArrows.ext₀ rfl

end HigherFusion
