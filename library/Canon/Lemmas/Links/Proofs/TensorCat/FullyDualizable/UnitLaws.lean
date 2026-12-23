import Canon.Bridge.Proofs.TensorCat.TC.Composite
import Canon.Lemmas.Links.Proofs.TensorCat.FullyDualizable.Squares
import Canon.TensorCat.TC.Adjunction

/-!
# Functors induced on composites with an identity bimodule category

A bimodule category is its own composite with an identity bimodule category, on either side. The
comparison isomorphisms of a functor induced on such a composite, by a bimodule functor on the
identity bimodule category and by the identity of the other factor, carry the balancings and the
lineators to the associators of the actions. The four sections are for the four positions of the
identity bimodule category: on the right or on the left, in the target or in the source.
-/

namespace Published.Links.IsFullyDualizable

open CategoryTheory MonoidalCategory TensorCat TensorCat.FinBimodCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w

variable {k : Type w} [Field k] {A B : FinTensorCat.{w, w, w + 1} k} {M Y : FinBimodCat k A B}

section RightTarget

variable {Q : FinBimodCat k B B} {ε : Q ⟶ regular B} {h : Y ⟶ M} {c : Composite M Q Y}
  {e : ∀ (m : M.carrier) (q : Q.carrier), h.toFunctor.obj ((c.functor.functor.obj m).obj q) ≅
    ((Composite.rightUnit M).functor.functor.obj ((𝟙 M : M ⟶ M).toFunctor.obj m)).obj
      (ε.toFunctor.obj q)}
  (he : c.IsInducedIso (Composite.rightUnit M) (𝟙 M) ε h e)

include he

/-- On `m ⊠ q ↦ m ⊙ᵣ ε q` the balancing is the associator of the right action. -/
theorem rightTarget_balance (m : M.carrier) (d : B.carrier) (q : Q.carrier) {q' : Q.carrier}
    (g : d ⊙ₗ q ⟶ q') :
    h.toFunctor.map ((c.functor.balancing m d q).hom ≫ (c.functor.functor.obj m).map g) ≫
        (e m q').hom =
      (e (m ⊙ᵣ d) q).hom ≫
        (MonoidalRightAction.actionAssocIso (C := B.carrier) m d (ε.toFunctor.obj q)).inv ≫
          MonoidalRightActionStruct.actionHomRight (C := B.carrier) m
            (μₗ ε.toFunctor d q ≫ ε.toFunctor.map g) :=
  let c' := c.toHorizontalComposite (Composite.rightUnit M) e he
  (map_comp_comp h.toFunctor (c'.balance m d q) (c'.naturality_right m g)).trans
    (congrArg ((e (m ⊙ᵣ d) q).hom ≫ ·)
      ((congrArg (· ≫ _) (map_id_app_comp (Composite.rightUnit M).functor.functor _)).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
          (MonoidalRightAction.actionHomRight_comp (C := B.carrier) m (μₗ ε.toFunctor d q)
            (ε.toFunctor.map g)).symm))))

/-- On `m ⊠ q ↦ m ⊙ᵣ ε q` the left lineator is the middle associator. -/
theorem rightTarget_left (a : A.carrier) (m : M.carrier) (q : Q.carrier) :
    μₗ h.toFunctor a ((c.functor.functor.obj m).obj q) ≫
        h.toFunctor.map (μₗ (c.functor.functor.flip.obj q) a m) ≫ (e (a ⊙ₗ m) q).hom =
      a ⊴ₗ (e m q).hom ≫
        (BimoduleCategory.middleAssocIso (D := B.carrier) a m (ε.toFunctor.obj q)).inv :=
  ((c.toHorizontalComposite (Composite.rightUnit M) e he).leftAction a m q).trans
    (congrArg (a ⊴ₗ (e m q).hom ≫ ·)
      (comp_map_id_app (Composite.rightUnit M).functor.functor _))

/-- On `m ⊠ q ↦ m ⊙ᵣ ε q` the right lineator is the associator of the right action. -/
theorem rightTarget_right (m : M.carrier) (q : Q.carrier) (d : B.carrier) {q' : Q.carrier}
    (g : q ⊙ᵣ d ⟶ q') :
    μᵣ h.toFunctor ((c.functor.functor.obj m).obj q) d ≫
        h.toFunctor.map (μᵣ (c.functor.functor.obj m) q d ≫ (c.functor.functor.obj m).map g) ≫
          (e m q').hom =
      (e m q).hom ⊵ᵣ d ≫
        (MonoidalRightAction.actionAssocIso (C := B.carrier) m (ε.toFunctor.obj q) d).inv ≫
          MonoidalRightActionStruct.actionHomRight (C := B.carrier) m
            (μᵣ ε.toFunctor q d ≫ ε.toFunctor.map g) :=
  let c' := c.toHorizontalComposite (Composite.rightUnit M) e he
  (comp_map_comp_comp h.toFunctor (c'.rightAction m q d) (c'.naturality_right m g)).trans
    (congrArg ((e m q).hom ⊵ᵣ d ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (MonoidalRightAction.actionHomRight_comp (C := B.carrier) m (μᵣ ε.toFunctor q d)
        (ε.toFunctor.map g)).symm)))

end RightTarget

section LeftSource

variable {P : FinBimodCat k A A} {η : regular A ⟶ P} {h : M ⟶ Y} {c : Composite P M Y}
  {e : ∀ (a : A.carrier) (m : M.carrier),
    h.toFunctor.obj (((Composite.leftUnit M).functor.functor.obj a).obj m) ≅
      (c.functor.functor.obj (η.toFunctor.obj a)).obj ((𝟙 M : M ⟶ M).toFunctor.obj m)}
  (he : (Composite.leftUnit M).IsInducedIso c η (𝟙 M) h e)

include he

/-- On `a ⊙ₗ m ↦ η a ⊠ m` the associator of the left action is the balancing. -/
theorem leftSource_balance (a a' : A.carrier) (m : M.carrier) :
    h.toFunctor.map (αₗ a a' m).hom ≫ (e a (a' ⊙ₗ m)).hom =
      (e (a ⊗ a') m).hom ≫
        (c.functor.functor.map (δᵣ η.toFunctor a a')).app m ≫
          (c.functor.balancing (η.toFunctor.obj a) a' m).hom :=
  (((Composite.leftUnit M).toHorizontalComposite c e he).balance a a' m).trans
    (congrArg ((e (a ⊗ a') m).hom ≫ (c.functor.functor.map (δᵣ η.toFunctor a a')).app m ≫ ·)
      (comp_map_id (c.functor.functor.obj (η.toFunctor.obj a)) _))

/-- On `a ⊙ₗ m ↦ η a ⊠ m` the associator of the left action is the left lineator. -/
theorem leftSource_left (a a' : A.carrier) (m : M.carrier) :
    μₗ h.toFunctor a (a' ⊙ₗ m) ≫ h.toFunctor.map (αₗ a a' m).inv ≫ (e (a ⊗ a') m).hom =
      a ⊴ₗ (e a' m).hom ≫ μₗ (c.functor.functor.flip.obj m) a (η.toFunctor.obj a') ≫
        (c.functor.functor.map (μₗ η.toFunctor a a')).app m :=
  ((Composite.leftUnit M).toHorizontalComposite c e he).leftAction a a' m

/-- On `a ⊙ₗ m ↦ η a ⊠ m` the middle associator is the right lineator. -/
theorem leftSource_right (a : A.carrier) (m : M.carrier) (d : B.carrier) :
    μᵣ h.toFunctor (a ⊙ₗ m) d ≫ h.toFunctor.map (BimoduleCategory.middleAssocIso a m d).hom ≫
        (e a (m ⊙ᵣ d)).hom =
      (e a m).hom ⊵ᵣ d ≫ μᵣ (c.functor.functor.obj (η.toFunctor.obj a)) m d :=
  (((Composite.leftUnit M).toHorizontalComposite c e he).rightAction a m d).trans
    (congrArg ((e a m).hom ⊵ᵣ d ≫ ·)
      (comp_map_id (c.functor.functor.obj (η.toFunctor.obj a)) _))

end LeftSource

section LeftTarget

variable {Q : FinBimodCat k A A} {ε : Q ⟶ regular A} {h : Y ⟶ M} {c : Composite Q M Y}
  {e : ∀ (q : Q.carrier) (m : M.carrier), h.toFunctor.obj ((c.functor.functor.obj q).obj m) ≅
    ((Composite.leftUnit M).functor.functor.obj (ε.toFunctor.obj q)).obj
      ((𝟙 M : M ⟶ M).toFunctor.obj m)}
  (he : c.IsInducedIso (Composite.leftUnit M) ε (𝟙 M) h e)

include he

/-- On `q ⊠ m ↦ ε q ⊙ₗ m` the balancing is the associator of the left action. -/
theorem leftTarget_balance {q' q : Q.carrier} (a : A.carrier) (g : q' ⟶ q ⊙ᵣ a) (m : M.carrier) :
    h.toFunctor.map ((c.functor.functor.map g).app m ≫ (c.functor.balancing q a m).hom) ≫
        (e q (a ⊙ₗ m)).hom =
      (e q' m).hom ≫
        MonoidalLeftActionStruct.actionHomLeft (C := A.carrier)
            (ε.toFunctor.map g ≫ δᵣ ε.toFunctor q a) m ≫
          (MonoidalLeftAction.actionAssocIso (C := A.carrier) (ε.toFunctor.obj q) a m).hom :=
  let c' := c.toHorizontalComposite (Composite.leftUnit M) e he
  (map_comp_comp h.toFunctor (c'.naturality_left g m) (c'.balance q a m)).trans
    (congrArg ((e q' m).hom ≫ ·) ((congrArg (_ ≫ _ ≫ ·)
      (comp_map_id ((Composite.leftUnit M).functor.functor.obj (ε.toFunctor.obj q)) _)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
          (MonoidalLeftAction.comp_actionHomLeft (C := A.carrier) (ε.toFunctor.map g)
            (δᵣ ε.toFunctor q a) m).symm))))

/-- On `q ⊠ m ↦ ε q ⊙ₗ m` the left lineator is the associator of the left action. -/
theorem leftTarget_left (a : A.carrier) {q q' : Q.carrier} (g : a ⊙ₗ q ⟶ q') (m : M.carrier) :
    μₗ h.toFunctor a ((c.functor.functor.obj q).obj m) ≫
        h.toFunctor.map (μₗ (c.functor.functor.flip.obj m) a q ≫ (c.functor.functor.map g).app m) ≫
          (e q' m).hom =
      a ⊴ₗ (e q m).hom ≫
        (MonoidalLeftAction.actionAssocIso (C := A.carrier) a (ε.toFunctor.obj q) m).inv ≫
          MonoidalLeftActionStruct.actionHomLeft (C := A.carrier)
            (μₗ ε.toFunctor a q ≫ ε.toFunctor.map g) m :=
  let c' := c.toHorizontalComposite (Composite.leftUnit M) e he
  (comp_map_comp_comp h.toFunctor (c'.leftAction a q m) (c'.naturality_left g m)).trans
    (congrArg (a ⊴ₗ (e q m).hom ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (MonoidalLeftAction.comp_actionHomLeft (C := A.carrier) (μₗ ε.toFunctor a q)
        (ε.toFunctor.map g) m).symm)))

/-- On `q ⊠ m ↦ ε q ⊙ₗ m` the right lineator is the middle associator. -/
theorem leftTarget_right (q : Q.carrier) (m : M.carrier) (d : B.carrier) :
    μᵣ h.toFunctor ((c.functor.functor.obj q).obj m) d ≫
        h.toFunctor.map (μᵣ (c.functor.functor.obj q) m d) ≫ (e q (m ⊙ᵣ d)).hom =
      (e q m).hom ⊵ᵣ d ≫
        (BimoduleCategory.middleAssocIso (C := A.carrier) (ε.toFunctor.obj q) m d).hom :=
  ((c.toHorizontalComposite (Composite.leftUnit M) e he).rightAction q m d).trans
    (congrArg ((e q m).hom ⊵ᵣ d ≫ ·)
      (comp_map_id ((Composite.leftUnit M).functor.functor.obj (ε.toFunctor.obj q)) _))

end LeftTarget

section RightSource

variable {P : FinBimodCat k B B} {η : regular B ⟶ P} {h : M ⟶ Y} {c : Composite M P Y}
  {e : ∀ (m : M.carrier) (b : B.carrier),
    h.toFunctor.obj (((Composite.rightUnit M).functor.functor.obj m).obj b) ≅
      (c.functor.functor.obj ((𝟙 M : M ⟶ M).toFunctor.obj m)).obj (η.toFunctor.obj b)}
  (he : (Composite.rightUnit M).IsInducedIso c (𝟙 M) η h e)

include he

/-- On `m ⊙ᵣ b ↦ m ⊠ η b` the associator of the right action is the balancing. -/
theorem rightSource_balance (m : M.carrier) (b b' : B.carrier) :
    h.toFunctor.map (αᵣ m b b').inv ≫ (e m (b ⊗ b')).hom =
      (e (m ⊙ᵣ b) b').hom ≫ (c.functor.balancing m b (η.toFunctor.obj b')).hom ≫
        (c.functor.functor.obj m).map (μₗ η.toFunctor b b') :=
  (((Composite.rightUnit M).toHorizontalComposite c e he).balance m b b').trans
    (congrArg ((e (m ⊙ᵣ b) b').hom ≫ ·) (map_id_app_comp c.functor.functor _))

/-- On `m ⊙ᵣ b ↦ m ⊠ η b` the middle associator is the left lineator. -/
theorem rightSource_left (a : A.carrier) (m : M.carrier) (b : B.carrier) :
    μₗ h.toFunctor a (m ⊙ᵣ b) ≫ h.toFunctor.map (BimoduleCategory.middleAssocIso a m b).inv ≫
        (e (a ⊙ₗ m) b).hom =
      a ⊴ₗ (e m b).hom ≫ μₗ (c.functor.functor.flip.obj (η.toFunctor.obj b)) a m :=
  (((Composite.rightUnit M).toHorizontalComposite c e he).leftAction a m b).trans
    (congrArg (a ⊴ₗ (e m b).hom ≫ ·) (comp_map_id_app c.functor.functor _))

/-- On `m ⊙ᵣ b ↦ m ⊠ η b` the associator of the right action is the right lineator. -/
theorem rightSource_right (m : M.carrier) (b b' : B.carrier) :
    μᵣ h.toFunctor (m ⊙ᵣ b) b' ≫ h.toFunctor.map (αᵣ m b b').inv ≫ (e m (b ⊗ b')).hom =
      (e m b).hom ⊵ᵣ b' ≫ μᵣ (c.functor.functor.obj m) (η.toFunctor.obj b) b' ≫
        (c.functor.functor.obj m).map (μᵣ η.toFunctor b b') :=
  ((Composite.rightUnit M).toHorizontalComposite c e he).rightAction m b b'

end RightSource

end Published.Links.IsFullyDualizable
