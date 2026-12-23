import Canon.Lemmas.HigherFusion.Condensation.Proofs.ArrowClasses
import Canon.Lemmas.HigherFusion.Condensation.Proofs.InnerCondensation

/-!
# The condensation of a composite through a condensation

Let `φ` be a condensation of `x` onto `y` with arrows `f` and `g`. For arrows `p` from `a` to `y`
and `q` from `y` to `b` the composite `(q ∘ f) ∘ (g ∘ p)` condenses onto `q ∘ p`: whisker the inner
condensation of `f ∘ g` onto the identity of `y` with `p` and `q`.

## Main definitions

* `HigherFusion.Condensation.compositeCondensation hX φ hy p q`: this condensation.

## Main results

* `HigherFusion.Condensation.compositeCondensation_X`,
  `HigherFusion.Condensation.compositeCondensation_Y`: its source and its target.
-/

universe u

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)} {a b x y : X.Obj}

/-- The arrow `f : x ⟶ y` of a condensation. -/
noncomputable def projectionClass (φ : condensationPresentation.{u} (n + 1) ⟶ X)
    (hx : objMap φ (condensationPresentationX (n + 1)) = x)
    (hy : objMap φ (condensationPresentationY (n + 1)) = y) : ArrowClass X x y :=
  arrowMap φ hx hy (SSet.π₀.mk (objMap (compSecond _ _ _ _) (presentationWitness n)))

/-- The arrow `g : y ⟶ x` of a condensation. -/
noncomputable def inclusionClass (φ : condensationPresentation.{u} (n + 1) ⟶ X)
    (hx : objMap φ (condensationPresentationX (n + 1)) = x)
    (hy : objMap φ (condensationPresentationY (n + 1)) = y) : ArrowClass X y x :=
  arrowMap φ hy hx (SSet.π₀.mk (objMap (compFirst _ _ _ _) (presentationWitness n)))

/-- The composite of `g` and `f`. -/
theorem arrowComp_inclusionClass_projectionClass (hX : IsNFoldSegal X)
    (φ : condensationPresentation.{u} (n + 1) ⟶ X)
    (hx : objMap φ (condensationPresentationX (n + 1)) = x)
    (hy : objMap φ (condensationPresentationY (n + 1)) = y) :
    arrowComp hX (inclusionClass φ hx hy) (projectionClass φ hx hy) =
      SSet.π₀.mk (objMap (homSpaceMapOfEq φ hy hy)
        (objMap (compComposite _ _ _ _) (presentationWitness n))) := by
  unfold inclusionClass projectionClass
  rw [arrowMap_mk, arrowMap_mk]
  have h {S T : NUpleSimplicialSpace.{u} n} {g g' : S ⟶ T} (e : g = g') (t : S.Obj) :
      SSet.π₀.mk (objMap g t) = SSet.π₀.mk (objMap g' t) := by rw [e]
  exact (congrArg₂ (arrowComp hX) (h (compSpaceMapOfEq_comp_compFirst φ hy hx hy).symm _)
    (h (compSpaceMapOfEq_comp_compSecond φ hy hx hy).symm _)).trans
      ((arrowComp_mk hX (objMap (compSpaceMapOfEq φ hy hx hy) (presentationWitness n))).trans
        (h (compSpaceMapOfEq_comp_compComposite φ hy hx hy) _))

/-- The condensation of `(q ∘ f) ∘ (g ∘ p)` onto `q ∘ p` for arrows `p : a ⟶ y` and `q : y ⟶ b` and
a condensation `φ` onto `y` with arrows `f` and `g`: the inner condensation of `φ`, whiskered with
`p` and `q`. -/
noncomputable def compositeCondensation (hX : IsCompleteNFoldSegal X)
    (φ : condensationPresentation.{u} (n + 1) ⟶ X)
    (hy : objMap φ (condensationPresentationY (n + 1)) = y) (p : ArrowClass X a y)
    (q : ArrowClass X y b) : SSet.π₀ (coherentNat (condensationShape.{u} n) (X.homSpace a b)) :=
  compClass hX.1 (compClass hX.1 (constClass _ p) (innerCondensation hX φ hy)) (constClass _ q)

/-- The condensation starts at `(q ∘ f) ∘ (g ∘ p)`. -/
theorem compositeCondensation_X (hX : IsCompleteNFoldSegal X)
    (φ : condensationPresentation.{u} (n + 1) ⟶ X)
    (hx : objMap φ (condensationPresentationX (n + 1)) = x)
    (hy : objMap φ (condensationPresentationY (n + 1)) = y) (p : ArrowClass X a y)
    (q : ArrowClass X y b) :
    SSet.mapπ₀ (coherentNat.evalAt (op (zeroIndex n))
        (objMap (condensationShapeUnit n) (condensationPresentationX n)))
          (compositeCondensation hX φ hy p q) =
      arrowComp hX.1 (arrowComp hX.1 p (inclusionClass φ hx hy))
        (arrowComp hX.1 (projectionClass φ hx hy) q) := by
  unfold compositeCondensation
  rw [evalAt_compClass_eq, evalAt_compClass_eq, evalAt_constClass, evalAt_constClass,
    evalAt_innerCondensation, objMap_presentationInner_X,
    ← arrowComp_inclusionClass_projectionClass hX.1 φ hx hy, arrowComp_assoc, arrowComp_assoc,
    arrowComp_assoc]

/-- The condensation ends at `q ∘ p`. -/
theorem compositeCondensation_Y (hX : IsCompleteNFoldSegal X)
    (φ : condensationPresentation.{u} (n + 1) ⟶ X)
    (hy : objMap φ (condensationPresentationY (n + 1)) = y) (p : ArrowClass X a y)
    (q : ArrowClass X y b) :
    SSet.mapπ₀ (coherentNat.evalAt (op (zeroIndex n))
        (objMap (condensationShapeUnit n) (condensationPresentationY n)))
          (compositeCondensation hX φ hy p q) = arrowComp hX.1 p q := by
  unfold compositeCondensation
  rw [evalAt_compClass_eq, evalAt_compClass_eq, evalAt_constClass, evalAt_constClass,
    evalAt_innerCondensation, objMap_presentationInner_Y, objMap_homSpaceMapOfEq_idHom,
    arrowComp_id]

end HigherFusion.Condensation
