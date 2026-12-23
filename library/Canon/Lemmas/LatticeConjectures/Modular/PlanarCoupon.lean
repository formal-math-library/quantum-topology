import Canon.Lemmas.LatticeConjectures.Modular.PlanarAppend

/-!
# The coupon of a chain

The coupon of a chain creates a pair of its leftmost gap and follows the chain.

## Main definitions

* `LatticeConjectures.Modular.coupon`: the coupon of a chain.

## Main results

* `LatticeConjectures.Modular.slide_create_annihilate`: a pair created and closed again slides off.
-/

open CategoryTheory MonoidalCategory FusionTheory

universe u v w

namespace LatticeConjectures.Modular

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {α : Type*}
  {pt : α → M × Bool}

/-- The coupon of a chain. -/
noncomputable def coupon {l : List α} {g h : M} (c : Chain T pt l g h) :
    𝟙_ T.Obj ⟶ simpleObj T (T.dual g) ⊗ (pointsObj T pt l ⊗ simpleObj T h) :=
  adjointHom (labelEvaluation g) ≫ simpleObj T (T.dual g) ◁ chainVec c

/-- A pair that is created and annihilated straightens what follows it. -/
theorem slide_create_annihilate (k : M) {X : T.Obj} (F : simpleObj T k ⟶ X) :
    (ρ_ (simpleObj T k)).inv ≫
        simpleObj T k ◁ (adjointHom (labelEvaluation k) ≫ simpleObj T (T.dual k) ◁ F) ≫
          (α_ _ _ X).inv ≫ adjointHom (labelCoevaluation k) ▷ X ≫ (λ_ X).hom = F := by
  have h := congrArg adjointHom (label_evaluation_coevaluation (T := T) k)
  simp only [adjointHom_comp, adjointHom_whiskerLeft, adjointHom_whiskerRight,
    adjointHom_leftUnitor, adjointHom_rightUnitor_inv,
    show adjointHom (α_ (simpleObj T k) (simpleObj T (T.dual k)) (simpleObj T k)).hom =
      (α_ _ _ _).inv from isUnitaryIso_associator _ _ _, Category.assoc] at h
  rw [whiskerLeft_comp, Category.assoc, associator_inv_naturality_right_assoc,
    whisker_exchange_assoc, leftUnitor_naturality, reassoc_of% h]
  simp

end LatticeConjectures.Modular
