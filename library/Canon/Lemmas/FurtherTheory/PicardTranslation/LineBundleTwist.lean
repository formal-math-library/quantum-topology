import Canon.Lemmas.ClassicalLanglands.Connection.InvertibleTensor
import Canon.Lemmas.ClassicalLanglands.SquareRoot.StackClass

/-!
# Tensoring with an invertible module

Tensoring with an invertible module is an equivalence on invertible modules, so the maps between two
of them are those between their tensor products with it.

## Main results

* `FurtherTheory.InvertibleFactor.existsUnique_tensorMap`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands.CurveBridge
open Scheme.Modules (tensorObj tensorMap tensorMapIso tmul structureModule dualEval IsInvertible)

namespace FurtherTheory.InvertibleFactor

variable {X : Scheme.{u}} {M M' N N' : X.Modules}

/-- Two factors with trivial product are contracted. -/
def contract (hM : HasFrames M) (hN : HasFrames N) (hN' : HasFrames N')
    (e : tensorObj N N' ≅ structureModule X) : tensorObj (tensorObj M N) N' ≅ M :=
  Scheme.Modules.tensorAssocOfFrames hM hN hN' ≪≫ tensorMapIso (Iso.refl M) e ≪≫
    Scheme.Modules.tensorSwap M (structureModule X) ≪≫ Scheme.Modules.tensorUnitIso M

theorem contract_tmul (hM : HasFrames M) (hN : HasFrames N) (hN' : HasFrames N')
    (e : tensorObj N N' ≅ structureModule X) {U : X.Opens} (m : Γ(M, U)) (n : Γ(N, U))
    (n' : Γ(N', U)) :
    (contract hM hN hN' e).hom.app U (tmul (tmul m n) n') =
      (show Γ(X, U) from e.hom.app U (tmul n n')) • m := by
  refine (congrArg (fun x => (Scheme.Modules.tensorUnitHom M).app U
    ((Scheme.Modules.tensorSwapHom M (structureModule X)).app U
      ((tensorMapIso (Iso.refl M) e).hom.app U x)))
        (Scheme.Modules.tensorAssocOfFrames_tmul hM hN hN' m n n')).trans ?_
  rw [Scheme.Modules.tensorMapIso_hom, tensorMap_app_tmul, Scheme.Modules.tensorSwapHom_tmul,
    Scheme.Modules.tensorUnitHom_tmul]
  rfl

/-- The contraction is natural. -/
theorem contract_natural (hM : HasFrames M) (hM' : HasFrames M') (hN : HasFrames N)
    (hN' : HasFrames N') (e : tensorObj N N' ≅ structureModule X) (u : M ⟶ M') :
    tensorMap (tensorMap u (𝟙 N)) (𝟙 N') ≫ (contract hM' hN hN' e).hom =
      (contract hM hN hN' e).hom ≫ u := by
  refine Scheme.Modules.tensorObj_hom_ext₃ hM hN hN' fun U m n n' => ?_
  refine (congrArg ((contract hM' hN hN' e).hom.app U) ((tensorMap_app_tmul _ _ _ n').trans
    (congrArg (tmul · _) (tensorMap_app_tmul u (𝟙 N) m n)))).trans ?_
  refine (contract_tmul hM' hN hN' e (u.app U m) n n').trans ?_
  refine Eq.trans ?_ (congrArg (u.app U) (contract_tmul hM hN hN' e m n n')).symm
  exact ((u.val.app (Opposite.op U)).hom.map_smul _ _).symm

/-- Tensoring line bundles with one of them. -/
def twist (N : X.LineBundle) : X.LineBundle ⥤ X.LineBundle where
  obj M := ⟨tensorObj M.obj N.obj, M.property.tensorObj N.property⟩
  map u := ObjectProperty.homMk (tensorMap u.hom (𝟙 N.obj))
  map_id M := ObjectProperty.hom_ext _ (Scheme.Modules.tensorMap_id M.obj N.obj)
  map_comp u v := ObjectProperty.hom_ext _ ((congrArg (tensorMap (u.hom ≫ v.hom))
    (Category.id_comp (𝟙 N.obj)).symm).trans (Scheme.Modules.tensorMap_comp _ _ _ _))

/-- Twisting with two line bundles with trivial product does nothing. -/
def twistIso (N N' : X.LineBundle) (e : tensorObj N.obj N'.obj ≅ structureModule X) :
    twist N ⋙ twist N' ≅ 𝟭 X.LineBundle :=
  NatIso.ofComponents (fun M => ObjectProperty.isoMk _
      (contract M.property.hasFrames N.property.hasFrames N'.property.hasFrames e))
    fun {M M'} u => ObjectProperty.hom_ext _ (contract_natural M.property.hasFrames
      M'.property.hasFrames N.property.hasFrames N'.property.hasFrames e u.hom)

/-- **Twisting with a line bundle is an equivalence.** -/
theorem isEquivalence_twist (N : X.LineBundle) : (twist N).IsEquivalence := by
  have h := Scheme.Modules.isIso_dualEval (M := N.obj) fun x => N.property.exists_frame x
  let N' : X.LineBundle := ⟨_, N.property.dual⟩
  exact (CategoryTheory.Equivalence.mk (twist N) (twist N')
    (twistIso N N' (asIso (dualEval N.obj))).symm (twistIso N' N (Scheme.Modules.tensorSwap _ _ ≪≫
      asIso (dualEval N.obj)))).isEquivalence_functor

/-- **A line bundle can be cancelled**: an isomorphism between the tensor products of two line
bundles with isomorphic ones is the product with a unique isomorphism between them. -/
theorem existsUnique_tensorMap {x x' n n' : X.LineBundle} (v : n.obj ≅ n'.obj)
    (w : tensorObj x.obj n.obj ⟶ tensorObj x'.obj n'.obj) :
    ∃! u : x.obj ⟶ x'.obj, tensorMap u v.hom = w := by
  have := isEquivalence_twist n
  let e : tensorObj x'.obj n.obj ≅ tensorObj x'.obj n'.obj := tensorMapIso (Iso.refl x'.obj) v
  have key : ∀ u : x.obj ⟶ x'.obj, tensorMap u v.hom = tensorMap u (𝟙 n.obj) ≫ e.hom := by
    intro u
    refine (congrArg₂ tensorMap (Category.comp_id u).symm (Category.id_comp v.hom).symm).trans
      ((Scheme.Modules.tensorMap_comp u (𝟙 x'.obj) (𝟙 n.obj) v.hom).trans ?_)
    exact congrArg (_ ≫ ·) (Scheme.Modules.tensorMapIso_hom (Iso.refl x'.obj) v).symm
  obtain ⟨u, hu⟩ := (twist n).map_surjective (X := x) (Y := x') (ObjectProperty.homMk (w ≫ e.inv))
  have hu' : tensorMap u.hom (𝟙 n.obj) = w ≫ e.inv := congrArg (·.hom) hu
  refine ⟨u.hom, (key _).trans ((Iso.eq_comp_inv e).1 hu'), fun u' h' => ?_⟩
  have h : (twist n).map (ObjectProperty.homMk u' : x ⟶ x') = (twist n).map u :=
    ObjectProperty.hom_ext _ (((Iso.eq_comp_inv e).2 ((key _).symm.trans h')).trans hu'.symm)
  exact congrArg (·.hom) ((twist n).map_injective h)

/-- The map that is left is an isomorphism if the product is one. -/
theorem isIso_of_isIso_tensorMap {x x' n n' : X.LineBundle} (v : n.obj ≅ n'.obj)
    (u : x.obj ⟶ x'.obj) (h : IsIso (tensorMap u v.hom)) : IsIso u := by
  obtain ⟨u', hu', -⟩ := existsUnique_tensorMap (x := x') (x' := x) v.symm (inv (tensorMap u v.hom))
  have key : ∀ {y : X.LineBundle} {m : X.LineBundle} (w : y.obj ⟶ y.obj),
      tensorMap w (𝟙 m.obj) = 𝟙 _ → w = 𝟙 _ := fun {y m} w hw =>
    (existsUnique_tensorMap (x := y) (x' := y) (Iso.refl m.obj) (𝟙 _)).unique hw
      (Scheme.Modules.tensorMap_id _ _)
  refine ⟨u', key (y := x) (m := n) _ ?_, key (y := x') (m := n') _ ?_⟩
  · refine (congrArg (tensorMap (u ≫ u')) v.hom_inv_id.symm).trans
      ((Scheme.Modules.tensorMap_comp _ _ _ _).trans ?_)
    exact (congrArg (_ ≫ ·) hu').trans (IsIso.hom_inv_id _)
  · refine (congrArg (tensorMap (u' ≫ u)) v.inv_hom_id.symm).trans
      ((Scheme.Modules.tensorMap_comp _ _ _ _).trans ?_)
    exact (congrArg (· ≫ _) hu').trans (IsIso.inv_hom_id _)

end FurtherTheory.InvertibleFactor

end
