import Canon.Lemmas.InfinityCat.LaxAddMax.Functor
import Canon.Lemmas.InfinityCat.OrderedAction

/-!
# The Segal condition for a lax monoidal functor

Over the monoidal category of the maximum, the identity of the natural numbers, a lax monoidal
functor from addition, has all the properties of a left action on a point but preservation of
coCartesian edges.

## Main results

* `InfinityCat.LaxAddMax.segal`: the Segal condition of a left action.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

namespace LaxAddMax

open MonoidBar OrderedAction

/-- A family for the sum, as a family for the maximum and a marked point. -/
def splitFunctor (k : ℕ) :
    OrderedElements.Fibre (orderedBarFunctor.{0} (Multiplicative ℕ)) (level.{0} k) ⥤
      OrderedElements.Fibre (orderedBarFunctor MaxNat) (level.{0} k) ×
        OrderedElements.Fibre (orderedBarFunctor.{0} (Multiplicative ℕ)) (level.{0} 0) :=
  Functor.prod' { obj := fun x => ⟨toMax ∘ x.val⟩, map := fun h => ⟨fun i => h.down i⟩ }
    (OrderedElements.pushFunctor (orderedBarFunctor.{0} (Multiplicative ℕ)) (lastHom.{0} k))

/-- A family for the maximum and a marked point as a family for the sum. -/
def backFunctor (k : ℕ) :
    OrderedElements.Fibre (orderedBarFunctor MaxNat) (level.{0} k) ×
        OrderedElements.Fibre (orderedBarFunctor.{0} (Multiplicative ℕ)) (level.{0} 0) ⥤
      OrderedElements.Fibre (orderedBarFunctor.{0} (Multiplicative ℕ)) (level.{0} k) where
  obj x := ⟨fun i => Multiplicative.ofAdd (x.1.val i).val⟩
  map h := ⟨fun i => h.1.down i⟩

/-- The Segal condition of a left action on a point. -/
theorem segal (k : ℕ) :
    ∃ F : (fibre (proj ≫ orderedBarProj MaxNat) (NDelta.pt fun _ => ⦋k⦌) : SSet.{0}) ⟶
        tensoredUnderlying (orderedBarProj MaxNat) proj,
      IsAssociatedFunctor (proj ≫ orderedBarProj MaxNat) (NDelta.lastVertexEdge k) F ∧
        IsEquivalence (lift (fibreMap proj rfl (NDelta.pt fun _ : Fin 1 => ⦋k⦌)) F) := by
  let A := orderedBarFunctor.{0} (Multiplicative ℕ)
  refine ⟨OrderedElements.pushMap A (lastHom.{0} k),
    OrderedElements.isAssociatedFunctor_pushMap A _, ?_⟩
  let P := fibreMap (p := nerveMap (OrderedElements.π A)) (q := orderedBarProj MaxNat) proj rfl
    (nerveEquiv.symm (level.{0} k))
  have : Quiver.IsThin (OrderedElements.Fibre (orderedBarFunctor MaxNat) (level.{0} k) ×
      OrderedElements.Fibre A (level.{0} 0)) := fun _ _ =>
    ⟨fun a b => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
  have h1 : IsIso (nerveMap (splitFunctor k)) :=
    ⟨nerveMap (backFunctor k),
      nerve_hom_ext_of_isThin fun _ => ComposableArrows.ext₀ (OrderedElements.Fibre.ext rfl),
      nerve_hom_ext_of_isThin fun _ => ComposableArrows.ext₀
        (Prod.ext rfl (OrderedElements.Fibre.ext (funext fun i => i.elim0)))⟩
  have key : (OrderedElements.fibreIso A (level.{0} k)).hom ≫
      lift P (OrderedElements.pushMap A (lastHom.{0} k)) =
      nerveMap (splitFunctor k) ≫ (nerveProdIso _ _).hom ≫
        ((OrderedElements.fibreIso (orderedBarFunctor MaxNat) (level.{0} k)).hom ⊗ₘ
          (OrderedElements.fibreIso A (level.{0} 0)).hom) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · refine (cancel_mono (Subcomplex.ι _)).1 ?_
      simp only [Category.assoc, lift_fst]
      rfl
    · simp only [Category.assoc, lift_snd, OrderedElements.pushMap, Iso.hom_inv_id_assoc]
      rfl
  have h3 : IsIso ((OrderedElements.fibreIso A (level.{0} k)).hom ≫
      lift P (OrderedElements.pushMap A (lastHom.{0} k))) :=
    key ▸ @IsIso.comp_isIso _ _ _ _ _ _ _ h1 (@IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance
      ((tensorIso (OrderedElements.fibreIso (orderedBarFunctor MaxNat) (level.{0} k))
        (OrderedElements.fibreIso A (level.{0} 0))).isIso_hom))
  have hP : IsIso (lift P (OrderedElements.pushMap A (lastHom.{0} k))) :=
    IsIso.of_isIso_comp_left (OrderedElements.fibreIso A (level.{0} k)).hom _
  exact @isEquivalence_of_isIso _ _ _ hP
    (@quasicategory_fibre _ _ _ isCoCartesianFibration_proj.1 _)

end LaxAddMax

end InfinityCat
