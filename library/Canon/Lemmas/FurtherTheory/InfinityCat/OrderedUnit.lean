import Canon.InfinityCat.MonoidalFunctorModule
import Canon.Lemmas.InfinityCat.MonoidNerveEdges
import Canon.Lemmas.InfinityCat.OrderedMonoidBar
import Canon.Lemmas.InfinityCat.NerveEquivalent

/-!
# The unit of the monoidal category of an ordered monoid

The families of units are a monoidal functor from the point to the monoidal infinity-category of
an ordered monoid.  A coCartesian arrow out of such a family is the image of an arrow of the base,
and naturally equivalent maps into this infinity-category agree on objects.

## Main results

* `FurtherTheory.OrderedUnit.unit`, `isMonoidalFunctor_unit`
* `FurtherTheory.OrderedUnit.arrow_eq`
* `FurtherTheory.OrderedUnit.app_eq_of_areNaturallyEquivalent`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.MonoidBar

namespace FurtherTheory.OrderedUnit

variable (M : Type u) [Monoid M] [PartialOrder M] [MulLeftMono M] [MulRightMono M]

/-- The functor of the families of units. -/
def unitFunctor : (DeltaN.{u} 1)ᵒᵖ ⥤ OrderedElements (orderedBarFunctor M) where
  obj X := ⟨X, fun _ => 1⟩
  map g := ⟨g, le_of_eq (funext fun _ => segProd_one _ _)⟩
  map_id _ := Subtype.ext rfl
  map_comp _ _ := Subtype.ext rfl

/-- The unit: the families of units, as a section over the base. -/
def unit : NDelta.{u} 1 ⟶ nerve (OrderedElements (orderedBarFunctor M)) :=
  nerveMap (unitFunctor M)

/-- The unit is a monoidal functor from the point. -/
theorem isMonoidalFunctor_unit : IsMonoidalFunctor (𝟙 _) (orderedBarProj M) (unit M) := by
  refine ⟨rfl, fun e _ => ?_⟩
  obtain ⟨x, y, g, rfl⟩ := ComposableArrows.mk₁_surjective e
  exact (congrArg (IsCoCartesianEdge (orderedBarProj M))
    (nerveMap_app_mk₁ (unitFunctor M) g)).mpr
      ((OrderedElements.isCoCartesianEdge_iff _ _).2 (funext fun _ => segProd_one _ _))

variable {M}

/-- A coCartesian arrow out of a family of units is the image of its arrow of the base. -/
theorem arrow_eq {v : ((ihom (Δ[1] : SSet.{u})).obj
      (nerve (OrderedElements (orderedBarFunctor M)))) _⦋0⦌}
    (hv : IsCoCartesianEdge (orderedBarProj M) (ihomEdge v)) {t : (NDelta.{u} 1) _⦋0⦌}
    (h : (arrowEnd _ 0).app _ v = (unit M).app _ t) :
    v = ((ihom (Δ[1] : SSet.{u})).map (unit M)).app _
      (((ihom (Δ[1] : SSet.{u})).map (orderedBarProj M)).app _ v) := by
  refine ihomEdge_injective (Eq.trans ?_ (Eq.trans (congrArg ((unit M).app _)
    (ihomEdge_map_app (orderedBarProj M) v).symm) (ihomEdge_map_app (unit M) _).symm))
  obtain ⟨⟨b, a⟩, ⟨b', a'⟩, g, hg⟩ := ComposableArrows.mk₁_surjective (ihomEdge v)
  obtain ⟨c, rfl⟩ := nerveEquiv.symm.surjective t
  have hs : (⟨b, a⟩ : OrderedElements (orderedBarFunctor M)) = (unitFunctor M).obj c := by
    refine (congrArg nerveEquiv ((congrArg ((nerve _).δ 1) hg).symm.trans
      ((ihomEdge_δ_one_eq v).trans h))).trans ?_
    exact congrArg nerveEquiv (nerveMap_app_mk₀ (unitFunctor M) c)
  obtain ⟨rfl, ha⟩ : b = c ∧ HEq a (fun _ : Fin (c.unop.shape 0).len => (1 : M)) := by
    injection hs with h₁ h₂
    exact ⟨h₁, h₂⟩
  obtain rfl := eq_of_heq ha
  rw [hg] at hv ⊢
  have h' := (OrderedElements.isCoCartesianEdge_iff _ g).1 hv
  obtain rfl : a' = fun _ => 1 := h'.symm.trans (funext fun _ => segProd_one _ _)
  exact ((congrArg ((unit M).app _) (nerveMap_app_mk₁ (OrderedElements.π _) g)).trans
    (nerveMap_app_mk₁ (unitFunctor M) g.1)).symm.trans rfl

/-- Naturally equivalent maps into the infinity-category of an ordered monoid agree on objects. -/
theorem app_eq_of_areNaturallyEquivalent {K : SSet.{u}}
    {f g : K ⟶ nerve (OrderedElements (orderedBarFunctor M))} (h : AreNaturallyEquivalent f g)
    (k : K _⦋0⦌) : f.app _ k = g.app _ k := by
  obtain ⟨H, rfl, rfl, hH⟩ := h
  refine (δ_one_component H k).symm.trans (Eq.trans ?_ (δ_zero_component H k))
  obtain ⟨⟨X, a⟩, ⟨Y, b⟩, φ, hφ⟩ := ComposableArrows.mk₁_surjective
    (SSet.yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ H))
  have hiso : IsIso φ := isIso_of_isInvertibleEdge_edgeMk φ
    (isInvertibleEdge_of_edge_eq
      (f := Edge.mk' (SSet.yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ H)))
      (f' := nerve.edgeMk φ) (hφ.trans rfl) (hH k))
  have hval : IsIso φ.1 := Functor.map_isIso (OrderedElements.π (orderedBarFunctor M)) φ
  have h0 : IsIso (φ.1.unop 0) :=
    ⟨(inv φ.1).unop 0, congrFun (congrArg Quiver.Hom.unop (IsIso.inv_hom_id φ.1)) 0,
      congrFun (congrArg Quiver.Hom.unop (IsIso.hom_inv_id φ.1)) 0⟩
  obtain ⟨⟨I⟩⟩ := X
  obtain ⟨⟨J⟩⟩ := Y
  obtain rfl : I = J := funext fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact SimplexCategory.ext (le_antisymm (SimplexCategory.len_le_of_epi (φ.1.unop 0))
      (SimplexCategory.len_le_of_mono (φ.1.unop 0)))
  have hid : ∀ {ψ : (op ⟨I⟩ : (DeltaN.{u} 1)ᵒᵖ) ⟶ op ⟨I⟩}, IsIso ψ → ψ = 𝟙 _ := fun {ψ} hψ =>
    Quiver.Hom.unop_inj (funext fun i => by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      have : IsIso (ψ.unop 0) :=
        ⟨(inv ψ).unop 0, congrFun (congrArg Quiver.Hom.unop (IsIso.inv_hom_id ψ)) 0,
          congrFun (congrArg Quiver.Hom.unop (IsIso.hom_inv_id ψ)) 0⟩
      exact SimplexCategory.eq_id_of_isIso (ψ.unop 0))
  have h₁ : (orderedBarFunctor M).map (𝟙 _) a ≤ b := hid hval ▸ φ.2
  have h₂ : (orderedBarFunctor M).map (𝟙 _) b ≤ a :=
    hid (Functor.map_isIso (OrderedElements.π (orderedBarFunctor M)) (inv φ)) ▸ (inv φ).2
  rw [CategoryTheory.Functor.map_id] at h₁ h₂
  obtain rfl : a = b := le_antisymm h₁ h₂
  rw [hφ]
  exact ComposableArrows.ext₀ rfl

end FurtherTheory.OrderedUnit
