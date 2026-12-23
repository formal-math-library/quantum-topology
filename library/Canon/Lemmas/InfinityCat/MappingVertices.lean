import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.CategoryTheory.Monoidal.Closed.Basic

/-!
# Vertices of simplicial sets of maps and evaluation at a vertex

The vertices of the simplicial set of maps from `A` to `C` are the maps from `A` to `C`, and
restriction along a map into `A` acts on them by composition.  A vertex of `A` gives an
evaluation map from the simplicial set of maps to `C`.  For `A` the point, evaluation at its
vertex is an isomorphism, whose inverse sends a simplex to the map with that value.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- The vertex of the target of a map out of the unit simplicial set, seen as a map, is the
composite of the vertex of the source with the map. -/
theorem unitHomEquiv_symm_app {K L : SSet.{u}} (φ : K ⟶ L) (x : K _⦋0⦌) :
    (unitHomEquiv L).symm (φ.app _ x) = (unitHomEquiv K).symm x ≫ φ := by
  apply (unitHomEquiv L).injective
  rw [Equiv.apply_symm_apply]
  show φ.app _ x = φ.app _ ((unitHomEquiv K) ((unitHomEquiv K).symm x))
  rw [Equiv.apply_symm_apply]

/-- The vertices of the simplicial set of maps from `A` to `C` are the maps from `A` to `C`. -/
noncomputable def ihomVertexEquiv (A C : SSet.{u}) : ((ihom A).obj C) _⦋0⦌ ≃ (A ⟶ C) :=
  (unitHomEquiv _).symm.trans MonoidalClosed.curryHomEquiv'.symm

/-- Restriction along a map `f` from `B` to `A` sends the vertex of a map from `A` to `C` to the
vertex of its composite with `f`. -/
theorem ihomVertexEquiv_pre {A B : SSet.{u}} (f : B ⟶ A) (C : SSet.{u})
    (v : ((ihom A).obj C) _⦋0⦌) :
    ihomVertexEquiv B C (((MonoidalClosed.pre f).app C).app _ v) = f ≫ ihomVertexEquiv A C v := by
  show MonoidalClosed.uncurry' ((unitHomEquiv _).symm (((MonoidalClosed.pre f).app C).app _ v)) =
    f ≫ MonoidalClosed.uncurry' ((unitHomEquiv _).symm v)
  rw [unitHomEquiv_symm_app, MonoidalClosed.uncurry', MonoidalClosed.uncurry',
    MonoidalClosed.uncurry_pre_app, rightUnitor_inv_naturality_assoc]

/-- Evaluation at a vertex `a` of `A`: the map from the simplicial set of maps from `A` to `C`
to `C`. -/
noncomputable def evAt {A : SSet.{u}} (a : 𝟙_ SSet.{u} ⟶ A) (C : SSet.{u}) :
    (ihom A).obj C ⟶ C :=
  (λ_ _).inv ≫ a ▷ (ihom A).obj C ≫ (ihom.ev A).app C

/-- Evaluation at `a` sends the vertex of a map `f` from `A` to `C` to the value of `f` at
`a`. -/
theorem comp_evAt {A : SSet.{u}} (a : 𝟙_ SSet.{u} ⟶ A) (C : SSet.{u})
    (g : 𝟙_ SSet.{u} ⟶ (ihom A).obj C) : g ≫ evAt a C = a ≫ MonoidalClosed.uncurry' g := by
  rw [evAt, MonoidalClosed.uncurry', leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
    ← MonoidalClosed.uncurry_eq, rightUnitor_inv_naturality_assoc, unitors_inv_equal]

/-- Evaluation at `a` on vertices, in terms of the maps that the vertices stand for. -/
theorem evAt_app_zero {A : SSet.{u}} (a : 𝟙_ SSet.{u} ⟶ A) (C : SSet.{u})
    (v : ((ihom A).obj C) _⦋0⦌) :
    (evAt a C).app _ v = unitHomEquiv C (a ≫ ihomVertexEquiv A C v) := by
  rw [← (unitHomEquiv C).symm_apply_eq, unitHomEquiv_symm_app, comp_evAt]
  rfl

/-- The vertex of the point, as a map from the unit simplicial set. -/
noncomputable def unitToPoint : 𝟙_ SSet.{u} ⟶ Δ[0] :=
  stdSimplex.isTerminalObj₀.from _

/-- On the simplicial set of maps from the point to `C`, evaluation at the vertex of the point
is injective on vertices. -/
theorem evAt_unitToPoint_injective (C : SSet.{u}) :
    Function.Injective ((evAt unitToPoint.{u} C).app (op ⦋0⦌)) := by
  intro v w h
  rw [evAt_app_zero, evAt_app_zero] at h
  have hiso : IsIso unitToPoint.{u} :=
    Limits.isIso_of_isTerminal CartesianMonoidalCategory.isTerminalTensorUnit
      stdSimplex.isTerminalObj₀ _
  exact (ihomVertexEquiv Δ[0] C).injective
    ((cancel_epi unitToPoint.{u}).1 ((unitHomEquiv C).injective h))

/-- The map from `C` to the simplicial set of maps from the point to `C` that sends a simplex
to the map with that value. -/
noncomputable def constPoint (C : SSet.{u}) : C ⟶ (ihom Δ[0]).obj C :=
  MonoidalClosed.curry (snd _ _)

/-- The map with a given value, evaluated at the vertex of the point, gives the value back. -/
theorem constPoint_evAt (C : SSet.{u}) : constPoint C ≫ evAt unitToPoint.{u} C = 𝟙 C := by
  rw [evAt, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
    ← MonoidalClosed.uncurry_eq, constPoint, MonoidalClosed.uncurry_curry, whiskerRight_snd,
    ← leftUnitor_hom, Iso.inv_hom_id]

/-- A map from the point to `C` is the map with the value that it takes at the vertex of the
point. -/
theorem evAt_constPoint (C : SSet.{u}) :
    evAt unitToPoint.{u} C ≫ constPoint C = 𝟙 ((ihom Δ[0]).obj C) := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, constPoint, MonoidalClosed.uncurry_curry,
    whiskerLeft_snd, MonoidalClosed.uncurry_id_eq_ev, evAt]
  have key : snd Δ[0] ((ihom Δ[0]).obj C) ≫ (λ_ _).inv ≫ unitToPoint.{u} ▷ (ihom Δ[0]).obj C =
      𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · rw [Category.assoc, Category.assoc, whiskerRight_snd, ← leftUnitor_hom, Iso.inv_hom_id,
        Category.comp_id, Category.id_comp]
  rw [← Category.assoc, ← Category.assoc, Category.assoc (snd _ _), key, Category.id_comp]

end InfinityCat
