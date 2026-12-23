import Canon.Lemmas.HigherCat.BarGammaInvertible
import Canon.Lemmas.HigherCat.EdgeImage
import Canon.Lemmas.HigherCat.InvertibleGammaLine

/-!
# Morphisms of the delooping of a commutative monoid

The bar construction of a commutative monoid `M` is a symmetric monoidal category with one object
whose endomorphisms are the elements of `M`.

## Main definitions

* `FurtherTheory.deloop M`: this category, as a `Γ`-object.
* `FurtherTheory.barArrow a`: the arrow labelled by the element `a`.
* `FurtherTheory.barLabel x a`: its class in the homotopy category.

## Main results

* `FurtherTheory.barLabel_injective`: elements are determined by their morphisms.
* `FurtherTheory.map_barLabel`: the functor of a homomorphism applies it to the labels.
* `FurtherTheory.isIso_barLabel`: morphisms labelled by the elements of a group are invertible.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

noncomputable section

namespace FurtherTheory

/-- The symmetric monoidal category with one object whose endomorphisms are the elements of `M`. -/
abbrev deloop (M : Type) [AddCommMonoid M] : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 1) :=
  (barGamma (0 + 1)).obj (AddCommMonCat.of M)

/-- The index of arrows. -/
theorem consFunctor_one : (consFunctor 0).obj (⦋1⦌, zeroIndex 0) = fun _ => ⦋1⦌ := by
  funext i
  fin_cases i
  rfl

section

variable {M M' : Type} [AddCommMonoid M] [AddCommMonoid M']

/-- The levels of the delooping are those of a Segal space. -/
theorem isSegalSpace_deloop : IsSegalSpace ((deloop M).obj (1 : ℕ)).zeroSlice := by
  rw [← slice_first_eq_zeroSlice]
  exact ((isSymmetricMonoidal_barGamma M).1 (1 : ℕ)).1 0 _

/-- There is one object. -/
instance : Subsingleton ((deloop M).obj (1 : ℕ)).Obj :=
  barGamma.subsingleton_obj (A := M) 1 (K := zeroIndex (0 + 1)) (i := 0) rfl

/-- There is one object in the simplicial space of arrows. -/
instance : Subsingleton ((((deloop M).obj (1 : ℕ)).zeroSlice _⦋0⦌) _⦋0⦌) :=
  barGamma.subsingleton_obj (A := M) 1 (i := 0) rfl

/-- The arrow labelled by `a`. -/
def barArrow (a : M) : (((deloop M).obj (1 : ℕ)).zeroSlice _⦋1⦌) _⦋0⦌ :=
  fun _ => (boxSubmonoid.eval_corner_bijective (A := M) consFunctor_one).surjective a |>.choose

/-- The label of that arrow. -/
theorem eval_barArrow (a : M) (i : Fin 1) :
    boxSubmonoid.eval (GridVertex.low _) (GridVertex.high _) (barArrow a i) = a :=
  ((boxSubmonoid.eval_corner_bijective (A := M) consFunctor_one).surjective a).choose_spec

/-- Arrows with different labels are different. -/
theorem barArrow_injective : Function.Injective (barArrow (M := M)) := fun a b h =>
  (eval_barArrow a 0).symm.trans ((congrArg _ (congrFun h 0)).trans (eval_barArrow b 0))

/-- The map of a homomorphism sends the arrow labelled by `a` to the one labelled by its image. -/
theorem map_barArrow (φ : M →+ M') (a : M) :
    ((((barGamma (0 + 1)).map (AddCommMonCat.ofHom φ)).app (1 : ℕ)).app
      (op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)))).app (op ⦋0⦌) (barArrow a) = barArrow (φ a) :=
  funext fun i => (boxSubmonoid.eval_corner_bijective consFunctor_one).injective
    ((congrArg φ (eval_barArrow a i)).trans (eval_barArrow (φ a) i).symm)

/-- The morphism labelled by `a`. -/
def barLabel (x : ((deloop M).obj (1 : ℕ)).Obj) (a : M) : hoCat.mk x ⟶ hoCat.mk x :=
  hoCat.homOfEdge (barArrow a) (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- Morphisms with different labels are different. -/
theorem barLabel_injective (x : ((deloop M).obj (1 : ℕ)).Obj) :
    Function.Injective (barLabel x) := by
  intro a b h
  have h₁ := hoCat.π₀_mk_eq_of_homMk_eq isSegalSpace_deloop h
  have key : ∀ c : M, (hoPullback.fst _ _).app (op ⦋0⦌)
      (mapSpace.point ((deloop M).obj (1 : ℕ)).zeroSlice (barArrow c)
        (x := ((deloop M).obj (1 : ℕ)).objZero x) (y := ((deloop M).obj (1 : ℕ)).objZero x)
        (Subsingleton.elim _ _) (Subsingleton.elim _ _)) = barArrow c := fun c => by
    refine (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv
      (hoPullback.lift_fst _)).trans ?_)
    exact SSet.yonedaEquiv_const _
  exact barArrow_injective ((key a).symm.trans (Eq.trans (congrArg (π₀DiscreteEquiv _)
    (congrArg (SSet.mapπ₀ (hoPullback.fst _ _)) h₁)) (key b)))

/-- The functor of the map of a homomorphism applies it to the labels of the morphisms. -/
theorem map_barLabel (φ : M →+ M') (x : ((deloop M).obj (1 : ℕ)).Obj) (a : M) :
    (hoCat.map (((barGamma (0 + 1)).map (AddCommMonCat.ofHom φ)).app (1 : ℕ))).map
      (barLabel x a) = barLabel (objMap (((barGamma (0 + 1)).map (AddCommMonCat.ofHom φ)).app
        (1 : ℕ)) x) (φ a) := by
  obtain ⟨_, _, h⟩ := hoCat.exists_map_homOfEdge_eq
    (((barGamma (0 + 1)).map (AddCommMonCat.ofHom φ)).app (1 : ℕ)) (barArrow a)
    (Subsingleton.elim _ (((deloop M).obj (1 : ℕ)).objZero x))
    (Subsingleton.elim _ (((deloop M).obj (1 : ℕ)).objZero x))
  exact h.trans (hoCat.homOfEdge_congr _ (map_barArrow φ a) _ _ _ _)

end

/-- The morphisms labelled by the elements of a group are invertible. -/
instance isIso_barLabel {M : Type} [AddCommGroup M] (x : ((deloop M).obj (1 : ℕ)).Obj) (a : M) :
    IsIso (barLabel x a) := by
  let G : SimplexCategory ⥤ (Fin 1 → SimplexCategory) :=
    Prod.sectL SimplexCategory (zeroIndex 0) ⋙ consFunctor 0
  have hG : G = sliceFunctor (0 : Fin 1) (fun _ => ⦋1⦌) := by
    apply Functor.pi_ext
    intro i
    fin_cases i
    rfl
  have h := (isInvertible_barSet_comp_iff G 0 (fun _ => ⦋1⦌) hG
    (fun j hj => absurd (Subsingleton.elim j 0) hj)
    ((((Functor.whiskerLeft G.op (barGammaObjIso M 1).hom).app (op ⦋1⦌)).app (op ⦋0⦌))
      (barArrow a))).2 (AddGroup.isAddUnit _)
  exact (GammaLine.isIso_homOfEdge_iff isSegalSpace_deloop _ _ _).2
    (h.map (Functor.whiskerLeft G.op (barGammaObjIso M 1).inv))

end FurtherTheory
