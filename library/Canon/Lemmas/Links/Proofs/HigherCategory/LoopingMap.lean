import Canon.Lemmas.HigherCat.GroupNerveArrows
import Canon.Lemmas.Links.Proofs.HigherCategory.StrictLoops
import Canon.Published.HigherCategory.LoopingMap

/-!
# Maps of strict loops and maps of loopings

A map `f : X ⟶ Y` of multi-simplicial spaces induces a map `Canon.MultiSimplicialSpace.loopsMap f c`
from the strict loops of `X` at an object `c` to those of `Y` at the image of `c`, and a map
`Published.HigherCategory.loopingMap f c` of the loopings, which are homotopy fibres. For
injectively fibrant spaces the strict loops are weakly equivalent to the looping, and the two maps
agree under these equivalences. The strict loops can be taken in several directions at once; they
agree with the iterated looping.

For a general space the strict loops are not the looping: in the simplicial space that is constant
at the nerve of a group `G` there is one strict loop, and the classes of loops are the elements
of `G`.

## Main results

* `Published.Links.LoopingMap.loopsMap_agrees`: the agreement for injectively fibrant spaces.
* `Published.Links.LoopingMap.loopsMap_agrees_iterated`: the same for loops in `k` directions.
* `Published.Links.LoopingMap.not_isWeakEquivalence_of_constNerve`: the strict loops of a constant
  simplicial space are not its looping.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat NUpleSimplicialSpace MonoidalCategory
  CartesianMonoidalCategory
open Canon.MultiSimplicialSpace (loops loopsMap)

namespace Published.Links.LoopingMap

open StrictLoops HigherCategory

variable {k n : ℕ}

/-- **Maps of strict loops in `k` directions.** Let `f : X ⟶ Y` be a map of injectively fibrant
(k+n)-uple simplicial spaces and `c` an object of `X`. The strict loops of `X` at `c` in the first
`k` directions and those of `Y` at the image of `c` are weakly equivalent to the `k`-fold iterated
loopings, and these equivalences carry `Canon.MultiSimplicialSpace.loopsMap f c` to the map of
iterated loopings induced by `f`. -/
theorem loopsMap_agrees_iterated {X Y : Canon.MultiSimplicialSpace.{u} (k + n)}
    (hX : Canon.IsInjectivelyFibrant X) (hY : Canon.IsInjectivelyFibrant Y) (f : X ⟶ Y)
    (c : X.Object) :
    (∀ j, IsWeakEquivalence ((toLooping X c).app j)) ∧
      (∀ j, IsWeakEquivalence
        ((toLooping Y (Canon.MultiSimplicialSpace.Object.map f c)).app j)) ∧
      loopsMap f c ≫ toLooping Y (Canon.MultiSimplicialSpace.Object.map f c) =
        toLooping X c ≫ iteratedLoopingMap k ((Bridge.castIndex (Nat.add_comm k n)).map f) rfl :=
  ⟨isWeakEquivalence_toLooping hX c, isWeakEquivalence_toLooping hY _,
    loopsMap_comp_toLooping f c⟩

/-- The map of iterated loopings is obtained by applying `Published.HigherCategory.loopingMap` again
and again: the map of `(k+1)`-fold loopings is the map of `k`-fold loopings of the map of
loopings. -/
theorem iteratedLoopingMap_succ {X Y : NUpleSimplicialSpace.{u} (n + (k + 1))} (f : X ⟶ Y)
    (x : X.Obj) : iteratedLoopingMap (k + 1) f (rfl : objMap f x = _) =
      iteratedLoopingMap k (loopingMap f x) (objMap_homSpaceMapOfEq_idHom f rfl) :=
  rfl

/-- **Maps of strict loops and maps of loopings.** Let `f : X ⟶ Y` be a map of injectively fibrant
(1+n)-uple simplicial spaces and `c` an object of `X`. The strict loops of `X` at `c` and those of
`Y` at the image of `c` are weakly equivalent to the loopings, and these equivalences carry the map
`Canon.MultiSimplicialSpace.loopsMap f c` to the map `Published.HigherCategory.loopingMap f c`. -/
theorem loopsMap_agrees {X Y : Canon.MultiSimplicialSpace.{u} (1 + n)}
    (hX : Canon.IsInjectivelyFibrant X) (hY : Canon.IsInjectivelyFibrant Y) (f : X ⟶ Y)
    (c : X.Object) :
    (∀ j, IsWeakEquivalence ((toLooping X c).app j)) ∧
      (∀ j, IsWeakEquivalence
        ((toLooping Y (Canon.MultiSimplicialSpace.Object.map f c)).app j)) ∧
      loopsMap f c ≫ toLooping Y (Canon.MultiSimplicialSpace.Object.map f c) =
        toLooping X c ≫ loopingMap ((Bridge.castIndex (Nat.add_comm 1 n)).map f) c :=
  loopsMap_agrees_iterated hX hY f c

/-! ### A constant simplicial space -/

/-- In a constant simplicial space there is one strict loop at an object. -/
theorem subsingleton_loops (K : SSet.{u}) (c : (NUpleSimplicialSpace.const (1 + 0) K).Obj)
    (j : (Fin 0 → SimplexCategory)ᵒᵖ) : Subsingleton
      (((loops (k := 1) (n := 0) (NUpleSimplicialSpace.const (1 + 0) K) c).obj j) _⦋0⦌) := by
  have key (σ : ((loops (k := 1) (n := 0) (NUpleSimplicialSpace.const (1 + 0) K) c).obj j) _⦋0⦌) :
      σ.1 = c := by
    obtain ⟨a, ha⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1
      (Canon.MultiSimplicialSpace.mem_loopsSubcomplex.1 σ.2 (zeroIndex (1 + 0))
        (fun _ ↦ SimplexCategory.const _ _ 0) ⟨0, 0, rfl⟩)
    obtain rfl : a = 𝟙 _ := Subsingleton.elim _ _
    exact ha.symm.trans (Functor.map_id_apply K _ c)
  exact ⟨fun σ τ ↦ Subtype.ext ((key σ).trans (key τ).symm)⟩

/-- In the simplicial space that is constant at the nerve of a group `G` the path components of the
looping correspond to the elements of `G`. -/
theorem nonempty_equiv_π₀_looping (G : Type u) [Group G]
    (x : (NUpleSimplicialSpace.const (0 + 1) (nerve (SingleObj G))).Obj)
    (j : (Fin 0 → SimplexCategory)ᵒᵖ) : Nonempty (SSet.π₀
      (((NUpleSimplicialSpace.const (0 + 1) (nerve (SingleObj G))).looping x).obj j) ≃ G) :=
  ⟨Equiv.ofBijective (GroupNerve.arrowClass
    ((lift ((NUpleSimplicialSpace.const (0 + 1) (nerve (SingleObj G))).objPoint x)
      ((NUpleSimplicialSpace.const (0 + 1) (nerve (SingleObj G))).objPoint x)).app j))
    (GroupNerve.arrowClass_bijective _)⟩

/-- In the simplicial space that is constant at the nerve of a nontrivial group, the strict loops
are not weakly equivalent to the looping. So the agreement of `loopsMap_agrees` does not hold for
all spaces. -/
theorem not_isWeakEquivalence_of_constNerve (G : Type u) [Group G] [Nontrivial G]
    (c : (NUpleSimplicialSpace.const (1 + 0) (nerve (SingleObj G))).Obj)
    (j : (Fin 0 → SimplexCategory)ᵒᵖ)
    (φ : (loops (k := 1) (n := 0) (NUpleSimplicialSpace.const (1 + 0) (nerve (SingleObj G)))
      c).obj j ⟶ ((NUpleSimplicialSpace.const (0 + 1) (nerve (SingleObj G))).looping c).obj j) :
    ¬ IsWeakEquivalence φ := by
  intro h
  obtain ⟨e⟩ := nonempty_equiv_π₀_looping G c j
  have := subsingleton_loops (nerve (SingleObj G)) c j
  obtain ⟨a, b, hab⟩ := exists_pair_ne G
  obtain ⟨u, hu⟩ := h.bijective_mapπ₀.surjective (e.symm a)
  obtain ⟨v, hv⟩ := h.bijective_mapπ₀.surjective (e.symm b)
  have huv : u = v := by
    induction u with | _ s => ?_
    induction v with | _ t => ?_
    rw [Subsingleton.elim s t]
  exact hab (e.symm.injective (hu.symm.trans ((congrArg _ huv).trans hv)))

end Published.Links.LoopingMap
