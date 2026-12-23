import Canon.Bridge.Proofs.InfinityCat.PathObjectLocalization
import Canon.Lemmas.InfinityCat.CatTransfer.WeakEquivalence
import Canon.Lemmas.InfinityCat.CoherentCore
import Canon.Lemmas.InfinityCat.CoreKanComplex

/-!
# The core of a coherent nerve and the nerve of equivalences

Let `C` be a simplicial category with powers by simplices whose mapping objects are Kan complexes.
If the projections of the powers are invertible in the coherent nerve, then the nerve of the
category of the morphisms that are invertible there is weakly equivalent to its core.

## Main results

* `CoherentNerve.exists_isWeakEquivalence_core`
-/

universe v u

open CategoryTheory Simplicial MonoidalCategory SimplicialCategory Opposite SSet InfinityCat
open HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] [∀ X Y : C, KanComplex (sHom X Y)]

/-- The coherent nerve of the invertible morphisms is a Kan complex. -/
instance kanComplex_simplicialNerve_equivalences :
    KanComplex (SimplicialNerve (equivalences C).Obj) := by
  have := kanComplex_core_of_innerHorns (SimplicialNerve C)
  exact isFibrant_of_fibration (equivalencesToCore C)

variable (P : Powers C) (hP : ∀ Y m t, IsInvertibleEdge (nerveEdge (P.proj Y m t)))

include hP in
/-- The evaluation of a power is a simplex of invertible morphisms. -/
theorem ev_mem (Y : C) (m : SimplexCategory) :
    P.ev Y m ∈ ((equivalences C).hom (P.pow Y m) Y).obj (op m) := by
  intro v
  have hv : v = SimplexCategory.const ⦋0⦌ m (v.toOrderHom 0) :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i =>
      congrArg v.toOrderHom (Subsingleton.elim (α := Fin 1) i 0)))
  rw [hv]
  exact hP Y m _

include hP in
/-- The map into a power given by a simplex of invertible morphisms is invertible. -/
theorem lift_mem {X Y : C} {m : SimplexCategory} {x : (sHom X Y).obj (op m)}
    (hx : x ∈ ((equivalences C).hom X Y).obj (op m)) : IsInvertibleEdge (nerveEdge (P.lift x)) := by
  refine isInvertibleEdge_nerveEdge_of_comp (hP Y m 0) ?_
  rw [P.lift_proj]
  exact hx _

omit P in
/-- The composite of a morphism with a simplex, in the subcategory. -/
theorem sComp_constSimplex_val {X Y Z : (equivalences C).Obj} (f : X ⟶ Y) {d : SimplexCategoryᵒᵖ}
    (x : (sHom Y Z).obj d) :
    (show ((equivalences C).hom X Z : SSet.{v}).obj d from sComp (constSimplex f d) x).1 =
      sComp (constSimplex f.1 d)
        (show ((equivalences C).hom Y Z : SSet.{v}).obj d from x).1 :=
  congrArg (fun k => sComp ((sHom ((equivalences C).obj X) ((equivalences C).obj Y)).map
    (d.unop.const ⦋0⦌ 0).op k) _) (congrArg Subtype.val ((SSet.unitHomEquiv
      ((equivalences C).hom X Y : SSet.{v})).apply_symm_apply ⟨homEquiv' _ _ f.1, f.2⟩))

/-- The powers, in the subcategory of invertible morphisms. -/
def equivalencesPowers : Powers (equivalences C).Obj where
  pow Y m := P.pow (show C from Y) m
  ev Y m := ⟨P.ev (show C from Y) m, ev_mem P hP _ _⟩
  bijective X Y m := by
    refine ⟨fun f g h => Subtype.ext (P.hom_ext ?_), fun ⟨x, hx⟩ =>
      ⟨⟨P.lift x, (mem_equivalences_hom_iff _).2 (lift_mem P hP hx)⟩, Subtype.ext ?_⟩⟩
    · exact (sComp_constSimplex_val f _).symm.trans
        ((congrArg Subtype.val h).trans (sComp_constSimplex_val g _))
    · exact (sComp_constSimplex_val _ _).trans (P.lift_ev x)

include hP in
/-- **The nerve of equivalences is the core of the coherent nerve.** -/
theorem exists_isWeakEquivalence_core :
    ∃ w : nerve (equivalences C).Obj ⟶ (InfinityCat.core (SimplicialNerve C) : SSet.{max u v}),
      HigherCat.IsWeakEquivalence w ∧
        w ≫ (InfinityCat.core (SimplicialNerve C)).ι =
          nerveMap (underlying (equivalences C).inclusion) ≫ ofNerve C := by
  refine ⟨ofNerve _ ≫ equivalencesToCore C, ?_, ?_⟩
  · refine HigherCat.IsWeakEquivalence.comp ?_ (HigherCat.isWeakEquivalence_of_isIso _)
    exact CatTransfer.isWeakEquivalence_of_isLocalization (isLocalization_ofNerve_of_powers
      (equivalencesPowers P hP) ⊤ (fun _ _ _ => trivial)
        fun _ _ _ _ => Straightening.isInvertibleEdge_of_kan _)
  · exact (Category.assoc _ _ _).trans
      (ofNerve_comp_mapOfEnriched (G := (equivalences C).inclusion))

end CoherentNerve

end
