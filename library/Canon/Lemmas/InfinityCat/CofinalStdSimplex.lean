import Canon.Lemmas.InfinityCat.CofinalAdjoint
import Canon.Lemmas.InfinityCat.CofinalFinal
import Canon.Lemmas.InfinityCat.CofinalIso
import Mathlib.AlgebraicTopology.SimplicialSet.Op
import Mathlib.CategoryTheory.Category.GaloisConnection

/-!
# Cofinal maps of standard simplices

A map of standard simplices `Δ[m] ⟶ Δ[n]` is cofinal exactly when it sends the last vertex to
the last vertex; its opposite is cofinal exactly when it sends the first vertex to the first
vertex.

## Main results

* `InfinityCat.isCofinal_stdSimplex_map_iff`: the cofinal maps of standard simplices.
* `InfinityCat.isCofinal_opFunctor_map_stdSimplex_map_iff`: the maps of standard simplices
  whose opposite is cofinal.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

variable {m n : ℕ}

/-- The monotone map between the lifted finite linear orders given by a morphism of the simplex
category. -/
def simplexMap (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : ULift.{u} (Fin (m + 1))) : ULift.{u} (Fin (n + 1)) :=
  ULift.up (θ.toOrderHom x.down)

/-- The map `simplexMap θ` between the lifted finite linear orders is monotone. -/
lemma simplexMap_monotone (θ : ⦋m⦌ ⟶ ⦋n⦌) : Monotone (simplexMap.{u} θ) :=
  fun _ _ h => θ.toOrderHom.monotone h

/-- Under the identification of the standard simplices with nerves of finite linear orders, the
map of standard simplices given by a morphism of the simplex category is the nerve of the
corresponding monotone map. -/
lemma stdSimplex_map_comp_isoNerve (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    stdSimplex.map θ ≫ (stdSimplex.isoNerve.{u} n).hom =
      (stdSimplex.isoNerve.{u} m).hom ≫ nerveMap (simplexMap_monotone.{u} θ).functor :=
  nerve_hom_ext fun _ => ComposableArrows.ext₀ rfl

/-- A map of standard simplices is cofinal exactly when the nerve of the corresponding monotone
map is. -/
theorem isCofinal_stdSimplex_map_iff_nerveMap (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    IsCofinal (stdSimplex.map θ : (Δ[m] : SSet.{u}) ⟶ Δ[n]) ↔
      IsCofinal (nerveMap (simplexMap_monotone.{u} θ).functor) := by
  rw [← isCofinal_comp_iso_iff _ (stdSimplex.isoNerve.{u} n), stdSimplex_map_comp_isoNerve,
    isCofinal_iso_comp_iff]

/-- A cofinal map of standard simplices is cofinal in the sense of order theory: every vertex
of the target lies below the image of a vertex of the source. -/
theorem exists_le_of_isCofinal_stdSimplex_map (θ : ⦋m⦌ ⟶ ⦋n⦌)
    (h : IsCofinal (stdSimplex.map θ : (Δ[m] : SSet.{u}) ⟶ Δ[n])) (j : Fin (n + 1)) :
    ∃ i, j ≤ θ.toOrderHom i := by
  have hfin : (simplexMap_monotone.{u} θ).functor.Final :=
    final_of_isCofinal_nerveMap _ ((isCofinal_stdSimplex_map_iff_nerveMap θ).1 h)
  obtain ⟨a⟩ : Nonempty (StructuredArrow (ULift.up j) (simplexMap_monotone.{u} θ).functor) :=
    (hfin.out _).is_nonempty
  exact ⟨a.right.down, (leOfHom a.hom : ULift.up j ≤ simplexMap.{u} θ a.right)⟩

/-- A map of standard simplices is cofinal exactly when it sends the last vertex to the last
vertex. -/
theorem isCofinal_stdSimplex_map_iff (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    IsCofinal (stdSimplex.map θ : (Δ[m] : SSet.{u}) ⟶ Δ[n]) ↔
      θ.toOrderHom (Fin.last m) = Fin.last n := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := exists_le_of_isCofinal_stdSimplex_map θ h (Fin.last n)
    exact le_antisymm (Fin.le_last _) (hi.trans (θ.toOrderHom.monotone (Fin.le_last i)))
  · intro h
    rw [isCofinal_stdSimplex_map_iff_nerveMap]
    have hne : ∀ j : ULift.{u} (Fin (n + 1)),
        (Finset.univ.filter fun i : Fin (m + 1) => j.down ≤ θ.toOrderHom i).Nonempty :=
      fun j => ⟨Fin.last m, Finset.mem_filter.2 ⟨Finset.mem_univ _, h.ge.trans' (Fin.le_last _)⟩⟩
    let l : ULift.{u} (Fin (n + 1)) → ULift.{u} (Fin (m + 1)) := fun j =>
      ULift.up ((Finset.univ.filter fun i : Fin (m + 1) => j.down ≤ θ.toOrderHom i).min' (hne j))
    have gc : GaloisConnection l (simplexMap.{u} θ) := by
      intro j i
      constructor
      · intro hji
        have h1 := (Finset.mem_filter.1 (Finset.min'_mem _ (hne j))).2
        exact h1.trans (θ.toOrderHom.monotone hji)
      · intro hji
        exact Finset.min'_le _ i.down (Finset.mem_filter.2 ⟨Finset.mem_univ _, hji⟩)
    exact isCofinal_nerveMap_of_adjunction gc.adjunction

/-- The identification of the opposite of a standard simplex with the standard simplex carries
the opposite of a map of standard simplices to the map of the order-reversed morphism. -/
lemma opFunctor_map_stdSimplex_map_comp_opIso (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    opFunctor.map (stdSimplex.map θ) ≫ (stdSimplex.opIso.{u} ⦋n⦌).hom =
      (stdSimplex.opIso.{u} ⦋m⦌).hom ≫ stdSimplex.map (SimplexCategory.rev.map θ) := by
  apply NatTrans.ext
  funext d
  refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  induction d using Opposite.rec with | _ d =>
  induction d using SimplexCategory.rec with | _ d =>
  refine stdSimplex.ext _ _ fun i ↦ ?_
  simp only [NatTrans.comp_app, CategoryTheory.comp_apply]
  rw [stdSimplex.opIso_hom_app_hom_apply, stdSimplex.opIso_hom_app_hom_apply]
  rw [stdSimplex.opObjEquiv_apply]
  change (θ.toOrderHom (opObjEquiv x i.rev)).rev =
    (SimplexCategory.rev.map θ).toOrderHom ((opObjEquiv x i.rev).rev)
  rw [SimplexCategory.rev_map_apply, Fin.rev_rev]

/-- The opposite of a map of standard simplices is cofinal exactly when the map sends the
first vertex to the first vertex. -/
theorem isCofinal_opFunctor_map_stdSimplex_map_iff (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    IsCofinal (opFunctor.map (stdSimplex.map θ : (Δ[m] : SSet.{u}) ⟶ Δ[n])) ↔
      θ.toOrderHom 0 = 0 := by
  rw [← isCofinal_comp_iso_iff _ (stdSimplex.opIso.{u} ⦋n⦌),
    opFunctor_map_stdSimplex_map_comp_opIso, isCofinal_iso_comp_iff,
    isCofinal_stdSimplex_map_iff, SimplexCategory.rev_map_apply, Fin.rev_last, Fin.rev_eq_iff,
    Fin.rev_last]

end InfinityCat
