import Canon.Lemmas.InfinityCat.FullInclusionHom
import Canon.Lemmas.InfinityCat.Monadicity.MonadOfAdjunction
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.SectionClasses

/-!
# CoCartesian sections among the lifts of their base

The coCartesian sections over a vertex of the parameters are the lifts of their base that send
edges to coCartesian edges: a full part of the fibre of `Fun(K, E) ⟶ Fun(K, B)`.

## Main results

* `InfinityCat.sectionsAt.toFunctors`: the inclusion.
* `InfinityCat.sectionsAt.bijective_map_toFunctors`: it is fully faithful on homotopy categories.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat.sectionsAt

variable {K B E T : SSet.{u}} (q : E ⟶ B) (G : K ⊗ T ⟶ B) (t : T _⦋0⦌)

/-- The sections, among the lifts of their base. -/
def toFunctors : (sectionsAt q G t : SSet.{u}) ⟶
    (InfinityCat.fibre ((ihom K).map q) (homVertexEquiv K B (base G t)) : SSet.{u}) :=
  Subcomplex.lift (MonoidalClosed.curry (family q G t)) (range_le_fibre _ _ _ (by
    rw [← MonoidalClosed.curry_natural_right, family_comp, Monadicity.curry_fst_eq_const]))

/-- The lift of a section is its map of two variables. -/
theorem toFunctors_ι :
    toFunctors q G t ≫ (InfinityCat.fibre ((ihom K).map q) (homVertexEquiv K B (base G t))).ι =
      MonoidalClosed.curry (family q G t) :=
  Subcomplex.lift_ι _ _

variable {q G t}

/-- The value of a section is the map that its lift is. -/
theorem homVertexEquiv_symm_toFunctors (a : (sectionsAt q G t : SSet.{u}) _⦋0⦌) :
    (homVertexEquiv K E).symm ((toFunctors q G t).app _ a).1 = value q G t a :=
  Monadicity.homVertexEquiv_symm_curry_app (family q G t) a

instance : Mono (toFunctors q G t) := ⟨fun {Z} h h' e => hom_ext (by
  have e' := congrArg (fun r => MonoidalClosed.uncurry
    (r ≫ (InfinityCat.fibre ((ihom K).map q) (homVertexEquiv K B (base G t))).ι)) e
  simpa only [Category.assoc, toFunctors_ι, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_curry] using e')⟩

/-- A simplex of lifts whose vertices are sections is one of sections. -/
theorem mem_range_toFunctors {n : ℕ}
    (σ : (InfinityCat.fibre ((ihom K).map q) (homVertexEquiv K B (base G t)) : SSet.{u}) _⦋n⦌)
    (h : ∀ v : ⦋0⦌ ⟶ ⦋n⦌, (InfinityCat.fibre ((ihom K).map q)
      (homVertexEquiv K B (base G t)) : SSet.{u}).map v.op σ ∈
        Set.range ((toFunctors q G t).app (op ⦋0⦌))) :
    σ ∈ Set.range ((toFunctors q G t).app (op ⦋n⦌)) := by
  let F := InfinityCat.fibre ((ihom K).map q) (homVertexEquiv K B (base G t))
  let z : Δ[n] ⟶ (ihom K).obj E := SSet.yonedaEquiv.symm σ ≫ F.ι
  have hz : MonoidalClosed.uncurry z ≫ q = fst K Δ[n] ≫ base G t := by
    rw [← MonoidalClosed.uncurry_natural_right, Category.assoc, fibre_ι_comp, comp_const,
      ← Monadicity.curry_fst_eq_const, MonoidalClosed.uncurry_curry]
  obtain ⟨m, hm⟩ := exists_lift (MonoidalClosed.uncurry z) hz fun y e => by
    obtain ⟨v, rfl⟩ := stdSimplex.objEquiv.symm.surjective y
    obtain ⟨a, ha⟩ := h v
    have hv : z.app _ (stdSimplex.objEquiv.symm v) = ((toFunctors q G t).app _ a).1 := by
      rw [ha]
      rfl
    rw [← MonoidalClosed.curry_uncurry z] at hv
    rw [← Monadicity.homVertexEquiv_symm_curry_app, hv, homVertexEquiv_symm_toFunctors]
    exact isCoCartesianEdge_value a e
  have hσ : m ≫ toFunctors q G t = SSet.yonedaEquiv.symm σ := by
    rw [← cancel_mono F.ι, Category.assoc, toFunctors_ι, ← MonoidalClosed.curry_natural_left, hm]
    exact MonoidalClosed.curry_uncurry z
  exact ⟨SSet.yonedaEquiv m, (SSet.yonedaEquiv_comp m _).symm.trans
    ((congrArg SSet.yonedaEquiv hσ).trans (Equiv.apply_symm_apply _ _))⟩

/-- **Sections are fully faithful among lifts** of their base. -/
theorem bijective_map_toFunctors [Quasicategory (sectionsAt q G t : SSet.{u})]
    [Quasicategory (InfinityCat.fibre ((ihom K).map q) (homVertexEquiv K B (base G t)) : SSet.{u})]
    (a b : (sectionsAt q G t : SSet.{u}) _⦋0⦌) :
    Function.Bijective fun m : Truncated.HomotopyCategory.mk (V := (truncation 2).obj
        (sectionsAt q G t : SSet.{u})) a ⟶ Truncated.HomotopyCategory.mk b =>
      (Truncated.mapHomotopyCategory ((truncation 2).map (toFunctors q G t))).map m :=
  bijective_map_of_mono_of_full _ (fun _ σ h => mem_range_toFunctors σ h) a b

end InfinityCat.sectionsAt
