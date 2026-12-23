import Canon.Lemmas.FoundationalLemmas.OmegaExamples.SingularWeakEquivalence

/-!
# Realizations of maps of singular complexes

A space `T` and the realization `|Sing T|` of its singular complex have the same path components
and homotopy groups, through the counit `|Sing T| → T`. So a continuous map `f` and the map
`|Sing f|` induce bijections on path components, and on the homotopy groups in each dimension and
at each base point, under the same conditions.

## Main results

* `FurtherNotions.bijective_onPathComponents_singular_iff`: path components.
* `FurtherNotions.bijective_onHomotopyGroup_singular_iff`: homotopy groups.
-/

open CategoryTheory DeltaGeneratedQuillen

namespace FurtherNotions

variable {S T : TopCat.{0}} (f : S ⟶ T)

/-- The counit `|Sing T| → T` is natural. -/
theorem counit_comp_singular :
    (sSetTopAdj.counit.app T).hom.comp (SSet.toTop.map (TopCat.toSSet.map f)).hom =
      f.hom.comp (sSetTopAdj.counit.app S).hom :=
  congrArg TopCat.Hom.hom (sSetTopAdj.counit.naturality f)

/-- A continuous map is bijective on path components exactly when the realization of its map of
singular complexes is. -/
theorem bijective_onPathComponents_singular_iff :
    Function.Bijective (SSet.toTop.map (TopCat.toSSet.map f)).hom.onPathComponents ↔
      Function.Bijective f.hom.onPathComponents := by
  have hS := (FoundationalLemmas.OmegaExamples.isWeakHomotopyEquiv_counit S).1
  have hT := (FoundationalLemmas.OmegaExamples.isWeakHomotopyEquiv_counit T).1
  have key : (sSetTopAdj.counit.app T).hom.onPathComponents ∘
        (SSet.toTop.map (TopCat.toSSet.map f)).hom.onPathComponents =
      f.hom.onPathComponents ∘ (sSetTopAdj.counit.app S).hom.onPathComponents :=
    funext fun a => Quotient.inductionOn a fun p =>
      congrArg ZerothHomotopy.mk (DFunLike.congr_fun (counit_comp_singular f) p)
  rw [← hT.of_comp_iff', key, hS.of_comp_iff]

/-- A continuous map is bijective on the `n`-th homotopy groups at the image of a point `p` of
`|Sing S|` exactly when the realization of its map of singular complexes is at `p`. -/
theorem bijective_onHomotopyGroup_singular_iff (n : ℕ) (p : SSet.toTop.obj (TopCat.toSSet.obj S)) :
    Function.Bijective
        ((SSet.toTop.map (TopCat.toSSet.map f)).hom.onHomotopyGroup (Fin n) p) ↔
      Function.Bijective (f.hom.onHomotopyGroup (Fin n) ((sSetTopAdj.counit.app S).hom p)) := by
  have hS := (FoundationalLemmas.OmegaExamples.isWeakHomotopyEquiv_counit S).2 n p
  have hT := (FoundationalLemmas.OmegaExamples.isWeakHomotopyEquiv_counit T).2 n
    ((SSet.toTop.map (TopCat.toSSet.map f)).hom p)
  have h : ∀ {g h : C(SSet.toTop.obj (TopCat.toSSet.obj S), T)}, g = h →
      (Function.Bijective (g.onHomotopyGroup (Fin n) p) ↔
        Function.Bijective (h.onHomotopyGroup (Fin n) p)) := by
    rintro g _ rfl
    rfl
  have h₁ : ((sSetTopAdj.counit.app T).hom.comp
      (SSet.toTop.map (TopCat.toSSet.map f)).hom).onHomotopyGroup (Fin n) p = _ :=
    piMap_comp_rfl _ _ p n
  have h₂ : (f.hom.comp (sSetTopAdj.counit.app S).hom).onHomotopyGroup (Fin n) p = _ :=
    piMap_comp_rfl _ _ p n
  have h₃ := h (counit_comp_singular f)
  rw [h₁, h₂] at h₃
  exact (hT.of_comp_iff' _).symm.trans (h₃.trans (Function.Bijective.of_comp_iff _ hS))

end FurtherNotions
