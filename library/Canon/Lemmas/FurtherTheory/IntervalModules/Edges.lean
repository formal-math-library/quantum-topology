import Canon.Lemmas.FurtherTheory.DefectTriples.IntervalValues
import Mathlib.AlgebraicTopology.SimplicialSet.StrictSegal

/-!
# The map of little intervals is determined by its edges

Every edge of the families of unions of intervals is that of a morphism, and a map to the nerve of
a category is determined by its values on edges.  So the comparison of unions of intervals with
algebra colours is the only map that sends the edge of a morphism to its operation.

## Main results

* `FurtherTheory.LittleIntervals.exists_eq_edge`.
* `FurtherTheory.LittleIntervals.eq_intervalModules`.
-/

universe w u

open CategoryTheory FactorizationHomology InfinityCat ChainFactorization Opposite
open Simplicial SSet

noncomputable section

namespace FurtherTheory

namespace LittleIntervals

/-- Two maps to the nerve of a category that agree on edges are equal. -/
theorem eq_of_edges {X : SSet.{u}} {D : Type u} [Category.{0} D] {f g : X ⟶ nerve D}
    (h : ∀ e : X _⦋1⦌, f.app (op ⦋1⦌) e = g.app (op ⦋1⦌) e) : f = g := by
  have key : ∀ (n : ℕ) (x : X _⦋n⦌), f.app (op ⦋n⦌) x = g.app (op ⦋n⦌) x := fun n x => by
    rcases n with _ | n
    · have h₀ := congrArg ((nerve D).δ 0) (h (X.σ 0 x))
      rw [← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply] at h₀
      have hx : X.δ 0 (X.σ 0 x) = x := SSet.δ_comp_σ_self_apply (i := 0) x
      rwa [hx] at h₀
    · refine (Nerve.strictSegal D).spineInjective (Path.ext' fun i => ?_)
      change (nerve D).map _ (f.app _ x) = (nerve D).map _ (g.app _ x)
      rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
      exact h _
  ext Δ x
  exact key Δ.unop.len x

/-- Every edge of the families of unions of intervals is the edge of a morphism. -/
theorem exists_eq_edge (e : (cubeFamilies.{w} 1 : SSet.{w}) _⦋1⦌) :
    ∃ (A B : RectFam.{w} 1) (F : A ⟶ B)
      (hm : (FrOp.ofNerve 1).app (op ⦋1⦌) (ComposableArrows.mk₁ F.1) ∈
        (cubeFamilies.{w} 1).obj (op ⦋1⦌)), e = ⟨_, hm⟩ := by
  have h := CoherentNerve.eq_ofOrderFunctor_mk₁ (RectFam.nerveIso.{w}.inv.app (op ⦋1⦌) e)
  let F := (CoherentNerve.underlying (RectFam.nerveIso.{w}.inv.app (op ⦋1⦌) e)).map
    (CoherentNerve.edgePath (⟨0⟩ : ULift (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2)))
  have h₁ : RectFam.nerveIso.hom.app (op ⦋1⦌) (RectFam.nerveIso.inv.app (op ⦋1⦌) e) = e :=
    ConcreteCategory.congr_hom (NatTrans.congr_app RectFam.nerveIso.inv_hom_id (op ⦋1⦌)) e
  have he : e = RectFam.nerveIso.hom.app (op ⦋1⦌)
      ((CoherentNerve.ofNerve (RectFam.{w} 1)).app (op ⦋1⦌) (ComposableArrows.mk₁ F)) :=
    h₁.symm.trans (congrArg (RectFam.nerveIso.{w}.hom.app (op ⦋1⦌)) h)
  have hv := RectFam.nerveMap_app_edge F
  refine ⟨_, _, F, hv ▸ (RectFam.nerveIso.hom.app (op ⦋1⦌) _).2, ?_⟩
  exact he.trans (Subtype.ext hv)

/-- **The comparison of unions of intervals with algebra colours is the only map that sends the
edge of a morphism to its operation.** -/
theorem eq_intervalModules {f : (cubeFamilies.{w} 1 : SSet.{w}) ⟶ nerve ModuleFamily.{w}}
    (hf : ∀ {A B : RectFam.{w} 1} (F : A ⟶ B)
      (hm : (FrOp.ofNerve 1).app (op ⦋1⦌) (ComposableArrows.mk₁ F.1) ∈
        (cubeFamilies.{w} 1).obj (op ⦋1⦌)),
      f.app (op ⦋1⦌) (⟨_, hm⟩ : (cubeFamilies.{w} 1 : SSet.{w}) _⦋1⦌) =
        (ComposableArrows.mk₁ (intervalModulesFunctor.1.map F) : (nerve ModuleFamily.{w}) _⦋1⦌)) :
    f = intervalModules :=
  eq_of_edges fun e => by
    obtain ⟨A, B, F, hm, rfl⟩ := exists_eq_edge e
    rw [hf, intervalModules_app_edge]

end LittleIntervals

end FurtherTheory
