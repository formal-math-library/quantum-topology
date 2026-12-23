import Canon.Lemmas.InfinityCat.HochschildTrace.Trivial
import Canon.Lemmas.InfinityCat.KanExtension.InitialCone
import Canon.Lemmas.InfinityCat.TrivialDelta

/-!
# The trace of the unit

The unit of a symmetric monoidal infinity-category is its own trace.  As an associative algebra it
is a section over pointed finite sets, all of whose edges are coCartesian, restricted to ordered
sets.  So all edges of the bar construction and its cone are coCartesian, and `[0]` is an initial
object of the simplicial index category.

## Main results

* `InfinityCat.isHochschildTrace_of_isCoCartesianEdge`
-/

universe u

open CategoryTheory SSet Simplicial Opposite FurtherTheory

namespace InfinityCat

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}}

/-- **The trace of the unit is the unit.** -/
theorem isHochschildTrace_of_isCoCartesianEdge (hq : IsSymmetricMonoidal q) {σ : NFin.{u} ⟶ V}
    (hσ : σ ≫ q = 𝟙 _) (h : ∀ e, IsCoCartesianEdge q (σ.app (op ⦋1⦌) e)) :
    IsHochschildTrace q (AssociativeCut.forgetMap ≫ σ) (nerveMap TrivialTrace.cone ≫ σ) := by
  have := hq.isCoCartesianFibration.1
  have hc : ∀ {Y : SSet.{u}} (f : Y ⟶ NFin.{u}), (f ≫ σ) ≫ q = f := fun f ↦ by
    rw [Category.assoc, hσ, Category.comp_id]
  obtain ⟨-, -, ⟨k, hk, hk₀, hk₁, -⟩, ⟨γ, hγ, hγ'⟩, -⟩ := TrivialTrace.isHochschildTrace_cone.{u}
  refine ⟨hq, ⟨hc _, fun e he ↦ ⟨?_, h _⟩⟩, ⟨k ≫ σ, ?_, ?_, ?_, fun x ↦ h _⟩,
    ⟨γ, (hc _).trans ((Category.comp_id _).symm.trans hγ), hγ'⟩, ?_⟩
  · exact (congrArg NFin.IsInertEdge
      (ConcreteCategory.congr_hom (NatTrans.congr_app (hc AssociativeCut.forgetMap) _) e)).mpr he.1
  · exact (hc _).trans ((Category.comp_id _).symm.trans hk)
  · exact congrArg (· ≫ σ) hk₀
  · exact congrArg (· ≫ σ) hk₁
  · have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
    exact NerveCone.isColimitOver_of_isInitial (v := op (DeltaN.of fun _ ↦ ⦋0⦌))
      (Limits.initialOpOfTerminal (Limits.IsTerminal.ofUniqueHom
        (fun X k ↦ SimplexCategory.isTerminalZero.from (X.shape k))
        fun _ _ ↦ DeltaN.hom_zero_ext _ _)) fun _ ↦ h _

end InfinityCat
