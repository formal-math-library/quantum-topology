/-
Webs with integral splittings are dual webs.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.IntegralSplitting
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamPairing

/-!
# Dual webs from integral splittings

* `GlFoam.HasIntegralSplitting.isDualWeb`: a web with an integral splitting is a dual web, so the
  colour matrices of slab foams into it are maps of state spaces and renamings act on it.
-/

namespace GlFoam

variable {N : ℕ} {Γ : PlaneWeb}

/-- A web with an integral splitting is a dual web. -/
theorem HasIntegralSplitting.isDualWeb (h : HasIntegralSplitting N Γ) : IsDualWeb N Γ :=
  ⟨fun _ hγ => h.isFillable hγ, h.covectorsSeparate,
    fun _ hoff hint => h.mem_colourLattice hoff hint⟩

end GlFoam
