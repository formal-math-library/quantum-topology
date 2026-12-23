/-
Dual families and integral splittings are trace invariants of webs.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.TraceFoamSubdivision
import Canon.Lemmas.LinkPoly.FoamEvaluation.TraceFoamDegree
import Canon.Lemmas.LinkPoly.FoamEvaluation.TraceFoamMove
import Canon.Lemmas.LinkPoly.FoamEvaluation.WebToColumnsBridge

/-!
# Dual families along traces

Subdivisions and moves that respect levels come with foams both ways that carry the colourings,
so having dual families, or an integral splitting, is a trace invariant.

* `GlFoam.IsLevelMove.hasDualFamilies_iff`: a move keeps dual families.
* `GlFoam.isTraceInvariant_hasDualFamilies`, `GlFoam.isTraceInvariant_hasIntegralSplitting`: the
  invariance.
-/

namespace GlFoam

namespace IsLevelMove

variable {Γ Γ' : PlaneWeb} {σ : Fin Γ.numEdges ≃ Fin Γ'.numEdges} {f : ℝ × ℝ → ℝ × ℝ} {ε : ℝ}
  {N : ℕ}

/-- The colourings match with equal degrees. -/
theorem colouringDegree_comp (h : IsLevelMove Γ Γ' σ f ε)
    {γ : Fin Γ.numEdges → Finset (Fin N)} (hγ : Γ.IsColouring γ) :
    Γ'.colouringDegree (γ ∘ σ.symm) = Γ.colouringDegree γ := by
  have hs : (fun e => (γ ∘ σ.symm) (σ e)) = γ := funext fun e => congrArg γ (σ.symm_apply_apply e)
  rw [h.colouringDegree_eq ((h.isColouring_iff _).2 (hs.symm ▸ hγ)), hs]

/-- **A move keeps dual families.** -/
theorem hasDualFamilies_iff (h : IsLevelMove Γ Γ' σ f ε) (N : ℕ) :
    HasDualFamilies N Γ ↔ HasDualFamilies N Γ' :=
  h.carriesColourings.hasDualFamilies_iff h.symm.carriesColourings
    (fun γ _ => by ext1 e; simp) (fun γ _ => by ext1 e; simp)
    fun γ hγ => h.colouringDegree_comp hγ

/-- **A move keeps integral splittings.** -/
theorem hasIntegralSplitting_iff (h : IsLevelMove Γ Γ' σ f ε) (N : ℕ) :
    HasIntegralSplitting N Γ ↔ HasIntegralSplitting N Γ' :=
  h.carriesColourings.hasIntegralSplitting_iff h.symm.carriesColourings
    (fun γ _ => by ext1 e; simp) (fun γ _ => by ext1 e; simp)
    fun γ hγ => h.colouringDegree_comp hγ

end IsLevelMove

/-- **Having dual families is a trace invariant.** -/
theorem isTraceInvariant_hasDualFamilies (N : ℕ) :
    PlaneWeb.IsTraceInvariant fun Γ => HasDualFamilies N Γ :=
  ⟨fun h => h.hasDualFamilies_iff N, fun _ _ _ ht hh hth hne hcons hord =>
    IsLevelMove.hasDualFamilies_iff ⟨ht, hh, hth, hne, hcons, hord⟩ N⟩

/-- **Having an integral splitting is a trace invariant.** -/
theorem isTraceInvariant_hasIntegralSplitting (N : ℕ) :
    PlaneWeb.IsTraceInvariant fun Γ => HasIntegralSplitting N Γ :=
  ⟨fun h => h.hasIntegralSplitting_iff N, fun _ _ _ ht hh hth hne hcons hord =>
    IsLevelMove.hasIntegralSplitting_iff ⟨ht, hh, hth, hne, hcons, hord⟩ N⟩

end GlFoam
