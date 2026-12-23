/-
Level data fitted to coloured webs, and the transfer weights they give.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.OpenWeight
import Canon.Lemmas.LinkPoly.FoamEvaluation.PlaneCrossings

/-!
# Data fitted to coloured webs

References fit the arcs of every coloured slab foam over a web once they join the splits of the
coloured web bijectively to its merges, pair by pair of pigments.  So the transfer weight of a
slab foam is given by data that depend on the coloured webs alone.

* `GlFoam.LevelData.Fits`: the condition on a coloured web.
* `GlFoam.SlabFoam.transferWeight_mul_levelGauge_of_fits`: the transfer weight.
-/

namespace GlFoam

variable {N : ℕ}

/-- The references join, for every pair of pigments, the splits of positive sense to the merges
of that sense, and the integers have the parity of the circles. -/
structure LevelData.Fits (L : LevelData N) {Γ : PlaneWeb}
    (γ : Fin Γ.numEdges → Finset (Fin N)) : Prop where
  refs : ∀ i j, i < j →
    IsLevelReference (L.refs i j) (Γ.upCrossings γ i j) (Γ.downCrossings γ i j)
  parity : L.HasParity γ

namespace SlabFoam

variable {Γ Γ' : PlaneWeb} {L₀ L₁ : LevelData N}

/-- Fitted data fit the arcs of every coloured slab foam between the webs. -/
theorem fitsReferences_of_fits (W : SlabFoam Γ Γ') (y : Colouring N W.toFoam)
    (h₀ : L₀.Fits (W.bottomPigments y)) (h₁ : L₁.Fits (W.topPigments y)) :
    y.FitsReferences L₀ L₁ := by
  refine ⟨fun i j hij => ?_, fun i j hij => ?_⟩
  · obtain ⟨e₀, e₁⟩ := W.startsAt_endsAt_bottom y (i := i) (j := j)
    rw [e₀, e₁]
    exact h₀.refs i j hij
  · obtain ⟨e₀, e₁⟩ := W.endsAt_startsAt_top y (i := i) (j := j)
    rw [e₀, e₁]
    exact h₁.refs i j hij

/-- **Transfer weights from fitted data.** -/
theorem transferWeight_mul_levelGauge_of_fits (W : SlabFoam Γ Γ') (y : Colouring N W.toFoam)
    (hb : FoamBetween.IsFillable (W.bottomPigments y))
    (ht : FoamBetween.IsFillable (W.topPigments y))
    (h₀ : L₀.Fits (W.bottomPigments y)) (h₁ : L₁.Fits (W.topPigments y)) :
    transferWeight W y * levelGauge L₀ (W.bottomPigments y) =
      levelGauge L₁ (W.topPigments y) * y.openWeight L₀ L₁ :=
  transferWeight_mul_levelGauge W y hb ht (W.fitsReferences_of_fits y h₀ h₁) h₀.parity h₁.parity

end SlabFoam

end GlFoam
