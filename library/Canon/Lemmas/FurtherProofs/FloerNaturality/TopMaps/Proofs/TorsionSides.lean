/-
The torsion generators of an admissible multi-diagram with lower and upper families.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.NearbyMaps.Proofs.TorsionCorners
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopMaps.Proofs.SideSetting

/-!
# Torsion generators as a setting for changes of circles

In an admissible multi-diagram with lower and upper families all torsion generators together are a
setting for the maps with a top generator in a corner.

## Main results

* `FurtherProofs.FloerNaturality.isSideSetting_torsionGenerators`.
-/

open Set HeegaardFloer Manifold3 FloerAnalysis FurtherTheory.FloerNaturality

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N} {m : Fin D.k} {f : Flavour} {T T' : Set (Fin N)}
  {i j l : Fin N}

/-- Torsion passes along triangles with a torsion corner between the first two families. -/
theorem mem_torsionGenerators_iff_lower (hk : D.k = 1) (m : Fin D.k) (hij : i ≠ j) (hjl : j ≠ l)
    (hil : i ≠ l) (hT : FurtherTheory.FloerNaturality.IsBlock D T) (hi : i ∈ T) (hj : j ∈ T)
    {y : D.Generator i j} {x : D.Generator j l} {v : D.Generator i l}
    (hy : y ∈ torsionGenerators D m i j) (ψ : D.TriClass y x v) :
    x ∈ torsionGenerators D m j l ↔ v ∈ torsionGenerators D m i l :=
  ((swapGenerator_mem_torsionGenerators_iff m hjl).symm.trans
    (mem_torsionGenerators_iff hk m hil.symm hij hjl.symm hT hi hj hy (rotateClass ψ)).symm).trans
      (swapGenerator_mem_torsionGenerators_iff m hil)

/-- **The torsion generators** of an admissible multi-diagram with lower and upper families. -/
theorem isSideSetting_torsionGenerators (hk : D.k = 1) (hadm : D.IsAdmissible)
    (hne : ∀ a ∈ T, ∀ b ∈ T', a ≠ b)
    (hT : ∀ a ∈ T, ∀ b ∈ T, AreEquivalentFamilies (D.w m) (D.curve a) (D.curve b))
    (hT' : ∀ a ∈ T', ∀ b ∈ T', AreEquivalentFamilies (D.w m) (D.curve a) (D.curve b)) :
    IsSideSetting D m f T T' (torsionGenerators D m) :=
  isSideSetting_of_isAdmissible hadm hT hk hne hT' (fun _ _ _ _ => subset_rfl)
    (fun _ _ _ _ hab => isClassClosed_torsionGenerators m hab)
    (fun a' ha' a ha b hb h _ hy _ _ ⟨ψ⟩ => mem_torsionGenerators_iff_lower hk m h (hne a ha b hb)
      (hne a' ha' b hb) (isSide_of_isAdmissible hadm hT).isBlock ha' ha hy ψ)
    fun a ha b hb b' hb' h _ hy _ _ ⟨ψ⟩ => mem_torsionGenerators_iff hk m (hne a ha b hb) h
      (hne a ha b' hb') (isSide_of_isAdmissible hadm hT').isBlock hb hb' hy ψ

end FurtherProofs.FloerNaturality
