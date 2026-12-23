/-
Each wound circle carries the torsion parts over.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.RisenLifts
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.ThetaShiftExists
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.TorsionParts

/-!
# The steps of the induction

For many turns and a small sine the torsion generators of a winding with one index less go to risen
torsion generators, different parts to different parts (Ozsváth and Szabó, *Holomorphic disks and
three-manifold invariants: properties and applications*, Section 10).

## Main results

* `FloerTheory.TorsionNonvanishing.WindFrame.exists_steps`
-/

open scoped Manifold Topology Real
open Set Function Filter HeegaardFloer FloerAnalysis
open FloerTheory.AbsoluteGrading (IsTorsionAt)

noncomputable section

namespace FloerTheory.TorsionNonvanishing.WindFrame

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {d k : ℕ}

/-- **Each wound circle carries the torsion parts over.** -/
theorem exists_steps (F : WindFrame X d k) (hd : 0 < d) (A : Finset (Fin k)) (j : Fin k)
    (hj : j ∈ A) : F.CarriesParts hd (A.erase j) A := by
  have := F.isOfType.t2Space
  obtain ⟨N₀, hlifts⟩ := F.exists_risenLifts hd
  refine ⟨N₀ + 1, fun N hN δ' hδ' => ?_⟩
  obtain ⟨δ₁, hδ₁, hlifts⟩ := hlifts N (by omega)
  obtain ⟨δw, hδw, hwind⟩ := F.exists_isWinding (-(N : ℤ))
  set δ₂ := min δ' δw with hδ₂
  have hδ₂0 : 0 < δ₂ := lt_min hδ' hδw
  refine ⟨min δ₁ (δ₂ / 2), lt_min hδ₁ (half_pos hδ₂0), fun h hf hw => ?_⟩
  obtain ⟨ψ, hψ⟩ := hw.isSmallTranslate.exists_phase A
  obtain ⟨η, ⟨-, hflat⟩, hη⟩ := ((eventually_isThetaShift (δ := δ₂) (δ' := δ₂ / 2)
    (fun g hg => hwind g (hg.mono (min_le_right _ _))) (half_lt_self hδ₂0)
    (hf.mono (min_le_right _ _)) hj hψ).and
    (hlifts h (hf.mono (min_le_left _ _)) hw _ j hj ψ hψ)).exists
  have hw' := hwind _ (hflat.mono (min_le_right _ _))
  obtain ⟨f, hf'⟩ := hw.exists_liftMap hw' hd hj (by omega) (hη hw')
  exact ⟨_, hflat.mono (min_le_left _ _), hw', f, fun x hx => ⟨(hf' x hx).1, (hf' x hx).2.2⟩⟩

end FloerTheory.TorsionNonvanishing.WindFrame

end
