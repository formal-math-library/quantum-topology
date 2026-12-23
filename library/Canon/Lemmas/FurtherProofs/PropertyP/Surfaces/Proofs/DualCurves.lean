/-
Closed surfaces of genus at least two have dual pairs of curves and maps to the circle.
-/
import Canon.Lemmas.Manifold.CircleClassRealisation
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.PairingClass
import Canon.Lemmas.StableMappingClass.Johnson.RelatorExponent

/-!
# Dual curves on a closed surface

The generators of the fundamental group of a closed surface are closed curves, and each has a map to
the circle of degree one along it and of degree zero along the others.

## Main results

* `FurtherProofs.PropertyP.hasDualCurves_of_two_le`
-/

noncomputable section

open Set Function Topology Bruschlinsky
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S]

open Surface.Johnson (expo) in
/-- **A closed surface of genus at least two has three closed curves** with dual maps to the circle.
-/
theorem hasDualCurves_of_two_le {n : ℕ} (hS : Surface.IsOfType S n 0 0) (hn : 2 ≤ n) :
    HasDualCurves (univ : Set S) 3 := by
  have := hS.pathConnectedSpace
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  obtain ⟨x⟩ := (inferInstance : Nonempty S)
  obtain ⟨E⟩ := nonempty_fundamentalGroup_mulEquiv hS x
  obtain ⟨s⟩ : Nonempty (Fin 3 ↪ Fin n ⊕ Fin n) := Embedding.nonempty_of_card_le (by simp; omega)
  let φ (i : Fin 3) : PresentedGroup {Surface.surfaceRelator n} →* Multiplicative ℤ :=
    QuotientGroup.lift _ (.mk' (fun w => .ofAdd (expo w (s i))) fun w w' => by
      rw [Surface.Johnson.expo_mul, Finsupp.add_apply, ofAdd_add])
      (Subgroup.normalClosure_le_normal (singleton_subset_iff.2 (congrArg Multiplicative.ofAdd (by
          rw [StableMappingClass.expo_surfaceRelator, Finsupp.zero_apply]))))
  choose u hu hu' using fun i => Manifold.exists_contMDiff_circle_fundamentalGroupEquiv_eq
    (I := 𝓡 2) (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡 2) S)
    ((φ i).comp E.toMonoidHom)
  choose c hc hd using fun j => exists_hasDegree_loopDegree (E.symm (.of (s j)))
  refine ⟨fun i y => u i y, c, fun i => ⟨(hu i).continuous.continuousOn,
    fun y _ => Circle.norm_coe _, hc i⟩, fun i j => ?_⟩
  have h1 : loopDegree x (u i) (E.symm (.of (s j))) = φ i (.of (s j)) :=
    (hu' i _).trans (congrArg (φ i) (E.apply_symm_apply _))
  convert hd j (u i) using 1
  rw [h1]
  show _ = expo (.of (s j)) (s i)
  rw [Surface.Johnson.expo_of, Finsupp.single_apply]
  simp only [s.injective.eq_iff, eq_comm]

end FurtherProofs.PropertyP

end
