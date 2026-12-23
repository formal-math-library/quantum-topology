/-
Maps to the circle next to a fibre, for the fibred row.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Fibred.Basic
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.DualCurve
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.MirrorContext

/-!
# Fibres, crossings and seams

Being fibred only depends on a map next to its fibre.  The conjugate of a crossing map is one.  The
fibre of a map with a collar is connected and has as many dual curves as the surface of the collar.

## Main results

* `FurtherProofs.InstantonKnot.IsFibredMap.congr`
* `FurtherProofs.PropertyP.IsCrossing.star`
* `FurtherProofs.PropertyP.IsCollar.isConnectedFibre`
-/

noncomputable section

open Set Filter Function Topology Complex
open scoped Manifold ContDiff ComplexConjugate

namespace FurtherProofs.PropertyP

open InstantonKnot

/-- The conjugate of a crossing map is a crossing map. -/
theorem IsCrossing.star {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    {g b : S → ℂ} (hg : IsCrossing g b) : IsCrossing (fun s => conj (g s)) b := by
  have h1 : ∀ z : ℂ, conj z = 1 ↔ z = 1 := fun z => (starRingEnd ℂ).injective.eq_iff' (map_one _)
  have h2 : ∀ z : ℂ, conj z = -1 ↔ z = -1 :=
    fun z => (starRingEnd ℂ).injective.eq_iff' (by rw [map_neg, map_one])
  obtain ⟨c, hc, θ, hθ, hθ1, hθ2⟩ := hg.exists_degree_one
  refine ⟨conjCLE.contDiff.contMDiff.comp hg.contMDiff, fun s => by rw [norm_conj, hg.norm_eq_one],
    fun s hs h0 => hg.mfderiv_ne_zero s (fun h => hs ((h1 _).2 h)) ?_, by simpa only [h1] using
      hg.isConnected, by simpa only [h2] using hg.exists_curve, ⟨fun t => c (-t), ?_, ?_⟩, by
      simpa only [h1] using hg.exists_handle⟩
  · refine ContinuousLinearMap.ext fun v => conjCLE.injective ((DFunLike.congr_fun
      (conjCLE.hasFDerivAt.hasMFDerivAt.comp s (hg.contMDiff.mdifferentiableAt
        (by simp)).hasMFDerivAt).mfderiv v).symm.trans ((DFunLike.congr_fun h0 v).trans ?_))
    exact (map_zero conjCLE).symm
  · exact ⟨hc.continuous.comp continuous_neg, fun t => by
      rw [neg_add, ← sub_eq_add_neg, hc.periodic.sub_eq], fun t => mem_univ _⟩
  · refine ⟨fun t => -θ (-t), (hθ.comp continuous_neg).neg, fun t => ?_, fun t => ?_⟩
    · have h3 := hθ1 (-(t + 1))
      rw [neg_add, neg_add_cancel_right] at h3
      simp only [neg_add, h3]
      ring
    · simp only [hθ2, ← exp_conj]
      simp only [map_mul, conj_ofReal, conj_I, map_ofNat]
      push_cast
      ring_nf

/-- The fibre of a map with a collar. -/
theorem IsCollar.isConnectedFibre {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [T2Space N] {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [CompactSpace S] [ConnectedSpace S] {A : N → ℂ}
    {J : S × ℝ → N} {ρ : ℝ} (hJ : IsCollar A J ρ) (hA : IsCircleMap A)
    (hS : HasDualCurves (univ : Set S) 3) : IsConnectedFibre A := by
  obtain ⟨e⟩ := hJ.nonempty_homeomorph
  refine ⟨hA, fun x hx h0 => ?_, isConnected_iff_connectedSpace.2
    (e.surjective.connectedSpace e.continuous), hS.of_homeomorph ((Homeomorph.Set.univ S).trans e)⟩
  obtain ⟨s, hs⟩ := hJ.exists_eq x (by rw [hx, arg_one, abs_zero]; exact hJ.pos)
  obtain ⟨v, hv⟩ := hJ.turnRate_eq_one hA.contMDiff s ⟨neg_lt_zero.2 hJ.pos, hJ.pos⟩
  rw [hx, arg_one] at hs
  rw [hs, turnRate_eq_im (hA.contMDiff.mdifferentiableAt (by simp)), complexRate, h0] at hv
  exact one_ne_zero (hv.symm.trans ((congrArg im (mul_zero (conj (A x)))).trans zero_im))

end FurtherProofs.PropertyP

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {E E' : N → ℂ}

/-- Being fibred only depends on the map next to its fibre. -/
theorem IsFibredMap.congr (h : IsFibredMap E') (hE : IsCircleMap E) (hE' : IsCircleMap E')
    (h1 : ∀ x, E' x = 1 → E x = 1) (h2 : ∀ x, E x = 1 → E' =ᶠ[𝓝 x] E) : IsFibredMap E := by
  obtain ⟨f, hf, he⟩ := hE.exists_eq_mul_exp hE' h1 h2
  obtain ⟨u, hu, hu1, hu2⟩ := h
  have h3 : (fun x => E x * exp ((f x + u x : ℝ) * I)) = fun x => E' x * exp (u x * I) :=
    funext fun x => by rw [he, mul_assoc, ← exp_add, ← add_mul, ofReal_add]
  refine ⟨fun x => f x + u x, hf.add hu, by rwa [h3], ?_⟩
  rw [h3]
  refine le_of_eq_of_le ?_ hu2
  rw [complexity, complexity, show {x | E' x = 1} = {x | E x = 1} from
    Subset.antisymm h1 fun x hx => (h2 x hx).self_of_nhds.trans hx]

end FurtherProofs.InstantonKnot

end
