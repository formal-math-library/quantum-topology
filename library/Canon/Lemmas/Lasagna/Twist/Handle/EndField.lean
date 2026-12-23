/-
The framing of a link scaled along the rays.
-/
import Canon.Lemmas.Lasagna.UnitBall.LinkField
import Canon.Lemmas.Lasagna.UnitBall.StraightenLocal

/-!
# The framing of a link along the rays

The framing of a link of the unit sphere, scaled along the rays through its points, extends
smoothly to a neighbourhood of these rays.  So it is the value at the ends of the framing of every
surface which crosses centred spheres along the link.

## Main results

* `Lasagna.SphereLink.exists_rayField`: the smooth field.
-/

open scoped Manifold ContDiff
open Set Metric

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- **The framing along the rays.** -/
theorem SphereLink.exists_rayField (K : SphereLink) :
    ∃ (O : Set E4) (u : E4 → E4), IsOpen O ∧ ContDiffOn ℝ ∞ u O ∧
      ∀ q ∈ K.carrier, ∀ t : ℝ, 0 < t → t • (q : E4) ∈ O ∧
        ∃ v ∈ K.framing, v.proj = q ∧ u (t • (q : E4)) = t • sphereVec v := by
  obtain ⟨U, P, V, hU, hKU, -, hVs, hPV, hPid⟩ := K.exists_linkField
  have hdir : ContDiffOn ℝ ∞ (fun y : E4 => ‖y‖⁻¹ • y) {0}ᶜ := fun y hy =>
    (((contDiffAt_norm ℝ hy).inv (norm_ne_zero_iff.2 hy)).smul contDiffAt_id).contDiffWithinAt
  refine ⟨{0}ᶜ ∩ (fun y => ‖y‖⁻¹ • y) ⁻¹' U, fun y => ‖y‖ • V (‖y‖⁻¹ • y),
    hdir.continuousOn.isOpen_inter_preimage isOpen_compl_singleton hU, fun y hy =>
      (contDiffAt_norm ℝ hy.1).contDiffWithinAt.smul
        ((hVs.comp (hdir.mono inter_subset_left) fun z hz => hz.2) y hy), fun q hq t ht => ?_⟩
  have hnorm : ‖t • (q : E4)‖ = t := by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg ht.le]
  have hdirq : ‖t • (q : E4)‖⁻¹ • t • (q : E4) = q := by rw [hnorm, inv_smul_smul₀ ht.ne']
  have hqU : (q : E4) ∈ U := hKU ⟨q, hq, rfl⟩
  refine ⟨⟨smul_ne_zero ht.ne' (norm_ne_zero_iff.1 (by simp : ‖(q : E4)‖ ≠ 0)),
    by show ‖t • (q : E4)‖⁻¹ • t • (q : E4) ∈ U; rwa [hdirq]⟩, ?_⟩
  obtain ⟨v, hv, hP, hV⟩ := hPV _ hqU
  obtain ⟨v₁, hv₁, hq₁⟩ := K.exists_mem_framing hq
  refine ⟨v, hv, Subtype.ext ?_, by
    simp only
    rw [hdirq, hnorm, hV]⟩
  rw [← hP]
  subst hq₁
  exact hPid v₁ hv₁

end Lasagna

end
