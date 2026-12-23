/-
Smooth curves and surfaces over the closed unit disc.
-/
import Canon.Khovanov.Mutation.Region
import Canon.Lemmas.Khovanov.MarkedRegion.TangentCone
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smooth curves and surfaces over the disc

The smooth curves in the closed unit disc and the smooth surfaces in the solid cylinder, transverse
to the boundary, are those of the disc as a region of the plane: transversality holds near a point
as soon as it holds at the point.

## Main results

* `Supplements.MarkedRegion.isNeatAt_closedBall_iff`
* `Supplements.MarkedRegion.isNeatAt_closedBall_prod_iff`
-/

open Set Filter Topology Metric BarNatan.CylinderCobordism
open scoped ContDiff

noncomputable section

namespace Supplements.MarkedRegion

/-- The velocity of a curve in a set is a tangent vector. -/
theorem mem_tangentConeAt_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {γ : ℝ → E} {v : E} {t : ℝ} (h : HasDerivAt γ v t) (hs : ∀ t, γ t ∈ s) :
    v ∈ tangentConeAt ℝ s (γ t) := by
  have h1 := (h.hasFDerivAt.hasFDerivWithinAt (s := univ)).mapsTo_tangent_cone
    (show (1 : ℝ) ∈ tangentConeAt ℝ univ t by simp)
  rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at h1
  exact tangentConeAt_mono (image_subset_iff.2 fun t _ => hs t) h1

/-- The vectors tangent to the side wall of the solid cylinder. -/
theorem mem_tangentConeAt_wall {p v : ℂ × ℝ} :
    (p ∈ sphere (0 : ℂ) 1 ×ˢ univ → v ∈ tangentConeAt ℝ (sphere (0 : ℂ) 1 ×ˢ univ) p) ↔
      IsTangentToDisc p.1 v.1 := by
  simp only [mem_prod, mem_univ, and_true, mem_sphere_zero_iff_norm, IsTangentToDisc]
  refine forall_congr' fun hp => ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := fderiv_eq_zero_of_mem_tangentConeAt (u := fun q : ℂ × ℝ => ‖q.1‖ ^ 2 - 1)
      (((contDiff_fst.norm_sq ℝ).sub contDiff_const).differentiable one_ne_zero p) (by simp [hp])
      (fun q hq => by simp [mem_sphere_zero_iff_norm.1 hq.1]) h
    rw [fderiv_sub_const, (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).norm_sq.fderiv] at h1
    simp [Complex.inner] at h1
    linarith
  · have hp0 : p.1 ≠ 0 := norm_ne_zero_iff.1 (hp ▸ one_ne_zero)
    have h1 : (v.1 / p.1).re = 0 := by
      rw [Complex.div_re, ← add_div, mul_comm, mul_comm v.1.im, h, zero_div]
    have h2 : HasDerivAt
        (fun t : ℝ => (p.1 * Complex.exp (t * (v.1 / p.1)), p.2 + t * v.2)) v 0 := by
      have h3 := (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const (v.1 / p.1)).cexp).const_mul p.1
      have h4 := ((hasDerivAt_id (0 : ℝ)).mul_const v.2).const_add p.2
      simpa [mul_div_cancel₀ _ hp0] using HasDerivAt.prodMk h3 h4
    simpa using mem_tangentConeAt_of_hasDerivAt (s := sphere (0 : ℂ) 1 ×ˢ univ) h2 fun t => by
      simp [hp, Complex.norm_exp, h1]

/-- The vectors tangent to the unit circle. -/
theorem mem_tangentConeAt_sphere {z v : ℂ} :
    (z ∈ sphere (0 : ℂ) 1 → v ∈ tangentConeAt ℝ (sphere (0 : ℂ) 1) z) ↔ IsTangentToDisc z v := by
  have h := mem_tangentConeAt_wall (p := (z, 0)) (v := (v, 0))
  simp only [mem_prod, mem_univ, and_true] at h
  refine (forall_congr' fun hz => ⟨fun h => ?_, fun h => ?_⟩).trans h
  · exact subset_tangentConeAt_prod_left (by simp) ⟨v, h, rfl⟩
  · exact tangentConeAt_mono (image_subset_iff.2 fun q hq => hq.1) ((hasFDerivAt_fst (𝕜 := ℝ)
      (p := (z, (0 : ℝ)))).hasFDerivWithinAt.mapsTo_tangent_cone h)

/-- A vector tangent to the boundary of the disc extends to a tangent vector field. -/
theorem exists_isTangentToDisc {p v : ℂ} (h : IsTangentToDisc p v) :
    ∃ V : ℂ → ℂ, Continuous V ∧ V p = v ∧ ∀ᶠ q in 𝓝 p, IsTangentToDisc q (V q) := by
  by_cases hp : ‖p‖ = 1
  · have hp0 : p ≠ 0 := norm_ne_zero_iff.1 (hp ▸ one_ne_zero)
    refine ⟨fun q => v / p * q, by fun_prop, div_mul_cancel₀ v hp0, .of_forall fun q _ => ?_⟩
    have h1 : (v / p).re = 0 := by
      rw [Complex.div_re, ← add_div, mul_comm, mul_comm v.im, h hp, zero_div]
    rw [Complex.mul_re, Complex.mul_im, h1]
    ring
  · refine ⟨fun _ => v, continuous_const, rfl, ?_⟩
    filter_upwards [(isOpen_ne_fun continuous_norm continuous_const).mem_nhds hp] with q hq hq'
    exact absurd hq' hq

/-- **Smooth curves in the disc**, transverse to the circle. -/
theorem isNeatAt_closedBall_iff {T : Set ℂ} {p : ℂ} : IsNeatAt (closedBall 0 1) T p ↔
    ∃ (U : Set ℂ) (g : ℂ → ℝ), IsOpen U ∧ p ∈ U ∧ ContDiff ℝ ∞ g ∧
      (∀ q ∈ U, ∃ v, IsTangentToDisc q v ∧ fderiv ℝ g q v ≠ 0) ∧
      T ∩ U = {q | q ∈ U ∧ q ∈ closedBall (0 : ℂ) 1 ∧ g q = 0} := by
  simp only [IsNeatAt, frontier_closedBall _ one_ne_zero, mem_tangentConeAt_sphere]
  constructor
  · rintro ⟨g, hg, hT, v, hv, hgv⟩
    obtain ⟨V, hV, rfl, hVt⟩ := exists_isTangentToDisc hv
    have hgV : Continuous fun q => fderiv ℝ g q (V q) :=
      (hg.continuous_fderiv (by simp)).clm_apply hV
    obtain ⟨U, hUs, hU, hpU⟩ := _root_.eventually_nhds_iff.1
      (hT.and (hVt.and ((isOpen_ne_fun hgV continuous_const).mem_nhds hgv)))
    refine ⟨U, g, hU, hpU, hg, fun q hq => ⟨V q, (hUs q hq).2⟩, Set.ext fun q => ?_⟩
    exact ⟨fun hq => ⟨hq.2, (hUs q hq.2).1.1 hq.1⟩, fun hq => ⟨(hUs q hq.1).1.2 hq.2, hq.1⟩⟩
  · rintro ⟨U, g, hU, hpU, hg, hv, hT⟩
    refine ⟨g, hg, ?_, hv p hpU⟩
    filter_upwards [hU.mem_nhds hpU] with q hq
    simpa [hq] using Set.ext_iff.1 hT q

/-- **Smooth surfaces in the solid cylinder**, transverse to the side wall. -/
theorem isNeatAt_closedBall_prod_iff {C : Set (ℂ × ℝ)} {p : ℂ × ℝ} (hp : p.2 ∈ Ioo (0 : ℝ) 1) :
    IsNeatAt (closedBall 0 1 ×ˢ univ) C p ↔
      ∃ (U : Set (ℂ × ℝ)) (g : ℂ × ℝ → ℝ), IsOpen U ∧ p ∈ U ∧ ContDiff ℝ ∞ g ∧
        (∀ q ∈ U, ∃ v, IsTangentToCylinder q v ∧ fderiv ℝ g q v ≠ 0) ∧
        C ∩ U = {q | q ∈ U ∧ q ∈ solidCylinder ∧ g q = 0} := by
  simp only [IsNeatAt, frontier_prod_univ_eq, frontier_closedBall _ one_ne_zero,
    mem_tangentConeAt_wall]
  have hlev : ∀ᶠ q : ℂ × ℝ in 𝓝 p, q.2 ∈ Ioo (0 : ℝ) 1 :=
    continuousAt_snd.eventually (isOpen_Ioo.mem_nhds hp)
  constructor
  · rintro ⟨g, hg, hC, v, hv, hgv⟩
    obtain ⟨V, hV, hVp, hVt⟩ := exists_isTangentToDisc hv
    have hgV : Continuous fun q : ℂ × ℝ => fderiv ℝ g q (V q.1, v.2) :=
      (hg.continuous_fderiv (by simp)).clm_apply (by fun_prop)
    obtain ⟨U, hUs, hU, hpU⟩ := _root_.eventually_nhds_iff.1 (hC.and
      ((continuousAt_fst.eventually hVt).and (hlev.and
        ((isOpen_ne_fun hgV continuous_const).mem_nhds (by rwa [mem_ofPred_eq, hVp])))))
    refine ⟨U, g, hU, hpU, hg, fun q hq => ?_, Set.ext fun q => ?_⟩
    · obtain ⟨-, h1, h2, h3⟩ := hUs q hq
      exact ⟨(V q.1, v.2), ⟨h1, fun h => absurd h (by
        rintro (h | h); exacts [h2.1.ne' h, h2.2.ne h])⟩, h3⟩
    · constructor
      · intro hq
        obtain ⟨h1, -, h2, -⟩ := hUs q hq.2
        exact ⟨hq.2, ⟨(h1.1 hq.1).1.1, Ioo_subset_Icc_self h2⟩, (h1.1 hq.1).2⟩
      · intro hq
        exact ⟨(hUs q hq.1).1.2 ⟨⟨hq.2.1.1, trivial⟩, hq.2.2⟩, hq.1⟩
  · rintro ⟨U, g, hU, hpU, hg, hv, hC⟩
    obtain ⟨v, hv, hgv⟩ := hv p hpU
    refine ⟨g, hg, ?_, v, hv.1, hgv⟩
    filter_upwards [hU.mem_nhds hpU, hlev] with q hq hq'
    have h1 := Set.ext_iff.1 hC q
    simp only [mem_inter_iff, hq, and_true, mem_ofPred_eq, true_and] at h1
    rw [h1, solidCylinder, mem_prod, mem_prod, and_iff_left (Ioo_subset_Icc_self hq'),
      and_iff_left (mem_univ _)]

end Supplements.MarkedRegion

end
