/-
The normal planes of a holomorphic curve with critical points.
-/
import Canon.Lemmas.FloerApplications.Taubes.Regularity.TangentPlanes

/-!
# The normal planes at critical points

The tangent planes of a holomorphic curve extend over its critical points.  So do the normal planes:
there is a smooth field of complex lines along the curve that consists of the normal planes where
the curve is an immersion.

## Main results

* `FarFloer.Taubes.isLineField_of_forall_exists`: complements of smooth fields of complex lines.
* `FarFloer.Taubes.exists_isLineField`: the normal planes.
* `FarFloer.Taubes.eventually_nhdsNE_mem_immersedPart`: critical points are isolated.
-/

universe u

open Complex EmbeddedContact Filter HeegaardFloer Manifold3 Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J}}
  {o : Manifold.Orientation (𝓡 3) M} {v : Parametrisation M}

/-- **The complements of a smooth field of complex lines.** -/
theorem isLineField_of_forall_exists {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
    (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    {Q : v.Domain → ℝ × Space →L[ℝ] ℝ × Space}
    (h : ∀ z₀ ∈ v.interior, ∃ (t : v.Domain → ℝ × Space) (U : Set v.Domain), IsOpen U ∧ z₀ ∈ U ∧
      IsSmoothAlong v t U ∧ ∀ z ∈ U, t z ≠ 0 ∧ ∀ w, Q z w =
        w - complexLine α J (v.map z).2 (t z) (quotientMap α J (v.map z).2 (t z) w)) :
    IsLineField α J v Q := by
  have hq {x : M} {t : ℝ × Space} (ht : t ≠ 0) (c : ℂ) :
      quotientMap α J x t (complexLine α J x t c) = c := by
    rw [quotientMap_complexLine hα hJ, quotientMap_self hα hJ _ ht, mul_one]
  refine ⟨fun {η U} hU hUv hη => ?_, fun {z} hz w => ?_, fun {z} hz w => ?_, fun {z} hz => ?_⟩
  · refine isSmoothAlong_of_forall_exists fun z₀ hz₀ => ?_
    obtain ⟨t, W, hW, hz, ht, hQ⟩ := h z₀ (hUv hz₀)
    have hUW := hU.inter hW
    have h1 := ht.mono (inter_subset_right (s := U))
    have h2 := hη.mono (inter_subset_left (t := W))
    refine ⟨_, hUW, ⟨hz₀, hz⟩, (h2.add hUW ((h1.complexLine hα hJ hUW
      (h1.contMDiffOn_quotientMap hα hJ hUW (fun z hz => (hQ z hz.2).1) h2)).smul hUW
        (contMDiffOn_const (c := (-1 : ℝ))))).congr fun z hz => ?_⟩
    rw [(hQ z hz.2).2, neg_one_smul, sub_eq_add_neg]
  all_goals
    obtain ⟨t, W, -, hzW, -, hQ⟩ := h z hz
    obtain ⟨ht, hQ⟩ := hQ z hzW
  · rw [hQ, hQ, map_sub, hq ht, sub_self, map_zero, sub_zero]
  · rw [hQ, hQ, quotientMap_complexStructure hα hJ, map_sub, complexStructure_complexLine hα hJ]
  · have h1 : (Q z).range = (quotientMap α J (v.map z).2 (t z)).ker := by
      ext w
      refine ⟨?_, fun hw => ⟨w, ?_⟩⟩
      · rintro ⟨w, rfl⟩
        change quotientMap α J (v.map z).2 (t z) (Q z w) = 0
        rw [hQ, map_sub, hq ht, sub_self]
      · refine (hQ w).trans ?_
        rw [show quotientMap α J (v.map z).2 (t z) w = 0 from hw, map_zero, sub_zero]
    have h2 : (quotientMap α J (v.map z).2 (t z)).range = ⊤ :=
      LinearMap.range_eq_top.2 fun c => ⟨complexLine α J (v.map z).2 (t z) c, hq ht c⟩
    have h3 := (quotientMap α J (v.map z).2 (t z)).toLinearMap.finrank_range_add_finrank_ker
    have h4 : Module.finrank ℝ (ℝ × Space) = 4 := by
      rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
    rw [h4, h2, finrank_top, finrank_real_complex] at h3
    rw [h1]
    omega

/-- **The normal planes** extend over the critical points. -/
theorem exists_isLineField [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hv : v.IsCurve α J.1) : ∃ Q, IsLineField α J.1 v Q ∧
      ∀ z ∈ immersedPart v, Q z = normalPart α J.1 v z := by
  classical
  have : IsManifold 𝓘(ℂ) ω v.Domain := hv.2.2.2.1
  have : IsManifold 𝓘(ℝ, ℂ) ∞ v.Domain :=
    HeegaardFloer.SmoothEmbedding.isManifold_real v.Domain
  have : T2Space v.Domain := hv.2.1
  have hJ := J.2
  choose! t U m hU hzU ht hd using fun z₀ (hz : z₀ ∈ v.interior) =>
    exists_curveDeriv_eq hα hv hz
  let R (x : M) (t : ℝ × Space) : ℝ × Space →L[ℝ] ℝ × Space :=
    ContinuousLinearMap.id ℝ _ - (complexLine α J.1 x t).comp (quotientMap α J.1 x t)
  let Q (z : v.Domain) : ℝ × Space →L[ℝ] ℝ × Space :=
    if z ∈ immersedPart v then normalPart α J.1 v z else R (v.map z).2 (t z z)
  refine ⟨Q, isLineField_of_forall_exists hα hJ fun z₀ hz₀ => ?_, fun z hz => if_pos hz⟩
  have hW : IsOpen (U z₀ ∩ ((chartAt ℂ z₀).source ∩ v.interior)) :=
    (hU z₀ hz₀).inter ((chartAt ℂ z₀).open_source.inter
      v.punctures.finite_toSet.isClosed.isOpen_compl)
  refine ⟨t z₀, _, hW, ⟨hzU z₀ hz₀, mem_chart_source ℂ z₀, hz₀⟩, (ht z₀ hz₀).mono inter_subset_left,
    fun z hz => ⟨(hd z₀ hz₀ z hz.1).1, fun w => ?_⟩⟩
  obtain ⟨h0, h1⟩ := hd z₀ hz₀ z hz.1
  by_cases hi : z ∈ immersedPart v
  · have h2 := h1 1
    set c := (chartAt ℂ z₀ z - chartAt ℂ z₀ z₀) ^ m z₀ *
      (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ z₀) z) 1
    have hc : c ≠ 0 := by
      intro hc
      rw [hc, map_zero] at h2
      exact one_ne_zero (hi.2 (h2.trans (map_zero _).symm))
    rw [show Q z = normalPart α J.1 v z from if_pos hi,
      normalPart_apply hα hJ (hv.2.2.2.2.2.1 z hz.2.2) one_ne_zero, h2,
      quotientMap_complexLine_left hα hJ, complexLine_complexLine hα hJ, mul_comm,
      mul_inv_cancel_left₀ hc]
  · obtain rfl : z = z₀ := by
      by_contra hne
      refine hi ⟨hz.2.2, injective_curveDeriv hα (hv.2.2.2.2.2.1 z hz.2.2) fun h => ?_⟩
      have h2 := congrArg (quotientMap α J.1 (v.map z).2 (t z₀ z))
        ((h1 1).symm.trans (congrArg (fun L => L 1) h))
      obtain ⟨d, hd0, hd⟩ := exists_hasMFDerivAt_chart hz.2.1
      rw [quotientMap_complexLine hα hJ, quotientMap_self hα hJ _ h0, mul_one, hd.mfderiv] at h2
      exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.2 fun h => hne ((chartAt ℂ z₀).injOn hz.2.1
        (mem_chart_source ℂ z₀) h))) (mul_ne_zero hd0 one_ne_zero) (h2.trans (map_zero _))
    rw [show Q z = R (v.map z).2 (t z z) from if_neg hi]
    rfl

/-- Critical points are isolated. -/
theorem eventually_nhdsNE_mem_immersedPart [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hv : v.IsCurve α J.1) (z₀ : v.Domain) :
    ∀ᶠ z in 𝓝[≠] z₀, z ∈ immersedPart v := by
  have : T2Space v.Domain := hv.2.1
  filter_upwards [eventually_mem_interior z₀,
    nhdsNE_le_cofinite z₀ (finite_diff_immersedPart hα hn hv).compl_mem_cofinite] with z h1 h2
  exact by_contra fun h => h2 ⟨h1, h⟩

end FarFloer.Taubes
