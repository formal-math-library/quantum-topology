/-
A function on the 3-sphere that is measurable on no open set.
-/
import Canon.InstantonFloer.Orientation.SobolevSections
import Canon.Lemmas.InstantonFloer.SphereIntegral
import Canon.Lemmas.Jacobi.WildForm
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# A function on the 3-sphere that is measurable on no open set

The function is the sign `Jacobi.WildForm.sign`, which is measurable on no interval, of the quotient
of the first two coordinates. As it is constant on rays, the polar coordinates carry it to `ℝ⁴`,
and there its restriction to almost every line in the direction of the first coordinate is that
sign, up to a factor.

## Main results

* `SingularInstanton.exists_wild`: the product of this function with a continuous function on
  `ℝ × S³` is measurable only if the continuous function is zero.
-/

open MeasureTheory Set Filter Topology Jacobi.WildForm
open scoped Quaternion

noncomputable section

namespace SingularInstanton

/-- The radial projection to the sphere takes null sets back to null sets. -/
theorem quasiMeasurePreserving_radial :
    Measure.QuasiMeasurePreserving (fun x : EuclideanSpace ℝ (Fin 4) => ‖x‖⁻¹ • x) volume
      ((volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere.map Subtype.val) := by
  have hm : Measurable fun x : EuclideanSpace ℝ (Fin 4) => ‖x‖⁻¹ • x :=
    measurable_norm.inv.smul measurable_id
  refine ⟨hm, Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_⟩
  rw [Measure.map_apply measurable_subtype_coe hN] at h0
  rw [Measure.map_apply hm hN]
  have h2 := (volume.measurePreserving_homeomorphUnitSphereProd
    (E := EuclideanSpace ℝ (Fin 4))).quasiMeasurePreserving.preimage_null
    (s := (Subtype.val ⁻¹' N) ×ˢ univ) (by rw [Measure.prod_prod, h0, zero_mul])
  rw [comap_subtype_coe_apply (measurableSet_singleton _).compl] at h2
  refine measure_mono_null (t := {0} ∪ _) (fun x hx => ?_)
    (measure_union_null (measure_singleton _) h2)
  by_cases h : x = 0
  · exact Or.inl h
  · exact Or.inr ⟨⟨x, h⟩, ⟨by simpa using hx, mem_univ _⟩, rfl⟩

/-- The sign of a multiple of the coordinate, times a function without zeros, is measurable on no
interval. -/
theorem not_aestronglyMeasurable_sign {c d y : ℝ} (hcd : c < d) (hy : y ≠ 0) {G : ℝ → ℝ}
    (hG : Measurable G) (h0 : ∀ t ∈ Ioo c d, G t ≠ 0) :
    ¬ AEStronglyMeasurable fun t => G t * sign (t / y) := fun h => by
  have h1 : AEMeasurable (fun t => sign (t / y)) (volume.restrict (Ioo c d)) := by
    refine (hG.inv.aemeasurable.mul h.aemeasurable.restrict).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact inv_mul_cancel_left₀ (h0 t ht) _
  have h2 : (fun t => sign (t / y)) ⁻¹' {1} = {t | t / y ∈ half} := ext fun t => by
    by_cases ht : t / y ∈ half <;> norm_num [sign, ht]
  have h3 := (nullMeasurableSet_restrict measurableSet_Ioo.nullMeasurableSet).1
    (h2 ▸ h1.nullMeasurableSet_preimage (measurableSet_singleton (1 : ℝ)))
  have h4 : Measure.QuasiMeasurePreserving (fun t : ℝ => y * t) volume volume :=
    ⟨measurable_const_mul y, Measure.AbsolutelyContinuous.mk fun N hN h => by
      rw [Measure.map_apply (measurable_const_mul y) hN, Real.volume_preimage_mul_left hy, h,
        mul_zero]⟩
  obtain ⟨a, b, hab, h5⟩ := mem_nhds_iff_exists_Ioo_subset.1
    ((continuous_const_mul y).continuousAt.preimage_mem_nhds (x := (c + d) / 2 / y)
      (t := Ioo c d) (by
        rw [mul_div_cancel₀ _ hy]
        exact Ioo_mem_nhds (by linarith) (by linarith)))
  have h6 : (fun t => y * t) ⁻¹' ({t | t / y ∈ half} ∩ Ioo c d) ∩ Ioo a b = half ∩ Ioo a b :=
    ext fun t => by
      simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mul_div_cancel_left₀ _ hy]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h5 h.2⟩, h.2⟩⟩
  exact not_nullMeasurableSet_half (hab.1.trans hab.2)
    (h6 ▸ (h3.preimage h4).inter measurableSet_Ioo.nullMeasurableSet)
/-- The sign of the quotient of two coordinates, times a continuous function which is not zero, is
not measurable on the 3-sphere. -/
theorem not_aestronglyMeasurable_sphere {g : EuclideanSpace ℝ (Fin 4) → ℝ} (hg : Continuous g)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ = 1) (h0 : g x ≠ 0) :
    ¬ AEStronglyMeasurable (fun x => g x * sign (x 0 / x 1))
      ((volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere.map Subtype.val) := fun h => by
  let v : ℝ × (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 4) :=
    fun z => WithLp.toLp 2 (Fin.insertNth 0 z.1 z.2)
  have hv : MeasurePreserving v := (PiLp.volume_preserving_toLp (Fin 4)).comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm
  have hvc : Continuous v := (PiLp.continuous_toLp 2 _).comp
    (Continuous.finInsertNth (A := fun _ : Fin 4 => ℝ) 0 continuous_fst continuous_snd)
  have h1 := ((h.comp_quasiMeasurePreserving quasiMeasurePreserving_radial).comp_measurePreserving
    hv).prodMk_right
  have hvx : v (x 0, fun i => x i.succ) = x := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [v, Fin.insertNth_zero']
  have hc : ContinuousAt (fun z => g (‖v z‖⁻¹ • v z)) (x 0, fun i => x i.succ) :=
    hg.continuousAt.comp ((hvc.norm.continuousAt.inv₀ (by rw [hvx, hx]; exact one_ne_zero)).smul
      hvc.continuousAt)
  obtain ⟨I, hI, J, hJ, hIJ⟩ := mem_nhds_prod_iff.1
    (hc.eventually_ne (y := 0) (by simpa only [hvx, hx, inv_one, one_smul] using h0))
  obtain ⟨y, ⟨hy, hy0⟩, hyJ⟩ := (Measure.dense_of_ae (h1.and (Measure.ae_eval_ne
    (μ := fun _ : Fin 3 => (volume : Measure ℝ)) 0 0))).inter_nhds_nonempty hJ
  obtain ⟨c, d, hcd, hI'⟩ := mem_nhds_iff_exists_Ioo_subset.1 hI
  refine not_aestronglyMeasurable_sign (hcd.1.trans hcd.2) hy0
    (G := fun t => g (‖v (t, y)‖⁻¹ • v (t, y))) ?_ (fun t ht => hIJ (mk_mem_prod (hI' ht) hyJ)) ?_
  · have h2 : Measurable fun t => v (t, y) := hv.measurable.comp measurable_prodMk_right
    exact hg.measurable.comp (h2.norm.inv.smul h2)
  · refine hy.congr (.of_forall fun t => ?_)
    have h3 : v (t, y) ≠ 0 := fun h => hy0 (by simpa [v, Fin.insertNth_zero'] using congr(($h) 1))
    have h4 : (‖v (t, y)‖⁻¹ • v (t, y)) 0 / (‖v (t, y)‖⁻¹ • v (t, y)) 1 = t / y 0 := by
      rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
        mul_div_mul_left _ _ (inv_ne_zero (norm_ne_zero_iff.2 h3))]
      simp [v, Fin.insertNth_zero']
    exact congrArg (fun s => g (‖v (t, y)‖⁻¹ • v (t, y)) * sign s) h4

/-- **A function that is measurable on no open set of the 3-sphere**: its product with a continuous
function on the cylinder is measurable only if that function is zero there. -/
theorem exists_wild : ∃ s : ℍ[ℝ] → ℝ, ∀ g : ℝ × EuclideanSpace ℝ (Fin 4) → ℝ, Continuous g →
    (∃ p, ‖toQuaternion p.2‖ = 1 ∧ g p ≠ 0) →
      ¬ AEStronglyMeasurable (fun p => g p * s (toQuaternion p.2)) cylinderMeasure := by
  refine ⟨fun x => sign (x.re / x.imI), fun g hg ⟨p, hp, h0⟩ h => ?_⟩
  obtain ⟨t, ht, ht0⟩ := (Measure.dense_of_ae h.prodMk_left).inter_nhds_nonempty
    ((hg.comp (Continuous.prodMk_left p.2)).continuousAt.eventually_ne (x := p.1) (y := 0) h0)
  exact not_aestronglyMeasurable_sphere (hg.comp (Continuous.prodMk_right t))
    (by rwa [norm_toQuaternion] at hp) ht0 ht

end SingularInstanton

end
