import Canon.Lemmas.ClassicalLanglands.Semistable.ProjectiveLineCurve
import Canon.Lemmas.FurtherTheory.ProjectiveLine.Cohomology
import Canon.Lemmas.FurtherNotions.StableMap.Genus
import Canon.Lemmas.FurtherNotions.StableMap.SpecialPoints.ArithmeticGenus
import Canon.Lemmas.FurtherNotions.StableMap.SpecialPoints.Centres
import Canon.Lemmas.FurtherNotions.StableMap.SpecialPoints.FunctionFieldMaps
import Canon.Lemmas.FurtherNotions.StableMap.SpecialPoints.GenusZero

/-!
# Smooth rational curves

A smooth projective curve is a nodal curve, and its places are its closed points.  The projective
line has genus zero, and the other nodal curves whose function field has genus zero have nodes.

## Main results

* `FurtherNotions.StableMap.isNodalCurve_of_smooth`
* `FurtherNotions.StableMap.IsNodalCurve.exists_iso_projectiveLine_iff`
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace AlgebraicSet ClassicalLanglands

noncomputable section

namespace FurtherNotions.StableMap

variable {X : Scheme.{0}} [IsIntegral X] {f : X ⟶ Spec (.of ℂ)}

section Smooth

variable [IsSmoothProjectiveCurve f]

/-- **A closed point of a smooth curve** is the centre of exactly one place. -/
theorem placesAt_eq_singleton {x : X} (hx : IsClosed {x}) :
    placesAt f x = {CurveBridge.toPlace f ⟨x, hx⟩} := by
  let _ := functionFieldAlgebra f
  refine Set.eq_singleton_iff_unique_mem.2 ⟨fun a => ⟨⟨a, rfl⟩, fun ha => ?_⟩, fun v hv =>
    CurveBridge.place_ext (le_antisymm (fun z hz => ?_) ?_)⟩
  · refine ((CurveBridge.toPlace f ⟨x, hx⟩).ring.mem_nonunits_iff_or).2 ?_
    refine or_iff_not_imp_left.2 fun h0 ⟨b, hb⟩ => ha (.of_mul_eq_one b ?_)
    refine IsFractionRing.injective _ X.functionField ?_
    rw [map_mul, hb, mul_inv_cancel₀ h0, map_one]
  · by_contra hz'
    obtain ⟨a, ha⟩ := ((CurveBridge.toPlace f ⟨x, hx⟩).ring.mem_or_inv_mem z).resolve_left hz'
    have h1 := (hv a).2 fun hu => hz' ⟨↑(hu.unit⁻¹), ?_⟩
    · rcases v.ring.mem_nonunits_iff_or.1 (ha ▸ h1) with h | h
      · exact hz' (inv_eq_zero.1 h ▸ zero_mem _)
      · exact h (by rwa [inv_inv])
    · rw [map_units_inv, IsUnit.unit_spec, ha, inv_inv]
  · rintro _ ⟨a, rfl⟩
    exact (hv a).1

variable (f) in
/-- **A smooth projective curve** is a nodal curve. -/
theorem isNodalCurve_of_smooth : IsNodalCurve f := by
  let _ := functionFieldAlgebra f
  have := CurveBridge.isCurveField f
  have h (x : X) : IsClosed {x} ↔ x ≠ genericPoint X := by
    refine ⟨fun hx he => ?_, (CurveBridge.eq_genericPoint_or_isClosed f x).resolve_left⟩
    exact CurveField.ring_ne_top (CurveBridge.toPlace f ⟨x, hx⟩)
      (top_unique fun z _ => surjective_algebraMap_stalk_iff.2 he z)
  have hc (x : X) (hx : IsClosed {x}) : (placesAt f x).encard = 1 := by
    rw [placesAt_eq_singleton hx, Set.encard_singleton]
  refine ⟨inferInstance, h, fun x hx => ⟨(hc x hx).trans_le one_le_two, fun z c hz => ?_⟩,
    (Set.finite_singleton (genericPoint X)).subset fun x hx => ?_⟩
  · have h1 := ValuationSubring.nonunits_le (hz _ ((placesAt_eq_singleton hx).ge rfl))
    have h2 := add_mem h1 ((CurveBridge.toPlace f ⟨x, hx⟩).algebraMap_mem c)
    rwa [sub_add_cancel] at h2
  · by_contra hne
    have h1 := (hc x ((h x).2 hne)).symm.trans hx
    simp at h1

end Smooth

/-- **A nodal curve is a projective line** if and only if its function field has genus zero and it
has no nodes. -/
theorem IsNodalCurve.exists_iso_projectiveLine_iff (h : IsNodalCurve f) :
    letI := functionFieldAlgebra f
    (∃ e : X ≅ (projectiveLine ℂ).left, e.hom ≫ (projectiveLine ℂ).hom = f) ↔
      CurveField.genus ℂ X.functionField = 0 ∧ nodes f = ∅ := by
  let _ := functionFieldAlgebra f
  have hP := projectiveLine.isSmoothProjectiveCurve_hom ℂ
  have : IsIntegral (projectiveLine ℂ).left := CurveBridge.isIntegral (projectiveLine ℂ).hom
  let _ := functionFieldAlgebra (projectiveLine ℂ).hom
  let _ := HasDerivedCategory.standard X.Modules
  let _ := HasDerivedCategory.standard (projectiveLine ℂ).left.Modules
  let _ := HasDerivedCategory.standard (ModuleCat.{0} ℂ)
  have hP' := isNodalCurve_of_smooth (projectiveLine ℂ).hom
  have h0 : Module.finrank ℂ (Scheme.Modules.cohomologyModule (projectiveLine ℂ).hom
      (SheafOfModules.unit (projectiveLine ℂ).left.ringCatSheaf) 1) = 0 :=
    have := projectiveLine.subsingleton_cohomology_one_unit ℂ
    Module.finrank_zero_of_subsingleton
  have hX := h.finrank_cohomology
  refine ⟨?_, fun ⟨hg, hn⟩ => ?_⟩
  · rintro ⟨e, rfl⟩
    rw [finrank_cohomology_of_iso, h0] at hX
    exact ⟨by omega, (Set.ncard_eq_zero h.finite_nodes).1 (by omega)⟩
  · have := h.isCurveField
    have := hP'.isCurveField
    have hP0 := hP'.finrank_cohomology
    rw [h0] at hP0
    obtain ⟨σ⟩ := nonempty_algEquiv_ratFunc hg
    obtain ⟨τ⟩ := nonempty_algEquiv_ratFunc (k := ℂ)
      (K := (projectiveLine ℂ).left.functionField) (by omega)
    obtain ⟨e, he, -⟩ := h.exists_iso hP' (τ.trans σ.symm) fun y hy => by
      obtain ⟨x, hx, -⟩ := h.existsUnique_mem_placesAt (Checks.IdealPointModel.placeMap
        (τ.trans σ.symm) (CurveBridge.toPlace (projectiveLine ℂ).hom ⟨y, hy⟩))
      have hlt := lt_of_le_of_ne (h.isNodalAt x (h.isClosed_singleton_of_mem _ hx)).encard_le
        (hn ▸ Set.notMem_empty x : x ∉ nodes f)
      rw [← one_add_one_eq_two, ENat.lt_add_one_iff ENat.one_ne_top] at hlt
      rw [placesAt_eq_singleton hy, Set.image_singleton]
      exact ⟨x, (Set.encard_le_one_iff_subsingleton.1 hlt).eq_singleton_of_mem hx |>.symm⟩
    exact ⟨e, he⟩

end FurtherNotions.StableMap
