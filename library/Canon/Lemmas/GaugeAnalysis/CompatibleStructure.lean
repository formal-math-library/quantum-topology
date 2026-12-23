/-
Almost complex structures compatible with a contact form exist.
-/
import Canon.EmbeddedContact.Current
import Canon.HeegaardFloer.Holomorphic.GenericPath
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.GaugeAnalysis.PlaneStructure
import Canon.Lemmas.Manifold.DifferentialForm.ChartIndependence
import Canon.Lemmas.Manifold3.ReebVector
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# Structures compatible with a contact form

On a closed three-manifold with a contact form some almost complex structure on the symplectisation
is compatible with the form.  It comes from an embedding in Euclidean space by the formula of
`GaugeAnalysis.Plane.complexStructure`.

## Main results

* `GaugeAnalysis.exists_isCompatibleStructure`: a compatible structure exists.
-/

open Set Module HeegaardFloer EmbeddedContact
open scoped Manifold ContDiff Topology

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  SeminormedAddCommGroup.toPseudoMetricSpace SeminormedAddCommGroup.toIsTopologicalAddGroup
  NormedSpace.toModule DivisionSemiring.toSemiring Field.toDivisionRing NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod

noncomputable section

namespace GaugeAnalysis

universe u

/-- Euclidean three-space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- A one-form on the model space as a covector. -/
def covector (a : E3 [⋀^Fin 1]→L[ℝ] ℝ) : E3 →L[ℝ] ℝ :=
  a.toContinuousLinearMap 0 0

/-- A two-form on the model space as a bilinear pairing. -/
def bilinear (η : E3 [⋀^Fin 2]→L[ℝ] ℝ) : E3 →L[ℝ] E3 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => η.toContinuousLinearMap ![u, 0] 1
      map_add' := fun u u' => by
        ext v
        have h := η.map_update_add (![u, v] : Fin 2 → E3) 0 u u'
        have e : ∀ z : E3, Function.update (![u, v] : Fin 2 → E3) 0 z = ![z, v] := fun z => by
          funext i; fin_cases i <;> simp
        have e' : ∀ z : E3, Function.update (![z, 0] : Fin 2 → E3) 1 v = ![z, v] := fun z => by
          funext i; fin_cases i <;> simp
        simp only [e] at h
        show η (Function.update ![u + u', 0] 1 v) =
          η (Function.update ![u, 0] 1 v) + η (Function.update ![u', 0] 1 v)
        simpa only [e'] using h
      map_smul' := fun c u => by
        ext v
        have h := η.map_update_smul (![u, v] : Fin 2 → E3) 0 c u
        have e : ∀ z : E3, Function.update (![u, v] : Fin 2 → E3) 0 z = ![z, v] := fun z => by
          funext i; fin_cases i <;> simp
        have e' : ∀ z : E3, Function.update (![z, 0] : Fin 2 → E3) 1 v = ![z, v] := fun z => by
          funext i; fin_cases i <;> simp
        simp only [e] at h
        show η (Function.update ![c • u, 0] 1 v) = c • η (Function.update ![u, 0] 1 v)
        simpa only [e'] using h }

/-- A covector evaluates as the form. -/
theorem covector_apply (a : E3 [⋀^Fin 1]→L[ℝ] ℝ) (v : E3) : covector a v = a (fun _ => v) := by
  show a (Function.update (0 : Fin 1 → E3) 0 v) = _
  congr 1
  funext i
  fin_cases i
  simp

/-- A pairing evaluates as the form. -/
theorem bilinear_apply (η : E3 [⋀^Fin 2]→L[ℝ] ℝ) (u v : E3) : bilinear η u v = η ![u, v] := by
  show η (Function.update ![u, 0] 1 v) = _
  congr 1
  funext i
  fin_cases i <;> simp

variable (α) in
/-- The value of the contact form at a point as a covector. -/
def formAt (x : M) : E3 →L[ℝ] ℝ := covector (α x)

variable (α) in
/-- The value of `dα` at a point as a pairing. -/
def curvatureAt (x : M) : E3 →L[ℝ] E3 →L[ℝ] ℝ := bilinear (Manifold.extDeriv (𝓡 3) α x)

/-- At each point the contact form and its derivative are a contact pair. -/
theorem isContactPair (hα : Manifold3.IsContactForm o α) (x : M) :
    Plane.IsContactPair (formAt α x) (curvatureAt α x) := by
  obtain ⟨Ω, b, hb, hΩ⟩ := Manifold3.Reeb.exists_wedge hα x
  obtain ⟨R, ⟨hR, hη⟩, -⟩ := Manifold3.Reeb.existsUnique_isReebVector hα x
  refine ⟨fun v => (bilinear_apply _ v v).trans ?_, fun u hu h => ?_,
    R, (covector_apply _ _).trans hR, fun w => (bilinear_apply _ R w).trans (hη w)⟩
  · exact (show E3 [⋀^Fin 2]→L[ℝ] ℝ from Manifold.extDeriv (𝓡 3) α x).map_eq_zero_of_eq
      ![v, v] (i := 0) (j := 1) rfl (by decide)
  · exact Manifold3.Reeb.eq_zero_of_wedge_ne_zero (fun v => α x (fun _ => v))
      (Manifold.extDeriv (𝓡 3) α x) Ω hΩ b hb.ne' u ((covector_apply _ _).symm.trans hu)
      fun w => (bilinear_apply _ u w).symm.trans (h w)

/-- The derivative of a chart is a change of tangent coordinates. -/
theorem mfderiv_chart {x₀ x : M} (hx : x ∈ (extChartAt (𝓡 3) x₀).source) :
    (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) x₀) x : E3 →L[ℝ] E3) =
      tangentCoordChange (𝓡 3) x x₀ x := by
  rw [extChartAt_source] at hx
  have : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  exact (TangentBundle.continuousLinearMapAt_trivializationAt (I := 𝓡 3) hx).symm.trans
    (TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hx)

/-- The derivative of the inverse of a chart is a change of tangent coordinates. -/
theorem mfderiv_chart_symm (x₀ : M) {z : E3} (hz : z ∈ (extChartAt (𝓡 3) x₀).target) :
    (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) x₀).symm z : E3 →L[ℝ] E3) =
      tangentCoordChange (𝓡 3) x₀ ((extChartAt (𝓡 3) x₀).symm z)
        ((extChartAt (𝓡 3) x₀).symm z) := by
  have hx : (extChartAt (𝓡 3) x₀).symm z ∈ (chartAt E3 x₀).source :=
    extChartAt_source (𝓡 3) x₀ ▸ (extChartAt (𝓡 3) x₀).map_target hz
  have h := TangentBundle.symmL_trivializationAt (I := 𝓡 3) hx
  rw [TangentBundle.symmL_trivializationAt_eq_core hx, (extChartAt (𝓡 3) x₀).right_inv hz,
    modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at h
  exact h.symm

/-- The changes of coordinates at one point in the two directions are inverse. -/
theorem coordChange_cancel {x₀ x : M} (hx : x ∈ (extChartAt (𝓡 3) x₀).source) (v : E3) :
    tangentCoordChange (𝓡 3) x₀ x x (tangentCoordChange (𝓡 3) x x₀ x v) = v :=
  (tangentCoordChange_comp ⟨⟨mem_extChartAt_source x, hx⟩, mem_extChartAt_source x⟩).trans
    (tangentCoordChange_self (mem_extChartAt_source x))

/-- The covector in a chart is the covector at the point after the change of coordinates. -/
theorem covector_formInChart (x₀ : M) (z : E3) :
    covector (Manifold.formInChartB (𝓡 3) x₀ α z) =
      (formAt α ((extChartAt (𝓡 3) x₀).symm z)).comp
        (tangentCoordChange (𝓡 3) x₀ ((extChartAt (𝓡 3) x₀).symm z)
          ((extChartAt (𝓡 3) x₀).symm z)) :=
  ContinuousLinearMap.ext fun v =>
    ((covector_apply _ v).trans (Manifold.formInChart_apply x₀ α z fun _ => v)).trans
      (covector_apply _ _).symm

/-- The pairing in a chart is the pairing at the point after the change of coordinates. -/
theorem bilinear_formInChart (x₀ : M) (z : E3) :
    bilinear (Manifold.formInChartB (𝓡 3) x₀ (Manifold.extDeriv (𝓡 3) α) z) =
      (curvatureAt α ((extChartAt (𝓡 3) x₀).symm z)).bilinearComp
        (tangentCoordChange (𝓡 3) x₀ ((extChartAt (𝓡 3) x₀).symm z)
          ((extChartAt (𝓡 3) x₀).symm z))
        (tangentCoordChange (𝓡 3) x₀ ((extChartAt (𝓡 3) x₀).symm z)
          ((extChartAt (𝓡 3) x₀).symm z)) := by
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  refine ((bilinear_apply _ v w).trans (Manifold.formInChart_apply x₀ _ z ![v, w])).trans
    (Eq.trans ?_ (bilinear_apply _ _ _).symm)
  congr 1
  funext i
  fin_cases i <;> rfl

/-- **A compatible almost complex structure exists** for every contact form on a closed
three-manifold. -/
theorem exists_isCompatibleStructure [T2Space M] [CompactSpace M]
    (hα : Manifold3.IsContactForm o α) :
    ∃ J : EndomorphismField (𝓡 3) M, IsCompatibleStructure α J := by
  obtain ⟨N, ι, hι, -, hdι⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 3) (M := M)
  let d : M → E3 →L[ℝ] EuclideanSpace ℝ (Fin N) := fun x => mfderiv (𝓡 3) (𝓡 N) ι x
  have hd : ∀ x, Function.Injective (d x) := hdι
  have hE : finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
  refine ⟨fun x => Plane.complexStructure (formAt α x) (curvatureAt α x) (d x),
    fun x₀ => ?_, fun x v hv => ?_, fun x v => ?_, fun x v hv => ?_⟩
  · set φ := extChartAt (𝓡 3) x₀ with hφ
    let T : E3 → E3 →L[ℝ] E3 := fun z => tangentCoordChange (𝓡 3) x₀ (φ.symm z) (φ.symm z)
    have hpair : ∀ z ∈ φ.target,
        Plane.IsContactPair ((formAt α (φ.symm z)).comp (T z))
          ((curvatureAt α (φ.symm z)).bilinearComp (T z) (T z)) ∧
        Function.Injective ((d (φ.symm z)).comp (T z)) := fun z hz => by
      have hxs := φ.map_target hz
      have hinv : ∀ v, T z (tangentCoordChange (𝓡 3) (φ.symm z) x₀ (φ.symm z) v) = v :=
        coordChange_cancel hxs
      have hsurj : Function.Surjective (T z) := fun v => ⟨_, hinv v⟩
      have hinj : Function.Injective (T z) :=
        (LinearMap.injective_iff_surjective (f := (T z).toLinearMap)).2 hsurj
      have h := isContactPair hα (φ.symm z)
      refine ⟨⟨fun v => h.self _, fun u hu hw => hinj ?_, ?_⟩, (hd _).comp hinj⟩
      · rw [map_zero]
        refine h.nondeg _ hu fun w => ?_
        obtain ⟨w', rfl⟩ := hsurj w
        exact hw w'
      · obtain ⟨R, hR, hη⟩ := h.exists_reeb
        obtain ⟨R', rfl⟩ := hsurj R
        exact ⟨R', hR, fun w => hη _⟩
    have ha : ContDiffOn ℝ ∞ (fun z => (formAt α (φ.symm z)).comp (T z)) φ.target := by
      refine contDiffOn_clm_apply.2 fun v => ?_
      refine ((ContinuousAlternatingMap.apply ℝ E3 ℝ fun _ : Fin 1 => v).contDiff.comp_contDiffOn
        (hα.1 x₀)).congr fun z _ => ?_
      exact (ContinuousLinearMap.ext_iff.1 (covector_formInChart x₀ z) v).symm.trans
        (covector_apply _ v)
    have hη : ContDiffOn ℝ ∞
        (fun z => (curvatureAt α (φ.symm z)).bilinearComp (T z) (T z)) φ.target := by
      refine contDiffOn_clm_apply.2 fun v => contDiffOn_clm_apply.2 fun w => ?_
      refine ((ContinuousAlternatingMap.apply ℝ E3 ℝ ![v, w]).contDiff.comp_contDiffOn
        ((Manifold.IsSmoothForm.extDeriv hα.1) x₀)).congr fun z _ => ?_
      exact (ContinuousLinearMap.ext_iff.1
        (ContinuousLinearMap.ext_iff.1 (bilinear_formInChart x₀ z) v) w).symm.trans
        (bilinear_apply _ v w)
    have hD : ContDiffOn ℝ ∞ (fun z => (d (φ.symm z)).comp (T z)) φ.target := by
      have hsm : ContDiffOn ℝ ∞ (ι ∘ φ.symm) φ.target :=
        contMDiffOn_iff_contDiffOn.1 (hι.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀))
      refine ((hsm.fderiv_of_isOpen (isOpen_extChartAt_target x₀) (m := ∞) (by simp)).congr
        fun z hz => ?_)
      have hs : MDifferentiableAt (𝓡 3) (𝓡 3) φ.symm z := by
        have h := mdifferentiableWithinAt_extChartAt_symm (I := 𝓡 3) hz
        rwa [modelWithCornersSelf_coe, range_id, mdifferentiableWithinAt_univ] at h
      rw [← mfderiv_eq_fderiv, mfderiv_comp z ((hι.mdifferentiable (by simp)) _) hs]
      exact congrArg (d (φ.symm z)).comp (mfderiv_chart_symm x₀ hz).symm
    refine (Plane.contDiffOn_structure (n := ⊤) ha hη hD hE hpair).congr fun z hz => ?_
    exact (Plane.structure_comp (isContactPair hα (φ.symm z))
      (S := tangentCoordChange (𝓡 3) (φ.symm z) x₀ (φ.symm z)) (T := T z)
      (coordChange_cancel (φ.map_target hz)) (hpair z hz).1).symm
  · have h := isContactPair hα x
    have h1 := (Plane.structure_spec h hE (hd x)).1
    rw [h.reeb_eq (R := (v : E3)) ((covector_apply _ _).trans hv.1)
      fun w => (bilinear_apply _ _ w).trans (hv.2 w)] at h1
    exact h1
  · exact (covector_apply _ _).symm.trans
      ((Plane.structure_spec (isContactPair hα x) hE (hd x)).2.1 v)
  · have h := (Plane.structure_spec (isContactPair hα x) hE (hd x)).2.2 v
      ((covector_apply _ _).trans hv)
    exact ⟨h.1, fun h0 => lt_of_lt_of_eq (h.2 h0) (bilinear_apply _ _ _)⟩

end GaugeAnalysis

end
