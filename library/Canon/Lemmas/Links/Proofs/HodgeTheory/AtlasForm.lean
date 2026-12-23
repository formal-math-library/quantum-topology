import Canon.Lemmas.Links.Proofs.HodgeTheory.AlternatingCoefficients
import Canon.Lemmas.Links.Proofs.HodgeTheory.AtlasManifold
import Canon.Lemmas.Manifold.DifferentialForm.LocalSmooth
import Canon.Published.Riemannian.SquareIntegrableForm

/-!
# Differential forms on the manifold of an atlas

A global form of a `HodgeRiemann.ChartAtlas` is a family of smooth forms in the charts which the
transitions respect. On a manifold with these charts it is the same as a smooth differential form.

## Main definitions and results

* `Realization.toGlobal`: the coefficients of a differential form in the charts.
* `Realization.formEquiv`: the smooth forms of degree `k` are the global forms of degree `k`.
-/

open HodgeRiemann Module Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace Published.Links.SquareIntegrableForm

theorem finiteDimensional_alternating (d k : ℕ) :
    FiniteDimensional ℝ ((Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℝ) :=
  .of_injective (coeff k) fun A B h => Pi.single_injective
    (M := fun q : ℕ => (Fin d → ℂ) [⋀^Fin q]→L[ℝ] ℝ) k (by rw [← forms_coeff, ← forms_coeff, h])

/-- A form on given vectors at equal points. -/
theorem form_apply_congr {n k : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    (η : (x : N) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ) {x y : N} (h : x = y)
    (v : Fin k → EuclideanSpace ℝ (Fin n)) : η x v = η y v := by
  subst h
  rfl

namespace Realization

variable {ι : Type} [Fintype ι] {d k : ℕ} {X : ChartAtlas ι d}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (d * 2))) M]
  [IsManifold (𝓡 (d * 2)) ∞ M] (R : Realization X M)

theorem contMDiff_point (σ : ι) : ContMDiff 𝓘(ℝ, Fin d → ℂ) (𝓡 (d * 2)) ∞ (R.point σ) := by
  have h := contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓡 (d * 2)) (n := ∞)
    (IsManifold.subset_maximalAtlas (R.chart_mem σ))
  rw [R.target_eq σ, contMDiffOn_univ] at h
  exact h.comp (real d).contDiff.contMDiff

/-- The coordinates in the chart `σ`. -/
def coord (σ : ι) (x : M) : Fin d → ℂ := (real d).symm (R.chart σ x)

omit [IsManifold (𝓡 (d * 2)) ∞ M] in
theorem coord_point (σ : ι) (z : Fin d → ℂ) : R.coord σ (R.point σ z) = z := by
  rw [coord, R.chart_point, (real d).symm_apply_apply]

theorem contMDiffAt_coord {σ : ι} {x : M} (hx : x ∈ (R.chart σ).source) :
    ContMDiffAt (𝓡 (d * 2)) 𝓘(ℝ, Fin d → ℂ) ∞ (R.coord σ) x :=
  (real d).symm.contDiff.contMDiff.contMDiffAt.comp x
    (contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (R.chart_mem σ)) hx)

/-- The tangent vectors at a point of a chart, from their coordinates. -/
def frame (σ : ι) (z : Fin d → ℂ) : (Fin d → ℂ) →L[ℝ] EuclideanSpace ℝ (Fin (d * 2)) :=
  mfderiv 𝓘(ℝ, Fin d → ℂ) (𝓡 (d * 2)) (R.point σ) z

theorem frame_trans {σ τ : ι} {z : Fin d → ℂ} (hz : z ∈ X.dom σ τ) :
    (R.frame τ (X.trans σ τ z)).comp (fderiv ℝ (X.trans σ τ) z) = R.frame σ z := by
  have h1 : R.point τ ∘ X.trans σ τ =ᶠ[𝓝 z] R.point σ := by
    filter_upwards [(X.isOpen_dom σ τ).mem_nhds hz] with w hw
    exact (R.point_eq_point_iff.2 ⟨hw, rfl⟩).symm
  have h2 : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (X.trans σ τ) z :=
    ((X.contDiffAt_trans hz).differentiableAt (by simp)).mdifferentiableAt
  have h3 := mfderiv_comp z ((R.contMDiff_point τ).mdifferentiable (by simp) _) h2
  rw [mfderiv_eq_fderiv] at h3
  have h4 := h1.mfderiv_eq (I := 𝓘(ℝ, Fin d → ℂ)) (I' := 𝓡 (d * 2))
  exact h3.symm.trans h4

/-- The coordinates of a tangent vector. -/
def coframe (σ : ι) (x : M) : EuclideanSpace ℝ (Fin (d * 2)) →L[ℝ] (Fin d → ℂ) :=
  mfderiv (𝓡 (d * 2)) 𝓘(ℝ, Fin d → ℂ) (R.coord σ) x

theorem coframe_frame (σ : ι) (z v : Fin d → ℂ) :
    R.coframe σ (R.point σ z) (R.frame σ z v) = v := by
  have h1 := mfderiv_comp z ((R.contMDiffAt_coord (R.point_mem_source σ z)).mdifferentiableAt
    (by simp)) ((R.contMDiff_point σ).mdifferentiable (by simp) z)
  have h2 : R.coord σ ∘ R.point σ = id := funext (R.coord_point σ)
  rw [h2, mfderiv_id] at h1
  exact (DFunLike.congr_fun h1 v).symm

theorem frame_coframe (σ : ι) (z : Fin d → ℂ) (v : EuclideanSpace ℝ (Fin (d * 2))) :
    R.frame σ z (R.coframe σ (R.point σ z) v) = v := by
  have h : Function.Surjective (R.frame σ z) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (R.frame σ z).toLinearMap)
      (real d).toLinearEquiv.finrank_eq).1 (Function.LeftInverse.injective
        (g := R.coframe σ (R.point σ z)) (R.coframe_frame σ z))
  obtain ⟨w, rfl⟩ := h v
  rw [R.coframe_frame]

/-- A differential form read in the chart `σ`. -/
def inChart (η : (x : M) → TangentSpace (𝓡 (d * 2)) x [⋀^Fin k]→L[ℝ] ℝ) (σ : ι)
    (z : Fin d → ℂ) : (Fin d → ℂ) [⋀^Fin k]→L[ℝ] ℝ :=
  Manifold.pullback 𝓘(ℝ, Fin d → ℂ) (𝓡 (d * 2)) (R.point σ) η z

/-- The coefficients of a differential form in the charts. -/
def toGlobal (η : (x : M) → TangentSpace (𝓡 (d * 2)) x [⋀^Fin k]→L[ℝ] ℝ) :
    ι → (Fin d → ℂ) → Form d := fun σ z => coeff k (R.inChart η σ z)

theorem isGlobal_toGlobal {η : (x : M) → TangentSpace (𝓡 (d * 2)) x [⋀^Fin k]→L[ℝ] ℝ}
    (hη : Manifold.IsSmoothForm (𝓡 (d * 2)) η) : X.IsGlobal (R.toGlobal η) := by
  have := finiteDimensional_alternating d k
  refine ⟨fun σ => ?_, fun σ τ z hz => ?_⟩
  · exact (LinearMap.toContinuousLinearMap (coeff k)).contDiff.comp
      ((Manifold.isSmoothForm_self_iff _).1 (hη.pullback (R.contMDiff_point σ)))
  · simp only [toGlobal]
    rw [pullback_coeff]
    refine congrArg (coeff k) (ContinuousAlternatingMap.ext fun v => ?_)
    change η _ (fun i => R.frame τ (X.trans σ τ z) (fderiv ℝ (X.trans σ τ) z (v i))) =
      η _ fun i => R.frame σ z (v i)
    rw [← R.frame_trans hz]
    exact form_apply_congr η (R.point_eq_point_iff.2 ⟨hz, rfl⟩).symm _

/-- The form with given coefficients in the charts, at a point of the chart `σ`. -/
def ofChart (k : ℕ) (f : ι → (Fin d → ℂ) → Form d) (σ : ι) :
    (x : M) → TangentSpace (𝓡 (d * 2)) x [⋀^Fin k]→L[ℝ] ℝ :=
  Manifold.pullback (𝓡 (d * 2)) 𝓘(ℝ, Fin d → ℂ) (R.coord σ) fun z => forms d (f σ z) k

theorem ofChart_eq {f : ι → (Fin d → ℂ) → Form d} (hf : X.IsGlobal f) {σ τ : ι} {x : M}
    (hσ : x ∈ (R.chart σ).source) (hτ : x ∈ (R.chart τ).source) :
    R.ofChart k f σ x = R.ofChart k f τ x := by
  obtain ⟨z, rfl⟩ : ∃ z, R.point σ z = x := ⟨_, R.point_symm_chart hσ⟩
  obtain ⟨w, hw⟩ : ∃ w, R.point τ w = R.point σ z := ⟨_, R.point_symm_chart hτ⟩
  obtain ⟨h1, h2⟩ := R.point_eq_point_iff.1 hw.symm
  refine ContinuousAlternatingMap.ext fun (v : Fin k → EuclideanSpace ℝ (Fin (d * 2))) => ?_
  have h3 : ∀ u, R.coframe τ (R.point σ z) u =
      fderiv ℝ (X.trans σ τ) z (R.coframe σ (R.point σ z) u) := fun u => by
    conv_lhs => rw [← R.frame_coframe σ z u, ← R.frame_trans h1]
    rw [← hw, ← h2]
    exact R.coframe_frame _ _ _
  change forms d (f σ (R.coord σ (R.point σ z))) k (fun i => R.coframe σ (R.point σ z) (v i)) =
    forms d (f τ (R.coord τ (R.point σ z))) k fun i => R.coframe τ (R.point σ z) (v i)
  simp only [h3]
  rw [R.coord_point, ← hw, R.coord_point, ← hf.2 σ τ z h1, h2, forms_pullback]
  rfl

/-- The differential form with given coefficients in the charts. -/
def ofGlobal (k : ℕ) (f : ι → (Fin d → ℂ) → Form d) :
    (x : M) → TangentSpace (𝓡 (d * 2)) x [⋀^Fin k]→L[ℝ] ℝ :=
  fun x => R.ofChart k f (R.exists_mem_source x).choose x

theorem isSmoothForm_ofGlobal {f : ι → (Fin d → ℂ) → Form d} (hf : X.IsGlobal f) :
    Manifold.IsSmoothForm (𝓡 (d * 2)) (R.ofGlobal k f) := by
  refine Manifold.isSmoothForm_of_forall_contDiffWithinAt fun x => ?_
  obtain ⟨σ, hσ⟩ := R.exists_mem_source x
  have h1 : ∀ᶠ y in 𝓝 ((extChartAt (𝓡 (d * 2)) x).symm (extChartAt (𝓡 (d * 2)) x x)),
      R.ofGlobal k f y = R.ofChart k f σ y := by
    rw [extChartAt_to_inv]
    filter_upwards [(R.chart σ).open_source.mem_nhds hσ] with y hy
    exact R.ofChart_eq hf (R.exists_mem_source y).choose_spec hy
  have h2 := Manifold.formInChart_eventuallyEq_of_eventuallyEq x (mem_extChartAt_target x) h1
  refine ContDiffWithinAt.congr_of_eventuallyEq ?_ h2 (h2.self_of_nhdsWithin (mem_range_self _))
  have h3 : ContDiff ℝ ∞ fun z => forms d (f σ z) k :=
    (LinearMap.toContinuousLinearMap (LinearMap.proj (R := ℝ)
      (φ := fun q : ℕ => (Fin d → ℂ) [⋀^Fin q]→L[ℝ] ℝ) k ∘ₗ (forms d).toLinearMap)).contDiff.comp
      (hf.1 σ)
  refine Manifold.contDiffWithinAt_formInChart_pullback ?_
    (((Manifold.isSmoothForm_self_iff _).2 h3).contDiffWithinAt (R.coord σ x))
  filter_upwards [(R.chart σ).open_source.mem_nhds hσ] with y hy
  exact R.contMDiffAt_coord hy

theorem toGlobal_ofGlobal {f : ι → (Fin d → ℂ) → Form d} (hf : f ∈ X.globalGr k) :
    R.toGlobal (R.ofGlobal k f) = f := by
  funext σ z
  rw [← coeff_forms (hf.2 σ z)]
  refine congrArg (coeff k) (ContinuousAlternatingMap.ext fun v => ?_)
  have h := R.ofChart_eq (k := k) hf.1 (R.exists_mem_source (R.point σ z)).choose_spec
    (R.point_mem_source σ z)
  change R.ofChart k f _ (R.point σ z) (fun i => R.frame σ z (v i)) = _
  rw [h]
  change forms d (f σ (R.coord σ (R.point σ z))) k
    (fun i => R.coframe σ (R.point σ z) (R.frame σ z (v i))) = _
  simp only [R.coframe_frame, R.coord_point]

theorem toGlobal_injective : Function.Injective (R.toGlobal (k := k)) := fun η η' h => by
  funext x
  obtain ⟨σ, z, rfl⟩ := R.exists_point_eq x
  refine ContinuousAlternatingMap.ext fun (v : Fin k → EuclideanSpace ℝ (Fin (d * 2))) => ?_
  have h1 : R.inChart η σ z = R.inChart η' σ z := Pi.single_injective
    (M := fun q : ℕ => (Fin d → ℂ) [⋀^Fin q]→L[ℝ] ℝ) k (by
      rw [← forms_coeff, ← forms_coeff]
      exact congrArg (forms d) (congrFun (congrFun h σ) z))
  have h2 : ∀ θ : (x : M) → TangentSpace (𝓡 (d * 2)) x [⋀^Fin k]→L[ℝ] ℝ,
      θ (R.point σ z) v = R.inChart θ σ z fun i => R.coframe σ (R.point σ z) (v i) := fun θ =>
    congrArg (θ (R.point σ z)) (funext fun i => (R.frame_coframe σ z (v i)).symm)
  rw [h2, h2, h1]

/-- The smooth forms of degree `k` on the manifold are the global forms of degree `k`. -/
def formEquiv (k : ℕ) :
    Published.Riemannian.smoothForms (n := d * 2) (M := M) ℝ k ≃ₗ[ℝ] X.globalGr k :=
  .ofBijective
    { toFun := fun η => ⟨R.toGlobal η.1, R.isGlobal_toGlobal η.2, fun _ _ => coeff_mem_gr _⟩
      map_add' := fun η θ => Subtype.ext <| funext fun σ => funext fun z =>
        map_add (coeff k) (R.inChart η.1 σ z) (R.inChart θ.1 σ z)
      map_smul' := fun r η => Subtype.ext <| funext fun σ => funext fun z =>
        map_smul (coeff k) r (R.inChart η.1 σ z) }
    ⟨fun _ _ h => Subtype.ext (R.toGlobal_injective (congrArg Subtype.val h)), fun f =>
      ⟨⟨R.ofGlobal k f.1, R.isSmoothForm_ofGlobal f.2.1⟩, Subtype.ext (R.toGlobal_ofGlobal f.2)⟩⟩

end Realization

end Published.Links.SquareIntegrableForm
