/-
Symplectic manifolds as symplectic orbifolds, with the sphere as an example.
-/
import Canon.Geometry.Orbifold.SymplecticAtlas
import Canon.Lemmas.Geometry.Orbifold.ChartIsotropy
import Canon.Lemmas.Manifold.DifferentialForm.Constant
import Canon.Lemmas.Manifold.DifferentialForm.OpensSheaf
import Canon.Lemmas.Manifold.DifferentialForm.PullbackComp
import Canon.Lemmas.Manifold.SubmersionDescent
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Symplectic manifolds are symplectic orbifolds

A manifold with a smooth, closed and non-degenerate two-form is a symplectic orbifold: its charts,
those of the maximal atlas, are charts with trivial groups, and near a common point of two of them
the restriction of one to the domain of the other maps to both.

## Main results

* `SymplecticOrbifoldAtlas.ofManifold`: the atlas of a manifold.
* `SymplecticOrbifoldAtlas.exists_sphere`: the unit sphere of three-space with its area form. The
  complements of two opposite points are domains of charts, of which neither contains the other.
-/

open TopologicalOrbifold TopologicalSpace
open scoped Manifold ContDiff EuclideanSpace

noncomputable section

universe u

namespace SymplecticOrbifoldAtlas

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {e e' : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}

/-- A local coordinate of a manifold as a chart of an orbifold with the trivial group. -/
def coordinateChart (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) : Chart n M :=
  letI : MulAction PUnit (⟨e.target, e.open_target⟩ : Opens (EuclideanSpace ℝ (Fin n))) :=
    { smul := fun _ v => v, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  { domain := ⟨e.source, e.open_source⟩
    Γ := PUnit
    cover := ⟨e.target, e.open_target⟩
    continuousConstSMul := ⟨fun _ => continuous_id⟩
    φ :=
      { toFun := fun x => Quotient.mk _ (e.toHomeomorphSourceTarget x)
        invFun := Quotient.lift e.toHomeomorphSourceTarget.symm fun _ _ ⟨_, h⟩ => h ▸ rfl
        left_inv := e.toHomeomorphSourceTarget.left_inv
        right_inv := Quotient.ind fun v => congrArg _ (e.toHomeomorphSourceTarget.right_inv v)
        continuous_toFun := continuous_quotient_mk'.comp e.toHomeomorphSourceTarget.continuous
        continuous_invFun := e.toHomeomorphSourceTarget.symm.continuous.quotient_lift _ } }

/-- The change of coordinates as a transition between two such charts. -/
def coordinateTransition (h : e.source ⊆ e'.source) :
    (coordinateChart e).Transition (coordinateChart e') where
  f := MonoidHom.id _
  injective_f := Function.injective_id
  lift := e'.toHomeomorphSourceTarget ∘ Set.inclusion h ∘ e.toHomeomorphSourceTarget.symm
  isEmbedding_lift := e'.toHomeomorphSourceTarget.isEmbedding.comp
    ((Topology.IsEmbedding.inclusion h).comp e.toHomeomorphSourceTarget.symm.isEmbedding)
  map_smul _ _ := rfl
  proj_lift v := e'.left_inv (h (e.map_target v.2))

/-- An injective linear map of `ℝⁿ` to itself is bijective. -/
theorem bijective_of_injective {L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (h : Function.Injective L) : Function.Bijective L :=
  ⟨h, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 h⟩

/-- The embedding of a transition between charts of a manifold is the change of coordinates. -/
theorem lift_eq (s : (coordinateChart e).Transition (coordinateChart e'))
    (v : (coordinateChart e).cover) : (s.lift v).1 = e' ((coordinateChart e).proj v) := by
  rw [← s.proj_lift v]
  exact (e'.right_inv (s.lift v).2).symm

variable [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- The projection of a chart of a manifold is smooth. -/
theorem contMDiff_proj (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) :
    ContMDiff (𝓡 n) (𝓡 n) ∞ (coordinateChart e).proj := fun v =>
  (contMDiffAt_symm_of_mem_maximalAtlas he v.2).comp v contMDiff_subtype_val.contMDiffAt

/-- The differentials of the projection of a chart of a manifold are bijective. -/
theorem bijective_mfderiv_proj (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M)
    (v : (coordinateChart e).cover) :
    Function.Bijective (mfderiv (𝓡 n) (𝓡 n) (coordinateChart e).proj v) := by
  have h := mfderiv_comp v
    ((contMDiffAt_of_mem_maximalAtlas he (e.map_target v.2)).mdifferentiableAt (by simp))
    ((contMDiff_proj he).mdifferentiable (by simp) v)
  rw [show e ∘ (coordinateChart e).proj = Subtype.val from funext fun w => e.right_inv w.2,
    Manifold.mfderiv_opens_subtype_val] at h
  exact bijective_of_injective fun a b hab => (DFunLike.congr_fun h a).trans <|
    (congrArg (mfderiv (𝓡 n) (𝓡 n) e ((coordinateChart e).proj v)) hab).trans
      (DFunLike.congr_fun h b).symm

/-- The embedding of a transition between charts of a manifold is smooth. -/
theorem contMDiff_lift (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M)
    (he' : e' ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M)
    (s : (coordinateChart e).Transition (coordinateChart e')) :
    ContMDiff (𝓡 n) (𝓡 n) ∞ s.lift := fun v => by
  refine (ContMDiffAt.subtypeVal_comp_iff _ _ v).1 ?_
  rw [show Subtype.val ∘ s.lift = e' ∘ (coordinateChart e).proj from funext (lift_eq s)]
  refine (contMDiffAt_of_mem_maximalAtlas he' ?_).comp v (contMDiff_proj he v)
  rw [← s.proj_lift v]
  exact e'.map_target (s.lift v).2

/-- The differentials of the embedding of such a transition are bijective. -/
theorem bijective_mfderiv_lift (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M)
    (he' : e' ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M)
    (s : (coordinateChart e).Transition (coordinateChart e')) (v : (coordinateChart e).cover) :
    Function.Bijective (mfderiv (𝓡 n) (𝓡 n) s.lift v) := by
  have h := mfderiv_comp v ((contMDiff_proj he').mdifferentiable (by simp) (s.lift v))
    ((contMDiff_lift he he' s).mdifferentiable (by simp) v)
  rw [show (coordinateChart e').proj ∘ s.lift = (coordinateChart e).proj from
    funext s.proj_lift] at h
  exact bijective_of_injective fun a b hab => (bijective_mfderiv_proj he v).1 <|
    (DFunLike.congr_fun h a).trans <| (congrArg (mfderiv (𝓡 n) (𝓡 n)
      (coordinateChart e').proj (s.lift v)) hab).trans (DFunLike.congr_fun h b).symm

/-- The embedding of such a transition preserves the forms that a form on the manifold induces on
the charts. -/
theorem pullback_lift (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M)
    (he' : e' ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M)
    (s : (coordinateChart e).Transition (coordinateChart e'))
    (η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin 2]→L[ℝ] ℝ)
    {α : (x : (coordinateChart e).cover) → TangentSpace (𝓡 n) x [⋀^Fin 2]→L[ℝ] ℝ}
    {β : (x : (coordinateChart e').cover) → TangentSpace (𝓡 n) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hβ : β = Manifold.pullback (𝓡 n) (𝓡 n) (coordinateChart e').proj η)
    (hα : α = Manifold.pullback (𝓡 n) (𝓡 n) (coordinateChart e).proj η) :
    Manifold.pullback (𝓡 n) (𝓡 n) s.lift β = α := by
  subst hα hβ
  funext v
  rw [Manifold.pullback_pullback_apply ((contMDiff_lift he he' s).mdifferentiable (by simp) v)
    ((contMDiff_proj he').mdifferentiable (by simp) _),
    show (coordinateChart e').proj ∘ s.lift = (coordinateChart e).proj from funext s.proj_lift]

variable [IsManifold (𝓡 n) ∞ M] {η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin 2]→L[ℝ] ℝ}

/-- A smooth, closed, non-degenerate two-form on a manifold induces a symplectic form on the cover
of every chart. -/
theorem exists_form (hs : Manifold.IsSmoothForm (𝓡 n) η) (hc : Manifold.extDeriv (𝓡 n) η = 0)
    (hn : ∀ x (v : TangentSpace (𝓡 n) x), (∀ w, η x ![v, w] = 0) → v = 0)
    {c : Chart n M} (h : c ∈ coordinateChart '' IsManifold.maximalAtlas (𝓡 n) ∞ M) :
    ∃ τ : SymplecticForm (𝓡 n) c.cover,
      τ.toFun = Manifold.pullback (𝓡 n) (𝓡 n) c.proj η := by
  obtain ⟨e, he, rfl⟩ := h
  refine Manifold.exists_symplecticForm (hs.pullback (contMDiff_proj he)) ?_ fun v a ha => ?_
  · rw [Manifold.extDeriv_pullback hs (contMDiff_proj he), hc, Manifold.pullback_zero]
  · have hb := bijective_mfderiv_proj he v
    refine hb.1 ((hn _ _ fun w => ?_).trans (map_zero _).symm)
    obtain ⟨b, rfl⟩ := hb.2 w
    refine Eq.trans (congrArg (η _) (funext fun i => ?_)) (ha b)
    fin_cases i <;> rfl

/-- **Symplectic manifolds.** A Hausdorff manifold with a smooth, closed and non-degenerate
two-form is a symplectic orbifold with trivial groups: its charts are those of the manifold. -/
def ofManifold [T2Space M] (hs : Manifold.IsSmoothForm (𝓡 n) η)
    (hc : Manifold.extDeriv (𝓡 n) η = 0)
    (hn : ∀ x (v : TangentSpace (𝓡 n) x), (∀ w, η x ![v, w] = 0) → v = 0) :
    SymplecticOrbifoldAtlas n M where
  t2Space := inferInstance
  charts := coordinateChart '' IsManifold.maximalAtlas (𝓡 n) ∞ M
  exists_mem_domain x := ⟨_, ⟨chartAt _ x, IsManifold.chart_mem_maximalAtlas x, rfl⟩,
    mem_chart_source _ x⟩
  form _ h := (exists_form hs hc hn h).choose
  contMDiff_smul := by
    rintro _ ⟨e, he, rfl⟩ γ
    exact contMDiff_id
  pullback_smul := by
    rintro _ ⟨e, he, rfl⟩ γ
    funext v
    ext z
    show Manifold.pullback (𝓡 n) (𝓡 n) id _ v z = _
    rw [Manifold.pullback_apply, mfderiv_id]
    rfl
  compatible := by
    rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩ x hx hx'
    have hr : e.restr e'.source ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M :=
      restr_mem_maximalAtlas _ he e'.open_source
    refine ⟨_, ⟨_, hr, rfl⟩, ⟨hx, e'.open_source.interior_eq.symm ▸ hx'⟩,
      coordinateTransition fun y hy => hy.1,
      coordinateTransition fun y hy => interior_subset hy.2,
      ⟨contMDiff_lift hr he _, bijective_mfderiv_lift hr he _, ?_⟩,
      contMDiff_lift hr he' _, bijective_mfderiv_lift hr he' _, ?_⟩
    · exact pullback_lift hr he _ η (exists_form hs hc hn ⟨e, he, rfl⟩).choose_spec
        (exists_form hs hc hn ⟨_, hr, rfl⟩).choose_spec
    · exact pullback_lift hr he' _ η (exists_form hs hc hn ⟨e', he', rfl⟩).choose_spec
        (exists_form hs hc hn ⟨_, hr, rfl⟩).choose_spec
  isotropy := by
    rintro _ ⟨e, -, rfl⟩ _ ⟨e', -, rfl⟩ v w -
    have : Subsingleton (coordinateChart e).Γ := inferInstanceAs (Subsingleton PUnit)
    have : Subsingleton (coordinateChart e').Γ := inferInstanceAs (Subsingleton PUnit)
    exact AdditionalLemmas.Orbifold.nonempty_stabilizer_mulEquiv_of_subsingleton _ _ v w

/-! ### The sphere -/

/-- The two-form `dxᵢ ∧ dxⱼ` on three-space. -/
def coordArea (i j : Fin 3) : EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.alternatizeUncurryFin ((EuclideanSpace.proj i).smulRight
    (ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) ℝ (0 : Fin 1)
      (EuclideanSpace.proj j)))

/-- The two-form on three-space whose value at `x` on `v` and `w` is the determinant of `x`, `v`
and `w`. -/
def detForm (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ :=
  x 0 • coordArea 1 2 + x 1 • coordArea 2 0 + x 2 • coordArea 0 1

theorem detForm_apply (x v w : EuclideanSpace ℝ (Fin 3)) :
    detForm x ![v, w] = (Matrix.of ![x.ofLp, v.ofLp, w.ofLp]).det := by
  have h : ∀ i j, coordArea i j ![v, w] = v i * w j - w i * v j := fun i j => by
    simp [coordArea, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_succ,
      Fin.removeNth_apply]
    ring
  rw [Matrix.det_fin_three]
  simp [detForm, h]
  ring

/-- The area form of the unit sphere of three-space. -/
def sphereArea : (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
    TangentSpace (𝓡 2) p [⋀^Fin 2]→L[ℝ] ℝ :=
  Manifold.pullback (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (↑) detForm

theorem isSmoothForm_sphereArea : Manifold.IsSmoothForm (𝓡 2) sphereArea := by
  refine Manifold.IsSmoothForm.pullback ((Manifold.isSmoothForm_self_iff _).2 ?_)
    contMDiff_coe_sphere
  unfold detForm
  fun_prop

theorem extDeriv_sphereArea : Manifold.extDeriv (𝓡 2) sphereArea = 0 :=
  Manifold.eq_zero_of_finrank_lt (by simp) _

theorem sphereArea_nondegenerate (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (v : TangentSpace (𝓡 2) p) (h : ∀ w, sphereArea p ![v, w] = 0) : v = 0 := by
  have hmem : ∀ a : EuclideanSpace ℝ (Fin 3), a ∈ (mvfderiv (𝓡 2)
      ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) p).range ↔
        p.1 0 * a 0 + p.1 1 * a 1 + p.1 2 * a 2 = 0 := fun a => by
    rw [range_mvfderiv_subtypeVal (n := 2) p, Submodule.mem_orthogonal_singleton_iff_inner_right,
      PiLp.inner_apply, Fin.sum_univ_three]
    simp [mul_comm]
  set a : EuclideanSpace ℝ (Fin 3) := mvfderiv (𝓡 2)
    ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) p v
  have hpa := (hmem a).1 ⟨v, rfl⟩
  have hp : p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 = 1 := by
    have := EuclideanSpace.real_norm_sq_eq p.1
    rw [norm_eq_of_mem_sphere, Fin.sum_univ_three] at this
    linarith
  obtain ⟨w, hw⟩ := (hmem !₂[p.1 1 * a 2 - p.1 2 * a 1, p.1 2 * a 0 - p.1 0 * a 2,
    p.1 0 * a 1 - p.1 1 * a 0]).2 (by simp; ring)
  have h0 : detForm p.1 ![a, !₂[p.1 1 * a 2 - p.1 2 * a 1, p.1 2 * a 0 - p.1 0 * a 2,
      p.1 0 * a 1 - p.1 1 * a 0]] = 0 := by
    rw [← hw]
    refine Eq.trans (congrArg (detForm p.1) (funext fun i => ?_)) (h w)
    fin_cases i <;> rfl
  rw [detForm_apply, Matrix.det_fin_three] at h0
  simp at h0
  have h1 : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 0 := by
    linear_combination h0 + (p.1 0 * a 0 + p.1 1 * a 1 + p.1 2 * a 2) * hpa -
      (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) * hp
  refine injective_mvfderiv_subtypeVal_sphere (n := 2) p ((?_ : a = 0).trans (map_zero _).symm)
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (a 0), sq_nonneg (a 1), sq_nonneg (a 2)]

/-- **The sphere.** The unit sphere of three-space with its area form is a symplectic orbifold with
trivial groups. The complements of two opposite points are domains of charts; they meet, and
neither contains the other. -/
theorem exists_sphere (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ A : SymplecticOrbifoldAtlas 2 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      (∀ c (hc : c ∈ A.charts), Subsingleton c.Γ ∧
        (A.form c hc).toFun = Manifold.pullback (𝓡 2) (𝓡 2) c.proj sphereArea) ∧
      (∃ c ∈ A.charts, (c.domain : Set _) = {p}ᶜ) ∧ ∃ c ∈ A.charts, (c.domain : Set _) = {-p}ᶜ := by
  refine ⟨ofManifold isSmoothForm_sphereArea extDeriv_sphereArea sphereArea_nondegenerate,
    ?_, ⟨_, ⟨_, IsManifold.chart_mem_maximalAtlas (-p), rfl⟩, ?_⟩,
    _, ⟨_, IsManifold.chart_mem_maximalAtlas p, rfl⟩, stereographic'_source (n := 2) (-p)⟩
  · rintro _ ⟨e, he, rfl⟩
    exact ⟨(inferInstance : Subsingleton PUnit), (exists_form isSmoothForm_sphereArea
      extDeriv_sphereArea sphereArea_nondegenerate ⟨e, he, rfl⟩).choose_spec⟩
  · exact (stereographic'_source (n := 2) (-(-p))).trans (by rw [neg_neg])

end SymplecticOrbifoldAtlas

end
