/-
Holomorphic symplectic forms on parametrised subsets of a complex vector space.
-/
import Canon.Lemmas.FurtherTheory.SkeinFloer.Submanifold
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Manifold.HolomorphicSymplecticForm

/-!
# Symplectic forms on parametrised subsets

A field of alternating forms on a complex vector space restricts to a complex manifold mapped to
it.  When in the chart at each point the coefficients of the restriction are holomorphic at that
point, with the cyclic sum of their derivatives zero and only the zero vector pairing to zero with
all vectors, the restriction is a holomorphic symplectic form.

## Main results

* `FurtherTheory.SkeinFloer.isHolomorphicSymplecticForm_restrictForm`
-/

open Set Function Filter Module Manifold Topology FarTopology.SkeinFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.SkeinFloer

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- An alternating bilinear form as an alternating form of degree two. -/
def alternatingForm [FiniteDimensional ℂ V] (β : LinearMap.BilinForm ℂ V) (hβ : β.IsAlt) :
    V [⋀^Fin 2]→L[ℂ] ℂ where
  toFun v := β (v 0) (v 1)
  map_update_add' v i x y := by fin_cases i <;> simp
  map_update_smul' v i c x := by fin_cases i <;> simp
  map_eq_zero_of_eq' v i j h hij := by
    fin_cases i <;> fin_cases j <;> simp_all [hβ _]
  cont := by
    let L : V →L[ℂ] V →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
      ((LinearMap.toContinuousLinearMap : (V →ₗ[ℂ] ℂ) ≃ₗ[ℂ] V →L[ℂ] ℂ).toLinearMap ∘ₗ β)
    show Continuous fun v : Fin 2 → V => L (v 0) (v 1)
    fun_prop

/-- The value of the alternating form of a bilinear form. -/
theorem alternatingForm_apply [FiniteDimensional ℂ V] (β : LinearMap.BilinForm ℂ V) (hβ : β.IsAlt)
    (v : Fin 2 → V) : alternatingForm β hβ v = β (v 0) (v 1) := rfl

variable {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ω M]

/-- The restriction of a field of alternating bilinear forms to a manifold mapped to the space. -/
def restrictForm [FiniteDimensional ℂ V] (β : V → LinearMap.BilinForm ℂ V)
    (hβ : ∀ v, (β v).IsAlt) (j : M → V) (x : M) : TangentSpace 𝓘(ℂ, E) x [⋀^Fin 2]→L[ℂ] ℂ :=
  (alternatingForm (β (j x)) (hβ (j x))).compContinuousLinearMap
    (show TangentSpace 𝓘(ℂ, E) x →L[ℂ] V from mfderiv 𝓘(ℂ, E) 𝓘(ℂ, V) j x)

/-- The differential of a map to a vector space, after the change of coordinates of tangent vectors
to the chart at a point, is the derivative of the map read in that chart. -/
theorem mfderiv_tangentCoordChange {j : M → V} (hj : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, V) ω j) (x₀ : M)
    {z : E} (hz : z ∈ (chartAt E x₀).target) (u : E) :
    mfderiv 𝓘(ℂ, E) 𝓘(ℂ, V) j ((chartAt E x₀).symm z)
        (tangentCoordChange 𝓘(ℂ, E) x₀ ((chartAt E x₀).symm z) ((chartAt E x₀).symm z) u) =
      fderiv ℂ (j ∘ (chartAt E x₀).symm) z u := by
  set c := chartAt E x₀ with hc
  set x := c.symm z with hx
  have hxs : x ∈ c.source := c.map_target hz
  have hcx : c x = z := c.right_inv hz
  have hsymm : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ω c.symm z :=
    (contMDiffOn_chart_symm (I := 𝓘(ℂ, E)) (x := x₀)).contMDiffAt (c.open_target.mem_nhds hz)
  have hg : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, V) (j ∘ c.symm) (c x) := by
    rw [hcx]
    exact ((hj.contMDiffAt (x := c.symm z)).comp z hsymm).mdifferentiableAt (by simp)
  have hcd : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) c x :=
    mdifferentiableAt_atlas (chart_mem_atlas E x₀) hxs
  have he : j =ᶠ[𝓝 x] (j ∘ c.symm) ∘ c := by
    filter_upwards [c.open_source.mem_nhds hxs] with y hy
    simp [c.left_inv hy]
  rw [he.mfderiv_eq, mfderiv_comp x hg hcd, mfderiv_chartAt_eq_tangentCoordChange hxs, hcx,
    mfderiv_eq_fderiv]
  have h1 : tangentCoordChange 𝓘(ℂ, E) x x₀ x (tangentCoordChange 𝓘(ℂ, E) x₀ x x u) = u := by
    rw [tangentCoordChange_comp, tangentCoordChange_self]
    all_goals simp [hxs, ← hc]
  exact congrArg (fderiv ℂ (j ∘ c.symm) z) h1

/-- In a chart the restriction has the coefficients of the form pulled back by the chart. -/
theorem twoFormInChart_restrictForm [FiniteDimensional ℂ V] {β : V → LinearMap.BilinForm ℂ V}
    (hβ : ∀ v, (β v).IsAlt) {j : M → V} (hj : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, V) ω j) (x₀ : M) {z : E}
    (hz : z ∈ (chartAt E x₀).target) (v : Fin 2 → E) :
    twoFormInChart x₀ (restrictForm β hβ j) z v =
      pullbackCoeff β (j ∘ (chartAt E x₀).symm) (v 0) (v 1) z := by
  rw [pullbackCoeff, ← mfderiv_tangentCoordChange hj x₀ hz, ← mfderiv_tangentCoordChange hj x₀ hz]
  rfl

/-- A family of alternating forms on a finite-dimensional space is as smooth as its values. -/
theorem contDiffAt_alternating {n : ℕ∞ω} {k : ℕ} [FiniteDimensional ℂ E] {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℂ G] {f : G → E [⋀^Fin k]→L[ℂ] ℂ} {z : G}
    (h : ∀ v, ContDiffAt ℂ n (fun y => f y v) z) : ContDiffAt ℂ n f z := by
  let b := Module.finBasis ℂ E
  let ev : (E [⋀^Fin k]→L[ℂ] ℂ) →ₗ[ℂ] (Fin k → Fin (finrank ℂ E)) → ℂ :=
    { toFun := fun a i => a fun j => b (i j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hev : LinearMap.ker ev = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun a ha => ContinuousAlternatingMap.toAlternatingMap_injective ?_
    exact Basis.ext_alternating b fun v _ => congrFun ha v
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective ev hev
  have hfg : f = fun y => g.toContinuousLinearMap (ev (f y)) :=
    funext fun y => (LinearMap.congr_fun hg (f y)).symm
  rw [hfg]
  exact g.toContinuousLinearMap.contDiff.contDiffAt.comp z (contDiffAt_pi.2 fun i => h _)

/-- The coefficients of a pulled back form after a change of coordinates. -/
theorem pullbackCoeff_comp (β : V → LinearMap.BilinForm ℂ V) {χ : E → V} {τ : E → E} {y : E}
    (hχ : DifferentiableAt ℂ χ (τ y)) (hτ : DifferentiableAt ℂ τ y) {ι : Type*} [Fintype ι]
    (b : Basis ι ℂ E) (u v : E) :
    pullbackCoeff β (χ ∘ τ) u v y = ∑ i, ∑ k, b.repr (fderiv ℂ τ y u) i *
      (b.repr (fderiv ℂ τ y v) k * pullbackCoeff β χ (b i) (b k) (τ y)) := by
  have h : ∀ w, fderiv ℂ (χ ∘ τ) y w = ∑ i, b.repr (fderiv ℂ τ y w) i • fderiv ℂ χ (τ y) (b i) := by
    intro w
    rw [fderiv_comp y hχ hτ, ContinuousLinearMap.comp_apply]
    conv_lhs => rw [← b.sum_repr (fderiv ℂ τ y w), map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  simp only [pullbackCoeff, h, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, comp_apply]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  ring

/-- **The restriction is symplectic** when in the chart at each point it is holomorphic, closed and
nondegenerate at that point. -/
theorem isHolomorphicSymplecticForm_restrictForm [FiniteDimensional ℂ V] [FiniteDimensional ℂ E]
    {β : V → LinearMap.BilinForm ℂ V} (hβ : ∀ v, (β v).IsAlt) {j : M → V}
    (hj : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, V) ω j)
    (hana : ∀ (x : M) (u v : E),
      AnalyticAt ℂ (pullbackCoeff β (j ∘ (chartAt E x).symm) u v) (chartAt E x x))
    (hcl : ∀ (x : M) (u v w : E),
      fderiv ℂ (pullbackCoeff β (j ∘ (chartAt E x).symm) v w) (chartAt E x x) u +
        fderiv ℂ (pullbackCoeff β (j ∘ (chartAt E x).symm) w u) (chartAt E x x) v +
        fderiv ℂ (pullbackCoeff β (j ∘ (chartAt E x).symm) u v) (chartAt E x x) w = 0)
    (hnd : ∀ (x : M) (u : E),
      (∀ v, pullbackCoeff β (j ∘ (chartAt E x).symm) u v (chartAt E x x) = 0) → u = 0) :
    IsHolomorphicSymplecticForm (restrictForm (E := E) β hβ j) := by
  have key : ∀ (x₀ : M) (v : Fin 2 → E), EqOn (fun z => twoFormInChart x₀ (restrictForm β hβ j) z v)
      (pullbackCoeff β (j ∘ (chartAt E x₀).symm) (v 0) (v 1)) (chartAt E x₀).target :=
    fun x₀ v z hz => twoFormInChart_restrictForm hβ hj x₀ hz v
  have hjc : ∀ (x : M), ∀ z ∈ (chartAt E x).target,
      ContDiffAt ℂ ω (j ∘ (chartAt E x).symm) z := fun x z hz =>
    ((hj.contMDiffAt (x := (chartAt E x).symm z)).comp z
      ((contMDiffOn_chart_symm (I := 𝓘(ℂ, E)) (x := x)).contMDiffAt
        ((chartAt E x).open_target.mem_nhds hz))).contDiffAt
  refine ⟨⟨fun x₀ z hz => (contDiffAt_alternating fun v => ?_).contDiffWithinAt,
    fun x u hu => hnd x u fun w => ?_⟩, fun x => ?_⟩
  · replace hz : z ∈ (chartAt E x₀).target := by simpa using hz
    set c₀ := chartAt E x₀
    set x := c₀.symm z
    set c := chartAt E x
    have hx : c₀ x = z := c₀.right_inv hz
    let τ : E → E := c ∘ c₀.symm
    have hU : (c₀.symm.trans c).source ∈ 𝓝 z :=
      (c₀.symm.trans c).open_source.mem_nhds ⟨hz, mem_chart_source E x⟩
    have hτ : ContDiffOn ℂ ω τ (c₀.symm.trans c).source := by
      rw [← contMDiffOn_iff_contDiffOn]
      exact (contMDiffOn_chart (I := 𝓘(ℂ, E)) (x := x)).comp
        ((contMDiffOn_chart_symm (I := 𝓘(ℂ, E)) (x := x₀)).mono fun y hy => hy.1)
        fun y hy => hy.2
    have he : (fun y => twoFormInChart x₀ (restrictForm β hβ j) y v) =ᶠ[𝓝 z] fun y =>
        ∑ i, ∑ k, (finBasis ℂ E).repr (fderiv ℂ τ y (v 0)) i *
          ((finBasis ℂ E).repr (fderiv ℂ τ y (v 1)) k *
            pullbackCoeff β (j ∘ c.symm) (finBasis ℂ E i) (finBasis ℂ E k) (τ y)) := by
      filter_upwards [hU] with y hy
      have hj' : j ∘ c₀.symm =ᶠ[𝓝 y] (j ∘ c.symm) ∘ τ := by
        filter_upwards [(c₀.symm.trans c).open_source.mem_nhds hy] with w hw
        exact congrArg j (c.left_inv (x := c₀.symm w) hw.2).symm
      refine (key x₀ v hy.1).trans ?_
      rw [← pullbackCoeff_comp β
        ((hjc x (τ y) (c.map_source hy.2)).differentiableAt (by simp))
        ((hτ.contDiffAt ((c₀.symm.trans c).open_source.mem_nhds hy)).differentiableAt (by simp)),
        pullbackCoeff, pullbackCoeff, hj'.fderiv_eq, hj'.eq_of_nhds]
    refine ContDiffAt.congr_of_eventuallyEq ?_ he
    have hd : ∀ u, ContDiffAt ℂ ω (fun y => fderiv ℂ τ y u) z := fun u =>
      ((hτ.contDiffAt hU).fderiv_right (m := ω) (by simp)).clm_apply contDiffAt_const
    have hb : ∀ u i, ContDiffAt ℂ ω (fun y => (finBasis ℂ E).repr (fderiv ℂ τ y u) i) z :=
      fun u i => ((finBasis ℂ E).coord i).toContinuousLinearMap.contDiff.contDiffAt.comp z (hd u)
    refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun k _ => (hb _ i).mul ((hb _ k).mul ?_)
    have hτz : τ z = c x := rfl
    exact ((hτz ▸ (hana x _ _).contDiffAt : ContDiffAt ℂ ω _ (τ z))).comp z (hτ.contDiffAt hU)
  · have hx : chartAt E x x ∈ (chartAt E x).target := mem_chart_target E x
    have h := mfderiv_tangentCoordChange hj x hx
    rw [(chartAt E x).left_inv (mem_chart_source E x)] at h
    have h' : ∀ u : E, mfderiv 𝓘(ℂ, E) 𝓘(ℂ, V) j x u =
        fderiv ℂ (j ∘ (chartAt E x).symm) (chartAt E x x) u := fun u => by
      rw [← h, tangentCoordChange_self (by simp)]
    have hu' : β (j x) (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, V) j x u) (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, V) j x w) = 0 :=
      hu w
    have e := (congrArg₂ (fun a b : V => β (j x) a b) (h' u) (h' w)).symm.trans hu'
    rwa [show j x = (j ∘ (chartAt E x).symm) (chartAt E x x) from
      congrArg j ((chartAt E x).left_inv (mem_chart_source E x)).symm] at e
  · have hx : chartAt E x x ∈ (chartAt E x).target := mem_chart_target E x
    have ht : (chartAt E x).target ∈ 𝓝 (chartAt E x x) := (chartAt E x).open_target.mem_nhds hx
    have hc : extChartAt 𝓘(ℂ, E) x x = chartAt E x x := by simp
    have hk : ∀ v : Fin 2 → E, (fun z => twoFormInChart x (restrictForm β hβ j) z v)
        =ᶠ[𝓝 (chartAt E x x)] pullbackCoeff β (j ∘ (chartAt E x).symm) (v 0) (v 1) := fun v => by
      filter_upwards [ht] with z hz using key x v hz
    have hdiff : DifferentiableAt ℂ (twoFormInChart x (restrictForm β hβ j)) (chartAt E x x) :=
      (contDiffAt_alternating (n := 1) fun v =>
        (hana x (v 0) (v 1)).contDiffAt.congr_of_eventuallyEq (hk v)).differentiableAt (by simp)
    rw [hc]
    ext v
    rw [extDeriv_apply hdiff]
    simp only [(hk _).fderiv_eq]
    have h := hcl x (v 0) (v 1) (v 2)
    have hanti : pullbackCoeff β (j ∘ (chartAt E x).symm) (v 0) (v 2) =
        -pullbackCoeff β (j ∘ (chartAt E x).symm) (v 2) (v 0) := by
      funext z
      simp only [pullbackCoeff, Pi.neg_apply]
      exact ((hβ _).neg_eq _ _).symm
    have e0 : ∀ i : Fin 3, pullbackCoeff β (j ∘ (chartAt E x).symm) (i.removeNth v 0)
        (i.removeNth v 1) = ![pullbackCoeff β (j ∘ (chartAt E x).symm) (v 1) (v 2),
          pullbackCoeff β (j ∘ (chartAt E x).symm) (v 0) (v 2),
          pullbackCoeff β (j ∘ (chartAt E x).symm) (v 0) (v 1)] i := fun i => by
      fin_cases i <;> rfl
    simp only [e0]
    refine (Fin.sum_univ_three _).trans ?_
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hanti, fderiv_neg,
      neg_apply]
    simpa [add_assoc, add_comm] using h

/-- Around a point where a subset is symplectic there is a chart in which, at that point, the form
is holomorphic, closed and nondegenerate. -/
theorem exists_symplecticChart {n : ℕ} [FiniteDimensional ℂ V] {S : Set V}
    {β : V → LinearMap.BilinForm ℂ V} (x : S) (h : IsSymplecticAt n S β x) :
    ∃ e ∈ immersedCharts ((Fin n → ℂ) × (Fin n → ℂ)) (Subtype.val : S → V), x ∈ e.source ∧
      (∀ u v, AnalyticAt ℂ (pullbackCoeff β (Subtype.val ∘ e.symm) u v) (e x)) ∧
      (∀ u v w, fderiv ℂ (pullbackCoeff β (Subtype.val ∘ e.symm) v w) (e x) u +
        fderiv ℂ (pullbackCoeff β (Subtype.val ∘ e.symm) w u) (e x) v +
        fderiv ℂ (pullbackCoeff β (Subtype.val ∘ e.symm) u v) (e x) w = 0) ∧
      ∀ u, (∀ v, pullbackCoeff β (Subtype.val ∘ e.symm) u v (e x) = 0) → u = 0 := by
  obtain ⟨χ, hχ, hana, hcl, hnd⟩ := h
  obtain ⟨e, he, hx, h0, heq⟩ := exists_mem_immersedCharts (j := (Subtype.val : S → V))
    IsEmbedding.subtypeVal (x := x) (χ := χ) (by rwa [Subtype.range_coe])
  have ht : e.target ∈ 𝓝 0 := e.open_target.mem_nhds (h0 ▸ e.map_source hx)
  have hk : ∀ u v, pullbackCoeff β (Subtype.val ∘ e.symm) u v =ᶠ[𝓝 0] pullbackCoeff β χ u v := by
    intro u v
    filter_upwards [ht] with z hz
    have h1 : (Subtype.val ∘ e.symm : _ → V) =ᶠ[𝓝 z] χ :=
      eventually_of_mem (e.open_target.mem_nhds hz) heq
    rw [pullbackCoeff, pullbackCoeff, h1.fderiv_eq, h1.eq_of_nhds]
  refine ⟨e, he, hx, fun u v => ?_, fun u v w => ?_, fun u hu => hnd u fun v => ?_⟩
  · rw [h0]
    exact (hana u v).congr (hk u v).symm
  · rw [h0, (hk v w).fderiv_eq, (hk w u).fderiv_eq, (hk u v).fderiv_eq]
    exact hcl u v w
  · rw [← (hk u v).eq_of_nhds, ← h0]
    exact hu v

end FurtherTheory.SkeinFloer

end
