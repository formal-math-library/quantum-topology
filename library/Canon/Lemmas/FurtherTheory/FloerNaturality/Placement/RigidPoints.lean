/-
Points of a compact Riemann surface at which only constants have simple poles.
-/
import Canon.Lemmas.FloerAnalysis.Diag.FormPrimitives
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.PolarDimension

/-!
# Rigid points

Finitely many points of a compact connected Riemann surface are rigid when the functions with at
most simple poles at them are constant.  By the residue theorem and its converse this means that
the holomorphic forms take all values at the points; then no non-constant sphere of the symmetric
product passes through the tuple of the points.

## Main definitions

* `FurtherTheory.FloerNaturality.Placement.IsRigid p`: the points `p` are rigid.

## Main results

* `FurtherTheory.FloerNaturality.Placement.isRigid_iff`: rigidity by the values of the forms.
* `FurtherTheory.FloerNaturality.Placement.IsRigid.sphere_eq`: there are no spheres.
* `FurtherTheory.FloerNaturality.Placement.isRigid_of_det_ne_zero`: rigidity from primitives.
-/

open Filter Set Topology Function FloerAnalysis.Diag StableMappingClass.Moduli RiemannSurface
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.FloerNaturality.Placement

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {ι : Type*}

/-- The points `p` are *rigid*: the functions which are holomorphic but for at most simple poles
at them are constant. -/
def IsRigid (p : ι → S) : Prop :=
  ∀ F ∈ polarFunctions (κ := Empty) Empty.elim p, ∃ a : ℂ, ∀ x ∉ range p, F x = a

variable [RiemannSurface S]

section Forms

variable [CompactSpace S] [ConnectedSpace S] [Fintype ι] {p : ι → S}

/-- **Rigidity by forms.**  Points are rigid exactly when the holomorphic forms take all values at
them. -/
theorem isRigid_iff (hp : Injective p) : IsRigid p ↔ Surjective (formValues p) := by
  classical
  constructor
  · intro h
    rw [← LinearMap.range_eq_top]
    by_contra hne
    obtain ⟨φ, hφ, hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    have hval : ∀ v : ι → ℂ, φ v = ∑ j, φ (Pi.single j 1) * v j := fun v => by
      conv_lhs => rw [← Finset.univ_sum_single v]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show (Pi.single j (v j) : ι → ℂ) = v j • Pi.single j (1 : ℂ) by
        rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]
    obtain ⟨F, hF⟩ := (exists_residue_eq_iff hp fun j => φ (Pi.single j 1)).2 fun θ => by
      rw [← hval]
      exact hker ⟨θ, rfl⟩
    obtain ⟨a, ha⟩ := h F F.2
    have hres : residueMap (κ := Empty) Empty.elim p F = 0 := by
      refine funext fun j => Tendsto.limUnder_eq
        (tendsto_mul_of_principalPart (g := fun _ => a) continuousAt_const ?_)
      filter_upwards [(tendsto_chartAt_symm_punctured (p j)).eventually
        (eventually_notMem_range j)] with w hw
      rw [Pi.zero_apply, zero_div, zero_add]
      exact ha _ hw
    refine hφ (LinearMap.ext fun v => ?_)
    rw [hval, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← congrFun hF j, hres, Pi.zero_apply, zero_mul]
  · intro h F hF
    have hres : residueMap (κ := Empty) Empty.elim p ⟨F, hF⟩ = 0 := by
      refine funext fun j => ?_
      obtain ⟨θ, hθ⟩ := h (Pi.single j 1)
      have := sum_residue_mul_formValues_eq_zero hp ⟨F, hF⟩ θ
      rw [hθ, Finset.sum_eq_single j (fun i _ hi => by rw [Pi.single_eq_of_ne hi, mul_zero])
        fun hj => absurd (Finset.mem_univ j) hj, Pi.single_eq_same, mul_one] at this
      exact this
    obtain ⟨g, hg⟩ := (range_componentFunctions (p := p)).ge (LinearMap.mem_ker.2 hres)
    obtain ⟨x₀⟩ := (inferInstance : Nonempty S)
    refine ⟨g x₀, fun x hx => ?_⟩
    have hx' := congrFun (congrArg Subtype.val hg) x
    refine hx'.symm.trans ((indicator_of_mem (show x ∈ (range p)ᶜ from hx)
      fun y : S => g y).trans (congrArg g ?_))
    exact ConnectedComponents.coe_eq_coe'.2 (by
      rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial)

end Forms

omit [RiemannSurface S] in
/-- A form read in the chart at a point is the form of another chart times the derivative. -/
theorem form_eq_mul_coordDeriv {θ : atlas ℂ S → ℂ → ℂ} (hθ : θ ∈ holomorphicOneForms S)
    (e : atlas ℂ S) {t : S} (ht : t ∈ e.1.source) :
    θ ⟨chartAt ℂ t, chart_mem_atlas ℂ t⟩ (chartAt ℂ t t) = θ e (e.1 t) * coordDeriv e.1 t := by
  have hz : chartAt ℂ t t ∈ ((chartAt ℂ t).symm.trans e.1).source :=
    ⟨mem_chart_target ℂ t, by
      show (chartAt ℂ t).symm (chartAt ℂ t t) ∈ e.1.source
      rwa [(chartAt ℂ t).left_inv (mem_chart_source ℂ t)]⟩
  refine ((hθ e ⟨chartAt ℂ t, chart_mem_atlas ℂ t⟩).2.2 _ hz).trans ?_
  congr 2
  exact congrArg e.1 ((chartAt ℂ t).left_inv (mem_chart_source ℂ t))

/-- A holomorphic form has a system of local primitives. -/
theorem exists_primitives {θ : atlas ℂ S → ℂ → ℂ} (hθ : θ ∈ holomorphicOneForms S) :
    ∃ h : S → S → ℂ, IsPrimitiveSystem h ∧ ∀ t, coordDeriv (h t) t =
      θ ⟨chartAt ℂ t, chart_mem_atlas ℂ t⟩ (chartAt ℂ t t) := by
  refine exists_isPrimitiveSystem fun s => ?_
  set e : atlas ℂ S := ⟨chartAt ℂ s, chart_mem_atlas ℂ s⟩
  refine ⟨fun t => θ e (e.1 t), e.1, ?_⟩
  filter_upwards [e.1.open_source.mem_nhds (mem_chart_source ℂ s)] with t ht
  have hc : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e.1 t := (contMDiffAt_of_mem_maximalAtlas (n := ω)
    (IsManifold.chart_mem_maximalAtlas s) ht).mdifferentiableAt (by simp)
  exact ⟨(mdifferentiableAt_iff_differentiableAt.2 ((hθ e e).1.differentiableAt
    (e.1.open_target.mem_nhds (e.1.map_source ht)))).comp t hc, hc, form_eq_mul_coordDeriv hθ e ht⟩

/-- A system of local primitives is one of a holomorphic form. -/
theorem exists_form {h : S → S → ℂ} (hh : IsPrimitiveSystem h) :
    ∃ θ ∈ holomorphicOneForms S, ∀ t, θ ⟨chartAt ℂ t, chart_mem_atlas ℂ t⟩ (chartAt ℂ t t) =
      coordDeriv (h t) t := by
  classical
  set θ : atlas ℂ S → ℂ → ℂ := fun e =>
    e.1.target.indicator fun z => deriv (h (e.1.symm z) ∘ e.1.symm) z with hθ
  have hval : ∀ (e : atlas ℂ S) {z : ℂ}, z ∈ e.1.target →
      θ e z = deriv (h (e.1.symm z) ∘ e.1.symm) z := fun e z hz => indicator_of_mem hz _
  have hmax : ∀ e : atlas ℂ S, e.1 ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S := fun e =>
    IsManifold.subset_maximalAtlas e.2
  have hloc : ∀ (e : atlas ℂ S) {z : ℂ}, z ∈ e.1.target → ∀ᶠ v in 𝓝 z,
      DifferentiableAt ℂ (h (e.1.symm z) ∘ e.1.symm) v ∧
        θ e v = deriv (h (e.1.symm z) ∘ e.1.symm) v := fun e z hz => by
    filter_upwards [(e.1.continuousAt_symm hz).eventually (hh (e.1.symm z)),
      e.1.open_target.mem_nhds hz] with v hv hvt
    obtain ⟨hd, c, hc⟩ := hv
    refine ⟨?_, ?_⟩
    · have := differentiableAt_comp_symm (hmax e) (e.1.map_target hvt) hd
      rwa [e.1.right_inv hvt] at this
    · rw [hval e hvt]
      have : h (e.1.symm v) ∘ e.1.symm =ᶠ[𝓝 v] fun y => (h (e.1.symm z) ∘ e.1.symm) y + c := by
        filter_upwards [(e.1.continuousAt_symm hvt).eventually hc] with y hy using hy
      rw [this.deriv_eq, deriv_add_const]
  refine ⟨θ, fun e e' => ⟨fun z hz => ?_, fun z hz => indicator_of_notMem hz _,
    fun z hz => ?_⟩, fun t => ?_⟩
  · have hd : DifferentiableAt ℂ (deriv (h (e.1.symm z) ∘ e.1.symm)) z :=
      ((Complex.analyticAt_iff_eventually_differentiableAt.2
        ((hloc e hz).mono fun v hv => hv.1)).deriv).differentiableAt
    exact (hd.congr_of_eventuallyEq
      ((hloc e hz).mono fun v hv => hv.2)).differentiableWithinAt
  · set v := (e'.1.symm.trans e.1) z with hv
    have hvt : v ∈ e.1.target := (e'.1.symm.trans e.1).map_source hz |>.1
    have hvs : e.1.symm v = e'.1.symm z := e.1.left_inv hz.2
    rw [hval e' hz.1, hval e hvt, hvs]
    have he : h (e'.1.symm z) ∘ e'.1.symm =ᶠ[𝓝 z]
        (h (e'.1.symm z) ∘ e.1.symm) ∘ (e'.1.symm.trans e.1) := by
      filter_upwards [(e'.1.symm.trans e.1).open_source.mem_nhds hz] with y hy
      exact congrArg (h (e'.1.symm z)) (e.1.left_inv hy.2).symm
    have hd : DifferentiableAt ℂ (h (e'.1.symm z) ∘ e.1.symm) v := by
      have := (hloc e hvt).self_of_nhds.1
      rwa [hvs] at this
    rw [he.deriv_eq, deriv_comp z hd (differentiableAt_transition e e' hz)]
  · rw [hval _ (mem_chart_target ℂ t), (chartAt ℂ t).left_inv (mem_chart_source ℂ t)]
    rfl

variable [CompactSpace S] [ConnectedSpace S] {d : ℕ} {p : Fin d → S}

/-- **No sphere passes through rigid points.** -/
theorem IsRigid.sphere_eq (h : IsRigid p) (hp : Injective p)
    {u v : ℂ → SymmetricProductSpace S d} (hu : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) u)
    (hv : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) v) (huv : ∀ z : ℂ, z ≠ 0 → u z = v z⁻¹)
    (h0 : u 0 = SymmetricProductSpace.mk p) (z : ℂ) : u z = u 0 := by
  choose θ hθ using fun i : Fin d => (isRigid_iff hp).1 h (Pi.single i 1)
  choose H hH hval using fun i => exists_primitives (θ i).2
  refine eq_apply_zero_of_det_ne_zero hH ?_ hu hv huv h0 z
  rw [show (Matrix.of fun i k => deriv (H i (p k) ∘ (chartAt ℂ (p k)).symm)
      (chartAt ℂ (p k) (p k))) = 1 from ?_]
  · simp
  · ext i k
    refine (hval i (p k)).trans ((congrFun (hθ i) k).trans ?_)
    rw [Matrix.one_apply, Pi.single_apply]
    simp only [eq_comm]

/-- **Rigidity from primitives.**  Points at which the forms of some primitives have a non-zero
determinant are rigid. -/
theorem isRigid_of_det_ne_zero (hp : Injective p) {h : Fin d → S → S → ℂ}
    (hh : ∀ i, IsPrimitiveSystem (h i))
    (hdet : (Matrix.of fun i k => coordDeriv (h i (p k)) (p k)).det ≠ 0) : IsRigid p := by
  refine (isRigid_iff hp).2 fun v => ?_
  choose θ hθ hval using fun i => exists_form (hh i)
  set A := Matrix.of fun i k => coordDeriv (h i (p k)) (p k)
  have hA : IsUnit A.det := isUnit_iff_ne_zero.2 hdet
  refine ⟨∑ i, (Matrix.vecMul v A⁻¹) i • ⟨θ i, hθ i⟩, ?_⟩
  have hform : ∀ i, formValues p ⟨θ i, hθ i⟩ = A i := fun i => funext fun k => hval i (p k)
  rw [map_sum]
  simp only [map_smul, hform]
  have : (∑ i, (Matrix.vecMul v A⁻¹) i • A i) = Matrix.vecMul (Matrix.vecMul v A⁻¹) A := by
    funext k
    simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
  rw [this, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hA, Matrix.vecMul_one]

end FurtherTheory.FloerNaturality.Placement

end
