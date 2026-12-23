/-
The circles of a bend on the surface of a collar.
-/
import Canon.Lemmas.FloerAnalysis.Diag.SmoothDiagram
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Grid.Proofs.BendCircles

/-!
# The circles of a bend on a collared surface

Let `C : X × ℝ → M` be a collar of the frontier of a bend.  The two circles of the bend lift to
smoothly embedded circles of `X` which meet in one point, and there they are the axes of a chart
of `X`, given by the two plane coordinates of the model.

## Main results

* `FloerAnalysis.Grid.IsBendIn.exists_circle`: the lifts;
* `FloerAnalysis.Grid.IsBendIn.exists_axes_chart`: the chart;
* `FloerAnalysis.Grid.exists_isCrossingChart_of_axes`: a chart with two axes gives a crossing
  chart on an embedded surface.
-/

noncomputable section

open Set Filter Metric Function Canon Canon.BirthModel Bridge.Stable Module
open scoped Manifold ContDiff Topology

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Grid

open FurtherProofs.RationalSurgery
open FloerAnalysis.BendLevel FloerAnalysis.Diag

attribute [local instance] finrank_real_complex_fact'

@[reducible] private def E2 := EuclideanSpace ℝ (Fin 2)

@[reducible] private def E3 := EuclideanSpace ℝ (Fin 3)

/-- A chart of a surface in which two sets are the axes gives a crossing chart of their images
under an embedding. -/
theorem exists_isCrossingChart_of_axes {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
    {ι : X → M} (hι : Topology.IsEmbedding ι) {A B : Set X} {c : OpenPartialHomeomorph X E2}
    {x : X} (hx : x ∈ c.source) (hc0 : c x = 0) (hA : ∀ᶠ z in 𝓝 x, z ∈ A ↔ c z 1 = 0)
    (hB : ∀ᶠ z in 𝓝 x, z ∈ B ↔ c z 0 = 0) :
    ∃ cc, Manifold3.IsCrossingChart (range ι) (ι '' A) (ι '' B) (ι x) cc := by
  have h0t : (0 : E2) ∈ c.target := hc0 ▸ c.map_source hx
  have hev : ∀ᶠ v in 𝓝 (0 : E2), v ∈ c.target ∧ (c.symm v ∈ A ↔ c (c.symm v) 1 = 0) ∧
      (c.symm v ∈ B ↔ c (c.symm v) 0 = 0) := by
    have ht : Tendsto c.symm (𝓝 (0 : E2)) (𝓝 x) := by
      have := (c.symm.continuousAt h0t).tendsto
      rwa [show c.symm 0 = x by rw [← hc0, c.left_inv hx]] at this
    filter_upwards [c.open_target.mem_nhds h0t, ht.eventually hA, ht.eventually hB] with v h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  set T : E2 ≃ₜ ℂ := Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.trans
    (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne'))
  have hTs : ∀ z : ℂ, T.symm z = Complex.orthonormalBasisOneI.repr (r • z) := fun z =>
    T.symm_apply_eq.2 (by simp [T, hr.ne'])
  have hTball : ∀ z ∈ ball (0 : ℂ) 1, T.symm z ∈ ball (0 : E2) r := fun z hz => by
    rw [mem_ball_zero_iff] at hz ⊢
    rw [hTs, LinearIsometryEquiv.norm_map, norm_smul, Real.norm_of_nonneg hr.le]
    nlinarith
  set c' := ((c.transHomeomorph T).symm.restrOpen (ball 0 1) isOpen_ball).symm
  have hsymm : ∀ z, c'.symm z = c.symm (T.symm z) := fun z => rfl
  have htgt : c'.target = ball 0 1 := by
    show (c.transHomeomorph T).target ∩ ball 0 1 = ball 0 1
    refine inter_eq_right.2 fun z hz => ?_
    simpa using (hball _ (hTball z hz)).1
  refine ⟨hι.toHomeomorph.symm.transOpenPartialHomeomorph c', by simpa using htgt, ?_,
    fun z hz => ?_⟩
  · show ι (c'.symm 0) = ι x
    rw [hsymm, hTs, smul_zero, map_zero, ← hc0, c.left_inv hx]
  · obtain ⟨h1, h2, h3⟩ := hball _ (hTball z hz)
    show (ι (c'.symm z) ∈ ι '' A ↔ _) ∧ (ι (c'.symm z) ∈ ι '' B ↔ _)
    rw [hsymm, hι.injective.mem_set_image, hι.injective.mem_set_image, h2, h3, c.right_inv h1,
      hTs]
    simp [hr.ne']

namespace IsBendIn

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {U V : Set M} {ψ : OpenPartialHomeomorph M Space} {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace E2 X] [IsManifold (𝓡 2) ∞ X] {C : X × ℝ → M}

variable (h : IsBendIn U V ψ) (hC : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ C)
  (hCi : Injective C) (hlev : range (level C) = frontier V)

include h hC hCi hlev

/-- A loop of the model lifts to a smoothly embedded circle of the surface. -/
theorem exists_circle {σ : ℝ} {i : Fin 3} (hi : i = 1 ∧ σ = 1 ∨ i = 2 ∧ σ = -1) :
    ∃ a : Circle → X, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ a ∧
      ∀ u, level C (a u) = ψ.symm (ovalLoop σ i u) := by
  have hσ : σ ^ 2 = 1 := by rcases hi with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
  have hi0 : i ≠ 0 := by rcases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  choose a ha using fun u : Circle =>
    hlev.ge (h.symm_mem_frontier_bend (p := ovalLoop σ i u) (ovalLoop_spec hi u).1)
  have hψs : ContMDiff (𝓡 3) (𝓡 3) ∞ ψ.symm := contMDiffOn_univ.1
    (h.target_eq ▸ contMDiffOn_symm_of_mem_maximalAtlas h.mem_maximalAtlas)
  set α : Circle → M := fun u => ψ.symm (ovalLoop σ i u)
  have hα : ContMDiff (𝓡 1) (𝓡 3) ∞ α := hψs.comp (contMDiff_ovalLoop σ i)
  have hαd : ∀ u, Injective (mfderiv (𝓡 1) (𝓡 3) α u) := fun u => by
    have h1 : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun v : Circle => (v : ℂ)) u :=
      (contMDiff_coe_sphere (n := 1) (m := ∞) u).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Space) (ovalDisc σ i) (u : ℂ) :=
      ((contDiff_ovalDisc σ i).contMDiff _).mdifferentiableAt (by simp)
    have h3 : mfderiv (𝓡 1) (𝓡 3) α u = (mfderiv (𝓡 3) (𝓡 3) ψ.symm (ovalLoop σ i u)).comp
        (mfderiv (𝓡 1) 𝓘(ℝ, Space) (ovalDisc σ i ∘ (fun v : Circle => (v : ℂ))) u) :=
      mfderiv_comp u (hψs.mdifferentiable (by simp) _) (h2.comp u h1)
    rw [h3, mfderiv_comp u h2 h1, mfderiv_eq_fderiv]
    refine Injective.comp (g := ⇑(mfderiv (𝓡 3) (𝓡 3) ψ.symm (ovalLoop σ i u))) ?_
      ((fderiv_ovalDisc_injective hσ hi0 (Circle.norm_coe u).le).comp
      ?_)
    · exact ((Manifold.isLocalDiffeomorphAt_chart_symm h.mem_maximalAtlas
        (h.mem_target (ovalLoop σ i u))).bijective_mfderiv (by simp)).1
    · convert! injective_mvfderiv_subtypeVal_sphere (n := 1) u
  have has : ContMDiff (𝓡 1) (𝓡 2) ∞ a := fun u => by
    obtain ⟨Ψ, hq, hΨ⟩ := hC (a u, 0)
    have hu : α u = C (a u, 0) := (ha u).symm
    have hαu : α u ∈ Ψ.target := by rw [hu, hΨ hq]; exact Ψ.map_source hq
    refine (contMDiffAt_fst.comp u ((Ψ.contMDiffOn_invFun.contMDiffAt
      (Ψ.open_target.mem_nhds hαu)).comp u (hα u))).congr_of_eventuallyEq ?_
    filter_upwards [hα.continuous.continuousAt.preimage_mem_nhds
      (Ψ.open_target.mem_nhds hαu)] with v hv
    have h1 : C (Ψ.invFun (α v)) = C (a v, 0) :=
      (hΨ (Ψ.map_target hv)).trans ((Ψ.right_inv hv).trans (ha v).symm)
    exact (congrArg Prod.fst (hCi h1)).symm
  have hls : ContMDiff (𝓡 2) (𝓡 3) ∞ (level C) :=
    hC.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  refine ⟨a, (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).2
    ⟨has, fun u v e => injective_ovalLoop hσ hi0 (h.injective_symm ?_), fun u => ?_⟩, ha⟩
  · rw [← ha u, ← ha v, e]
  · have : mfderiv (𝓡 1) (𝓡 3) α u =
        (mfderiv (𝓡 2) (𝓡 3) (level C) (a u)).comp (mfderiv (𝓡 1) (𝓡 2) a u) := by
      rw [show α = level C ∘ a from funext fun v => (ha v).symm,
        mfderiv_comp u (hls.mdifferentiable (by simp) _) (has.mdifferentiable (by simp) _)]
    exact fun v w e => hαd u (by rw [this]; exact congrArg (mfderiv (𝓡 2) (𝓡 3) (level C) (a u)) e)

/-- Where the lifts of the two loops meet, they are the axes of a chart. -/
theorem exists_axes_chart {a b : Circle → X} (ha : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ a)
    (hb : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ b)
    (ha' : ∀ u, level C (a u) = ψ.symm (ovalLoop 1 1 u))
    (hb' : ∀ u, level C (b u) = ψ.symm (ovalLoop (-1) 2 u)) {s t : Circle} (e : a s = b t) :
    ∃ c ∈ IsManifold.maximalAtlas (𝓡 2) ∞ X, a s ∈ c.source ∧ c (a s) = 0 ∧
      (∀ᶠ z in 𝓝 (a s), z ∈ range a ↔ c z 1 = 0) ∧
      ∀ᶠ z in 𝓝 (a s), z ∈ range b ↔ c z 0 = 0 := by
  have hls : ContMDiff (𝓡 2) (𝓡 3) ∞ (level C) :=
    hC.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  have hlinj : Injective (level C) := fun x y e => congrArg Prod.fst (hCi e)
  -- the common point is the centre
  have he : ovalLoop 1 1 s = ovalLoop (-1) 2 t := h.injective_symm (by rw [← ha', ← hb', e])
  have h0 : ovalLoop 1 1 s = 0 := inter_ovalLoop.le ⟨⟨s, rfl⟩, t, he.symm⟩
  have hs : s = -1 := injective_ovalLoop (σ := 1) (i := 1) (by norm_num) (by decide)
    (h0.trans (ovalLoop_neg_one _ _).symm)
  have ht : t = -1 := injective_ovalLoop (σ := -1) (i := 2) (by norm_num) (by decide)
    ((he.symm.trans h0).trans (ovalLoop_neg_one _ _).symm)
  subst hs ht
  set x₀ := a (-1)
  have hx₀ : level C x₀ = ψ.symm 0 := by rw [ha', h0]
  have hxs : level C x₀ ∈ ψ.source := hx₀ ▸ ψ.map_target (h.mem_target 0)
  have hψx : ψ (level C x₀) = 0 := by rw [hx₀, ψ.right_inv (h.mem_target 0)]
  -- the plane coordinates
  let P : Space →L[ℝ] E2 :=
    (EuclideanSpace.proj (1 : Fin 3)).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
      (EuclideanSpace.proj (2 : Fin 3)).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  have hP0 : ∀ p, P p 0 = p 1 := fun p => by simp [P]
  have hP1 : ∀ p, P p 1 = p 2 := fun p => by simp [P]
  set G : X → E2 := fun x => P (ψ (level C x))
  have hG : ∀ᶠ x in 𝓝 x₀, ContMDiffAt (𝓡 2) (𝓡 2) ∞ G x := by
    filter_upwards [hls.continuous.continuousAt.preimage_mem_nhds
      (ψ.open_source.mem_nhds hxs)] with x hx
    exact P.contDiff.contMDiff.contMDiffAt.comp x
      (((contMDiffOn_of_mem_maximalAtlas h.mem_maximalAtlas).contMDiffAt
        (ψ.open_source.mem_nhds hx)).comp x (hls x))
  -- the directions of the two circles are in the range of the differential
  have hdir : ∀ (c : Circle → X) (σ : ℝ) (i : Fin 3), Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ c →
      (i = 1 ∧ σ = 1 ∨ i = 2 ∧ σ = -1) → (∀ u, level C (c u) = ψ.symm (ovalLoop σ i u)) →
      ∃ (D : Space) (v : E2), mfderiv (𝓡 2) (𝓡 2) G x₀ v = P D ∧ D i ≠ 0 ∧
        ∀ j, j ≠ i → D j = 0 := by
    intro c σ i hc hi hc'
    obtain ⟨D, hD, hDi, hDj⟩ := exists_hasDerivAt_ovalLoop hi
    set γ : ℝ → X := fun θ => c (-1 * Circle.exp θ)
    have hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ :=
      ((Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).1 hc).1.comp
        (contMDiff_const.mul contMDiff_circleExp)
    have hγ0 : γ 0 = x₀ := hlinj <| by
      simp only [γ, Circle.exp_zero, mul_one, hc', hx₀, ovalLoop_neg_one]
    refine ⟨D, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ 0 (1 : ℝ), ?_, hDi, hDj⟩
    have hcomp : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (G ∘ γ) 0 =
        (mfderiv (𝓡 2) (𝓡 2) G x₀).comp (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ 0) := by
      rw [← hγ0]
      exact mfderiv_comp 0 (hγ0 ▸ hG.self_of_nhds.mdifferentiableAt (by simp))
        (hγ.mdifferentiable (by simp) 0)
    have hGγ : G ∘ γ = fun θ => P (ovalLoop σ i (-1 * Circle.exp θ)) := funext fun θ => by
      simp only [G, γ, comp_apply, hc', ψ.right_inv (h.mem_target _)]
    have hd : HasDerivAt (G ∘ γ) (P D) 0 := hGγ ▸ P.hasFDerivAt.comp_hasDerivAt 0 hD
    have := DFunLike.congr_fun hcomp (1 : ℝ)
    rw [mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv] at this
    exact (this.symm.trans (one_smul ℝ (P D)) :)
  obtain ⟨D₁, v₁, hv₁, hD₁, hD₁'⟩ := hdir a 1 1 ha (.inl ⟨rfl, rfl⟩) ha'
  obtain ⟨D₂, v₂, hv₂, hD₂, hD₂'⟩ := hdir b (-1) 2 hb (.inr ⟨rfl, rfl⟩) hb'
  let L : E2 →L[ℝ] E2 := mfderiv (𝓡 2) (𝓡 2) G x₀
  have hsurj : Surjective L := fun y => by
    refine ⟨(y 0 / D₁ 1) • v₁ + (y 1 / D₂ 2) • v₂, ?_⟩
    rw [map_add, map_smul, map_smul, show L v₁ = P D₁ from hv₁, show L v₂ = P D₂ from hv₂]
    ext j
    fin_cases j
    · simp [hP0, hD₂' 1 (by decide), div_mul_cancel₀ _ hD₁]
    · simp [hP1, hD₁' 2 (by decide), div_mul_cancel₀ _ hD₂]
  have hbij : Bijective (mfderiv (𝓡 2) (𝓡 2) G x₀) :=
    (⟨(LinearMap.injective_iff_surjective (f := (L : E2 →ₗ[ℝ] E2))).2 hsurj, hsurj⟩ :
      Bijective L)
  obtain ⟨Φ, hxΦ, hΦ⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    (BoundarylessManifold.isInteriorPoint (x := x₀)) hG hbij
  have hΦ0 : Φ x₀ = 0 := by rw [← hΦ hxΦ]; simp [G, hψx]
  -- near the centre the axes are the circles
  have hnear : ∀ᶠ x in 𝓝 x₀, x ∈ Φ.source ∧ level C x ∈ ψ.source ∧
      |ψ (level C x) 0| < 1 ∧ ‖ψ (level C x)‖ < 1 := by
    have hc : ContinuousAt (fun x => ψ (level C x)) x₀ :=
      (ψ.continuousAt hxs).comp hls.continuous.continuousAt
    filter_upwards [Φ.open_source.mem_nhds hxΦ, hls.continuous.continuousAt.preimage_mem_nhds
      (ψ.open_source.mem_nhds hxs), hc.preimage_mem_nhds
      ((isOpen_lt (by fun_prop : Continuous fun p : Space => |p 0|) continuous_const).mem_nhds
        (show |ψ (level C x₀) 0| < 1 by simp [hψx])),
      hc.preimage_mem_nhds ((isOpen_lt continuous_norm continuous_const).mem_nhds
        (show ‖ψ (level C x₀)‖ < 1 by simp [hψx]))] with x h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  have haxis : ∀ (c : Circle → X) (σ : ℝ) (i k : Fin 3),
      (i = 1 ∧ σ = 1 ∧ k = 2 ∨ i = 2 ∧ σ = -1 ∧ k = 1) →
      (∀ u, level C (c u) = ψ.symm (ovalLoop σ i u)) → ∀ x, level C x ∈ ψ.source →
      |ψ (level C x) 0| < 1 → ‖ψ (level C x)‖ < 1 → (x ∈ range c ↔ ψ (level C x) k = 0) := by
    intro c σ i k hik hc' x hxψ hu hn
    have hi : i = 1 ∧ σ = 1 ∨ i = 2 ∧ σ = -1 := hik.imp (fun h => ⟨h.1, h.2.1⟩) fun h =>
      ⟨h.1, h.2.1⟩
    constructor
    · rintro ⟨u, rfl⟩
      rw [hc', ψ.right_inv (h.mem_target _)]
      rcases hik with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        exact (ovalLoop_spec hi u).2.2 _ (by decide) (by decide)
    · intro hk
      have hlvl : height 1 (-1) 0 (ψ (level C x)) = 0 :=
        (h.mem_frontier_bend_iff hxψ).1 (hlev ▸ mem_range_self x)
      have heq : ψ (level C x) 0 ^ 3 / 3 - ψ (level C x) 0 +
          (ψ (level C x) 1 ^ 2 - ψ (level C x) 2 ^ 2) = 0 := by
        rw [← hlvl, height, coeff, cutoff_eq_one (by nlinarith [norm_nonneg (ψ (level C x))])]
        ring
      obtain ⟨u, hu'⟩ : ψ (level C x) ∈ range (ovalLoop σ i) := by
        refine mem_range_ovalLoop hi hlvl (fun j hj0 hji => ?_) ⟨?_, ?_⟩
        · rcases hik with ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩ <;> fin_cases j <;> simp_all
        · obtain ⟨hl, hr⟩ := abs_lt.1 hu
          rcases hik with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;>
            (rw [hk] at heq; by_contra! hneg; nlinarith [mul_pos_of_neg_of_neg hneg hneg])
        · obtain ⟨hl, hr⟩ := abs_lt.1 hu
          have h1 : (1 : ℝ) ≤ √3 := Real.one_le_sqrt.2 (by norm_num)
          rcases hik with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> linarith
      exact ⟨u, hlinj (by rw [hc', hu', ψ.left_inv hxψ])⟩
  refine ⟨Φ.toOpenPartialHomeomorph, Φ.toOpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    Φ.contMDiffOn_toFun Φ.contMDiffOn_invFun, hxΦ, hΦ0, ?_, ?_⟩
  · filter_upwards [hnear] with x ⟨h1, h2, h3, h4⟩
    rw [haxis a 1 1 2 (.inl ⟨rfl, rfl, rfl⟩) ha' x h2 h3 h4]
    show _ ↔ Φ x 1 = 0
    rw [← hΦ h1]
    simp [G, hP1]
  · filter_upwards [hnear] with x ⟨h1, h2, h3, h4⟩
    rw [haxis b (-1) 2 1 (.inr ⟨rfl, rfl, rfl⟩) hb' x h2 h3 h4]
    show _ ↔ Φ x 0 = 0
    rw [← hΦ h1]
    simp [G, hP0]

end IsBendIn

end FurtherProofs.RationalSurgery.FloerAnalysis.Grid

end
