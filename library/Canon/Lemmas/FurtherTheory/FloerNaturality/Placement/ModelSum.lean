/-
The connected sum with a torus as the standard model of a stabilised surface.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Placement.SumRigid
import Canon.Lemmas.FloerAnalysis.Naturality.TorusNeck
import Canon.Lemmas.FloerAnalysis.Stab.ModelStabilisation

/-!
# Connected sums with a torus are standard

A surface covered by holomorphic images of two others is determined by the two domains and the
points that are identified.  So the connected sum of a surface with the torus of two angles, glued
by `z w = ε`, is the standard model of a stabilised surface for the coordinate `z / (4 ε)`; the
torus is turned by the angles `(π, π)`.

## Main definitions

* `FurtherTheory.FloerNaturality.Placement.torusShift`: the turn of the torus.
* `FurtherTheory.FloerNaturality.Placement.neckCoordinates`: the coordinate `z / (4 ε)`.

## Main results

* `FurtherTheory.FloerNaturality.Placement.exists_homeomorph_of_parts`: the first statement.
* `FurtherTheory.FloerNaturality.Placement.exists_modelSum`: the second.
-/

open Set Topology Function Metric HeegaardFloer FloerAnalysis FloerAnalysis.StabilisationExample
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherTheory.FloerNaturality.Placement

section Parts

variable {S T P Q : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T] [TopologicalSpace P]
  [ChartedSpace ℂ P] [RiemannSurface P] [TopologicalSpace Q] [ChartedSpace ℂ Q] [RiemannSurface Q]

/-- **A surface covered by two parts** is determined by the parts and the points which are
identified. -/
theorem exists_homeomorph_of_parts {f₁ : OpenPartialHomeomorph S P} {f₂ : OpenPartialHomeomorph T P}
    {e₁ : OpenPartialHomeomorph S Q} {e₂ : OpenPartialHomeomorph T Q}
    (hf₁ : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f₁ f₁.source)
    (hf₂ : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f₂ f₂.source)
    (he₁ : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e₁ e₁.source)
    (he₂ : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e₂ e₂.source)
    (hf : f₁.target ∪ f₂.target = univ) (h₁ : f₁.source ⊆ e₁.source) (h₂ : f₂.source ⊆ e₂.source)
    (he : e₁ '' f₁.source ∪ e₂ '' f₂.source = univ)
    (hiff : ∀ x ∈ f₁.source, ∀ y ∈ f₂.source, f₁ x = f₂ y ↔ e₁ x = e₂ y) :
    ∃ h : P ≃ₜ Q, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h.symm ∧
      (∀ x ∈ f₁.source, h (f₁ x) = e₁ x) ∧ ∀ y ∈ f₂.source, h (f₂ y) = e₂ y := by
  have hs₁ : (f₁.symm ≫ₕ e₁).source = f₁.target := by
    ext q
    exact ⟨fun h => h.1, fun h => ⟨h, h₁ (f₁.map_target h)⟩⟩
  have hs₂ : (f₂.symm ≫ₕ e₂).source = f₂.target := by
    ext q
    exact ⟨fun h => h.1, fun h => ⟨h, h₂ (f₂.map_target h)⟩⟩
  have hkey : ∀ p ∈ f₁.target, ∀ q ∈ f₂.target,
      e₁ (f₁.symm p) = e₂ (f₂.symm q) ↔ p = q := fun p hp q hq => by
    rw [← hiff _ (f₁.map_target hp) _ (f₂.map_target hq), f₁.right_inv hp, f₂.right_inv hq]
  obtain ⟨F, hFs, hFt, hF₁, hF₂, -, -⟩ := Stab.exists_glue (f₁.symm ≫ₕ e₁) (f₂.symm ≫ₕ e₂)
    (fun p hp => by
      rw [hs₁, hs₂] at hp
      exact (hkey p hp.1 p hp.2).2 rfl)
    fun p hp q hq h => (hkey p (hs₁ ▸ hp) q (hs₂ ▸ hq)).1 h
  rw [hs₁] at hF₁ hFs
  rw [hs₂] at hF₂ hFs
  rw [hf] at hFs
  have hv₁ : ∀ x ∈ f₁.source, F (f₁ x) = e₁ x := fun x hx => by
    rw [hF₁ (f₁.map_source hx)]
    exact congrArg e₁ (f₁.left_inv hx)
  have hv₂ : ∀ x ∈ f₂.source, F (f₂ x) = e₂ x := fun x hx => by
    rw [hF₂ (f₂.map_source hx)]
    exact congrArg e₂ (f₂.left_inv hx)
  have hFt' : F.target = univ := by
    refine eq_univ_of_forall fun q => ?_
    rcases (he ▸ mem_univ q : q ∈ e₁ '' f₁.source ∪ e₂ '' f₂.source) with
      ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · rw [← hv₁ x hx]
      exact F.map_source (hFs ▸ mem_univ _)
    · rw [← hv₂ x hx]
      exact F.map_source (hFs ▸ mem_univ _)
  have hmd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F F.source := by
    intro p _
    refine MDifferentiableAt.mdifferentiableWithinAt ?_
    rcases (hf ▸ mem_univ p : p ∈ f₁.target ∪ f₂.target) with hp | hp
    · have hx := f₁.map_target hp
      refine MDifferentiableAt.congr_of_eventuallyEq (f := e₁ ∘ f₁.symm) ?_
        (Filter.eventuallyEq_of_mem (f₁.open_target.mem_nhds hp) hF₁)
      exact (he₁.mdifferentiableAt (e₁.open_source.mem_nhds (h₁ hx))).comp p
        (((FloerTheory.StageEdges.contMDiffOn_omega_and_symm hf₁).2.mdifferentiableOn
          (by simp)).mdifferentiableAt (f₁.open_target.mem_nhds hp))
    · have hx := f₂.map_target hp
      refine MDifferentiableAt.congr_of_eventuallyEq (f := e₂ ∘ f₂.symm) ?_
        (Filter.eventuallyEq_of_mem (f₂.open_target.mem_nhds hp) hF₂)
      exact (he₂.mdifferentiableAt (e₂.open_source.mem_nhds (h₂ hx))).comp p
        (((FloerTheory.StageEdges.contMDiffOn_omega_and_symm hf₂).2.mdifferentiableOn
          (by simp)).mdifferentiableAt (f₂.open_target.mem_nhds hp))
  have hsymm := (FloerTheory.StageEdges.contMDiffOn_omega_and_symm hmd).2.mdifferentiableOn
    (n := ω) (by simp)
  rw [hFs, mdifferentiableOn_univ] at hmd
  rw [hFt', mdifferentiableOn_univ] at hsymm
  exact ⟨F.toHomeomorphOfSourceEqUnivTargetEqUniv hFs hFt', hmd, hsymm, hv₁, hv₂⟩

end Parts

/-- The turn of the torus by the angles `(π, π)`. -/
def torusShift : AngleTorus ≃ₜ AngleTorus :=
  (Homeomorph.mulRight (Circle.exp π)).prodCongr (Homeomorph.mulRight (Circle.exp π))

/-- The values of the turn. -/
theorem torusShift_mk (u v : Circle) :
    torusShift (AngleTorus.mk u v) = AngleTorus.mk (u * Circle.exp π) (v * Circle.exp π) := rfl

/-- The turn commutes with the charts. -/
theorem chart_torusShift (p q : AngleTorus) :
    (torusShift q ∈ (AngleTorus.chart (torusShift p)).source ↔ q ∈ (AngleTorus.chart p).source) ∧
      AngleTorus.chart (torusShift p) (torusShift q) = AngleTorus.chart p q := by
  have h : ∀ a b : Circle, a * Circle.exp π / (b * Circle.exp π) = a / b := fun a b =>
    mul_div_mul_right_eq_div a b _
  constructor
  · show (((q.1 * Circle.exp π / (p.1 * Circle.exp π) : Circle) : ℂ) ∈ Complex.slitPlane ∧
      ((q.2 * Circle.exp π / (p.2 * Circle.exp π) : Circle) : ℂ) ∈ Complex.slitPlane) ↔ _
    rw [h, h]
    rfl
  · rw [AngleTorus.chart_apply, AngleTorus.chart_apply]
    simp only [AngleTorus.angleChart_apply]
    show (((q.1 * Circle.exp π / (p.1 * Circle.exp π) : Circle) : ℂ).arg : ℂ) +
      (((q.2 * Circle.exp π / (p.2 * Circle.exp π) : Circle) : ℂ).arg : ℂ) * Complex.I = _
    rw [h, h]

/-- The turn is holomorphic. -/
theorem contMDiff_torusShift : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω torusShift := by
  intro p
  refine contMDiffAt_iff.2 ⟨torusShift.continuous.continuousAt, ?_⟩
  simp only [extChartAt, OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp,
    range_id, contDiffWithinAt_univ]
  refine contDiffAt_id.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt ℂ p).open_target.mem_nhds
    ((chartAt ℂ p).map_source (mem_chart_source ℂ p))] with z hz
  exact (chart_torusShift p _).2.trans ((chartAt ℂ p).right_inv hz)

/-- The coordinate of the model at the puncture after the turn. -/
theorem coord_torusShift (y : AngleTorus) :
    (torusShift y ∈ (Stab.torusCoordinates.coord 0).source ↔
      y ∈ torusCoordinate.source ∧ ‖torusCoordinate y‖ < 1) ∧
      Stab.torusCoordinates.coord 0 (torusShift y) = 4 * torusCoordinate y := by
  have hc : Stab.torusCenter = torusShift (AngleTorus.mk 1 1) := by
    rw [torusShift_mk, one_mul]
    rfl
  obtain ⟨h1, h2⟩ := chart_torusShift (AngleTorus.mk 1 1) y
  rw [← hc] at h1 h2
  constructor
  · refine (Stab.mem_scaledChart_source _ _ _ _).trans (and_congr h1 ?_)
    show ‖(4 : ℂ) * (AngleTorus.chart Stab.torusCenter (torusShift y) - 0)‖ < 4 ↔ _
    rw [h2, sub_zero, norm_mul]
    norm_num
    rfl
  · refine (Stab.scaledChart_apply _ _ _ _).trans ?_
    show (4 : ℂ) * (AngleTorus.chart Stab.torusCenter (torusShift y) - 0) = _
    rw [h2, sub_zero]
    rfl

/-- The turn takes the lower circle of the datum to that of the model. -/
theorem image_torusShift_newLower : torusShift '' range newLower = range Stab.torusLower := by
  have h : Circle.exp π * Circle.exp π = 1 := by
    rw [← Circle.exp_add, ← two_mul, Circle.exp_two_pi]
  rw [← range_comp]
  refine Subset.antisymm (range_subset_iff.2 fun t => ⟨t * Circle.exp π, ?_⟩)
    (range_subset_iff.2 fun t => ⟨t * Circle.exp π, ?_⟩)
  · exact congrArg (AngleTorus.mk _) h.symm
  · exact congrArg₂ AngleTorus.mk ((mul_assoc _ _ _).trans
      ((congrArg (t * ·) h).trans (mul_one t))) h

/-- The turn takes the upper circle of the datum to that of the model. -/
theorem image_torusShift_newUpper : torusShift '' range newUpper = range Stab.torusUpper := by
  have h : Circle.exp π * Circle.exp π = 1 := by
    rw [← Circle.exp_add, ← two_mul, Circle.exp_two_pi]
  rw [← range_comp]
  refine Subset.antisymm (range_subset_iff.2 fun t => ⟨t * Circle.exp π, ?_⟩)
    (range_subset_iff.2 fun t => ⟨t * Circle.exp π, ?_⟩)
  · exact congrArg (AngleTorus.mk · _) h.symm
  · exact congrArg₂ AngleTorus.mk h ((mul_assoc _ _ _).trans
      ((congrArg (t * ·) h).trans (mul_one t)))

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {z : OpenPartialHomeomorph S ℂ} {ε : ℝ}

/-- The factor of the coordinate is not zero. -/
theorem neckFactor_ne_zero (hε : 0 < ε) : ((4 * ε : ℝ) : ℂ)⁻¹ ≠ 0 :=
  inv_ne_zero (Complex.ofReal_ne_zero.2 (by positivity))

omit [ChartedSpace ℂ S] [RiemannSurface S] in
/-- The image of the scaled coordinate is the disc of radius four. -/
theorem scaledChart_neck_target (hz : closedBall (0 : ℂ) 1 ⊆ z.target)
    (hε : ε ∈ Ioc (0 : ℝ) (1 / 16)) :
    (Stab.scaledChart z 0 (neckFactor_ne_zero hε.1)).target = ball 0 4 := by
  refine Stab.scaledChart_target _ _ _ (ball_subset_closedBall.trans
    ((closedBall_subset_closedBall ?_).trans hz))
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (by norm_num) hε.1.le),
      div_inv_eq_mul]
  linarith [hε.2]

/-- The coordinate `z / (4 ε)` about the centre of the chart. -/
def neckCoordinates (hzm : z ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hz : closedBall (0 : ℂ) 1 ⊆ z.target) (hε : ε ∈ Ioc (0 : ℝ) (1 / 16)) :
    BoundaryCoordinates S 1 where
  point _ := z.symm 0
  coord _ := Stab.scaledChart z 0 (neckFactor_ne_zero hε.1)
  coord_mem _ := Stab.scaledChart_mem_maximalAtlas hzm _ _
  point_mem _ := (Stab.mem_scaledChart_source _ _ _ _).2
    ⟨z.map_target (hz (mem_closedBall_self zero_le_one)), by
      rw [z.right_inv (hz (mem_closedBall_self zero_le_one))]
      simp⟩
  coord_point _ := by
    rw [Stab.scaledChart_apply, z.right_inv (hz (mem_closedBall_self zero_le_one))]
    simp
  closedBall_subset _ := by
    rw [scaledChart_neck_target hz hε]
    exact closedBall_subset_ball (by norm_num)
  pairwise_disjoint a b h := absurd (Subsingleton.elim a b) h

variable (hzm : z ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hz : closedBall (0 : ℂ) 1 ⊆ z.target)
  (hε : ε ∈ Ioc (0 : ℝ) (1 / 16))

/-- The image of the coordinate is the disc of radius four. -/
theorem neckCoordinates_target : ((neckCoordinates hzm hz hε).coord 0).target = ball 0 4 :=
  scaledChart_neck_target hz hε

/-- The values of the coordinate. -/
theorem neckCoordinates_apply (x : S) :
    (neckCoordinates hzm hz hε).coord 0 x = z x / (4 * ε : ℝ) := by
  refine (Stab.scaledChart_apply _ _ _ _).trans ?_
  rw [sub_zero, inv_mul_eq_div]

/-- The domain of the coordinate. -/
theorem mem_neckCoordinates_source (x : S) :
    x ∈ ((neckCoordinates hzm hz hε).coord 0).source ↔ x ∈ z.source ∧ ‖z x‖ < 16 * ε := by
  refine (Stab.mem_scaledChart_source _ _ _ _).trans (and_congr_right fun _ => ?_)
  rw [sub_zero, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg
      (mul_nonneg (by norm_num) hε.1.le),
    inv_mul_lt_iff₀ (mul_pos zero_lt_four hε.1)]
  ring_nf

/-- The part of the surface in the model. -/
theorem oldMap_neck_source :
    (Stab.oldMap (neckCoordinates hzm hz hε)).source = (z.symm '' closedBall 0 ε)ᶜ := by
  rw [Stab.oldMap_source]
  have h16 : 16 * ε ≤ 1 := by linarith [hε.2]
  have hε0 := hε.1
  congr 1
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hvt : v ∈ ((neckCoordinates hzm hz hε).coord 0).target := by
      rw [neckCoordinates_target]
      exact closedBall_subset_ball (by norm_num) hv
    have hs := ((neckCoordinates hzm hz hε).coord 0).map_target hvt
    obtain ⟨h1, -⟩ := (mem_neckCoordinates_source hzm hz hε _).1 hs
    refine ⟨_, mem_closedBall_zero_iff.2 ?_, z.left_inv h1⟩
    have h2 := neckCoordinates_apply hzm hz hε (((neckCoordinates hzm hz hε).coord 0).symm v)
    rw [((neckCoordinates hzm hz hε).coord 0).right_inv hvt] at h2
    have h3 := mem_closedBall_zero_iff.1 hv
    rw [h2, norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith),
      div_le_iff₀ (by linarith)] at h3
    linarith
  · rintro ⟨v, hv, rfl⟩
    have hv' := mem_closedBall_zero_iff.1 hv
    have hvt : v ∈ z.target := hz (mem_closedBall_zero_iff.2 (by linarith))
    have hs := (mem_neckCoordinates_source hzm hz hε (z.symm v)).2
      ⟨z.map_target hvt, by rw [z.right_inv hvt]; linarith⟩
    refine ⟨_, mem_closedBall_zero_iff.2 ?_,
      ((neckCoordinates hzm hz hε).coord 0).left_inv hs⟩
    rw [neckCoordinates_apply, z.right_inv hvt, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (by linarith), div_le_iff₀ (by linarith)]
    linarith

/-- A small disc of the coordinate is one of the chart. -/
theorem image_neckCoordinates_subset {r : ℝ} (hr : r < 4) :
    ((neckCoordinates hzm hz hε).coord 0).symm '' closedBall 0 r ⊆
      z.symm '' closedBall 0 (4 * ε * r) := by
  rintro _ ⟨v, hv, rfl⟩
  have hvt : v ∈ ((neckCoordinates hzm hz hε).coord 0).target :=
    neckCoordinates_target hzm hz hε ▸ closedBall_subset_ball hr hv
  have hxz := (mem_neckCoordinates_source hzm hz hε _).1
    (((neckCoordinates hzm hz hε).coord 0).map_target hvt)
  refine ⟨_, mem_closedBall_zero_iff.2 ?_, z.left_inv hxz.1⟩
  have hv' := neckCoordinates_apply hzm hz hε (((neckCoordinates hzm hz hε).coord 0).symm v)
  rw [((neckCoordinates hzm hz hε).coord 0).right_inv hvt] at hv'
  have hpos : (0 : ℝ) < 4 * ε := by linarith [hε.1]
  have hn := mem_closedBall_zero_iff.1 hv
  rwa [hv', norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_le_iff₀' hpos] at hn

omit [RiemannSurface S] in
/-- The part of the torus in the model, read before the turn. -/
theorem torusShift_mem_newMap_source (c : BoundaryCoordinates S 1)
    (hc : (c.coord 0).target = ball 0 4) (y : AngleTorus) :
    torusShift y ∈ (Stab.newMap c).source ↔
      (y ∈ torusCoordinate.source → 1 / 16 < ‖torusCoordinate y‖) := by
  obtain ⟨h1, h2⟩ := coord_torusShift y
  rw [Stab.newMap_source c hc, mem_compl_iff]
  constructor
  · intro hn hy
    by_contra hle
    rw [not_lt] at hle
    refine hn ⟨_, mem_closedBall_zero_iff.2 ?_,
      (Stab.torusCoordinates.coord 0).left_inv (h1.2 ⟨hy, hle.trans_lt (by norm_num)⟩)⟩
    rw [h2, norm_mul]
    norm_num
    linarith
  · rintro hn ⟨v, hv, he⟩
    have hvt : v ∈ (Stab.torusCoordinates.coord 0).target := by
      rw [Stab.torusCoordinates_target]
      exact closedBall_subset_ball (by norm_num) hv
    have hs := (Stab.torusCoordinates.coord 0).map_target hvt
    rw [he] at hs
    have h3 := hn (h1.1 hs).1
    rw [← he, (Stab.torusCoordinates.coord 0).right_inv hvt] at h2
    have h4 := mem_closedBall_zero_iff.1 hv
    rw [h2, norm_mul] at h4
    norm_num at h4
    linarith

/-- **The connected sum with the torus is the model** of a stabilised surface. -/
theorem exists_modelSum {S' : Type} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']
    {e₁ : OpenPartialHomeomorph S S'} {e₂ : OpenPartialHomeomorph AngleTorus S'}
    (h : IsPlumbing z torusCoordinate ε e₁ e₂) :
    ∃ F : Stab.ModelSurface (neckCoordinates hzm hz hε) ≃ₜ S', MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F ∧
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F.symm ∧
      (∀ x ∈ e₁.source, F (Stab.oldMap (neckCoordinates hzm hz hε) x) = e₁ x) ∧
      ∀ y, torusShift y ∈ (Stab.newMap (neckCoordinates hzm hz hε)).source →
        F (Stab.newMap (neckCoordinates hzm hz hε) (torusShift y)) = e₂ y := by
  set c := neckCoordinates hzm hz hε
  have hc : (c.coord 0).target = ball 0 4 := neckCoordinates_target hzm hz hε
  have hε0 := hε.1
  have hε16 := hε.2
  have h₁ : (Stab.oldMap c).source = e₁.source := (oldMap_neck_source hzm hz hε).trans h.1.symm
  set f₂ : OpenPartialHomeomorph AngleTorus (Stab.ModelSurface c) :=
    torusShift.toOpenPartialHomeomorph ≫ₕ Stab.newMap c
  have hf₂ : ∀ y, y ∈ f₂.source ↔ torusShift y ∈ (Stab.newMap c).source := fun y => by
    simp [f₂]
  have hbig : ∀ y, y ∈ f₂.source ↔ (y ∈ torusCoordinate.source → 1 / 16 < ‖torusCoordinate y‖) :=
    fun y => (hf₂ y).trans (torusShift_mem_newMap_source c hc y)
  have h₂ : f₂.source ⊆ e₂.source := fun y hy => by
    rw [h.2.1]
    rintro ⟨v, hv, rfl⟩
    have hv' := mem_closedBall_zero_iff.1 hv
    have hvt : v ∈ torusCoordinate.target :=
      closedBall_subset_target (mem_closedBall_zero_iff.2 (by linarith))
    have := (hbig _).1 hy (torusCoordinate.map_target hvt)
    rw [torusCoordinate.right_inv hvt] at this
    exact hε16.not_gt (this.trans_le hv')
  have hlt : ∀ y ∈ e₂.source, y ∈ torusCoordinate.source → ε < ‖torusCoordinate y‖ :=
    fun y hy hys => not_le.1 fun hle => (h.2.1.le hy) ⟨_, mem_closedBall_zero_iff.2 hle,
      torusCoordinate.left_inv hys⟩
  have hcov : e₁ '' (Stab.oldMap c).source ∪ e₂ '' f₂.source = univ := by
    refine eq_univ_of_forall fun q => ?_
    rcases (h.2.2.2.2.1 ▸ mem_univ q : q ∈ e₁.target ∪ e₂.target) with hq | hq
    · exact Or.inl ⟨_, h₁ ▸ e₁.map_target hq, e₁.right_inv hq⟩
    · have hy := e₂.map_target hq
      by_cases hyf : e₂.symm q ∈ f₂.source
      · exact Or.inr ⟨_, hyf, e₂.right_inv hq⟩
      · rw [hbig, Classical.not_imp, not_lt] at hyf
        obtain ⟨hys, hyn⟩ := hyf
        have hlt' := hlt _ hy hys
        have h0 : torusCoordinate (e₂.symm q) ≠ 0 := norm_pos_iff.1 (hε0.trans hlt')
        set v : ℂ := ε / torusCoordinate (e₂.symm q)
        have hvn : ‖v‖ = ε / ‖torusCoordinate (e₂.symm q)‖ := by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hε0.le]
        have hv1 : ‖v‖ < 1 := by
          rw [hvn, div_lt_one (hε0.trans hlt')]
          exact hlt'
        have hvε : ε < ‖v‖ := by
          rw [hvn, lt_div_iff₀ (hε0.trans hlt')]
          nlinarith
        have hvt : v ∈ z.target := hz (mem_closedBall_zero_iff.2 hv1.le)
        have hxs : z.symm v ∈ e₁.source := by
          rw [h.1]
          rintro ⟨v', hv', he⟩
          have := mem_closedBall_zero_iff.1 hv'
          have := z.symm.injOn (hz (mem_closedBall_zero_iff.2
              (this.trans (hlt'.le.trans (hyn.trans (by norm_num)))))) hvt he
          subst this
          exact hvε.not_ge this
        refine Or.inl ⟨_, h₁ ▸ hxs, ?_⟩
        rw [← e₂.right_inv hq]
        refine (h.2.2.2.2.2 _ hxs _ hy).2 ⟨z.map_target hvt, hys, ?_, ?_⟩
        · rwa [z.right_inv hvt]
        · rw [z.right_inv hvt]
          exact div_mul_cancel₀ _ h0
  have hiff : ∀ x ∈ (Stab.oldMap c).source, ∀ y ∈ f₂.source,
      Stab.oldMap c x = f₂ y ↔ e₁ x = e₂ y := fun x hx y hy => by
    have hx₁ : x ∈ e₁.source := h₁ ▸ hx
    rw [h.2.2.2.2.2 x hx₁ y (h₂ hy)]
    obtain ⟨h5, h6⟩ := coord_torusShift y
    constructor
    · intro he
      obtain ⟨h1, h2, h3, h4⟩ := Stab.coord_of_oldMap_eq_newMap c hx ((hf₂ y).1 hy) he
      obtain ⟨h1, h1'⟩ := (mem_neckCoordinates_source hzm hz hε x).1 h1
      rw [neckCoordinates_apply] at h2 h4
      have hz0 : z x ≠ 0 := fun h0 => h2 (by rw [h0, zero_div])
      refine ⟨h1, (h5.1 h3).1, by linarith, ?_⟩
      rw [h6, inv_div, eq_div_iff hz0] at h4
      push_cast at h4
      linear_combination h4 / 4
    · rintro ⟨h1, h2, h3, h4⟩
      have hy' := (hbig y).1 hy h2
      have hn := congrArg norm h4
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε0.le] at hn
      have hw0 : torusCoordinate y ≠ 0 := norm_pos_iff.1 (lt_of_le_of_lt (by norm_num) hy')
      have hz0 : z x ≠ 0 := fun h0 => by
        rw [h0, norm_zero, zero_mul] at hn
        exact hε0.not_ge hn.ge
      have hzp := norm_pos_iff.2 hz0
      have hxc := (mem_neckCoordinates_source hzm hz hε x).2 ⟨h1, by nlinarith⟩
      have hzε : ε < ‖z x‖ := not_le.1 fun hle => (h.1.le hx₁) ⟨_, mem_closedBall_zero_iff.2 hle,
        z.left_inv h1⟩
      have hw1 : ‖torusCoordinate y‖ < 1 := by
        by_contra hle
        rw [not_lt] at hle
        exact hzε.not_ge ((le_mul_of_one_le_right (norm_nonneg _) hle).trans_eq hn)
      refine (Stab.oldMap_eq_newMap c hx hxc).trans
        (congrArg (Stab.newMap c) (?_ : _ = torusShift y))
      rw [← (Stab.torusCoordinates.coord 0).left_inv (h5.2 ⟨h2, hw1⟩), h6, neckCoordinates_apply,
        inv_div]
      refine congrArg (Stab.torusCoordinates.coord 0).symm ?_
      push_cast
      rw [div_eq_iff hz0, ← h4]
      ring
  have huniv : (Stab.oldMap c).target ∪ f₂.target = univ := eq_univ_of_forall fun q =>
    (Stab.mem_oldMap_target_or c q).imp id fun hq => ⟨hq, mem_univ _⟩
  obtain ⟨F, hF, hF', hF₁, hF₂⟩ := exists_homeomorph_of_parts
    ((Stab.contMDiffOn_oldMap c).1.mdifferentiableOn (by simp)) (f₂ := f₂)
    (((Stab.contMDiffOn_newMap c).1.mdifferentiableOn (by simp)).comp
      ((contMDiff_torusShift.mdifferentiable (by simp)).mdifferentiableOn) fun y hy => (hf₂ y).1 hy)
    h.2.2.1 h.2.2.2.1 huniv h₁.le h₂ hcov hiff
  exact ⟨F, hF, hF', fun x hx => hF₁ x (h₁ ▸ hx), fun y hy => hF₂ y ((hf₂ y).2 hy)⟩

end FurtherTheory.FloerNaturality.Placement

end
