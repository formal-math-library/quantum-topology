/-
The region of a lasagna diagram and equations of its surface there.
-/
import Canon.Lasagna.Filling
import Canon.Lemmas.Lasagna.Cutting.Ball
import Canon.Lemmas.Lasagna.GlTwo.Coned.Equations

/-!
# The region of a diagram

The surface of a lasagna diagram lies in the closed unit ball less the open inner balls, crosses
the spheres that bound this region, and so has equations in it at every point.

## Main definitions and results

* `Lasagna.GlTwo.diagramRegion D`: the region.
* `Lasagna.GlTwo.exists_ballInverse`: the inverse of a parametrised ball as a map of `ℝ⁴`.
* `Lasagna.GlTwo.exists_frame_outer`, `Lasagna.GlTwo.exists_frame_inner`: transverse frames.
* `Lasagna.GlTwo.exists_diagramEquation`: the equations.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Function Module Metric

noncomputable section

namespace Lasagna.GlTwo

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The parametrised ball has a smooth inverse on an open set. -/
theorem exists_ballInverse (b : Ball (Manifold.Orientation.euclidean 4)) :
    ∃ (U V : Set E4) (f : E4 → E4), IsOpen U ∧ closedBall 0 1 ⊆ U ∧ IsOpen V ∧
      V = b.toFun '' U ∧ ContDiffOn ℝ ∞ b.toFun U ∧ ContDiffOn ℝ ∞ f V ∧
      (∀ p ∈ U, f (b.toFun p) = p) ∧ (∀ y ∈ V, b.toFun (f y) = y) ∧
      (∀ p ∈ U, ∀ v, fderiv ℝ f (b.toFun p) (fderiv ℝ b.toFun p v) = v) ∧
      ∀ y ∈ V, ∀ v, fderiv ℝ b.toFun (f y) (fderiv ℝ f y v) = v := by
  obtain ⟨U₀, hU₀, hU₀c, hb, -, -, -⟩ := b.exists_open'
  obtain ⟨U, V, f, hU, hUc, hV, hVU, hf, -, hfb, -, -, -, -, -⟩ := b.exists_inverse
  set U' := U ∩ U₀
  have hb' : ContDiffOn ℝ ∞ b.toFun U' :=
    (contMDiffOn_iff_contDiffOn.1 hb).mono inter_subset_right
  have hf' : ContDiffOn ℝ ∞ f V := contMDiffOn_iff_contDiffOn.1 hf
  set V' := V ∩ f ⁻¹' U'
  have hV' : IsOpen V' := hf'.continuousOn.isOpen_inter_preimage hV (hU.inter hU₀)
  have hVeq : V' = b.toFun '' U' := by
    ext y
    constructor
    · rintro ⟨hy, hyU⟩
      rw [hVU] at hy
      obtain ⟨p, hp, rfl⟩ := hy
      rw [mem_preimage, hfb p hp] at hyU
      exact ⟨p, hyU, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨hVU ▸ mem_image_of_mem _ hp.1, by rw [mem_preimage, hfb p hp.1]; exact hp⟩
  have hbf : ∀ y ∈ V', b.toFun (f y) = y := by
    rw [hVeq]
    rintro _ ⟨p, hp, rfl⟩
    rw [hfb p hp.1]
  have hbd : ∀ p ∈ U', DifferentiableAt ℝ b.toFun p := fun p hp =>
    (hb'.contDiffAt ((hU.inter hU₀).mem_nhds hp)).differentiableAt (by simp)
  have hfd : ∀ y ∈ V', DifferentiableAt ℝ f y := fun y hy =>
    (hf'.contDiffAt (hV.mem_nhds hy.1)).differentiableAt (by simp)
  refine ⟨U', V', f, hU.inter hU₀, subset_inter hUc hU₀c, hV', hVeq, hb',
    hf'.mono inter_subset_left, fun p hp => hfb p hp.1, hbf, fun p hp v => ?_, fun y hy v => ?_⟩
  · have hpV : b.toFun p ∈ V' := hVeq ▸ mem_image_of_mem _ hp
    rw [← ContinuousLinearMap.comp_apply, ← fderiv_comp p (hfd _ hpV) (hbd p hp),
      Filter.EventuallyEq.fderiv_eq (show f ∘ b.toFun =ᶠ[𝓝 p] id from
        eventually_of_mem ((hU.inter hU₀).mem_nhds hp) fun q hq => hfb q hq.1), fderiv_id]
    rfl
  · rw [← ContinuousLinearMap.comp_apply, ← fderiv_comp y (hbd _ hy.2) (hfd y hy),
      Filter.EventuallyEq.fderiv_eq (show b.toFun ∘ f =ᶠ[𝓝 y] id from
        eventually_of_mem (hV'.mem_nhds hy) hbf), fderiv_id]
    rfl

variable {ι : Type} [Finite ι] {L : ι → SphereLink} {T : SphereLink} (D : Lasagna.Diagram L T)

/-- The closed unit ball less the open inner balls. -/
def diagramRegion : Set E4 := closedBall 0 1 \ ⋃ i, (D.ball i).toFun '' ball 0 1

/-- The surface lies in the region. -/
theorem carrier_subset_diagramRegion : D.surface.carrier ⊆ diagramRegion D := by
  refine fun x hx => ⟨D.carrier_subset' hx, fun h => ?_⟩
  obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 h
  have hpc : p ∈ closedBall (0 : E4) 1 := ball_subset_closedBall hp
  obtain ⟨q, -, hq⟩ := (D.inter_image' i).subset ⟨hx, p, hpc, rfl⟩
  obtain ⟨U, -, hUc, -, hinj, -, -⟩ := (D.ball i).exists_open'
  have e : (q : E4) = p := hinj (hUc (sphere_subset_closedBall q.2)) (hUc hpc) hq
  rw [← e, mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 q.2] at hp
  exact lt_irrefl _ hp

/-- At a point of the unit sphere some frame is transverse to the sphere. -/
theorem exists_frame_outer {x : E4} (hx : x ∈ D.surface.carrier) (h1 : ‖x‖ = 1) :
    ∃ p ∈ D.surface.frames, p.1.proj = x ∧ ⟪x, vec p.1⟫ ≠ 0 := by
  obtain ⟨hcar, hfr, -⟩ := D.crosses_standard'
  obtain ⟨_, ⟨v, hv, rfl⟩, rfl⟩ :=
    hcar.subset ⟨hx, ⟨⟨x, mem_sphere_zero_iff_norm.2 h1⟩, rfl⟩⟩
  obtain ⟨a, ha, hframe⟩ := hfr v hv
  refine ⟨_, hframe, rfl, ?_⟩
  have e : (mfderiv (𝓡 4) (𝓡 4) Ball.standard.toFun (v.proj : E4) a : E4) = a := by
    rw [show Ball.standard.toFun = id from rfl, mfderiv_id]
    rfl
  show ⟪(v.proj : E4), (mfderiv (𝓡 4) (𝓡 4) Ball.standard.toFun (v.proj : E4) a : E4)⟫ ≠ 0
  rw [e, real_inner_comm]
  exact ha.ne'

/-- At a point of an inner sphere some frame is transverse to the sphere. -/
theorem exists_frame_inner {i : ι} {q : E4} (hq : ‖q‖ = 1)
    (hx : (D.ball i).toFun q ∈ D.surface.carrier) :
    ∃ p ∈ D.surface.frames, p.1.proj = (D.ball i).toFun q ∧
      ∃ a, ⟪q, a⟫ ≠ 0 ∧ vec p.1 = fderiv ℝ (D.ball i).toFun q a := by
  obtain ⟨hcar, hfr, -⟩ := D.crosses' i
  obtain ⟨q', ⟨v, hv, rfl⟩, he⟩ :=
    hcar.subset ⟨hx, ⟨⟨q, mem_sphere_zero_iff_norm.2 hq⟩, rfl⟩⟩
  obtain ⟨U, -, hUc, -, hinj, -, -⟩ := (D.ball i).exists_open'
  obtain rfl : (v.proj : E4) = q :=
    hinj (hUc (sphere_subset_closedBall v.proj.2))
      (hUc (mem_closedBall_zero_iff.2 hq.le)) he
  obtain ⟨a, ha, hframe⟩ := hfr v hv
  refine ⟨_, hframe, rfl, a, by rw [real_inner_comm]; exact ha.ne', ?_⟩
  show (mfderiv (𝓡 4) (𝓡 4) (D.ball i).toFun (v.proj : E4) a : E4) = _
  rw [mfderiv_eq_fderiv]
  rfl

/-- **The surface of a diagram has equations in its region.** -/
theorem exists_diagramEquation {x : E4} (hx : x ∈ D.surface.carrier) :
    ∃ U g, IsSurfaceEquation D.surface (diagramRegion D) U g ∧ x ∈ U := by
  have hcl : ∀ i, IsClosed (D.ball i).image := fun i => by
    obtain ⟨U, -, hUc, hb, -, -, -⟩ := (D.ball i).exists_open'
    exact ((isCompact_closedBall 0 1).image_of_continuousOn (hb.continuousOn.mono hUc)).isClosed
  refine exists_surfaceEquation D.surface (carrier_subset_diagramRegion D) (fun x hxb => ?_) hx
  have hsub : ∀ (i : ι) (K : SphereLink), (D.ball i).sphereMap '' K.carrier ⊆ (D.ball i).image :=
    fun i K => by
      rintro _ ⟨p, -, rfl⟩
      exact ⟨p, sphere_subset_closedBall p.2, rfl⟩
  rw [D.boundary_eq'] at hxb
  obtain ⟨p₀, hp₀, rfl⟩ | hxb := hxb
  · have hn : ‖(p₀ : E4)‖ = 1 := mem_sphere_zero_iff_norm.1 p₀.2
    have hxS : (p₀ : E4) ∈ D.surface.carrier :=
      (D.crosses_standard'.1.symm.subset ⟨p₀, hp₀, rfl⟩).1
    obtain ⟨p, hp, hpx, hne⟩ := exists_frame_outer D hxS hn
    refine ⟨fun y => 1 - ‖y‖ ^ 2, (⋃ i, (D.ball i).image)ᶜ,
      (isClosed_iUnion_of_finite hcl).isOpen_compl, fun h => ?_,
      (contDiff_const.sub (contDiff_id.norm_sq ℝ)).contDiffOn, fun y hy => ?_, fun y hy => ?_,
      p, hp, hpx, ?_⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact absurd hn (mem_ball_zero_iff.1 (D.image_subset' i hi)).ne
    · have h := mem_closedBall_zero_iff.1 hy.2.1
      nlinarith [norm_nonneg y]
    · obtain ⟨hyV, hyb⟩ := hy
      rw [D.boundary_eq'] at hyb
      rcases hyb with ⟨q, -, rfl⟩ | hyb
      · show 1 - ‖(q : E4)‖ ^ 2 = 0
        rw [mem_sphere_zero_iff_norm.1 q.2]
        norm_num
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hyb
        exact absurd (mem_iUnion.2 ⟨i, hsub i _ hi⟩) hyV
    · show fderiv ℝ (fun y => 1 - ‖y‖ ^ 2) (p₀ : E4) (vec p.1) ≠ 0
      rw [((hasStrictFDerivAt_norm_sq (p₀ : E4)).hasFDerivAt.const_sub 1).fderiv]
      simp only [neg_apply, smul_apply, innerSL_apply_apply, nsmul_eq_mul, ne_eq,
        neg_eq_zero, mul_eq_zero, Nat.cast_ofNat, OfNat.ofNat_ne_zero, false_or]
      exact hne
  · obtain ⟨i, q, hqK, rfl⟩ := mem_iUnion.1 hxb |>.imp fun i h => h
    have hn : ‖(q : E4)‖ = 1 := mem_sphere_zero_iff_norm.1 q.2
    obtain ⟨U, W, f, hU, hUc, hW, hWU, -, hf, hfb, hbf, hdf, -⟩ := exists_ballInverse (D.ball i)
    have hqU : (q : E4) ∈ U := hUc (sphere_subset_closedBall q.2)
    have hxS : (D.ball i).toFun q ∈ D.surface.carrier :=
      ((D.inter_image' i).symm.subset ⟨q, hqK, rfl⟩).1
    obtain ⟨p, hp, hpx, a, hne, hpa⟩ := exists_frame_inner D hn hxS
    refine ⟨fun y => ‖f y‖ ^ 2 - 1,
      W ∩ ((⋃ j : {j // j ≠ i}, (D.ball j.1).image)ᶜ ∩ ball 0 1),
      hW.inter ((isClosed_iUnion_of_finite fun j : {j // j ≠ i} => hcl j.1).isOpen_compl.inter
        isOpen_ball), ⟨hWU ▸ mem_image_of_mem _ hqU, fun h => ?_, ?_⟩,
      (((hf.mono inter_subset_left).norm_sq ℝ).sub contDiffOn_const), fun y hy => ?_,
      fun y hy => ?_, p, hp, hpx, ?_⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact Set.disjoint_left.1 (D.disjoint' j.2) hj ⟨q, sphere_subset_closedBall q.2, rfl⟩
    · exact D.image_subset' i ⟨q, sphere_subset_closedBall q.2, rfl⟩
    · show 0 ≤ ‖f y‖ ^ 2 - 1
      by_contra h
      refine hy.2.2 (mem_iUnion.2 ⟨i, f y, ?_, hbf y hy.1.1⟩)
      rw [mem_ball_zero_iff]
      nlinarith [norm_nonneg (f y), not_le.1 h]
    · obtain ⟨⟨-, hyo, hy1⟩, hyb⟩ := hy
      rw [D.boundary_eq'] at hyb
      rcases hyb with ⟨q', -, rfl⟩ | hyb
      · exact absurd (mem_sphere_zero_iff_norm.1 q'.2) (mem_ball_zero_iff.1 hy1).ne
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hyb
        by_cases hji : j = i
        · subst hji
          obtain ⟨q', -, rfl⟩ := hj
          show ‖f ((D.ball j).toFun q')‖ ^ 2 - 1 = 0
          rw [hfb _ (hUc (sphere_subset_closedBall q'.2)), mem_sphere_zero_iff_norm.1 q'.2]
          norm_num
        · exact absurd (mem_iUnion.2 ⟨⟨j, hji⟩, hsub j _ hj⟩) hyo
    · show fderiv ℝ (fun y => ‖f y‖ ^ 2 - 1) ((D.ball i).toFun q) (vec p.1) ≠ 0
      have hd : HasFDerivAt f (fderiv ℝ f ((D.ball i).toFun q)) ((D.ball i).toFun q) :=
        ((hf.contDiffAt (hW.mem_nhds (hWU ▸ mem_image_of_mem _ hqU))).differentiableAt
          (by simp)).hasFDerivAt
      rw [(hd.norm_sq.sub_const 1).fderiv, hpa]
      simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        hdf _ hqU, hfb _ hqU, nsmul_eq_mul, ne_eq, mul_eq_zero, Nat.cast_ofNat,
        OfNat.ofNat_ne_zero, false_or]
      exact hne

end Lasagna.GlTwo

end
