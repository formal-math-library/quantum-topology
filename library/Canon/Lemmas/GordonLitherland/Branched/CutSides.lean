/-
The two sides of the cut near a point off the pushed surface.
-/
import Canon.Lemmas.GordonLitherland.Branched.CutBall
import Canon.Lemmas.GordonLitherland.Branched.SurfaceRetraction
import Canon.Lemmas.Knot.GordonLitherland.NormalAlong

/-!
# The two sides of the cut

Near a point of the cut off the pushed surface the cut ball has two connected sides: with the
nearest-point retraction `p` the point of `ℝ³` under a nearby point `y` is `p + s n (p)` for a
unit normal field `n`, and the sides are `s > 0` and `s < 0`.

## Main definitions

* `Knot.GordonLitherland.sideRegion F f δ p`: the points of the ball over the `δ`-neighbourhood of
  `F` that lie above the pushed surface.
* `Knot.GordonLitherland.unitDisplacement p y`: the unit vector from the retraction to the point
  of `ℝ³` under `y`.

## Main results

* `Knot.GordonLitherland.IsNearestRetraction.exists_sides`.
-/

open scoped Manifold ContDiff Topology InnerProductSpace
open Set Metric Filter

noncomputable section

namespace Knot.GordonLitherland

variable {F C : Set E3} {f : E3 → ℝ} {δ : ℝ} {p : E3 → E3}

/-- The points of the ball over the `δ`-neighbourhood of `F` above the pushed surface. -/
def sideRegion (F : Set E3) (f : E3 → ℝ) (δ : ℝ) (p : E3 → E3) : Set E4 :=
  {y | ∃ x ∈ thickening δ F, 1 - f (p x) < ‖y‖ ∧ ‖y‖ ≤ 1 ∧ 0 < ‖y‖ ∧
    y = ‖y‖ • (stereoInv x : E4)}

/-- The unit vector from the retraction to the point under `y`. -/
def unitDisplacement (p : E3 → E3) (y : E4) : E3 :=
  ‖radialPoint y - p (radialPoint y)‖⁻¹ • (radialPoint y - p (radialPoint y))

/-- The directions that are not the pole form an open set on which the radial point is
continuous. -/
theorem continuousOn_radialPoint :
    IsOpen {y : E4 | 0 < ‖y‖ ∧ y 3 ≠ ‖y‖} ∧
      ContinuousOn radialPoint {y : E4 | 0 < ‖y‖ ∧ y 3 ≠ ‖y‖} := by
  refine ⟨(isOpen_lt continuous_const continuous_norm).inter
    (isOpen_ne_fun (EuclideanSpace.proj (3 : Fin 4) : E4 →L[ℝ] ℝ).continuous continuous_norm),
    fun y hy => ContinuousAt.continuousWithinAt ?_⟩
  have hne : (‖y‖⁻¹ • y) 3 ≠ 1 := fun h => hy.2 (by
    simp only [PiLp.smul_apply, smul_eq_mul] at h
    field_simp [hy.1.ne'] at h
    linarith)
  exact (differentiableAt_stereoProj hne).continuousAt.comp_of_eq
    ((continuousAt_id.norm.inv₀ hy.1.ne').smul continuousAt_id) rfl

/-- A point with these data lies on the ray of its radial point. -/
theorem eq_smul_stereoInv_radialPoint {y : E4} (hy : 0 < ‖y‖) (h3 : y 3 ≠ ‖y‖) :
    y = ‖y‖ • (stereoInv (radialPoint y) : E4) := by
  rw [radialPoint, stereoInv_stereoProj, smul_smul, mul_inv_cancel₀ hy.ne', one_smul]
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy.ne']
  · intro h
    simp only [PiLp.smul_apply, smul_eq_mul] at h
    field_simp [hy.ne'] at h
    exact h3 (by linarith)

/-- A point on a ray is not on the ray of the pole. -/
theorem apply_three_smul_stereoInv_ne {ρ : ℝ} (hρ : 0 < ρ) (x : E3) :
    (ρ • (stereoInv x : E4)) 3 ≠ ‖ρ • (stereoInv x : E4)‖ := by
  rw [norm_smul_stereoInv hρ.le]
  simp only [PiLp.smul_apply, smul_eq_mul]
  intro h
  exact stereoInv_apply_three_ne_one x (mul_left_cancel₀ hρ.ne' (h.trans (mul_one ρ).symm))

/-- At a point off the edge every tangent vector is in the positive tangent cone. -/
theorem mem_posTangentConeAt_of_mem_tangentConeAt {q w : E3} (hq : IsSurfaceAt F q) (hqF : q ∈ F)
    (hw : w ∈ tangentConeAt ℝ F q) : w ∈ posTangentConeAt F q := by
  obtain ⟨φ, hφ, hqs, hφF⟩ := hq
  have h0 := (mem_tangentConeAt_iff_of_surfaceChart hφ hφF hqs hqF).1 hw
  have := fderiv_chart_symm_mem_posTangentConeAt hφ hφF hqs (v := fderiv ℝ φ q w)
    (Eventually.of_forall fun s => by simp [show φ q 0 = 0 from chart_mem_of_mem hφF hqs hqF, h0])
  rwa [fderiv_chart_symm_comp hφ hqs] at this

/-- The data of a point of the side region. -/
theorem radialPoint_of_mem_sideRegion {y : E4} (hy : y ∈ sideRegion F f δ p) :
    radialPoint y ∈ thickening δ F ∧ 1 - f (p (radialPoint y)) < ‖y‖ ∧ ‖y‖ ≤ 1 ∧ 0 < ‖y‖ ∧
      y = ‖y‖ • (stereoInv (radialPoint y) : E4) := by
  obtain ⟨x, hx, h1, h2, h3, he⟩ := hy
  have : radialPoint y = x := by rw [he, radialPoint_smul h3]
  exact this ▸ ⟨hx, h1, h2, h3, he⟩

/-- Over the side region the foot is off the edge. -/
theorem IsDepth.retraction_notMem_edge (h : IsDepth F C f) {y : E4}
    (hy : y ∈ sideRegion F f δ p) : p (radialPoint y) ∉ C := fun hC => by
  obtain ⟨-, h1, h2, -⟩ := radialPoint_of_mem_sideRegion hy
  rw [h.eq_zero _ hC] at h1
  linarith

/-- The cut off the pushed surface is in the side region. -/
theorem IsNearestRetraction.cutSet_diff_subset (hr : IsNearestRetraction F δ p)
    (h : IsDepth F C f) : cutSet F f \ branchSet F f ⊆ sideRegion F f δ p := fun y hy => by
  obtain ⟨x, hx, h1, h2, he⟩ := h.exists_of_mem_cutSet_diff hy
  refine ⟨x, self_subset_thickening hr.pos F hx.1, ?_, h2, ?_, he⟩
  · rwa [hr.apply_self hx.1]
  · linarith [(h.mem_Ioo x hx).2]

/-- In the side region the cut ball is what lies over the complement of the surface. -/
theorem IsNearestRetraction.mem_cutBall_iff (hr : IsNearestRetraction F δ p) (h : IsDepth F C f)
    {y : E4} (hy : y ∈ sideRegion F f δ p) : y ∈ cutBall F f ↔ radialPoint y ∉ F := by
  obtain ⟨hx, h1, h2, h3, he⟩ := radialPoint_of_mem_sideRegion hy
  have hc : y ∈ cutSet F f ↔ radialPoint y ∈ F := by
    rw [he, h.smul_mem_cutSet_iff h3, radialPoint_smul h3]
    refine ⟨fun h => h.1, fun hF => ⟨hF, ?_, h2⟩⟩
    rw [hr.apply_self hF] at h1
    linarith
  simp [cutBall, h2, hc]

/-- A vector orthogonal to the tangent cone at a point off the edge is the unit normal up to a
multiple. -/
theorem exists_eq_smul_normal {q v n : E3}
    (hset : {u : E3 | ‖u‖ = 1 ∧ ∀ w ∈ tangentConeAt ℝ F q, ⟪u, w⟫_ℝ = 0} = {n, -n})
    (hv : ∀ w ∈ tangentConeAt ℝ F q, ⟪v, w⟫_ℝ = 0) : ∃ s : ℝ, |s| = ‖v‖ ∧ v = s • n := by
  rcases eq_or_ne v 0 with rfl | h0
  · exact ⟨0, by simp, by simp⟩
  have hne : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have hu : ‖v‖⁻¹ • v ∈ ({n, -n} : Set E3) := by
    rw [← hset]
    exact ⟨norm_smul_inv_norm h0, fun w hw => by rw [real_inner_smul_left, hv w hw, mul_zero]⟩
  rcases hu with hu | hu
  · exact ⟨‖v‖, abs_norm v, by rw [← hu, smul_smul, mul_inv_cancel₀ hne, one_smul]⟩
  · exact ⟨-‖v‖, by rw [abs_neg, abs_norm], by
      rw [neg_smul, ← smul_neg, ← (hu : _ = _), smul_smul, mul_inv_cancel₀ hne, one_smul]⟩

/-- The point at height `ρ` over a short normal `s • n` at `q`. -/
theorem IsNearestRetraction.normal_point (hr : IsNearestRetraction F δ p) (h : IsDepth F C f)
    {q n : E3} (hq : q ∈ F) (hn : ‖n‖ = 1) (hperp : ∀ w ∈ tangentConeAt ℝ F q, ⟪n, w⟫_ℝ = 0)
    {s ρ : ℝ} (hs : |s| < δ) (hlo : 1 - f q < ρ) (hup : ρ ≤ 1) :
    ρ • (stereoInv (q + s • n) : E4) ∈ sideRegion F f δ p ∧
      p (radialPoint (ρ • (stereoInv (q + s • n) : E4))) = q ∧
      (ρ • (stereoInv (q + s • n) : E4) ∈ cutBall F f ↔ s ≠ 0) ∧
      unitDisplacement p (ρ • (stereoInv (q + s • n) : E4)) = (s / |s|) • n := by
  have hρ : 0 < ρ := by linarith [(h.mem_Ico hq).2]
  have hd : dist (q + s • n) q < δ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hn, mul_one, Real.norm_eq_abs]
    exact hs
  have hp : p (q + s • n) = q := hr.eq_of_normal hq hd fun w hw => by
    rw [add_sub_cancel_left, real_inner_smul_left, hperp w hw, mul_zero]
  have hside : ρ • (stereoInv (q + s • n) : E4) ∈ sideRegion F f δ p := by
    refine ⟨q + s • n, mem_thickening_iff.2 ⟨q, hq, hd⟩, ?_⟩
    rw [norm_smul_stereoInv hρ.le, hp]
    exact ⟨hlo, hup, hρ, rfl⟩
  refine ⟨hside, by rw [radialPoint_smul hρ, hp], ?_, ?_⟩
  · rw [hr.mem_cutBall_iff h hside, radialPoint_smul hρ]
    refine ⟨fun hF hs0 => hF (by rw [hs0, zero_smul, add_zero]; exact hq), fun hs0 hF => ?_⟩
    have h0 := hp
    rw [hr.apply_self hF, add_eq_left, smul_eq_zero] at h0
    exact h0.elim hs0 fun h1 => by simp [h1] at hn
  · rw [unitDisplacement, radialPoint_smul hρ, hp, add_sub_cancel_left, norm_smul, hn, mul_one,
      smul_smul, Real.norm_eq_abs, inv_mul_eq_div]

/-- Every neighbourhood of a point off the edge contains an open one that meets the surface in a
connected set. -/
theorem exists_isPreconnected_inter {x : E3} (hx : IsSurfaceAt F x) {W : Set E3} (hW : W ∈ 𝓝 x) :
    ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ W ∧ IsPreconnected (F ∩ V) := by
  obtain ⟨φ, -, hxs, hφF⟩ := hx
  have h1 : φ.target ∩ φ.symm ⁻¹' interior W ∈ 𝓝 (φ x) :=
    (φ.continuousOn_symm.isOpen_inter_preimage φ.open_target isOpen_interior).mem_nhds
      ⟨φ.map_source hxs, by rw [mem_preimage, φ.left_inv hxs]; exact mem_interior_iff_mem_nhds.2 hW⟩
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 h1
  have hO : IsOpen (φ.source ∩ φ ⁻¹' ball (φ x) r) := φ.isOpen_inter_preimage isOpen_ball
  refine ⟨φ.source ∩ φ ⁻¹' ball (φ x) r, hO,
    mem_inter hxs (mem_preimage.2 (mem_ball_self hr)), fun z hz => ?_, ?_⟩
  · have := interior_subset (hsub hz.2).2
    rwa [φ.left_inv hz.1] at this
  have e : F ∩ (φ.source ∩ φ ⁻¹' ball (φ x) r) = φ.symm '' (ball (φ x) r ∩ {z | z 0 = 0}) := by
    ext q
    constructor
    · rintro ⟨hqF, hqs, hqb⟩
      exact ⟨φ q, ⟨hqb, chart_mem_of_mem hφF hqs hqF⟩, φ.left_inv hqs⟩
    · rintro ⟨z, ⟨hz, hz0⟩, rfl⟩
      have hzt := (hsub hz).1
      obtain ⟨q, ⟨hqs, hqF⟩, hqe⟩ : z ∈ φ '' (φ.source ∩ F) := by rw [hφF]; exact ⟨hzt, hz0⟩
      refine ⟨by rw [← hqe, φ.left_inv hqs]; exact hqF, φ.map_target hzt, ?_⟩
      rw [mem_preimage, φ.right_inv hzt]
      exact hz
  have hline : IsLinearMap ℝ fun z : E3 => z 0 := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  rw [e]
  exact ((convex_ball _ _).inter (convex_hyperplane hline 0)).isPreconnected.image _
    (φ.continuousOn_symm.mono fun z hz => (hsub hz.1).1)

/-- **The two sides.** -/
theorem IsNearestRetraction.exists_sides (hr : IsNearestRetraction F δ p) (h : IsDepth F C f)
    (hint : ∀ q ∈ F \ C, IsSurfaceAt F q) (hedge : ∀ q ∈ C, IsSurfaceWithEdgeAt F C q) {y : E4}
    (hy : y ∈ cutSet F f \ branchSet F f) {Ω : Set E4} (hΩ : Ω ∈ 𝓝 y) :
    ∃ (Nb P N : Set E4) (ν : E4 → E3), IsOpen Nb ∧ y ∈ Nb ∧
      Nb ∩ closedBall 0 1 ⊆ Ω ∩ sideRegion F f δ p ∧ ContinuousOn ν (Nb ∩ closedBall 0 1) ∧
      IsPreconnected P ∧ IsPreconnected N ∧ Nb ∩ cutBall F f = P ∪ N ∧
      (∀ z ∈ P, unitDisplacement p z = ν z) ∧ (∀ z ∈ N, unitDisplacement p z = -ν z) ∧
      ∀ z ∈ Nb ∩ cutSet F f, z ∈ closure P ∧ z ∈ closure N ∧ ‖ν z‖ = 1 ∧
        ∀ w ∈ posTangentConeAt F (p (radialPoint z)), ⟪ν z, w⟫_ℝ = 0 := by
  obtain ⟨x₀, hx₀, hlo, hup, hey⟩ := h.exists_of_mem_cutSet_diff hy
  have hρ₀ : 0 < ‖y‖ := by linarith [(h.mem_Ioo x₀ hx₀).2]
  have hr₀ : radialPoint y = x₀ := by rw [hey, radialPoint_smul hρ₀]
  obtain ⟨Un, n, hUn, hxUn, hn, -, hnn⟩ := exists_localNormal hint hedge hx₀.1
  have hnc : ContinuousAt n x₀ := hn.continuousOn.continuousAt (hUn.mem_nhds hxUn)
  set Θ : E3 → ℝ → ℝ → E4 := fun q s ρ => ρ • (stereoInv (q + s • n q) : E4) with hΘ
  -- one radius of safety in all three parameters
  obtain ⟨e, he, hball⟩ : ∃ e > 0, ∀ q : E3, ∀ s ρ : ℝ, dist q x₀ < e → |s| < e → |ρ - ‖y‖| < e →
      Θ q s ρ ∈ Ω ∧ 1 - f q < ρ ∧ q ∈ Un := by
    have h1 : ContinuousAt (fun q : E3 × ℝ × ℝ => Θ q.1 q.2.1 q.2.2) (x₀, 0, ‖y‖) :=
      continuousAt_snd.snd.smul
        ((continuous_subtype_val.comp continuous_stereoInv).continuousAt.comp
        (continuousAt_fst.add (continuousAt_snd.fst.smul (hnc.comp_of_eq continuousAt_fst rfl))))
    have h2 : Ω ∈ 𝓝 (Θ x₀ 0 ‖y‖) := by
      have : Θ x₀ 0 ‖y‖ = y := by simp [hΘ, ← hey]
      rwa [this]
    have hf := h.continuous
    have h4 : IsOpen {q : E3 × ℝ × ℝ | 1 - f q.1 < q.2.2} :=
      isOpen_lt (by fun_prop) (by fun_prop)
    have h3 : ∀ᶠ q : E3 × ℝ × ℝ in 𝓝 (x₀, 0, ‖y‖),
        Θ q.1 q.2.1 q.2.2 ∈ Ω ∧ 1 - f q.1 < q.2.2 ∧ q.1 ∈ Un :=
      (h1.eventually h2).and (Filter.Eventually.and
        (h4.mem_nhds (show (x₀, (0 : ℝ), ‖y‖) ∈ _ from hlo))
        (continuousAt_fst.eventually (hUn.mem_nhds hxUn)))
    obtain ⟨e, he, hsub⟩ := Metric.eventually_nhds_iff.1 h3
    refine ⟨e, he, fun q s ρ hq hs hρ => hsub (y := (q, s, ρ)) ?_⟩
    simp only [Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff]
    exact ⟨hq, hs, hρ⟩
  obtain ⟨V, hVo, hx₀V, hVe, hpiece⟩ := exists_isPreconnected_inter (hint x₀ hx₀)
    (ball_mem_nhds x₀ he)
  set ε := min e δ
  have hε : 0 < ε := lt_min he hr.pos
  set J : Set ℝ := Ioo (‖y‖ - e) (‖y‖ + e) ∩ Iic 1
  -- the data of a parameter
  have hdata : ∀ q ∈ F ∩ V, ∀ s : ℝ, |s| < ε → ∀ ρ ∈ J, Θ q s ρ ∈ Ω ∧ 1 - f q < ρ ∧
      ‖n q‖ = 1 ∧ {u : E3 | ‖u‖ = 1 ∧ ∀ w ∈ tangentConeAt ℝ F q, ⟪u, w⟫_ℝ = 0} = {n q, -n q} ∧
      (∀ w ∈ tangentConeAt ℝ F q, ⟪n q, w⟫_ℝ = 0) ∧ q ∉ C := by
    intro q hq s hs ρ hρ
    obtain ⟨h1, h2, h3⟩ := hball q s ρ (hVe hq.2) (hs.trans_le (min_le_left _ _))
      (abs_lt.2 ⟨by linarith [hρ.1.1], by linarith [hρ.1.2]⟩)
    obtain ⟨hn1, hset⟩ := hnn q ⟨h3, hq.1⟩
    exact ⟨h1, h2, hn1, hset, ((Set.ext_iff.1 hset (n q)).2 (mem_insert _ _)).2,
      fun hC => by rw [h.eq_zero q hC] at h2; linarith [mem_Iic.1 hρ.2]⟩
  -- the neighbourhood
  obtain ⟨hO, hrc⟩ := continuousOn_radialPoint
  set Nb : Set E4 := {z | 0 < ‖z‖ ∧ z 3 ≠ ‖z‖} ∩ radialPoint ⁻¹' (thickening δ F ∩
      (p ⁻¹' V ∩ {x | dist x (p x) < ε})) ∩ norm ⁻¹' Ioo (‖y‖ - e) (‖y‖ + e) with hNb
  have hNbo : IsOpen Nb := by
    refine IsOpen.inter (hrc.isOpen_inter_preimage hO ?_) (isOpen_Ioo.preimage continuous_norm)
    have h1 : IsOpen (thickening δ F ∩ p ⁻¹' V) :=
      hr.continuousOn.isOpen_inter_preimage isOpen_thickening hVo
    have h2 : IsOpen (thickening δ F ∩ (fun x => dist x (p x)) ⁻¹' Iio ε) :=
      ContinuousOn.isOpen_inter_preimage (continuous_dist.comp_continuousOn
        (continuousOn_id.prodMk hr.continuousOn)) isOpen_thickening isOpen_Iio
    convert h1.inter h2 using 1
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_Iio, mem_ofPred_eq]
    tauto
  have hyNb : y ∈ Nb := by
    refine ⟨⟨⟨hρ₀, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
    · rw [hey]
      exact apply_three_smul_stereoInv_ne hρ₀ x₀
    · rw [hr₀]; exact self_subset_thickening hr.pos F hx₀.1
    · rw [hr₀, mem_preimage, hr.apply_self hx₀.1]; exact hx₀V
    · rw [hr₀]
      simpa [hr.apply_self hx₀.1] using hε
    · exact ⟨by linarith, by linarith⟩
  -- the points of the neighbourhood in the ball are the points of the parameters
  have hinv : ∀ z ∈ Nb, ‖z‖ ≤ 1 →
      ∃ s : ℝ, |s| < ε ∧ p (radialPoint z) ∈ F ∩ V ∧ ‖z‖ ∈ J ∧
        z = Θ (p (radialPoint z)) s ‖z‖ := by
    rintro z ⟨⟨⟨hz0, hz3⟩, hth, hpV, hd⟩, hzn⟩ hz1
    have hq : p (radialPoint z) ∈ F ∩ V := ⟨hr.mem _ hth, hpV⟩
    obtain ⟨-, -, hn1, hset, -, hC⟩ := hdata _ hq 0 (by simpa using hε) _ ⟨hzn, hz1⟩
    obtain ⟨s, hs, he'⟩ := exists_eq_smul_normal hset fun w hw =>
      hr.inner_eq_zero hth (hint _ ⟨hq.1, hC⟩)
        (mem_posTangentConeAt_of_mem_tangentConeAt (hint _ ⟨hq.1, hC⟩) hq.1 hw)
    refine ⟨s, ?_, hq, ⟨hzn, hz1⟩, ?_⟩
    · rw [hs, ← dist_eq_norm]
      exact hd
    · simp only [hΘ]
      rw [← he', add_sub_cancel]
      exact eq_smul_stereoInv_radialPoint hz0 hz3
  have hout : ∀ q ∈ F ∩ V, ∀ s : ℝ, |s| < ε → ∀ ρ ∈ J,
      Θ q s ρ ∈ Nb ∧ Θ q s ρ ∈ Ω ∩ sideRegion F f δ p ∧ p (radialPoint (Θ q s ρ)) = q ∧
        (Θ q s ρ ∈ cutBall F f ↔ s ≠ 0) ∧
        unitDisplacement p (Θ q s ρ) = (s / |s|) • n q := by
    intro q hq s hs ρ hρ
    obtain ⟨hΩ', hlo', hn1, -, hperp, -⟩ := hdata q hq s hs ρ hρ
    obtain ⟨hside, hp, hcut, hu⟩ := hr.normal_point h hq.1 hn1 hperp
      (hs.trans_le (min_le_right _ _)) hlo' hρ.2
    obtain ⟨hth, -, -, hpos, heq⟩ := radialPoint_of_mem_sideRegion hside
    have hρ0 : 0 < ρ := by linarith [(h.mem_Ico hq.1).2]
    refine ⟨⟨⟨⟨hpos, ?_⟩, hth, ?_, ?_⟩, ?_⟩, ⟨hΩ', hside⟩, hp, hcut, hu⟩
    · exact apply_three_smul_stereoInv_ne hρ0 _
    · rw [mem_preimage, hp]; exact hq.2
    · rw [mem_ofPred_eq, hp, radialPoint_smul hρ0, dist_eq_norm, add_sub_cancel_left, norm_smul,
        hn1, mul_one, Real.norm_eq_abs]
      exact hs
    · rw [mem_preimage, norm_smul_stereoInv hρ0.le]
      exact hρ.1
  set I := fun S : Set ℝ => (fun q : E3 × ℝ × ℝ => Θ q.1 q.2.1 q.2.2) '' ((F ∩ V) ×ˢ S ×ˢ J)
  have hI : ∀ S ⊆ Ioo (-ε) ε, IsPreconnected S → IsPreconnected (I S) := by
    intro S hS hSc
    have hc : ContinuousOn (fun q : E3 × ℝ × ℝ => n q.1) ((F ∩ V) ×ˢ S ×ˢ J) :=
      hn.continuousOn.comp continuousOn_fst fun q hq => (hball q.1 q.2.1 q.2.2 (hVe hq.1.2)
        ((abs_lt.2 (hS hq.2.1)).trans_le (min_le_left _ _))
        (abs_lt.2 ⟨by linarith [hq.2.2.1.1], by linarith [hq.2.2.1.2]⟩)).2.2
    exact (hpiece.prod (hSc.prod ((convex_Ioo _ _).inter (convex_Iic 1)).isPreconnected)).image _
      (continuousOn_snd.snd.smul
        ((continuous_subtype_val.comp continuous_stereoInv).comp_continuousOn
        (continuousOn_fst.add (continuousOn_snd.fst.smul hc))))
  have hpos : Ioo 0 ε ⊆ Ioo (-ε) ε := Ioo_subset_Ioo_left (by linarith)
  have hneg : Ioo (-ε) 0 ⊆ Ioo (-ε) ε := Ioo_subset_Ioo_right hε.le
  refine ⟨Nb, I (Ioo 0 ε), I (Ioo (-ε) 0), fun z => n (p (radialPoint z)), hNbo, hyNb, ?_, ?_,
    hI _ hpos isPreconnected_Ioo, hI _ hneg isPreconnected_Ioo, ?_, ?_, ?_, ?_⟩
  · rintro z ⟨hzN, hz1⟩
    obtain ⟨s, hs, hq, hρ, he'⟩ := hinv z hzN (by simpa using hz1)
    rw [he']
    exact (hout _ hq s hs _ hρ).2.1
  · refine hn.continuousOn.comp ((hr.continuousOn.comp (hrc.mono fun z hz => hz.1.1.1)
      fun z hz => hz.1.1.2.1)) fun z hz => ?_
    obtain ⟨hq, hρ⟩ : p (radialPoint z) ∈ F ∩ V ∧ ‖z‖ ∈ J :=
      (hinv z hz.1 (by simpa using hz.2)).elim fun _ h => ⟨h.2.1, h.2.2.1⟩
    exact (hball _ 0 ‖z‖ (hVe hq.2) (by simpa using he)
      (abs_lt.2 ⟨by linarith [hρ.1.1], by linarith [hρ.1.2]⟩)).2.2
  · ext z
    constructor
    · rintro ⟨hzN, hzc⟩
      obtain ⟨s, hs, hq, hρ, he'⟩ := hinv z hzN (by simpa using hzc.1)
      have hs0 : s ≠ 0 := (hout _ hq s hs _ hρ).2.2.2.1.1 (he' ▸ hzc)
      rcases lt_or_gt_of_ne hs0 with hs0 | hs0
      · exact Or.inr ⟨(_, s, _), ⟨hq, ⟨(abs_lt.1 hs).1, hs0⟩, hρ⟩, he'.symm⟩
      · exact Or.inl ⟨(_, s, _), ⟨hq, ⟨hs0, (abs_lt.1 hs).2⟩, hρ⟩, he'.symm⟩
    · rintro (⟨⟨q, s, ρ⟩, ⟨hq, hs, hρ⟩, rfl⟩ | ⟨⟨q, s, ρ⟩, ⟨hq, hs, hρ⟩, rfl⟩)
      · obtain ⟨h1, -, -, h2, -⟩ := hout q hq s (abs_lt.2 (hpos hs)) ρ hρ
        exact ⟨h1, h2.2 hs.1.ne'⟩
      · obtain ⟨h1, -, -, h2, -⟩ := hout q hq s (abs_lt.2 (hneg hs)) ρ hρ
        exact ⟨h1, h2.2 hs.2.ne⟩
  · rintro _ ⟨⟨q, s, ρ⟩, ⟨hq, hs, hρ⟩, rfl⟩
    obtain ⟨-, -, hp, -, hu⟩ := hout q hq s (abs_lt.2 (hpos hs)) ρ hρ
    simp only
    rw [hu, hp, abs_of_pos hs.1, div_self hs.1.ne', one_smul]
  · rintro _ ⟨⟨q, s, ρ⟩, ⟨hq, hs, hρ⟩, rfl⟩
    obtain ⟨-, -, hp, -, hu⟩ := hout q hq s (abs_lt.2 (hneg hs)) ρ hρ
    simp only
    rw [hu, hp, abs_of_neg hs.2, div_neg, div_self hs.2.ne, neg_smul, one_smul]
  · rintro z ⟨hzN, hzc⟩
    obtain ⟨s, hs, hq, hρ, he'⟩ := hinv z hzN (by simpa using h.cutSet_subset_closedBall hzc)
    have hs0 : s = 0 := by
      by_contra hs0
      exact ((hout _ hq s hs _ hρ).2.2.2.1.2 hs0).2 (he' ▸ hzc)
    subst hs0
    obtain ⟨-, -, hn1, -, hperp, -⟩ := hdata _ hq 0 hs _ hρ
    have hlim : ∀ S : Set ℝ, Tendsto (fun t => Θ (p (radialPoint z)) t ‖z‖) (𝓝[S] 0) (𝓝 z) := by
      intro S
      have hc : Continuous fun t : ℝ => Θ (p (radialPoint z)) t ‖z‖ :=
        ((continuous_subtype_val.comp continuous_stereoInv).comp
          (by fun_prop : Continuous fun t : ℝ => p (radialPoint z) + t • n (p (radialPoint z)))
          ).const_smul ‖z‖
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := S))
      rwa [← he'] at this
    refine ⟨mem_closure_of_tendsto (hlim (Ioi 0)) ?_, mem_closure_of_tendsto (hlim (Iio 0)) ?_, hn1,
      fun w hw => hperp w (tangentConeAt_mono_field hw)⟩
    · filter_upwards [Ioo_mem_nhdsGT hε] with t ht using ⟨(_, t, _), ⟨hq, ht, hρ⟩, rfl⟩
    · filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.2 hε)] with t ht using
        ⟨(_, t, _), ⟨hq, ht, hρ⟩, rfl⟩

end Knot.GordonLitherland
