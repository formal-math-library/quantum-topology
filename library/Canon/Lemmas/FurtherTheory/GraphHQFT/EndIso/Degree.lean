/-
The degrees of tracks on an end of a coloured G-graph.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ArcDisc
import Canon.Lemmas.FurtherTheory.GraphHQFT.EndIso.Tracks
import Canon.Lemmas.FurtherTheory.GraphHQFT.GraphIso
import Canon.Lemmas.FurtherTheory.GraphHQFT.MarkedSurface.Meridians

/-!
# Degrees of tracks on an end of a coloured `G`-graph

A loop around a marked point of a surface that is an end of a coloured `G`-graph is a meridian of
the arc that ends there.  So a track of the marked point and the track of the arc that it determines
have the same degree.

## Main results

* `FurtherTheory.GraphHQFT.ColouredSurface.EndIso.elem_loop`: elements of loops.
* `FurtherTheory.GraphHQFT.ColouredSurface.EndIso.elem_eq_degree`: degrees of tracks.
-/

open Set Filter Topology CategoryTheory MonoidalCategory TensorCat RibbonGraphB HQFT
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- If a path `ρ` leads the image of a loop `β` to the loop `μ`, then the image of the loop
`γ β γ⁻¹` is `μ` along the image of `γ` and `ρ`. -/
theorem trans_eq_map_of_homotopic {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(Y, Z)) {y y' : Y} {z : Z} (γ : Path y y') (β : Path y' y') {ρ : Path (f y') z}
    {μ : Path z z} (h : ((ρ.trans μ).trans ρ.symm).Homotopic (β.map f.continuous)) :
    ((Path.Homotopic.Quotient.mk ((γ.map f.continuous).trans ρ)).trans (.mk μ)).trans
      (Path.Homotopic.Quotient.mk ((γ.map f.continuous).trans ρ)).symm =
      (Path.Homotopic.Quotient.mk ((γ.trans β).trans γ.symm)).map f := by
  have h' := Path.Homotopic.Quotient.eq.2 h
  have e : (Path.Homotopic.Quotient.mk ((γ.trans β).trans γ.symm)).map f = .mk
      (((γ.map f.continuous).trans (β.map f.continuous)).trans (γ.map f.continuous).symm) := by
    refine congrArg Path.Homotopic.Quotient.mk ?_
    simp only [Path.map_trans, Path.map_symm]
  rw [e, ← Path.Homotopic.Quotient.mk_symm, Path.trans_symm]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at h' ⊢
  rw [← h']
  simp

namespace ColouredSurface.EndIso

variable {M : ColouredSurface S φ} {P : ColouredXGraph S φ} {o : Bool} (r : M.EndIso P o)
  {p : M.Point} {a : M.marks}

/-- The image of a class of loops has the same element. -/
theorem elem_loop (β : M.Loop p) : GGraph.elem φ (r.loop β) = MarkedSurface.elem φ β := by
  obtain ⟨g, h, H⟩ := r.mapClass_eq
  have h₁ : MarkedSurface.elem φ β = φ (.op (FundamentalGroup.fromPath
      ((β.map g.1.1).cast (g.1.2 p.1 p.2).symm (g.1.2 p.1 p.2).symm))) :=
    congrArg (Quotient.lift _ _) g.2.symm
  rw [h₁, GGraph.elem_eq_of_rep φ h]
  induction β using Path.Homotopic.Quotient.ind with | mk β =>
  exact congrArg (fun δ => φ (.op (FundamentalGroup.fromPath (.mk δ))))
    (Path.ext (funext fun s => (H (β s) (r.offMarks (β s)) rfl).symm) :
      ((β.map r.offMarks.continuous).map h.1.1.continuous).cast
        (h.1.2 (r.point p).1 (r.point p).2).symm (h.1.2 (r.point p).1 (r.point p).2).symm =
      (β.map g.1.1.continuous).cast (g.1.2 p.1 p.2).symm (g.1.2 p.1 p.2).symm)

/-- Coordinates of the disc across the arc near a marked point, in the chart there. -/
theorem exists_chart (a : M.marks) : let c := extChartAt (𝓡 2) (a : M.M)
    ∃ (h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      HasFDerivAt h D (c a) ∧ h (c a) = 0 ∧
      (SignType.sign D.det : ℝ) * MarkedSurface.spinSign a = 1 ∧
      ∀ᶠ y in 𝓝 (c a), ContinuousAt h y ∧
        r.toFun (c.symm y) = P.graph.disc (r.tip a).1 (level (r.tip a).2) (h y) := by
  intro c
  obtain ⟨χ, hχ, hχa, h, -, hd⟩ := r.exists_coordinates a
  let D₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡 2) (𝓡 2) χ (a : M.M)
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    .id ℝ _ + (EuclideanSpace.proj 0).smulRight (EuclideanSpace.single 0 1)
  have hA : A.det = 2 := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, A]
    norm_num
  let h' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y => χ (c.symm y)
  have h₀ : HasFDerivAt h' D₀ (c a) := by
    have h : HasFDerivWithinAt h' D₀ (range (𝓡 2)) (c a) := hχ.hasMFDerivAt.2
    rwa [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at h
  have ha : c.symm (c a) = a := c.left_inv (mem_extChartAt_source _)
  have hc : Tendsto c.symm (𝓝 (c a)) (𝓝 (a : M.M)) := by
    have := (continuousAt_extChartAt_symm (I := 𝓡 2) (a : M.M)).tendsto
    rwa [ha] at this
  refine ⟨fun y => A (h' y - !₂[1 / 2, 0]), A.comp D₀, A.hasFDerivAt.comp _ (h₀.sub_const _), ?_,
    ?_, ?_⟩
  · simp [h', ha, hχa]
  · have hD : (A.comp D₀).det = 2 * D₀.det := by
      rw [← hA]
      exact LinearMap.det_comp _ _
    have hd' : 0 < MarkedSurface.spinSign a * D₀.det := hd
    have hs : MarkedSurface.spinSign a = 1 ∨ MarkedSurface.spinSign a = -1 := by
      rcases Int.units_eq_one_or (M.orientation.sign a) with h | h <;>
        by_cases h' : M.sign a <;> simp [MarkedSurface.spinSign, h, h']
    rw [hD]
    rcases hs with hs | hs <;> rw [hs] at hd' ⊢
    · rw [sign_pos (by linarith)]
      simp
    · rw [sign_neg (by linarith)]
      simp
  · filter_upwards [hc h, extChartAt_target_mem_nhds (I := 𝓡 2) (a : M.M)] with y hy hy'
    refine ⟨A.continuous.continuousAt.comp ((hy.1.comp (continuousAt_extChartAt_symm'' hy')).sub
      continuousAt_const), hy.2.trans (congrArg (P.graph.arc (r.tip a).1) ?_)⟩
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · simp [A, h']
      ring
    · simp [A, h']

/-- From a point close to a marked point, the loop around it is moved to the meridian of the arc. -/
theorem eventually_spin {ε : ℝ} (hε : MarkedSurface.IsSmall a ε) (γ : M.Arrival p a) :
    ∀ᶠ t in 𝓝[<] 1, ∃ (h : γ.IsLate ε t) (_ : r.IsAbove γ t)
      (ρ : Path (r.offMarks ⟨γ.1 t, γ.2.1 t h.1⟩) (P.graph.copy (.inl (r.tip a).1))),
      (∀ s, (ρ s : P.space.W) ∈ P.graph.above (.inl (r.tip a).1)) ∧
      ((ρ.trans (P.graph.meridian (r.tip a).1)).trans ρ.symm).Homotopic
        ((MarkedSurface.spin hε (b := ⟨γ.1 t, γ.2.1 t h.1⟩) (h.2 t le_rfl h.1)).map
          r.offMarks.continuous) := by
  obtain ⟨h, D, hh, hh₀, hs, H⟩ := r.exists_chart a
  let c := extChartAt (𝓡 2) (a : M.M)
  have hD : D.det ≠ 0 := fun h₀ => by simp [h₀] at hs
  have hw : Tendsto (fun t => c (γ.1 t)) (𝓝[<] 1) (𝓝[≠] (c a)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((continuousAt_extChartAt (a : M.M)).tendsto.mono_left
      inf_le_left).comp γ.2.2, ?_⟩
    filter_upwards [γ.eventually_isLate hε] with t ht h
    have := (ht.2 t le_rfl ht.1).2.1
    rw [show extChartAt (𝓡 2) (a : M.M) (γ.1 t) = c a from h, sub_self, norm_zero] at this
    exact lt_irrefl _ this
  have hV : ∀ᶠ w in 𝓝 (c a), ∀ θ, ContinuousAt h (c a + rot θ (w - c a)) ∧
      r.toFun (c.symm (c a + rot θ (w - c a))) =
        P.graph.disc (r.tip a).1 (level (r.tip a).2) (h (c a + rot θ (w - c a))) := by
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff_ball.1 H
    filter_upwards [Metric.ball_mem_nhds _ hδ] with w hw θ
    refine h _ ?_
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_rot, ← mem_ball_iff_norm]
    exact hw
  have hU : Metric.ball 0 1 ∈ 𝓝 (h (c a)) := hh₀ ▸ Metric.ball_mem_nhds _ one_pos
  filter_upwards [γ.eventually_isLate hε, r.eventually_isAbove γ,
    hw (mem_nhdsWithin_of_mem_nhds hV), hw (eventually_lineMap_ne hh hD),
    hw (mem_nhdsWithin_of_mem_nhds (eventually_lineMap_mem hh.continuousAt hU))]
    with t h₁ h₂ h₃ h₄ h₅
  let θ : unitInterval → ℝ := fun s => 2 * Real.pi * s
  let w := c (γ.1 t)
  let l := level (r.tip a).2
  have hm := h₁.2 t le_rfl h₁.1
  have hθ : ∀ s, (SignType.sign D.det : ℝ) * (MarkedSurface.spinSign a * θ s) = θ s := fun s => by
    rw [← mul_assoc, hs, one_mul]
  let y : unitInterval × unitInterval → EuclideanSpace ℝ (Fin 2) := fun z =>
    AffineMap.lineMap (h (c a + rot (MarkedSurface.spinSign a * θ z.2) (w - c a)))
      (rot (θ z.2) (h w)) (z.1 : ℝ)
  have hy : ∀ z, y z ≠ 0 ∧ ‖y z‖ ≤ 1 := fun z => by
    have h₆ := h₄ (MarkedSurface.spinSign a * θ z.2) z.1 z.1.2
    have h₇ := h₅ (MarkedSurface.spinSign a * θ z.2)
      (SignType.sign D.det * (MarkedSurface.spinSign a * θ z.2)) z.1 z.1.2
    rw [hθ, hh₀, zero_add, sub_zero] at h₆ h₇
    exact ⟨h₆, (mem_ball_zero_iff.1 h₇).le⟩
  have hyc : Continuous y := by
    have h₆ : Continuous fun z : unitInterval × unitInterval =>
        c a + rot (MarkedSurface.spinSign a * θ z.2) (w - c a) :=
      continuous_const.add (continuous_rot.comp (f := fun z : unitInterval × unitInterval =>
        (MarkedSurface.spinSign a * θ z.2, w - c a)) (by fun_prop))
    have h₇ : Continuous fun z : unitInterval × unitInterval =>
        h (c a + rot (MarkedSurface.spinSign a * θ z.2) (w - c a)) :=
      continuous_iff_continuousAt.2 fun z => ContinuousAt.comp (g := h) (h₃ _).1 h₆.continuousAt
    exact h₇.lineMap (continuous_rot.comp (f := fun z : unitInterval × unitInterval =>
      (θ z.2, h w)) (by fun_prop)) (continuous_subtype_val.comp continuous_fst)
  have hy₁ : ∀ s, y (1, s) = rot (θ s) (h w) := fun s => AffineMap.lineMap_apply_one _ _
  have hwn : ‖h w‖ ≤ 1 := by
    have := (hy (1, 0)).2
    rwa [hy₁, norm_rot] at this
  have hyn : ∀ z, P.graph.disc (r.tip a).1 l (y z) ∈ P.graph.supportᶜ := fun z =>
    P.graph.disc_notMem (r.tip_notMem a) (RibbonGraph.level_mem _)
      (by simp only [l]; cases (r.tip a).2 <;> simp [level]) (hy z).2 (hy z).1
  have hd : Continuous fun z => P.graph.disc (r.tip a).1 l (y z) := by
    have h₆ : ∀ i, Continuous fun z => y z i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hyc
    exact (P.graph.continuousOn_thick (.inl (r.tip a).1)).comp_continuous
      (f := fun z => ((1 + y z 0) / 2, l, y z 1))
      (((continuous_const.add (h₆ 0)).div_const 2).prodMk (continuous_const.prodMk (h₆ 1)))
      fun z => RibbonGraph.disc_mem_box (RibbonGraph.level_mem _) (hy z).2
  have hb : r.toFun (γ.1 t) = P.graph.disc (r.tip a).1 l (h w) := by
    have h₆ := (h₃ 0).2
    rw [rot_zero_left, add_sub_cancel, c.left_inv hm.1] at h₆
    exact h₆
  have hpos : 0 < h w 1 := by
    obtain ⟨q, ⟨hq, hq'⟩, e⟩ := h₂.2 t le_rfl h₂.1
    have := P.graph.injOn_thick (.inl (r.tip a).1) hq
      (RibbonGraph.disc_mem_box (RibbonGraph.level_mem _) hwn) (e.trans hb)
    exact lt_of_lt_of_eq hq' (congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) this)
  have hcos : ∀ s : unitInterval, s = 0 ∨ s = 1 → Real.cos (θ s) = 1 := by
    rintro _ (rfl | rfl) <;> simp [θ]
  have hys : ∀ s : unitInterval, s = 0 ∨ s = 1 → ∀ u, y (u, s) = h w := fun s hs u => by
    simp only [y, rot_of_cos_eq_one ((MarkedSurface.cos_spinSign_mul a _).trans (hcos s hs)),
      rot_of_cos_eq_one (hcos s hs), add_sub_cancel, AffineMap.lineMap_same_apply]
  let L : Path (r.offMarks ⟨γ.1 t, γ.2.1 t h₁.1⟩) (r.offMarks ⟨γ.1 t, γ.2.1 t h₁.1⟩) :=
    { toFun := fun s => ⟨_, hyn (1, s)⟩
      continuous_toFun := (hd.comp (.prodMk_right 1)).subtype_mk _
      source' := Subtype.ext ((congrArg _ (hys 0 (.inl rfl) 1)).trans hb.symm)
      target' := Subtype.ext ((congrArg _ (hys 1 (.inr rfl) 1)).trans hb.symm) }
  have hy₀ : ∀ s, P.graph.disc (r.tip a).1 l (y (0, s)) =
      r.toFun (turn (a : M.M) (γ.1 t) (MarkedSurface.spinSign a * θ s)) := fun s => by
    simp only [y, Set.Icc.coe_zero, AffineMap.lineMap_apply_zero]
    exact (h₃ _).2.symm
  obtain ⟨ρ, hρ, H'⟩ := P.graph.exists_homotopic_meridian (r.tip_notMem a) hwn hpos
    (δ := L) fun s => congrArg (P.graph.disc (r.tip a).1 l) (hy₁ s)
  refine ⟨h₁, h₂, ρ, hρ, H'.trans (.symm ⟨⟨⟨⟨fun z => ⟨_, hyn z⟩, hd.subtype_mk _⟩,
    fun s => Subtype.ext (hy₀ s), fun s => rfl⟩, fun u s hs => Subtype.ext ?_⟩⟩)⟩
  exact (congrArg _ ((hys s hs u).trans (hys s hs 0).symm)).trans (hy₀ s)

/-- **Degrees.**  A track of a marked point and the track of the arc that it determines have the
same degree. -/
theorem elem_eq_degree {γ : M.Arrival p a} {μ : M.Loop p} (h : γ.IsMeridian μ) :
    GGraph.degree φ (r.track γ.track) = MarkedSurface.elem φ μ := by
  have := nhdsLT_neBot_of_exists_lt (b := (1 : unitInterval)) ⟨0, zero_lt_one⟩
  obtain ⟨ε, hε⟩ := MarkedSurface.exists_isSmall a
  obtain ⟨t, ht, ht', ρ, hρ, H⟩ := (r.eventually_spin hε γ).exists
  rw [← r.elem_loop, h.eq_around hε ht, r.track_eq γ ht' hρ]
  exact congrArg (GGraph.elem φ) (trans_eq_map_of_homotopic r.offMarks _ _ H)

end ColouredSurface.EndIso

end FurtherTheory.GraphHQFT
