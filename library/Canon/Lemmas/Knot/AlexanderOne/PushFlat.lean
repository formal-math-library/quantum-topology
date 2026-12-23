/-
A surface pushed into the 4-ball is a proper submanifold.
-/
import Canon.Lemmas.Knot.AlexanderOne.Push
import Canon.TopManifold.Submanifold
import Canon.Lemmas.TopManifold.SubtypeChart

/-!
# Flatness of a pushed surface

Let `G` be a subset of the 3-sphere pushed into the 4-ball to a depth `d`.  A chart of the sphere
that flattens `G` near a point where the depth is positive gives a chart of type (α) of the
pushed surface, in the radial product structure of the ball; a chart that flattens `G` onto a
half-plane on which the depth is the coordinate transverse to the edge gives a chart of type (β).

## Main results

* `Knot.AlexanderOne.hasFlatChartAt_pushedSurface`: the charts off the boundary curve.
* `Knot.AlexanderOne.hasBoundaryChartAt_pushedSurface`: the charts at the boundary curve.
* `Knot.AlexanderOne.isProperSubmanifold_pushedSurface`: the pushed surface is a proper surface.
-/

open Set Metric Topology TopManifold

noncomputable section

namespace Knot.AlexanderOne

variable {G C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {d : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ}

/-- A vector of `ℝ⁴` lies in the coordinate plane when its last two coordinates vanish. -/
theorem mem_coordPlane_iff_last (z : EuclideanSpace ℝ (Fin 4)) :
    z ∈ coordPlane 4 2 ↔ z 2 = 0 ∧ z 3 = 0 := by
  refine ⟨fun h => ⟨h 2 le_rfl, h 3 (by decide)⟩, fun h i hi => ?_⟩
  fin_cases i
  · exact absurd hi (by decide)
  · exact absurd hi (by decide)
  · exact h.1
  · exact h.2

/-- Three continuous functions give a continuous map to `ℝ³`. -/
theorem continuousOn_vec_three {X : Type*} [TopologicalSpace X] {s : Set X} {a b c : X → ℝ}
    (ha : ContinuousOn a s) (hb : ContinuousOn b s) (hc : ContinuousOn c s) :
    ContinuousOn (fun x => (!₂[a x, b x, c x] : EuclideanSpace ℝ (Fin 3))) s := by
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
  fin_cases i <;> assumption

/-- Four continuous functions give a continuous map to `ℝ⁴`. -/
theorem continuousOn_vec_four {X : Type*} [TopologicalSpace X] {s : Set X} {a b c e : X → ℝ}
    (ha : ContinuousOn a s) (hb : ContinuousOn b s) (hc : ContinuousOn c s)
    (he : ContinuousOn e s) :
    ContinuousOn (fun x => (!₂[a x, b x, c x, e x] : EuclideanSpace ℝ (Fin 4))) s := by
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
  fin_cases i <;> assumption

/-- A point of the ball off the centre, as a positive multiple of a unit vector. -/
theorem pushDir_one_sub_smul {t : ℝ} (ht : t < 1) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    pushDir ((1 - t) • (x : EuclideanSpace ℝ (Fin 4))) = x ∧
      ‖(1 - t) • (x : EuclideanSpace ℝ (Fin 4))‖ = 1 - t :=
  ⟨pushDir_smul (by linarith) x, norm_smul_sphere (by linarith) x⟩

/-- **Charts of type (α).**  Where a chart of the sphere flattens `G` to a plane and the depth is
positive, the pushed surface is flat. -/
theorem hasFlatChartAt_pushedSurface (hd : IsPushDepth G C d)
    (χ : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (EuclideanSpace ℝ (Fin 3)))
    (hχ : ∀ y ∈ χ.source, y ∈ G ↔ χ y 2 = 0)
    {p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1} (hp : p ∈ pushedSurface G d)
    (hpχ : pushDir p ∈ χ.source) (hpC : pushDir p ∉ C) :
    HasFlatChartAt 4 2 (pushedSurface G d) p := by
  obtain ⟨hp0, hpG, hpn⟩ := (mem_pushedSurface_iff hd).1 hp
  -- the depth, transported to the chart and extended across the plane
  let pl : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun w => !₂[w 0, w 1, 0]
  have hplc : Continuous pl := by
    rw [← continuousOn_univ]
    exact continuousOn_vec_three (Continuous.continuousOn (by fun_prop))
      (Continuous.continuousOn (by fun_prop)) continuousOn_const
  set W : Set (EuclideanSpace ℝ (Fin 3)) := χ.target ∩ pl ⁻¹' χ.target with hW
  have hWo : IsOpen W := χ.open_target.inter (χ.open_target.preimage hplc)
  have hplG : ∀ w ∈ W, χ.symm (pl w) ∈ χ.source ∩ G := fun w hw => by
    refine ⟨χ.map_target hw.2, (hχ _ (χ.map_target hw.2)).2 ?_⟩
    rw [χ.right_inv hw.2]
    simp [pl]
  let δ : EuclideanSpace ℝ (Fin 3) → ℝ := fun w => d (χ.symm (pl w))
  have hδ : ContinuousOn δ W :=
    hd.continuousOn.comp (χ.continuousOn_symm.comp hplc.continuousOn fun w hw => hw.2)
      fun w hw => (hplG w hw).2
  have hplid : ∀ w : EuclideanSpace ℝ (Fin 3), w 2 = 0 → pl w = w := fun w hw => by
    ext i
    fin_cases i <;> simp [pl, hw]
  -- the chart
  let f : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun q =>
    !₂[χ (pushDir q) 0, χ (pushDir q) 1, χ (pushDir q) 2, 1 - ‖q‖ - δ (χ (pushDir q))]
  let π₃ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 3) := fun z => !₂[z 0, z 1, z 2]
  have hπ₃ : Continuous π₃ := by
    rw [← continuousOn_univ]
    exact continuousOn_vec_three (Continuous.continuousOn (by fun_prop))
      (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop))
  let g : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun z =>
    (1 - (z 3 + δ (π₃ z))) • (χ.symm (π₃ z) : EuclideanSpace ℝ (Fin 4))
  set U : Set (EuclideanSpace ℝ (Fin 4)) :=
    {q | q ≠ 0 ∧ pushDir q ∈ χ.source ∩ χ ⁻¹' W} ∩ ball 0 1 with hU
  set V : Set (EuclideanSpace ℝ (Fin 4)) :=
    π₃ ⁻¹' W ∩ (fun z => z 3 + δ (π₃ z)) ⁻¹' Ioo 0 1 with hV
  have hUo : IsOpen U := by
    refine IsOpen.inter ?_ isOpen_ball
    exact continuousOn_pushDir.isOpen_inter_preimage (isOpen_ne_fun continuous_id continuous_const)
      (χ.isOpen_inter_preimage hWo)
  have h3 : ContinuousOn (fun z : EuclideanSpace ℝ (Fin 4) => z 3 + δ (π₃ z)) (π₃ ⁻¹' W) :=
    (Continuous.continuousOn (by fun_prop)).add (hδ.comp hπ₃.continuousOn fun z hz => hz)
  have hVo : IsOpen V := h3.isOpen_inter_preimage (hWo.preimage hπ₃) isOpen_Ioo
  have hπf : ∀ q, π₃ (f q) = χ (pushDir q) := fun q => by
    ext i
    fin_cases i <;> simp [π₃, f]
  have hf3 : ∀ q, f q 3 = 1 - ‖q‖ - δ (χ (pushDir q)) := fun q => by simp [f]
  have hf : ∀ q, q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 → q ∈ U → f q ∈ V := by
    rintro q - ⟨⟨hq0, -, hqW⟩, hq1⟩
    refine ⟨by rw [mem_preimage, hπf]; exact hqW, ?_⟩
    simp only [mem_preimage, mem_Ioo, hπf, hf3]
    rw [mem_ball_zero_iff] at hq1
    constructor <;> linarith [norm_pos_iff.2 hq0]
  have hgdir : ∀ z ∈ V, pushDir (g z) = χ.symm (π₃ z) ∧ ‖g z‖ = 1 - (z 3 + δ (π₃ z)) :=
    fun z hz => pushDir_one_sub_smul hz.2.2 _
  have hg : ∀ z ∈ V, g z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ∧ g z ∈ U := by
    intro z hz
    obtain ⟨h1, h2⟩ := hgdir z hz
    have h4 : 0 < z 3 + δ (π₃ z) := hz.2.1
    have h5 : z 3 + δ (π₃ z) < 1 := hz.2.2
    refine ⟨mem_closedBall_zero_iff.2 (by linarith), ⟨?_, ?_⟩, mem_ball_zero_iff.2 (by linarith)⟩
    · exact smul_sphere_ne_zero (by linarith) _
    · rw [h1]
      exact ⟨χ.map_target hz.1.1, by rw [mem_preimage, χ.right_inv hz.1.1]; exact hz.1⟩
  have hgf : ∀ q, q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 → q ∈ U → g (f q) = q := by
    rintro q - ⟨⟨-, hqs, -⟩, -⟩
    simp only [g, hπf, hf3, χ.left_inv hqs]
    rw [sub_add_cancel, sub_sub_cancel, norm_smul_pushDir]
  have hfg : ∀ z ∈ V, f (g z) = z := by
    intro z hz
    obtain ⟨h1, h2⟩ := hgdir z hz
    simp only [f, h1, h2, χ.right_inv hz.1.1]
    ext i
    fin_cases i <;> simp [π₃]
  have hfc : ContinuousOn f (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ∩ U) := by
    have hc : ContinuousOn (fun q => χ (pushDir q))
        (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ∩ U) :=
      χ.continuousOn.comp (continuousOn_pushDir.mono fun q hq => hq.2.1.1) fun q hq => hq.2.1.2.1
    have hi : ∀ i : Fin 3, ContinuousOn (fun q => χ (pushDir q) i)
        (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ∩ U) := fun i =>
      (EuclideanSpace.proj i).continuous.comp_continuousOn hc
    exact continuousOn_vec_four (hi 0) (hi 1) (hi 2)
      ((continuous_const.sub continuous_norm).continuousOn.sub
        (hδ.comp hc fun q hq => hq.2.1.2.2))
  have hgc : ContinuousOn g V :=
    (continuousOn_const.sub (h3.mono fun z hz => hz.1)).smul
      (continuous_subtype_val.comp_continuousOn
        (χ.continuousOn_symm.comp hπ₃.continuousOn fun z hz => hz.1.1))
  let Φ := subtypeChartTo (p := fun q => q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)
    f g U V p hUo hVo hf hg hgf hfg hfc hgc
  refine ⟨Φ, ?_, image_source_inter_eq_of_mem_iff Φ _ _ fun q hq => ?_⟩
  · have h0 : χ (pushDir p) 2 = 0 := (hχ _ hpχ).1 hpG
    refine ⟨⟨hp0, hpχ, χ.map_source hpχ, ?_⟩, mem_ball_zero_iff.2 ?_⟩
    · rw [mem_preimage, hplid _ h0]
      exact χ.map_source hpχ
    · rw [hpn]
      linarith [hd.pos _ ⟨hpG, hpC⟩]
  · have hqU : (q : EuclideanSpace ℝ (Fin 4)) ∈ U := hq
    rw [mem_pushedSurface_iff hd, mem_coordPlane_iff_last]
    change _ ↔ f q 2 = 0 ∧ f q 3 = 0
    rw [hf3, show f q 2 = χ (pushDir q) 2 by simp [f], hχ _ hqU.1.2.1]
    have hδq : χ (pushDir q) 2 = 0 → δ (χ (pushDir q)) = d (pushDir q) := fun h => by
      simp only [δ]
      rw [hplid _ h, χ.left_inv hqU.1.2.1]
    constructor
    · rintro ⟨-, h, hn⟩
      exact ⟨h, by rw [hδq h, hn]; ring⟩
    · rintro ⟨h, hn⟩
      rw [hδq h] at hn
      exact ⟨hqU.1.1, h, by linarith⟩

/-- **Charts of type (β).**  Where a chart of the sphere carries `G` to a half-plane on which the
depth is the coordinate transverse to the edge, the pushed surface has a boundary chart at the
points of the edge. -/
theorem hasBoundaryChartAt_pushedSurface (hd : IsPushDepth G C d)
    (χ : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (EuclideanSpace ℝ (Fin 3)))
    (hχ : ∀ y ∈ χ.source, y ∈ G ↔ χ y 2 = 0 ∧ 0 ≤ χ y 0)
    (hχd : ∀ y ∈ χ.source, y ∈ G → d y = χ y 0)
    {p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1} (hp : p ∈ pushedSurface G d)
    (hpχ : pushDir p ∈ χ.source) (hpC : pushDir p ∈ C) :
    HasBoundaryChartAt 4 2 (pushedSurface G d) p := by
  obtain ⟨hp0, hpG, hpn⟩ := (mem_pushedSurface_iff hd).1 hp
  let f : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun q =>
    !₂[1 - ‖q‖, χ (pushDir q) 1, χ (pushDir q) 2, χ (pushDir q) 0 - (1 - ‖q‖)]
  let π₃ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 3) := fun z =>
    !₂[z 3 + z 0, z 1, z 2]
  have hπ₃ : Continuous π₃ := by
    rw [← continuousOn_univ]
    exact continuousOn_vec_three (Continuous.continuousOn (by fun_prop))
      (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop))
  let g : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun z =>
    (1 - z 0) • (χ.symm (π₃ z) : EuclideanSpace ℝ (Fin 4))
  set U : Set (EuclideanSpace ℝ (Fin 4)) := {q | q ≠ 0 ∧ pushDir q ∈ χ.source} with hU
  set V : Set (EuclideanSpace ℝ (Fin 4)) := π₃ ⁻¹' χ.target ∩ {z | z 0 < 1} with hV
  have hUo : IsOpen U :=
    continuousOn_pushDir.isOpen_inter_preimage (isOpen_ne_fun continuous_id continuous_const)
      χ.open_source
  have hVo : IsOpen V :=
    (χ.open_target.preimage hπ₃).inter (isOpen_lt (by fun_prop) continuous_const)
  have hπf : ∀ q, π₃ (f q) = χ (pushDir q) := fun q => by
    ext i
    fin_cases i <;> simp [π₃, f]
  have hf0 : ∀ q, f q 0 = 1 - ‖q‖ := fun q => by simp [f]
  have hf : ∀ q, q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 → q ∈ U →
      0 ≤ f q 0 ∧ f q ∈ V := by
    rintro q hq ⟨hq0, hqs⟩
    refine ⟨by rw [hf0]; linarith [mem_closedBall_zero_iff.1 hq], ?_, ?_⟩
    · rw [mem_preimage, hπf]
      exact χ.map_source hqs
    · rw [mem_ofPred_eq, hf0]
      linarith [norm_pos_iff.2 hq0]
  have hgdir : ∀ z ∈ V, pushDir (g z) = χ.symm (π₃ z) ∧ ‖g z‖ = 1 - z 0 :=
    fun z hz => pushDir_one_sub_smul hz.2 _
  have hg : ∀ z : EuclideanSpace ℝ (Fin 4), 0 ≤ z 0 → z ∈ V →
      g z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ∧ g z ∈ U := by
    intro z hz0 hz
    obtain ⟨h1, h2⟩ := hgdir z hz
    have h3 : z 0 < 1 := hz.2
    refine ⟨mem_closedBall_zero_iff.2 (by linarith), smul_sphere_ne_zero (by linarith) _, ?_⟩
    rw [h1]
    exact χ.map_target hz.1
  have hgf : ∀ q, q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 → q ∈ U → g (f q) = q := by
    rintro q - ⟨-, hqs⟩
    simp only [g, hπf, hf0, χ.left_inv hqs]
    rw [sub_sub_cancel, norm_smul_pushDir]
  have hfg : ∀ z : EuclideanSpace ℝ (Fin 4), 0 ≤ z 0 → z ∈ V → f (g z) = z := by
    intro z _ hz
    obtain ⟨h1, h2⟩ := hgdir z hz
    simp only [f, h1, h2, χ.right_inv hz.1]
    ext i
    fin_cases i <;> simp [π₃]
  have hfc : ContinuousOn f ({q | q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1} ∩ U) := by
    have hc : ContinuousOn (fun q => χ (pushDir q))
        ({q | q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1} ∩ U) :=
      χ.continuousOn.comp (continuousOn_pushDir.mono fun q hq => hq.2.1) fun q hq => hq.2.2
    have hi : ∀ i : Fin 3, ContinuousOn (fun q => χ (pushDir q) i)
        ({q | q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1} ∩ U) := fun i =>
      (EuclideanSpace.proj i).continuous.comp_continuousOn hc
    exact continuousOn_vec_four (continuous_const.sub continuous_norm).continuousOn (hi 1) (hi 2)
      ((hi 0).sub (continuous_const.sub continuous_norm).continuousOn)
  have h10 : Continuous fun z : EuclideanSpace ℝ (Fin 4) => 1 - z 0 := by fun_prop
  have hgc : ContinuousOn g ({z : EuclideanSpace ℝ (Fin 4) | 0 ≤ z 0} ∩ V) :=
    h10.continuousOn.smul
      (continuous_subtype_val.comp_continuousOn
        (χ.continuousOn_symm.comp hπ₃.continuousOn fun z hz => hz.2.1))
  let Φ : OpenPartialHomeomorph (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (EuclideanHalfSpace 4) :=
    subtypeChart (p := fun q => q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (q := fun z : EuclideanSpace ℝ (Fin 4) => 0 ≤ z 0) f g U V p
      (⟨0, by simp⟩ : {z : EuclideanSpace ℝ (Fin 4) // 0 ≤ z 0}) hUo hVo hf hg hgf hfg hfc hgc
  have hΦ : ∀ {q : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1},
      (q : EuclideanSpace ℝ (Fin 4)) ∈ U → (Φ q).1 = f q := fun hq => subtypeChart_apply hq
  have hpU : (p : EuclideanSpace ℝ (Fin 4)) ∈ U := ⟨hp0, hpχ⟩
  refine ⟨two_pos, Φ, hpU, ?_, image_source_inter_eq_of_mem_iff Φ _ _ fun q hq => ?_⟩
  · rw [hΦ hpU, hf0, hpn, hd.eq_zero _ hpC]
    ring
  · have hqU : (q : EuclideanSpace ℝ (Fin 4)) ∈ U := hq
    rw [mem_pushedSurface_iff hd, mem_ofPred_eq, hΦ hqU, mem_coordPlane_iff_last,
      show f q 2 = χ (pushDir q) 2 by simp [f],
      show f q 3 = χ (pushDir q) 0 - (1 - ‖(q : EuclideanSpace ℝ (Fin 4))‖) by simp [f]]
    constructor
    · rintro ⟨-, hG, hn⟩
      exact ⟨((hχ _ hqU.2).1 hG).1, by rw [← hχd _ hqU.2 hG, hn]; ring⟩
    · rintro ⟨h2, h3⟩
      have hG : pushDir q ∈ G :=
        (hχ _ hqU.2).2 ⟨h2, by linarith [mem_closedBall_zero_iff.1 q.2]⟩
      exact ⟨hqU.1, hG, by rw [hχd _ hqU.2 hG]; linarith⟩

/-- **A pushed surface is a proper surface**, given charts of the sphere that flatten `G` off `C`
and, at the points of `C`, carry it to half-planes on which the depth is the transverse
coordinate. -/
theorem isProperSubmanifold_pushedSurface (hd : IsPushDepth G C d) (hG : IsCompact G)
    (hint : ∀ x ∈ G \ C, ∃ χ : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (EuclideanSpace ℝ (Fin 3)), x ∈ χ.source ∧ ∀ y ∈ χ.source, y ∈ G ↔ χ y 2 = 0)
    (hedge : ∀ x ∈ C, ∃ χ : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (EuclideanSpace ℝ (Fin 3)), x ∈ χ.source ∧
        (∀ y ∈ χ.source, y ∈ G ↔ χ y 2 = 0 ∧ 0 ≤ χ y 0) ∧
        ∀ y ∈ χ.source, y ∈ G → d y = χ y 0) :
    IsProperSubmanifold 4 2 (pushedSurface G d) := by
  refine ⟨by norm_num, isClosed_pushedSurface hd hG, fun p hp => ?_⟩
  obtain ⟨-, hpG, -⟩ := (mem_pushedSurface_iff hd).1 hp
  by_cases hC : pushDir p ∈ C
  · obtain ⟨χ, h1, h2, h3⟩ := hedge _ hC
    exact Or.inr (hasBoundaryChartAt_pushedSurface hd χ h2 h3 hp h1 hC)
  · obtain ⟨χ, h1, h2⟩ := hint _ ⟨hpG, hC⟩
    exact Or.inl (hasFlatChartAt_pushedSurface hd χ h2 hp h1 hC)

end Knot.AlexanderOne
