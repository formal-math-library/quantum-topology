import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Flow
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.FlowFrames
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Isomorphisms

/-!
# Families of manifolds with walls over a cube are open parts of products

Let `W` be a family of framed manifolds with walls over the cube over a stratum that is a fibre
bundle over the stratum.  A flow towards the vertex `u = 1` embeds `W` into its part over the
stratum, which is the product with the fibre over the vertex.

## Main definitions

* `HigherFusion.FramedFamily.flowImage W σ O X`: the image of `W` in the product with this fibre.

## Main results

* `HigherFusion.FramedFamily.exists_iso_product`: such a family is an open part of the product of
  the cube with its fibre over the vertex, and all of it over the stratum.
-/

open Set Filter Topology SmoothFlow
open scoped ContDiff Matrix

noncomputable section

namespace HigherFusion.FramedFamily

open ParameterSpace (cube)

variable {P : ParameterSpace} {j : ℕ}

/-- The point over the parameter half-way to the vertex that lies over the point `v` of the
fibre. -/
def upper (W : FramedFamily (P.prod (cube j)))
    (σ : (P.prod (cube j)).Points W.dim → Fin W.dim → ℝ) (v : (P.prod (cube j)).Points W.dim) :
    (P.prod (cube j)).Points W.dim :=
  (σ (v.1, halfway v.2), halfway v.2)

/-- The start of the flow for the time `log 2` that ends in the point `w`. -/
def flowStart (W : FramedFamily (P.prod (cube j)))
    (O : Set ((Fin W.dim → ℝ) × P.Vec × (Fin j → ℝ)))
    (X : (Fin W.dim → ℝ) × P.Vec × (Fin j → ℝ) → (Fin W.dim → ℝ) × P.Vec × (Fin j → ℝ))
    (w : (P.prod (cube j)).Points W.dim) : (P.prod (cube j)).Points W.dim :=
  (P.prod (cube j)).ofVec (flow O X (-Real.log 2) ((P.prod (cube j)).toVec w))

/-- The product of the cube with the fibre over the vertex. -/
def fibreProduct (W : FramedFamily (P.prod (cube j))) : Set ((P.prod (cube j)).Points W.dim) :=
  {v | (v.1, v.2.1, 1) ∈ W.space ∧ v.2 ∈ overCube P j}

/-- The points of this product from which the flow goes back up to the time `log 2`. -/
def flowImage (W : FramedFamily (P.prod (cube j)))
    (σ : (P.prod (cube j)).Points W.dim → Fin W.dim → ℝ)
    (O : Set ((Fin W.dim → ℝ) × P.Vec × (Fin j → ℝ)))
    (X : (Fin W.dim → ℝ) × P.Vec × (Fin j → ℝ) → (Fin W.dim → ℝ) × P.Vec × (Fin j → ℝ)) :
    Set ((P.prod (cube j)).Points W.dim) :=
  {v | v ∈ W.fibreProduct ∧
    ∃ γ, γ 0 = (P.prod (cube j)).toVec (W.upper σ v) ∧ IsTrajectory O X (-Real.log 2) γ}

/-- The parameter half-way to the vertex depends continuously on the parameter. -/
theorem continuous_halfway : Continuous (halfway : (P.prod (cube j)).Point → _) := by
  refine continuous_fst.prodMk ?_
  exact continuous_pi fun k => by fun_prop

variable {W : FramedFamily (P.prod (cube j))} {w v : (P.prod (cube j)).Points W.dim}
  {τ σ : (P.prod (cube j)).Points W.dim → Fin W.dim → ℝ}
  {O : Set ((Fin W.dim → ℝ) × P.Vec × (Fin j → ℝ))}
  {X : (Fin W.dim → ℝ) × P.Vec × (Fin j → ℝ) → (Fin W.dim → ℝ) × P.Vec × (Fin j → ℝ)}

/-- The point half-way depends continuously on the point of the product. -/
theorem IsProduct.continuousOn_upper (h : W.IsProduct τ σ) :
    ContinuousOn (W.upper σ) W.fibreProduct := by
  have h1 : Continuous fun v : (P.prod (cube j)).Points W.dim => (v.1, halfway v.2) :=
    continuous_fst.prodMk (continuous_halfway.comp continuous_snd)
  exact (h.smooth_snd.continuousOn.comp h1.continuousOn fun v hv =>
    ⟨hv.1, halfway_mem hv.2⟩).prodMk (continuous_halfway.comp continuous_snd).continuousOn

namespace IsFlowField

/-- Over the stratum the flow goes back from every point. -/
theorem mem_flowImage_of_overStratum (hX : W.IsFlowField O X) (h : W.IsProduct τ σ)
    (hv : v ∈ W.fibreProduct) (hs : v.2 ∈ overStratum P j) : v ∈ W.flowImage σ O X := by
  refine ⟨hv, hX.exists_backward _ (h.snd (v.1, halfway v.2) hv.1 (halfway_mem hv.2)).1 _
    (Real.log_nonneg one_le_two) fun k => ?_⟩
  change 0 < 1 - Real.exp (Real.log 2) * (1 - (1 - (1 - v.2.2 k) / 2))
  rw [Real.exp_log two_pos]
  linarith [(hs k).1]

variable [FiniteDimensional ℝ P.Vec]

/-- The map to the product with the fibre: its image, and that it has an inverse. -/
theorem mem_flowImage (hX : W.IsFlowField O X) (hW : ∀ w ∈ W.space, w.2 ∈ overCube P j)
    (h : W.IsProduct τ σ) (hw : w ∈ W.space) :
    (τ (W.flowEnd O X w), w.2) ∈ W.flowImage σ O X ∧
      W.flowStart O X (W.upper σ (τ (W.flowEnd O X w), w.2)) = w ∧
        (w ∈ W.wall → (τ (W.flowEnd O X w), w.2.1, 1) ∈ W.wall) := by
  obtain ⟨γ, h0, hγ, h1, h2, h3, h4⟩ := hX.flowEnd_mem hW hw
  have hs : (W.flowEnd O X w).2 ∈ overStratum P j := h3 ▸ halfway_mem (hW w hw)
  obtain ⟨h5, h6, h7⟩ := h.fst _ h2 hs
  have h8 : (W.flowEnd O X w).2.1 = w.2.1 := by rw [h3]; rfl
  rw [h8] at h5 h7
  have hu : W.upper σ (τ (W.flowEnd O X w), w.2) = W.flowEnd O X w := by
    refine Prod.ext ?_ h3.symm
    change σ (τ (W.flowEnd O X w), halfway w.2) = _
    rw [← h3, h6]
  have hb : IsTrajectory O X (-Real.log 2) fun t => γ (Real.log 2 + t) :=
    hγ.shift right_mem_uIcc (by rw [add_neg_cancel]; exact left_mem_uIcc)
  have hc : w.2 ∈ overCube P j := hW w hw
  refine ⟨⟨⟨h5, hc⟩, _, ?_, hb⟩, ?_, fun hw' => h7.2 (h4.2 hw')⟩
  · rw [hu, add_zero, h1]
  · have h9 := hb.flow_eq hX.isOpen hX.contDiffOn
    rw [add_zero, h1, add_neg_cancel, h0] at h9
    rw [hu, flowStart, h9, ParameterSpace.ofVec_toVec]

/-- The map from the image to the family. -/
theorem of_mem_flowImage (hX : W.IsFlowField O X) (hW : ∀ w ∈ W.space, w.2 ∈ overCube P j)
    (h : W.IsProduct τ σ) (hv : v ∈ W.flowImage σ O X) :
    W.flowStart O X (W.upper σ v) ∈ W.space ∧ (W.flowStart O X (W.upper σ v)).2 = v.2 ∧
      τ (W.flowEnd O X (W.flowStart O X (W.upper σ v))) = v.1 ∧
        ((v.1, v.2.1, 1) ∈ W.wall → W.flowStart O X (W.upper σ v) ∈ W.wall) := by
  obtain ⟨⟨h1, h2⟩, γ, h0, hγ⟩ := hv
  have hs : halfway v.2 ∈ overStratum P j := halfway_mem h2
  obtain ⟨h3, h4⟩ := h.snd (v.1, halfway v.2) h1 hs
  have h3 : W.upper σ v ∈ W.space := h3
  have he : Real.exp (- -Real.log 2) = 2 := by rw [neg_neg, Real.exp_log two_pos]
  have hb : ∀ k, 1 - Real.exp (- -Real.log 2) * (1 - (W.upper σ v).2.2 k) = v.2.2 k := fun k => by
    change 1 - Real.exp (- -Real.log 2) * (1 - (1 - (1 - v.2.2 k) / 2)) = _
    rw [he]
    ring
  obtain ⟨w', hw', h5, h6, h7, h8⟩ := hX.end_mem hW h3 h0 hγ fun k => by
    rw [hb]
    exact (h2 k).1
  obtain rfl : w' = W.flowStart O X (W.upper σ v) := h5
  have h9 : W.flowEnd O X (W.flowStart O X (W.upper σ v)) = W.upper σ v := by
    have h10 := (hγ.shift (R := Real.log 2) right_mem_uIcc
      (by rw [neg_add_cancel]; exact left_mem_uIcc)).flow_eq hX.isOpen hX.contDiffOn
    rw [add_zero, neg_add_cancel, ← h6, h0] at h10
    rw [flowEnd, h10, ParameterSpace.ofVec_toVec]
  have h10 : τ (W.upper σ v) = v.1 := h4
  refine ⟨hw', h7.trans (Prod.ext rfl (funext hb)), h9.symm ▸ h10, fun hw => h8.2 ?_⟩
  refine (h.fst _ h3 hs).2.2.1 ?_
  rw [h10]
  exact hw

/-- The image is the part of the product in an open set. -/
theorem exists_isOpen (hX : W.IsFlowField O X) (h : W.IsProduct τ σ) :
    ∃ U, IsOpen U ∧ (∀ x : (P.prod (cube j)).Points W.dim, x.2 ∈ overStratum P j → x ∈ U) ∧
      W.fibreProduct ∩ U = W.flowImage σ O X := by
  refine ⟨{x | ∀ᶠ y in 𝓝 x, y ∈ W.fibreProduct → y ∈ W.flowImage σ O X},
    isOpen_setOfPred_eventually_nhds, fun x hx => ?_, Subset.antisymm
      (fun x hx => hx.2.self_of_nhds hx.1) fun x hx => ⟨hx.1, ?_⟩⟩
  · have h1 : ∀ᶠ y : (P.prod (cube j)).Points W.dim in 𝓝 x, ∀ k, 0 < y.2.2 k := by
      refine eventually_all.2 fun k => ?_
      have h2 : Continuous fun y : (P.prod (cube j)).Points W.dim => y.2.2 k :=
        (continuous_apply k).comp (continuous_snd.comp continuous_snd)
      exact h2.continuousAt.eventually (lt_mem_nhds (hx k).1)
    exact h1.mono fun y hy hyW => hX.mem_flowImage_of_overStratum h hyW fun k =>
      ⟨hy k, (hyW.2 k).2⟩
  · obtain ⟨h1, γ, h0, hγ⟩ := hx
    have h2 : ContinuousWithinAt (fun y => (-Real.log 2, (P.prod (cube j)).toVec (W.upper σ y)))
        W.fibreProduct x := continuousWithinAt_const.prodMk
      (ParameterSpace.continuous_toVec.continuousAt.comp_continuousWithinAt
        (h.continuousOn_upper x h1))
    have h3 := hγ.eventually_exists hX.isOpen hX.contDiffOn
    rw [h0] at h3
    exact (eventually_nhdsWithin_iff.1 (h2.eventually h3)).mono fun y hy hyW => ⟨hyW, hy hyW⟩

/-- The map to the product with the fibre is smooth. -/
theorem isSmoothOn_fst (hX : W.IsFlowField O X) (hW : ∀ w ∈ W.space, w.2 ∈ overCube P j)
    (h : W.IsProduct τ σ) :
    (P.prod (cube j)).IsSmoothOn (fun w => τ (W.flowEnd O X w)) W.space := by
  refine ParameterSpace.isSmoothOn_iff.2 ?_
  refine (ParameterSpace.isSmoothOn_iff.1 h.smooth_fst).comp (f := fun v => flow O X (Real.log 2)
    ((P.prod (cube j)).toVec ((P.prod (cube j)).ofVec v))) ?_ fun v hv => ?_
  · refine (extendsSmoothlyOn_flow hX.isOpen hX.contDiffOn _).comp
      (.of_contDiff ((P.prod (cube j)).contDiff_toVec_ofVec W.dim) _) fun v hv => ?_
    obtain ⟨γ, h0, hγ, -⟩ := hX.flowEnd_mem hW hv
    exact ⟨γ, h0, hγ⟩
  · obtain ⟨-, -, -, -, h1, h2, -⟩ := hX.flowEnd_mem hW hv
    exact ⟨h1, (congrArg (· ∈ overStratum P j) h2).mpr (halfway_mem (hW _ hv))⟩

/-- The map from the product with the fibre is smooth. -/
theorem isSmoothOn_snd (hX : W.IsFlowField O X) (h : W.IsProduct τ σ) :
    (P.prod (cube j)).IsSmoothOn (fun v => (W.flowStart O X (W.upper σ v)).1)
      (W.flowImage σ O X) := by
  have ha : ContDiff ℝ ∞ fun v : (Fin W.dim → ℝ) × P.Vec × (Fin j → ℝ) =>
      (v.1, v.2.1, fun k => 1 - (1 - v.2.2 k) / 2) := by
    refine contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk (contDiff_pi.2 fun k => ?_))
    exact contDiff_const.sub ((contDiff_const.sub ((contDiff_apply ℝ ℝ k).comp
      (contDiff_snd.comp contDiff_snd))).div_const 2)
  have h1 : ExtendsSmoothlyOn
      (fun v => (P.prod (cube j)).toVec (W.upper σ ((P.prod (cube j)).ofVec v)))
      ((P.prod (cube j)).ofVec ⁻¹' W.flowImage σ O X) := by
    refine ((ParameterSpace.isSmoothOn_iff.1 h.smooth_snd).comp (.of_contDiff ha _)
      fun v hv => ?_).prodMk (.of_contDiff (contDiff_snd.comp
        (((P.prod (cube j)).contDiff_toVec_ofVec W.dim).comp ha)) _)
    exact ⟨hv.1.1, halfway_mem hv.1.2⟩
  have h2 := (extendsSmoothlyOn_flow hX.isOpen hX.contDiffOn (-Real.log 2)).comp h1
    fun v hv => hv.2
  have h3 := (ExtendsSmoothlyOn.of_contDiff contDiff_fst univ).comp h2 (mapsTo_univ _ _)
  exact ParameterSpace.isSmoothOn_iff.2 h3

end IsFlowField

/-- The map `f`, with the inverse `g`, identifies the family with the part in the open set `U` of
the product of the cube with its fibre over the vertex `u = 1`.  Over the stratum this is all of the
product. -/
structure IsOpenProduct (W : FramedFamily (P.prod (cube j)))
    (U : Set ((P.prod (cube j)).Points W.dim))
    (f g : (P.prod (cube j)).Points W.dim → Fin W.dim → ℝ) : Prop where
  isOpen : IsOpen U
  mem_of_overStratum : ∀ v : (P.prod (cube j)).Points W.dim, v.2 ∈ overStratum P j → v ∈ U
  smooth_fst : (P.prod (cube j)).IsSmoothOn f W.space
  smooth_snd : (P.prod (cube j)).IsSmoothOn g (W.fibreProduct ∩ U)
  fst : ∀ w ∈ W.space, (f w, w.2) ∈ W.fibreProduct ∩ U ∧ g (f w, w.2) = w.1 ∧
    (w ∈ W.wall → (f w, w.2.1, 1) ∈ W.wall)
  snd : ∀ v ∈ W.fibreProduct ∩ U, (g v, v.2) ∈ W.space ∧ f (g v, v.2) = v.1 ∧
    ((v.1, v.2.1, 1) ∈ W.wall → (g v, v.2) ∈ W.wall)

/-- **A family of manifolds with walls over the cube that is a fibre bundle over the stratum** is an
open part of the product of the cube with its fibre over the vertex. -/
theorem exists_isOpenProduct [FiniteDimensional ℝ P.Vec] (W : FramedFamily (P.prod (cube j)))
    (hW : ∀ w ∈ W.space, ∃ m φ κ, W.IsChartAt (overCube P j) w m φ κ) (hwall : W.wall ⊆ W.space)
    (hB : W.IsFibreBundle (overStratum P j)) : ∃ U f g, W.IsOpenProduct U f g := by
  obtain ⟨τ, σ, h⟩ := hB.exists_isProduct
  obtain ⟨O, X, hX⟩ := exists_isFlowField hW hwall h
  obtain ⟨U, hU, hUs, hUW⟩ := hX.exists_isOpen h
  have hb : ∀ w ∈ W.space, w.2 ∈ overCube P j := fun w hw =>
    have ⟨_, _, _, h⟩ := hW w hw
    (h.mem_space.self_of_nhds.1 hw).1
  refine ⟨U, fun w => τ (W.flowEnd O X w), fun v => (W.flowStart O X (W.upper σ v)).1, hU, hUs,
    hX.isSmoothOn_fst hb h, hUW ▸ hX.isSmoothOn_snd h, fun w hw => ?_, fun v hv => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hX.mem_flowImage hb h hw
    exact ⟨hUW.ge h1, congrArg Prod.fst h2, h3⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hX.of_mem_flowImage hb h (hUW.le hv)
    rw [show ((W.flowStart O X (W.upper σ v)).1, v.2) = W.flowStart O X (W.upper σ v) from
      Prod.ext rfl h2.symm]
    exact ⟨h1, h3, h4⟩

/-- **A family of framed manifolds with walls over the cube that is a fibre bundle over the
stratum** is an open part of the product of the cube with its fibre over the vertex `u = 1`, and all
of it over the stratum. -/
theorem exists_iso_product [FiniteDimensional ℝ P.Vec] (W : FramedFamily (P.prod (cube j)))
    (hW : W.IsManifold (overCube P j)) (hB : W.IsFibreBundle (overStratum P j)) :
    ∃ U, IsOpen U ∧ (∀ x : (P.prod (cube j)).Points W.dim, x.2 ∈ overStratum P j → x ∈ U) ∧
      Nonempty (W.Iso ((W.pull fun b : (P.prod (cube j)).Point => (b.1, 1)).inter
        (U ∩ {x | x.2 ∈ overCube P j})) (overCube P j)) := by
  obtain ⟨τ, σ, h⟩ := hB.exists_isProduct
  obtain ⟨O, X, hX⟩ := exists_isFlowField hW.exists_isChartAt hW.subset h
  have hb : ∀ w ∈ W.space, w.2 ∈ overCube P j := fun _ => hW.mem_base
  obtain ⟨U, hU, hUs, hUW⟩ := hX.exists_isOpen h
  obtain ⟨F, hF, hF0, hF1, hFd⟩ := exists_isoFrame hW h hX
  refine ⟨U, hU, hUs, ?_⟩
  let W' := (W.pull fun b : (P.prod (cube j)).Point => (b.1, 1)).inter
    (U ∩ {x | x.2 ∈ overCube P j})
  have hW' : W'.space = W.flowImage σ O X := by
    rw [← hUW]
    exact Set.ext fun x => ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩
  have hin : ∀ w ∈ W.space,
      (τ (W.flowEnd O X w), w.2) ∈ U ∩ {x | x.2 ∈ overCube P j} := fun w hw =>
    have hu := hUW.ge (hX.mem_flowImage hb h hw).1
    ⟨hu.2, hu.1.2⟩
  have hf : W.IsSmoothMap W' (overCube P j) fun w => τ (W.flowEnd O X w) :=
    ⟨fun w hw => hW'.ge (hX.mem_flowImage hb h hw.1).1, fun w hw _ =>
      ⟨(hX.mem_flowImage hb h (hW.subset hw)).2.2 hw, hin w (hW.subset hw)⟩,
        (hX.isSmoothOn_fst hb h).contDiffOn.mono fun v hv => hv.1⟩
  have hst : ∀ v ∈ W'.space, ((W.flowStart O X (W.upper σ v)).1, v.2) =
      W.flowStart O X (W.upper σ v) := fun v hv =>
    Prod.ext rfl (hX.of_mem_flowImage hb h (hW'.le hv)).2.1.symm
  have hs' : W'.wall ⊆ W'.space := fun v hv => ⟨hW.subset hv.1, hv.2⟩
  have hg : W'.IsSmoothMap W (overCube P j) fun v => (W.flowStart O X (W.upper σ v)).1 := by
    refine ⟨fun v hv => ?_, fun v hv _ => ?_, (hX.isSmoothOn_snd h).contDiffOn.mono fun v hv =>
      hW'.le hv.1⟩
    · rw [hst v hv.1]
      exact (hX.of_mem_flowImage hb h (hW'.le hv.1)).1
    · rw [hst v (hs' hv)]
      exact (hX.of_mem_flowImage hb h (hW'.le (hs' hv))).2.2.2 hv.1
  have hF' : W.IsIsoFrame W' (overCube P j) (fun w => τ (W.flowEnd O X w)) F := by
    refine ⟨hF.mono (prod_mono (fun w hw => hw.1) le_rfl), fun w hw => hF0 w hw.1, fun w hw =>
      hF1 w hw.1, fun w hw => ?_⟩
    obtain ⟨L, hL, hLF⟩ := hFd w hw.1
    refine ⟨L, hL, fun v hv => ?_⟩
    rw [← hLF v hv]
    exact congrArg (· *ᵥ L v) (indicator_of_mem (hin w hw.1) _)
  obtain ⟨e, -⟩ := IsIsoFrame.exists_iso hf hg (fun w hw => congrArg Prod.fst
    (hX.mem_flowImage hb h hw.1).2.1) (fun v hv => by
      rw [hst v hv.1]
      exact (hX.of_mem_flowImage hb h (hW'.le hv.1)).2.2.1) hF' hW.subset hs'
  exact ⟨e⟩

end HigherFusion.FramedFamily

end
