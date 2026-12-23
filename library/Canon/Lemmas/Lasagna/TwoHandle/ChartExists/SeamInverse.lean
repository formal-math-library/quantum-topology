/-
The inverse of the map of the 0-handle, extended across all open attaching regions.
-/
import Canon.Lemmas.Lasagna.CoreFilling.HandleMaps
import Canon.Lemmas.Manifold.OpenSubsetExtension

/-!
# The inverse of the 0-handle across the open attaching regions

The interior of a 2-handlebody minus the images of the tori is open, meets the image of the closed
ball in a relatively closed set, and near each point of it the inverse of the map of the ball
extends smoothly.  So one smooth map `L` of that open set inverts the map of the ball; along the
open attaching regions it is a local diffeomorphism.

## Main result

* `Lasagna.IsHandleMaps.exists_seamInverse`: the extended inverse.
-/

open Set Metric Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Lasagna.IsHandleMaps

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}

/-- The tori of the tube in `ℝ⁴` are closed. -/
theorem isClosed_tori (T : Knot.Tube L) :
    IsClosed (⋃ j, Subtype.val '' T.boundaryTorus j : Set (EuclideanSpace ℝ (Fin 4))) := by
  refine isClosed_iUnion_of_finite fun j => ?_
  have e : Subtype.val '' T.boundaryTorus j = (fun x : Circle × ℂ =>
      (T j (Complex.arg (x.1 : ℂ), x.2) : EuclideanSpace ℝ (Fin 4))) ''
        (univ ×ˢ sphere (0 : ℂ) 1) := by
    ext p
    constructor
    · rintro ⟨_, ⟨⟨s, w⟩, ⟨-, hw⟩, rfl⟩, rfl⟩
      exact ⟨(Circle.exp s, w), ⟨mem_univ _, hw⟩, congrArg Subtype.val (T.apply_arg_exp j s w)⟩
    · rintro ⟨⟨x, w⟩, ⟨-, hw⟩, rfl⟩
      exact ⟨_, ⟨(Complex.arg (x : ℂ), w), ⟨mem_univ _, hw⟩, rfl⟩, rfl⟩
  rw [e]
  refine ((isCompact_univ.prod (isCompact_sphere (0 : ℂ) 1)).image ?_).isClosed
  have hc := T.continuous_apply_int_mul_arg j 1
  simp only [Int.cast_one, one_mul] at hc
  exact continuous_subtype_val.comp hc

/-- The tori lie on the sphere. -/
theorem norm_of_mem_tori {p : EuclideanSpace ℝ (Fin 4)}
    (hp : p ∈ ⋃ j, Subtype.val '' T.boundaryTorus j) : ‖p‖ = 1 := by
  obtain ⟨j, x, -, rfl⟩ := mem_iUnion.1 hp
  exact mem_sphere_zero_iff_norm.1 x.2

/-- The open attaching regions miss the tori. -/
theorem tube_notMem_tori (i : Fin m) (t : ℝ) {b : ℂ} (hb : ‖b‖ < 1) :
    (T i (t, b) : EuclideanSpace ℝ (Fin 4)) ∉ ⋃ j, Subtype.val '' T.boundaryTorus j := by
  simp only [mem_iUnion, not_exists]
  rintro j ⟨_, ⟨⟨s, w⟩, ⟨-, hw⟩, rfl⟩, e⟩
  exact hb.ne ((congrArg norm (T.injective (Subtype.ext e)).2.1).symm.trans
    (mem_sphere_zero_iff_norm.1 hw))

/-- Off the tori the closed ball is, near each of its points, cut out by a regular function. -/
theorem exists_ball_cutOut {p : EuclideanSpace ℝ (Fin 4)} (hp : ‖p‖ ≤ 1) :
    ∃ (ρ : EuclideanSpace ℝ (Fin 4) → ℝ) (v : EuclideanSpace ℝ (Fin 4)), ContDiff ℝ ∞ ρ ∧
      fderiv ℝ ρ p v ≠ 0 ∧
      ∀ᶠ y in 𝓝 p, y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ↔ 0 ≤ ρ y := by
  rcases hp.lt_or_eq with hlt | heq
  · let e : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
    refine ⟨fun y => 1 + innerSL ℝ e y, e, contDiff_const.add (innerSL ℝ e).contDiff, ?_, ?_⟩
    · rw [((innerSL ℝ e).hasFDerivAt.const_add 1).fderiv, innerSL_apply_apply,
        real_inner_self_eq_norm_sq]
      simp [e]
    · filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const hlt] with y hy
      have := abs_real_inner_le_norm e y
      rw [show ‖e‖ = 1 by simp [e], one_mul] at this
      simp only [mem_closedBall_zero_iff, hy.le, true_iff, innerSL_apply_apply]
      linarith [(abs_le.1 this).1]
  · exact ⟨fun y => 1 - ‖y‖ ^ 2, p, contDiff_const.sub (contDiff_norm_sq ℝ),
      by rw [Kirby.TraceGluing.fderiv_one_sub_norm_sq, heq]; norm_num,
      Kirby.TraceGluing.eventually_ball_iff p⟩

/-- **The inverse across the open attaching regions.**  A map `Lg`, smooth on an open set of the
interior, inverts the map of the closed ball there; the set contains the image of every open
attaching region, and `Lg` is a local diffeomorphism at these points. -/
theorem exists_seamInverse (h : IsHandleMaps o T g η) :
    ∃ (V : Set W) (Lg : W → EuclideanSpace ℝ (Fin 4)), IsOpen V ∧
      ContMDiffOn (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ Lg V ∧
      (∀ x, (𝓡∂ 4).IsInteriorPoint x →
        x ∉ g '' (⋃ j, Subtype.val '' T.boundaryTorus j) → x ∈ V) ∧
      (∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, g p ∈ V → Lg (g p) = p) ∧
      ∀ (i : Fin m) (t : ℝ) (b : ℂ), ‖b‖ < 1 → g (T i (t, b)) ∈ V ∧
        IsLocalDiffeomorphAt (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ Lg (g (T i (t, b))) := by
  classical
  have := h.compactSpace
  have := h.t2Space
  have : SecondCountableTopology (EuclideanHalfSpace 4) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : SecondCountableTopology W :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 4) W
  obtain ⟨φ, -, -, hgd, -⟩ := id h
  set tori : Set (EuclideanSpace ℝ (Fin 4)) := ⋃ j, Subtype.val '' T.boundaryTorus j with htori
  set B := closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 with hB
  have htB : tori ⊆ B := fun p hp => mem_closedBall_zero_iff.2 (norm_of_mem_tori hp).le
  set V : Set W := (𝓡∂ 4).interior W ∩ (g '' tori)ᶜ with hVdef
  have hVo : IsOpen V := ((𝓡∂ 4).isOpen_interior (n := ∞) (by simp)).inter
    (((isCompact_closedBall 0 1).of_isClosed_subset (isClosed_tori T) htB).image_of_continuousOn
      (h.continuousOn_ball.mono htB)).isClosed.isOpen_compl
  have hoff : ∀ p ∈ B, g p ∈ V → p ∉ tori := fun p _ hp hpt => hp.2 ⟨p, hpt, rfl⟩
  have hseam : ∀ (i : Fin m) (t : ℝ) (b : ℂ), ‖b‖ < 1 → g (T i (t, b)) ∈ V := fun i t b hb =>
    ⟨h.isInteriorPoint_seam i t hb, fun ⟨p, hp, e⟩ => tube_notMem_tori i t hb
      (h.injOn_ball (htB hp) (sphere_subset_closedBall (T i (t, b)).2) e ▸ hp)⟩
  set inv : W → EuclideanSpace ℝ (Fin 4) := invFunOn g B
  have hinv : ∀ p ∈ B, inv (g p) = p := fun p hp => h.injOn_ball.leftInvOn_invFunOn hp
  obtain ⟨Lg, hLg, hLeq⟩ := Manifold.exists_contMDiffOn_eqOn_of_local (I := 𝓡∂ 4) hVo
    (C := g '' B ∩ V) inter_subset_right (fun x hx hxc => by
      refine ⟨?_, hx⟩
      have hcl : IsClosed (g '' B) :=
        ((isCompact_closedBall 0 1).image_of_continuousOn h.continuousOn_ball).isClosed
      exact hcl.closure_subset (closure_mono inter_subset_left hxc)) (f := inv)
    (by
      rintro _ ⟨⟨p, hp, rfl⟩, hpV⟩
      obtain ⟨ρ, v, hρ, hv, hev⟩ := exists_ball_cutOut (mem_closedBall_zero_iff.1 hp)
      have hud : UniqueDiffWithinAt ℝ B p :=
        uniqueDiffOn_convex (convex_closedBall _ _) (by simp [interior_closedBall]) p hp
      have hloc : ∀ᶠ y in 𝓝 p, y ∈ B → Kirby.IsLocalDiffeomorphWithinAt (𝓡∂ 4) g B y := by
        filter_upwards [(isClosed_tori T).isOpen_compl.mem_nhds (hoff p hp hpV)] with y hy hys
          using hgd y ⟨hys, hy⟩
      obtain ⟨Γ, hpΓ, -, hΓ', hΓf⟩ := Kirby.exists_chart_extension hρ hv hev hp hud
        (hloc.mono fun y hy hys => (hy hys).1) (hloc.self_of_nhds hp)
      set κ := extChartAt (𝓡∂ 4) (g p)
      set Bc : Set W := g '' (B \ Γ.source)
      have hBc : IsClosed Bc := (((isCompact_closedBall 0 1).diff Γ.open_source).image_of_continuousOn
        (h.continuousOn_ball.mono sdiff_subset)).isClosed
      have hpB : g p ∉ Bc := by
        rintro ⟨p', ⟨hp', hp'Γ⟩, e⟩
        exact hp'Γ (h.injOn_ball hp' hp e ▸ hpΓ)
      have hκp : κ (g p) ∈ Γ.target := by
        rw [← ((hΓf p hpΓ).2 hp).2]
        exact Γ.map_source hpΓ
      refine ⟨(κ.source ∩ κ ⁻¹' Γ.target) ∩ Bcᶜ,
        inter_mem (inter_mem (extChartAt_source_mem_nhds _)
          ((continuousAt_extChartAt _).preimage_mem_nhds (Γ.open_target.mem_nhds hκp)))
          (hBc.isOpen_compl.mem_nhds hpB), Γ.symm ∘ κ, ?_, ?_⟩
      · exact (contMDiffOn_iff_contDiffOn.2 hΓ').comp
          (contMDiffOn_extChartAt.mono fun z hz => by
            simpa [κ, extChartAt_source] using hz.1.1) fun z hz => hz.1.2
      · rintro _ ⟨⟨-, hzB⟩, ⟨p', hp', rfl⟩, -⟩
        have hp'Γ : p' ∈ Γ.source := by
          by_contra hc
          exact hzB ⟨p', ⟨hp', hc⟩, rfl⟩
        show Γ.symm (κ (g p')) = inv (g p')
        rw [← ((hΓf p' hp'Γ).2 hp').2, Γ.left_inv hp'Γ, hinv p' hp'])
  have hLA : ∀ p ∈ B, g p ∈ V → Lg (g p) = p := fun p hp hpV => by
    rw [hLeq ⟨⟨p, hp, rfl⟩, hpV⟩, hinv p hp]
  refine ⟨V, Lg, hVo, hLg, fun x h1 h2 => ⟨h1, h2⟩, hLA, fun i t b hb =>
    ⟨hseam i t b hb, ?_⟩⟩
  set p : EuclideanSpace ℝ (Fin 4) := ↑(T i (t, b)) with hp'
  have hp : p ∈ B := sphere_subset_closedBall (T i (t, b)).2
  have hpV := hseam i t b hb
  have hLat : ∀ x ∈ V, ContMDiffAt (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ Lg x :=
    fun x hx => hLg.contMDiffAt (hVo.mem_nhds hx)
  have hud : UniqueDiffWithinAt ℝ B p :=
    uniqueDiffOn_convex (convex_closedBall _ _) (by simp [interior_closedBall]) p hp
  have hbij : Bijective (mfderiv (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) Lg (g p)) := by
    obtain ⟨-, Af, hAf, hAfb⟩ := hgd p ⟨hp, hoff p hp hpV⟩
    set dL := mfderiv (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) Lg (g p)
    obtain ⟨M, hM, hMw⟩ : ∃ M : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4),
        HasFDerivWithinAt (Lg ∘ g) M B p ∧ ∀ w, M w = dL (Af w) :=
      ⟨dL.comp Af, hasMFDerivWithinAt_iff_hasFDerivWithinAt.1
        (((hLat _ hpV).mdifferentiableAt (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt p hAf),
        fun _ => rfl⟩
    have h3 : HasFDerivWithinAt (Lg ∘ g) (ContinuousLinearMap.id ℝ _) B p := by
      refine (hasFDerivWithinAt_id p _).congr_of_eventuallyEq ?_ (hLA p hp hpV)
      filter_upwards [(h.continuousOn_ball p hp).preimage_mem_nhdsWithin (hVo.mem_nhds hpV),
        self_mem_nhdsWithin] with y hy hyB using hLA y hyB hy
    have key : ∀ w, (dL (Af w) : EuclideanSpace ℝ (Fin 4)) = w :=
      fun w => (hMw w).symm.trans (by rw [hud.eq hM h3]; rfl)
    refine ⟨fun x y hxy => ?_, fun w => ⟨Af w, key w⟩⟩
    obtain ⟨x', rfl⟩ := hAfb.2 x
    obtain ⟨y', rfl⟩ := hAfb.2 y
    have e : x' = y' := (key x').symm.trans (hxy.trans (key y'))
    rw [e]
  exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) hpV.1
    (eventually_of_mem (hVo.mem_nhds hpV) hLat) hbij

end Lasagna.IsHandleMaps

end
