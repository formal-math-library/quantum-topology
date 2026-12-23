/-
Flow lines without obstructions are regular.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Onto
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Solutions
import Canon.Lemmas.FurtherProofs.PropertyP.End.LayerFrame

/-!
# Regular flow lines

The linearised equation along a flow line between non-degenerate monopoles is solvable for every
right hand side with compact support in time, if its adjoint has no decaying solutions that are
orthogonal to the gauge orbits.

## Main results

* `FurtherProofs.MonopoleKnot.isObstruction_of_solvesPath`: solutions of the adjoint equation.
* `FurtherProofs.MonopoleKnot.isRegularLine_of_forall_isObstruction`: regular flow lines.
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory MonopoleFloer UniformSpace Filter
open FarTopology.InstantonClosed (FrameFields jetNorm jetNorm_nonneg)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction contMDiff_direction)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

/-- The velocity of a path run backwards. -/
theorem timeDeriv_comp_neg {Y : Type*} (z : ℝ → MonopoleFloer.Field Y) (t : ℝ) :
    timeDeriv 1 (fun s => z (-s)) t = -timeDeriv 1 z (-t) := by
  simp only [timeDeriv_one]
  exact Prod.ext (funext fun y => deriv_comp_neg (fun s => (z s).1 y) t)
    (funext fun y => deriv_comp_neg (fun s => (z s).2 y) t)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {x y : MonopoleFloer.Field Y} {z : ℝ → MonopoleFloer.Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)} (hq : IsTame e.isFrame u q)

include hu hu0

/-- **Decaying solutions of the adjoint equation** along a path of the flow are obstructions. -/
theorem isObstruction_of_solvesPath (hz : IsSmoothFamily z)
    (hflow : ∀ t, timeDeriv 1 z t = -gradient e.isFrame u q (z t)) {r : ℝ} (hr : 0 < r)
    {g : ℝ → FrameFields e.isFrame SpinorPair} (hg : g ∈ InstantonKnot.weightedPaths hT (-r) r)
    (hs : InstantonKnot.SolvesPath (freeOperator (he := e.isFrame) hn) (fun t =>
      pairTerm hn hq.isSmoothMap (pairSection e.isFrame (isSmoothField_slice hz (-t)))) 0 g) :
    (∀ t, (extendedSection.symm (g t)).1 = 0) ∧
      IsObstruction e.isFrame u q z fun t => (extendedSection.symm (g (-t))).2 := by
  have h := isJetScale_freeOperator hu hu0 hn hT
  have hc := hasSmoothCore_freeOperator hu hu0 hn hT
  have hv : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(g t) :=
    (h.isSmoothFamily_iff hc).2 (contDiff_embed_of_mem hg)
  obtain ⟨h1, h2⟩ := hasDerivAt_triple h hq.isSmoothMap (fun t => isSmoothField_slice hz (-t)) hv hs
  obtain ⟨h3, h4⟩ := isSmoothFamily_triple hv
  -- the solution run backwards
  have hm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun p : ℝ × Y => (-p.1, p.2) :=
    contMDiff_fst.neg.prodMk contMDiff_snd
  have hη : FarTopology.InstantonClosed.IsSmoothFamily fun t => (extendedSection.symm (g (-t))).1 :=
    h3.comp hm
  have hκ : IsSmoothFamily fun t => (extendedSection.symm (g (-t))).2 :=
    ⟨h4.1.comp hm, h4.2.comp hm⟩
  obtain ⟨A, hA, hA'⟩ := h.exists_norm_triple_le_exp hr hg 0
  have hlim : Tendsto (fun t => ∫ y, (extendedSection.symm (g (-t))).1 y ^ 2 ∂frameVolume e.toFun)
      (cocompact ℝ) (𝓝 0) := by
    have h5 : Tendsto (fun t : ℝ => (A * Real.exp (-r * |t|)) ^ 2) (cocompact ℝ) (𝓝 0) := by
      have h6 : Tendsto (fun t : ℝ => -r * |t|) (cocompact ℝ) atBot :=
        (tendsto_norm_cocompact_atTop (E := ℝ)).const_mul_atTop_of_neg (neg_lt_zero.2 hr)
      simpa using ((Real.tendsto_exp_atBot.comp h6).const_mul A).pow 2
    refine squeeze_zero (fun t => integral_nonneg fun y => sq_nonneg _) (fun t => ?_) h5
    have h6 := pow_le_pow_left₀ (jetNorm_nonneg _ _) (hA' (-t)).1 2
    rw [abs_neg] at h6
    refine le_trans (le_of_eq ?_) h6
    refine Eq.trans ?_ (FarTopology.InstantonClosed.meanNorm_sq e.isFrame
      (FarTopology.InstantonClosed.contMDiff_slice hη t).continuous).symm
    simp only [Real.norm_eq_abs, sq_abs]
  have h0 : extendedSection.symm ⇑(0 : FrameFields e.isFrame SpinorPair) = 0 := map_zero _
  have h5 : ∀ t y, HasDerivAt (fun s => (extendedSection.symm (g (-s))).1 y)
      (orbitAdjoint e.isFrame u (z t) (extendedSection.symm (g (-t))).2 y) t := fun t y => by
    refine ((h1 (-t) y).scomp t (hasDerivAt_neg t)).congr_deriv ?_
    rw [Pi.zero_apply, h0, neg_neg, neg_one_smul]
    exact (neg_sub _ _).trans (sub_zero _)
  have h6 : ∀ t, timeDeriv 1 (fun s => (extendedSection.symm (g (-s))).2) t =
      fieldDerivative (gradient e.isFrame u q) ![(extendedSection.symm (g (-t))).2] (z t) +
        orbitDirection e.isFrame u (z t) (extendedSection.symm (g (-t))).1 := fun t => by
    refine (timeDeriv_comp_neg (fun s => (extendedSection.symm (g s)).2) t).trans ?_
    rw [h2, Pi.zero_apply, h0, neg_neg]
    exact (neg_sub _ _).trans (sub_zero _)
  have h7 := eq_zero_of_adjoint hu hu0 hq hz hflow hη hκ h5 h6 (hlim.mono_left atBot_le_cocompact)
    (hlim.mono_left atTop_le_cocompact)
  have h8 : ∀ t, (extendedSection.symm (g (-t))).1 = 0 := fun t => congrFun h7 t
  refine ⟨fun t => by simpa using h8 (-t), hκ, ⟨A, r, hr, fun t => by simpa using (hA' (-t)).2⟩,
    fun t => ?_, fun t f hf => ?_⟩
  · rw [h6, h8, orbitDirection_zero, add_zero]
  · have h9 : orbitAdjoint e.isFrame u (z t) (extendedSection.symm (g (-t))).2 = 0 :=
      funext fun y => by
        have h9 := h5 t y
        simp only [h8] at h9
        exact h9.unique (hasDerivAt_const t (0 : ℝ))
    rw [fieldInner_comm, fieldInner_orbitDirection hn (isSmoothField_slice hz t)
      (isSmoothField_slice hκ t) hf, h9]
    simp

variable (hx : IsMonopole e.isFrame u q x) (hy : IsMonopole e.isFrame u q y)
  (hz : IsFlowLine e.isFrame u q x y z)

include hx hy

/-- **Variations below the solutions**: a decaying solution of the equation on sections along a flow
line with the right hand side `f` gives a solution of the linearised equation, whose right hand side
consists of the variations in `f`. -/
theorem exists_decaysBetween_of_solvesPath {r : ℝ} (hr : 0 < r)
    {f v : ℝ → FrameFields e.isFrame SpinorPair} (hv : v ∈ InstantonKnot.weightedPaths hT (-r) r)
    (hs : InstantonKnot.SolvesPath (freeOperator (he := e.isFrame) hn) (fun t =>
      pairTerm hn hq.isSmoothMap (pairSection e.isFrame (isSmoothField_slice hz.smooth t))) f v) :
    ∃ F : ℝ → Y → ℝ, FarTopology.InstantonClosed.IsSmoothFamily F ∧
      (∀ t y, HasDerivAt (fun s => F s y) ((extendedSection.symm (v t)).1 y) t) ∧
      DecaysBetween e.isFrame u x y (fun t =>
        (extendedSection.symm (v t)).2 + orbitDirection e.isFrame u (z t) (F t)) ∧
      pairFlow e.isFrame u q z (fun t =>
        (extendedSection.symm (v t)).2 + orbitDirection e.isFrame u (z t) (F t)) =
          fun t => (extendedSection.symm (f t)).2 := by
  have h := isJetScale_freeOperator hu hu0 hn hT
  have hc := hasSmoothCore_freeOperator hu hu0 hn hT
  have hvs : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(v t) :=
    (h.isSmoothFamily_iff hc).2 (contDiff_embed_of_mem hv)
  have hzt := isSmoothField_slice hz.smooth
  obtain ⟨h1, h2⟩ := hasDerivAt_triple h hq.isSmoothMap hzt hvs hs
  obtain ⟨-, h4⟩ := isSmoothFamily_triple hvs
  -- the primitive of the solution
  obtain ⟨G, X, hG, hG0, hG1⟩ := exists_pathPrimitive hc hr hv
  have hGs : FarTopology.InstantonClosed.IsSmoothFamily fun t => ⇑(G t) :=
    (h.isSmoothFamily_iff hc).2 fun n => contDiff_infty_iff_deriv.2
      ⟨fun t => (hG n t).differentiableAt, by
        rw [funext fun t => (hG n t).deriv]
        exact contDiff_embed_of_mem hv n⟩
  obtain ⟨h5, -⟩ := isSmoothFamily_triple hGs
  have hd : ∀ t y, HasDerivAt (fun s => (extendedSection.symm (G s)).1 y)
      ((extendedSection.symm (v t)).1 y) t := fun t y =>
    (hasDerivAt_components (h.hasDerivAt_of_coe hGs
      (by simpa only [SolvableOperator.embed_zero] using hG 0 t) y)).1
  have hh := isSmoothFamily_orbitDirection (e := e) hn hz.smooth h5
  -- the limits at the ends
  have hlim : ∀ {l : Filter ℝ} {x : MonopoleFloer.Field Y} {X : FrameFields e.isFrame SpinorPair},
      l ≤ cocompact ℝ → IsSmoothField x → TendsToField e.toFun l z x →
      (∀ n, Tendsto (fun t => hT.embed n (G t)) l (𝓝 (hT.embed n X))) →
        TendsToField e.toFun l (fun t => (extendedSection.symm (v t)).2 +
          orbitDirection e.isFrame u (z t) (extendedSection.symm (G t)).1)
            (orbitDirection e.isFrame u x (extendedSection.symm X).1) := by
    intro l x X hl hx hlx hGX
    have h6 : ∀ n, Tendsto (fun t => hT.embed n (v t)) l (𝓝 (hT.embed n 0)) := fun n => by
      obtain ⟨C, -, hC⟩ := exists_norm_embed_le_exp hr hv n
      rw [map_zero]
      refine squeeze_zero_norm hC ?_
      have h7 : Tendsto (fun t : ℝ => -r * |t|) l atBot :=
        ((tendsto_norm_cocompact_atTop (E := ℝ)).mono_left hl).const_mul_atTop_of_neg
          (neg_lt_zero.2 hr)
      simpa using (Real.tendsto_exp_atBot.comp h7).const_mul C
    have h7 := (tendsSmoothly_triple (h.tendsSmoothly h6)).2
    have h8 := tendsToField_orbitDirection hn hzt hx hlx
      (FarTopology.InstantonClosed.contMDiff_slice h5) (isSmoothExtended_symm X.contMDiff).1
      (tendsSmoothly_triple (h.tendsSmoothly hGX)).1
    have h9 : (extendedSection.symm ⇑(0 : FrameFields e.isFrame SpinorPair)).2 = 0 :=
      congrArg Prod.snd (map_zero extendedSection.symm)
    have hS := isSmoothField_orbitDirection (he := e.isFrame)
      (isSmoothExtended_symm X.contMDiff).1 hn hx
    have h0 : IsSmoothField (0 : MonopoleFloer.Field Y) := ⟨contMDiff_const, contMDiff_const⟩
    rw [h9] at h7
    have h10 := And.intro
      (tendsSmoothly_add e.isFrame (fun t => (isSmoothField_slice h4 t).1)
        (fun t => (isSmoothField_slice hh t).1) h0.1 hS.1 h7.1 h8.1)
      (tendsSmoothly_add e.isFrame (fun t => (isSmoothField_slice h4 t).2)
        (fun t => (isSmoothField_slice hh t).2) h0.2 hS.2 h7.2 h8.2)
    rw [Prod.fst_zero, Prod.snd_zero, zero_add, zero_add] at h10
    exact h10
  refine ⟨fun t => (extendedSection.symm (G t)).1, h5, hd, ⟨isSmoothFamily_add h4 hh,
    ⟨_, (isSmoothExtended_symm (0 : FrameFields e.isFrame SpinorPair).contMDiff).1, hlim
      atBot_le_cocompact hx.smooth hz.tendsto_atBot (by simpa only [map_zero] using hG0)⟩,
    ⟨_, (isSmoothExtended_symm X.contMDiff).1, hlim atTop_le_cocompact hy.smooth hz.tendsto_atTop
      hG1⟩⟩, funext fun t => ?_⟩
  rw [pairFlow_add hn hq.isSmoothMap hzt h4 hh,
    pairFlow_orbitDirection hu hu0 hq hz.smooth hz.flow h5, pairFlow, h2,
    show (fun y => deriv (fun s => (extendedSection.symm (G s)).1 y) t) =
      (extendedSection.symm (v t)).1 from funext fun y => (hd t y).deriv]
  abel

include hq hz in
/-- **Flow lines without obstructions are regular**, for an oriented frame. -/
theorem isRegularLine_of_orientedFrame
    (hxN : MonopoleFloer.IsNondegenerate e.isFrame u q (blowUp e.toFun x))
    (hyN : MonopoleFloer.IsNondegenerate e.isFrame u q (blowUp e.toFun y))
    (h0 : ∀ k, IsObstruction e.isFrame u q z k → k = 0) : IsRegularLine e.isFrame u q x y z := by
  rintro k hk ⟨R, hR⟩
  have hn := contMDiff_direction e.isFrame u hu hu0
  have hT := solvableOperator_freeOperator hu hu0 hn
  have h := isJetScale_freeOperator hu hu0 hn hT
  have hc := hasSmoothCore_freeOperator hu hu0 hn hT
  have hkt := isSmoothField_slice hk
  have hf : (fun t => pairSection e.isFrame (hkt t)) ∈ InstantonKnot.weightedPaths hT (-1) 1 :=
    mem_weightedPaths_of_eq_zero (h.contDiff_embed (isSmoothFamily_pathSection ⟨k, hk⟩))
      (R := R) (fun t ht => FrameFields.ext' ((congrArg (fun h => extendedSection (0, h))
        (hR t ht)).trans (map_zero extendedSection))) _ _
  obtain ⟨r, hr, v, hv, hs⟩ := (hz.isExponentialPath hu hu0 hT hq hx hy hxN hyN).exists_solvesPath
    (isSmoothTerm_pairTerm hu hu0 hn hq hT) hc (hx.injective_sub_pairTerm hu hu0 hq hxN)
    (hy.injective_sub_pairTerm hu hu0 hq hyN) one_pos hf fun r hr g hg hgs => by
      obtain ⟨h1, h2⟩ := isObstruction_of_solvesPath hu hu0 hq hz.smooth hz.flow hr hg hgs
      have h3 : ∀ t, g (-t) = 0 := fun t => FrameFields.ext' (extendedSection.symm.injective
        ((Prod.ext (h1 _) (congrFun (h0 _ h2) t)).trans (map_zero extendedSection.symm).symm))
      simp [h3]
  obtain ⟨F, -, -, h1, h2⟩ := exists_decaysBetween_of_solvesPath hu hu0 hq hx hy hz hr hv hs
  exact ⟨_, h1, h2.trans (funext fun t =>
    congrArg Prod.snd (extendedSection.symm_apply_apply ((0, k t) : Extended Y)))⟩

omit hu hu0 hx hy in
/-- **Flow lines without obstructions are regular**, between non-degenerate monopoles. -/
theorem isRegularLine_of_forall_isObstruction {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
    (hx : IsMonopole he u q x ∧ IsNondegenerate he u q (blowUp e x))
    (hy : IsMonopole he u q y ∧ IsNondegenerate he u q (blowUp e y)) (hz : IsFlowLine he u q x y z)
    (h0 : ∀ k, IsObstruction he u q z k → k = 0) : IsRegularLine he u q x y z := by
  obtain ⟨o, e, rfl⟩ := PropertyP.exists_orientedFrame he
  exact isRegularLine_of_orientedFrame hu hu0 hq hx.1 hy.1 hz hx.2 hy.2 h0

end FurtherProofs.MonopoleKnot
