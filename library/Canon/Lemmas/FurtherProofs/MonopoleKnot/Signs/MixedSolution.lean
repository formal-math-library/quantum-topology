/-
Decaying solutions of the equations between those of pairs and those of the blow-up.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.MixedTerm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Regular
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Variations

/-!
# Solutions between pairs and the blow-up

Along a path of the flow the linearised equations of pairs and those of the blow-up are connected by
the stretchings of the spinors.  The stretched solutions solve the equation of pairs up to a term on
the functions, which has the right sign.  So if the variations below decaying solutions satisfy
conditions that are injective modulo gauge, then the solutions are zero.

## Main results

* `FurtherProofs.MonopoleKnot.solvesPath_stretch`: stretched solutions.
* `FurtherProofs.MonopoleKnot.IsConvergingPoints.eq_zero_of_solvesPath`: decaying solutions.
-/

open Set Module Filter Topology UniformSpace MeasureTheory Manifold MonopoleFloer
open SpectralFlow (SolvableOperator)
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SeibergWitten (direction spinorSMul)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace unitInterval

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  (hT : SolvableOperator (freeOperator (he := e.isFrame) hn))

include hu hu0 hT

/-- The derivative of a stretched path. -/
theorem hasDerivAt_stretch {f v : ℝ → FrameFields e.isFrame SpinorPair} {ρ : ℝ → ℝ}
    {f' v' : FrameFields e.isFrame SpinorPair} {ρ' t : ℝ}
    (hf : HasDerivAt (fun s => (f s : Completion (FrameFields e.isFrame SpinorPair))) f' t)
    (hρ : HasDerivAt ρ ρ' t)
    (hv : HasDerivAt (fun s => (v s : Completion (FrameFields e.isFrame SpinorPair))) v' t) :
    HasDerivAt
      (fun s => (stretch e (f s) (ρ s) (v s) : Completion (FrameFields e.isFrame SpinorPair)))
      (stretchDeriv e (f t) f' (ρ t) ρ' (v t) + stretch e (f t) (ρ t) v' :
        FrameFields e.isFrame SpinorPair) t := by
  let P : convergingTerms hT := ⟨_, const_mem_convergingTerms (fieldMul_mem_adjointableTerms
    (isJetScale_freeOperator hu hu0 hn hT) (contMDiff_const (c := sectionSpinor)))⟩
  have hP (w : FrameFields e.isFrame SpinorPair) : termExtension hT P 0 w =
      (fieldMul e (contMDiff_const (c := sectionSpinor)) w : Completion _) :=
    (isOrderZero_termExtension P).apply_coe 0 w
  have h1 := (hv.fun_add ((hρ.sub_const 1).fun_smul
    ((termExtension hT P 0).hasFDerivAt.comp_hasDerivAt t hv))).fun_add
      (((hρ.const_sub 1).fun_mul (hf.inner ℝ hv)).fun_smul hf)
  simp only [Completion.inner_coe, hP, ← Completion.coe_smul, ← Completion.coe_add,
    Function.comp_apply] at h1
  refine (h1.congr_deriv (congrArg _ ?_)).congr_of_eventuallyEq (.of_forall fun s => congrArg _ ?_)
  · simp only [stretch, stretchDeriv, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sub_apply, LinearMap.smulRight_apply, innerₛₗ_apply_apply, Module.End.one_apply]
    module
  · simp [stretch, smul_smul]

variable {γ : ℝ → BlownUp Y}

/-- **Stretched solutions** along a path of the flow solve the equation of pairs up to multiples of
the squares of the norms of the spinors. -/
theorem solvesPath_stretch (hq : IsSmoothMap q) (hγ : IsSmoothTangentPath (coordinates γ))
    (hc : ∀ t, IsConfiguration e.toFun (γ t)) (hr : ∀ t, (γ t).radius ≠ 0)
    (hflow : ∀ t, tangentTimeDeriv (coordinates γ) t = -blownGradient e.isFrame u q (γ t)) {z : ℝ}
    (hz : ∀ t, 1 - z + z * (γ t).radius ≠ 0) {v : ℝ → FrameFields e.isFrame SpinorPair}
    (hv : SolvesPath (freeOperator hn) (fun t => mixedTerm hn hq (hc t) (hr t) z) 0 v) :
    SolvesPath (freeOperator hn) (fun t => pairTerm hn hq (pairSection e.isFrame
      (isSmoothField_blowDown (hc t).1))) (fun t => -z • orbitTerm hn (hc t) (v t))
        fun t => stretch e (spinorField e (hc t).1.2) (1 - z + z * (γ t).radius) (v t) := by
  intro t
  have h1 := hasDerivAt_spinorField (hn := hn) hq hγ hc hr hflow
    (isJetScale_freeOperator hu hu0 hn hT) 0 t
  simp only [SolvableOperator.embed_zero] at h1
  refine (hasDerivAt_stretch hu hu0 hT h1
    (((hasDerivAt_radius hγ hflow t).const_mul z).const_add (1 - z)) (hv t)).congr_deriv
      (congrArg _ ?_)
  have h2 := LinearMap.congr_fun (stretch_mul_mixedTerm_sub hn hq (hc t) (hr t) (hz t)) (v t)
  set f := spinorField e (hc t).1.2
  set g := spinorField e (contMDiff_blownGradient hn hq (hc t) (hr t))
  set R := stretch e f (1 - z + z * (γ t).radius)
  have h3 := LinearMap.congr_fun (freeOperator_sub_pairTerm (he := e.isFrame) hn hq
    (isSmoothField_blowDown (hc t).1)) (R (v t))
  have h4 : stretchDeriv e f (-g) (1 - z + z * (γ t).radius)
      (z * -(blownGradient e.isFrame u q (γ t)).2.1) (v t) =
        -(z • stretchDeriv e f g (γ t).radius (blownGradient e.isFrame u q (γ t)).2.1 (v t)) := by
    simp [stretchDeriv]
    module
  rw [h4, Pi.zero_apply, zero_add]
  simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.neg_apply, map_sub] at h2 h3 ⊢
  rw [add_sub_assoc, h3, ← neg_sub (R _), h2]
  module

omit [T2Space Y] hu hT in
/-- The component of a gauge direction in the direction of the constant changes of phase. -/
theorem inner_eq_of_add_orbitDirection_eq_zero {c : BlownUp Y} (hc : IsConfiguration e.toFun c)
    {v : FrameFields e.isFrame SpinorPair} {g : Y → ℝ}
    (h : (extendedSection.symm ⇑v).2 + orbitDirection e.isFrame u c.blowDown g = 0) :
    ⟪spinorField e (contMDiff_spinorSMul (he := e.isFrame) (u := u) hn (contMDiff_const
      (c := Complex.I)) hc.1.2), v⟫ =
        -(c.radius * ∫ y, g y * ‖c.spinor y‖ ^ 2 ∂frameVolume e.toFun) := by
  rw [← integral_const_mul, ← integral_neg]
  refine (inner_tripleField (e := e) ⟨contMDiff_const, contMDiff_const,
    contMDiff_spinorSMul hn contMDiff_const hc.1.2⟩ v).trans
      (integral_congr_ae (ae_of_all _ fun y => ?_))
  have h1 : (extendedSection.symm ⇑v).2.2 y + g y • spinorSMul (direction e.isFrame u y)
    Complex.I (c.radius • c.spinor y) = 0 := congrFun (congrArg Prod.snd h) y
  have h2 := (inner_spinorSMul (SeibergWitten.direction_sq_add_sq_add_sq e.isFrame u (hu0 y))
    Complex.norm_I (c.spinor y) (c.spinor y)).trans (real_inner_self_eq_norm_sq _)
  have h3 : ⟪spinorSMul (direction e.isFrame u y) Complex.I (c.spinor y),
      (extendedSection.symm ⇑v).2.2 y⟫ = -(c.radius * (g y * ‖c.spinor y‖ ^ 2)) := by
    rw [eq_neg_of_add_eq_zero_left h1, SeibergWitten.spinorSMul_smul, inner_neg_right,
      real_inner_smul_right, real_inner_smul_right, h2]
    ring
  exact h3

variable {hT} [ConnectedSpace Y] {x y : MonopoleFloer.Field Y} (hq : IsTame e.isFrame u q)
  {δ : EReal → BlownUp Y}

/-- **Decaying solutions** along a path of the flow are zero if the variations below them satisfy
conditions that are injective modulo gauge. -/
theorem IsConvergingPoints.eq_zero_of_solvesPath (h : IsConvergingPoints hT hq.isSmoothMap δ)
    (hγ : IsSmoothTangentPath (coordinates fun t : ℝ => δ t))
    (hflow : ∀ t : ℝ, tangentTimeDeriv (coordinates fun t : ℝ => δ t) t =
      -blownGradient e.isFrame u q (δ t)) (hx : IsMonopole e.isFrame u q x)
    (hy : IsMonopole e.isFrame u q y)
    (hz : IsFlowLine e.isFrame u q x y fun t : ℝ => (δ t).blowDown) (z : I) {r : ℝ} (hr : 0 < r)
    {v : ℝ → FrameFields e.isFrame SpinorPair}
    (hv : v ∈ InstantonKnot.weightedPaths hT (-r) r)
    (hs : SolvesPath (freeOperator hn) (fun t : ℝ => mixedTerm hn hq.isSmoothMap
      (h.isConfiguration t) (h.radius_ne_zero t) z) 0 v) {W : Type*} [AddCommGroup W] [Module ℝ W]
    {Λ : FrameFields e.isFrame SpinorPair →ₗ[ℝ] W} {t₀ : ℝ}
    (hΛ : ∀ (w : FrameFields e.isFrame SpinorPair) (g : Y → ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g →
      (extendedSection.symm ⇑w).2 = orbitDirection e.isFrame u (δ t₀).blowDown g → Λ w = 0)
    (hker : ∀ w, DecaysBetween e.isFrame u x y w →
      pairFlow e.isFrame u q (fun t : ℝ => (δ t).blowDown) w = 0 →
        ∀ b : FrameFields e.isFrame SpinorPair, (extendedSection.symm ⇑b).2 = w t₀ → Λ b = 0 →
          ∃ g : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g ∧
            ∀ t : ℝ, w t = orbitDirection e.isFrame u (δ t).blowDown g)
    (h0 : Λ (stretch e (spinorField e (h.isConfiguration t₀).1.2) (1 - z + z * (δ t₀).radius)
      (v t₀)) = 0) : v = 0 := by
  have hz0 (t : ℝ) : 0 < 1 - (z : ℝ) + z * (δ t).radius :=
    (lt_min one_pos ((h.isConfiguration t).2.1.lt_of_ne' (h.radius_ne_zero t))).trans_le
      (min_one_le_add_mul z _)
  have hρ : IsConverging fun a => 1 - (z : ℝ) + z * (δ a).radius :=
    (IsConverging.const (1 - (z : ℝ))).add (h.radius.map ((z : ℝ) • .id ℝ ℝ))
  let R : convergingTerms hT := ⟨_, stretch_mem_convergingTerms hu hu0
    (isConvergingFamily_spinorField hu hu0 h.isConfiguration h.pairs) hρ⟩
  set w : ℝ → FrameFields e.isFrame SpinorPair := fun t =>
    stretch e (spinorField e (h.isConfiguration t).1.2) (1 - z + z * (δ t).radius) (v t) with hw
  have hwr : w ∈ InstantonKnot.weightedPaths hT (-r) r := (isOrderZero_termExtension R).apply_mem hv
  have hws := solvesPath_stretch hu hu0 hT hq.isSmoothMap hγ (fun t => h.isConfiguration t)
    (fun t => h.radius_ne_zero t) hflow (fun t => (hz0 t).ne') hs
  obtain ⟨F, hF, hFd, hFw, hFf⟩ := exists_decaysBetween_of_solvesPath hu hu0 hq hx hy hz hr hwr hws
  have hsec (t : ℝ) := isSmoothField_blowDown (h.isConfiguration t).1
  have hFt (t : ℝ) := FarTopology.InstantonClosed.contMDiff_slice hF t
  simp only [FrameFields.coe_smul, map_smul, symm_orbitTerm] at hFf
  obtain ⟨g, hg, hwg⟩ := hker _ hFw (hFf.trans (funext fun t => by simp)) (w t₀ + tripleField e
    (w := (0, orbitDirection e.isFrame u (δ t₀).blowDown (F t₀)))
      ⟨contMDiff_const, isSmoothField_orbitDirection (hFt t₀) hn (hsec t₀)⟩) (by
        rw [FrameFields.coe_add, map_add]
        exact congrArg (_ + Prod.snd ·) (extendedSection.symm_apply_apply _)) (by
          rw [map_add, hw, h0, zero_add]
          exact hΛ _ _ (hFt t₀) (congrArg Prod.snd (extendedSection.symm_apply_apply _)))
  have h1 (t : ℝ) : (extendedSection.symm ⇑(w t)).2 +
      orbitDirection e.isFrame u (δ t).blowDown (F t + (-1 : ℝ) • g) = 0 := by
    rw [orbitDirection_add_smul (hFt t) hg, ← add_assoc, hwg t]
    simp
  have hw0 : w = 0 := hz.eq_zero_of_add_orbitDirection_eq_zero hu hu0 hq hx hy hr hwr hws
    (F := fun t => F t + (-1 : ℝ) • g)
    (hF.add (((contMDiff_const (c := (-1 : ℝ))).mul hg).comp contMDiff_snd))
    (fun t y => (hFd t y).add_const _) h1 fun t => ?_
  · exact funext fun t => eq_zero_of_stretch_eq_zero (h.isConfiguration t) (hz0 t).ne'
      (congrFun hw0 t)
  set G := F t + (-1 : ℝ) • g
  set κ := ⟪spinorField e (contMDiff_spinorSMul (he := e.isFrame) (u := u) hn (contMDiff_const
    (c := Complex.I)) (h.isConfiguration t).1.2), v t⟫
  have h2 : (1 - (z : ℝ) + z * (δ t).radius) * κ =
      -((δ t).radius * ∫ y, G y * ‖(δ t).spinor y‖ ^ 2 ∂frameVolume e.toFun) :=
    (inner_stretch (h.isConfiguration t).1.2 _ (fun y => by
      rw [real_inner_comm, inner_spinorSMul_I]) _ _).symm.trans
        (inner_eq_of_add_orbitDirection_eq_zero (hn := hn) hu0 (h.isConfiguration t) (h1 t))
  rw [FrameFields.coe_smul, map_smul, symm_orbitTerm]
  have h3 : ∫ y, G y * (-(z : ℝ) • κ • ((fun y => ‖(δ t).spinor y‖ ^ 2, 0) : Extended Y)).1 y
      ∂frameVolume e.toFun = -(z * κ * ∫ y, G y * ‖(δ t).spinor y‖ ^ 2 ∂frameVolume e.toFun) := by
    rw [← integral_const_mul, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp
    ring
  rw [h3, ← mul_nonneg_iff_of_pos_left (hz0 t)]
  refine le_of_le_of_eq (mul_nonneg (mul_nonneg z.2.1 (h.isConfiguration t).2.1) (sq_nonneg
    (∫ y, G y * ‖(δ t).spinor y‖ ^ 2 ∂frameVolume e.toFun))) ?_
  linear_combination (z * ∫ y, G y * ‖(δ t).spinor y‖ ^ 2 ∂frameVolume e.toFun) * h2

end FurtherProofs.MonopoleKnot
