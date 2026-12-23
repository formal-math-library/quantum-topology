/-
The operators along a trajectory of the blow-up.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.ConvergingFamily

/-!
# The operators along a trajectory

A trajectory of the blow-up between irreducible critical points, together with its ends, is a family
of points on `[-∞, ∞]` which converges in every order.  So the terms of order zero in the operators
of these points converge too, and with them those in the deformed operators, which orient the
trajectory.

## Main definition

* `FurtherProofs.MonopoleKnot.IsConvergingPoints hT hq δ`: converging families of points.

## Main results

* `FurtherProofs.MonopoleKnot.isConvergingPoints_of_isTrajectory`: trajectories with their ends.
* `FurtherProofs.MonopoleKnot.IsConvergingPoints.pointTerm_mem`: the operators of converging
  points.
* `FurtherProofs.MonopoleKnot.exists_isConvergingTerm_deformedHessian`: the deformed operators
  along a trajectory.
-/

open Set Module Filter Topology UniformSpace MeasureTheory Manifold
open FarTopology.InstantonClosed.Cylinder
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff BoundedContinuousFunction RealInnerProductSpace Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open InstantonKnot MonopoleFloer
open FarTopology.InstantonClosed (FrameFields jetNorm jetNorm_nonneg exists_jetNorm_bilin_le)
open InstantonFloer.Closed (OrientedFrame)
open SeibergWitten (direction imQ)

section Closed

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  [T2Space Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)}
  {f g : EReal → FrameFields e.isFrame SpinorPair} {r l : EReal → ℝ}
  (hf : IsConvergingFamily hT f) (hg : IsConvergingFamily hT g) (hr : IsConverging r)
  (hl : IsConverging l)

include hu hu0 hf hr

/-- Stretchings along converging families. -/
theorem stretch_mem_convergingTerms :
    (fun a => stretch e (f a) (r a)) ∈ convergingTerms hT := by
  have h1 := const_mem_convergingTerms (fieldMul_mem_adjointableTerms
    (isJetScale_freeOperator hu hu0 hn hT) (contMDiff_const (c := sectionSpinor)))
  exact add_mem (add_mem (one_mem _) (smul_mem_convergingTerms (hr.sub (.const 1)) h1))
    (smul_mem_convergingTerms ((IsConverging.const 1).sub hr) (smulRight_mem_convergingTerms hf hf))

include hg hl in
/-- Derivatives of stretchings along converging families. -/
theorem stretchDeriv_mem_convergingTerms :
    (fun a => stretchDeriv e (f a) (g a) (r a) (l a)) ∈ convergingTerms hT := by
  have h1 := const_mem_convergingTerms (fieldMul_mem_adjointableTerms
    (isJetScale_freeOperator hu hu0 hn hT) (contMDiff_const (c := sectionSpinor)))
  exact add_mem (smul_mem_convergingTerms hl (sub_mem h1 (smulRight_mem_convergingTerms hf hf)))
    (smul_mem_convergingTerms ((IsConverging.const 1).sub hr)
      (add_mem (smulRight_mem_convergingTerms hf hg) (smulRight_mem_convergingTerms hg hf)))

/-- Commutators of stretchings along converging families. -/
theorem stretch_mul_sub_mem_convergingTerms : (fun a => stretch e (f a) (r a) * freeOperator hn -
    freeOperator hn * stretch e (f a) (r a)) ∈ convergingTerms hT := by
  have h1 := const_mem_convergingTerms
    (sectionSpinor_mul_sub_mem_adjointableTerms (e := e) hu hu0 hn hT)
  have h2 := hf.map fun n => ⟨n + 1, hT.isScaleBounded_self n⟩
  simp only [stretch_mul_sub hT.isSymmetric]
  exact add_mem (smul_mem_convergingTerms (hr.sub (.const 1)) h1)
    (smul_mem_convergingTerms ((IsConverging.const 1).sub hr)
      (sub_mem (smulRight_mem_convergingTerms h2 hf) (smulRight_mem_convergingTerms hf h2)))

omit hu hu0 hf hr

variable [ConnectedSpace Y] in
/-- Products of converging families. -/
theorem IsConvergingFamily.bilin (h : IsJetScale hT) (hf : IsConvergingFamily hT f)
    (hg : IsConvergingFamily hT g) (β : SpinorPair →L[ℝ] SpinorPair →L[ℝ] SpinorPair) :
    IsConvergingFamily hT fun a => FrameFields.mk e.isFrame (fun y => β (f a y) (g a y))
      (contMDiff_bilin β (f a).contMDiff (g a).contMDiff) := by
  let B : FrameFields e.isFrame SpinorPair →ₗ[ℝ] FrameFields e.isFrame SpinorPair →ₗ[ℝ]
      FrameFields e.isFrame SpinorPair := LinearMap.mk₂ ℝ
    (fun w v => .mk e.isFrame (fun y => β (w y) (v y)) (contMDiff_bilin β w.contMDiff v.contMDiff))
    (fun w w' v => FrameFields.ext' (funext fun y => by simp))
    (fun c w v => FrameFields.ext' (funext fun y => by simp))
    (fun w v v' => FrameFields.ext' (funext fun y => by simp))
    (fun c w v => FrameFields.ext' (funext fun y => by simp))
  refine hf.bilinear (B := B) hg fun n hn2 => ?_
  obtain ⟨C, hC0, hC⟩ := exists_jetNorm_bilin_le e.isFrame
    finrank_euclideanSpace_fin β n hn2
  obtain ⟨N, hN⟩ := h.exists_norm_embed_le n
  obtain ⟨R, hR⟩ := h.exists_jetNorm_le n
  have h0 : ∀ w : FrameFields e.isFrame SpinorPair,
    0 ≤ jetNorm e.toFun n ⇑w := fun w => jetNorm_nonneg _ _
  have h1 : ∀ w : FrameFields e.isFrame SpinorPair,
      jetNorm e.toFun n ⇑w ≤ |R| * ‖(hT.shiftEquiv ^ n) w‖ := fun w => by
    rw [← hT.norm_embed]
    exact (hR w).trans (mul_le_mul_of_nonneg_right (le_abs_self R) (norm_nonneg _))
  refine ⟨|N| * (C * (|R| * |R|)), fun w v => ?_⟩
  rw [← hT.norm_embed]
  refine ((hN _).trans (mul_le_mul (le_abs_self N) (hC _ w.contMDiff _ v.contMDiff) (h0 _)
    (abs_nonneg N))).trans ?_
  rw [mul_assoc, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((mul_le_mul (h1 w) (h1 v) (h0 v)
    (by positivity)).trans_eq (by ring)) hC0) (abs_nonneg N)

include hu hu0 in
/-- The spinors of points whose pairs converge. -/
theorem isConvergingFamily_spinorField {δ : EReal → BlownUp Y}
    (hδ : ∀ a, IsConfiguration e.toFun (δ a))
    (hp : IsConvergingFamily hT fun a => pairSection e.isFrame (hδ a).1) :
    IsConvergingFamily hT fun a => spinorField e (hδ a).1.2 := by
  obtain ⟨_, h1, -⟩ := fieldMul_mem_adjointableTerms (isJetScale_freeOperator hu hu0 hn hT)
    (contMDiff_const (c := sectionSpinor))
  convert hp.map fun n => ⟨n, (h1 n).1⟩ using 2 with a
  have h0 : imQ (0 : Fin 3 → ℝ) = 0 := by simpa using SeibergWitten.imQ_smul 0 0
  refine FrameFields.ext' (funext fun y => ?_)
  simp only [fieldMul_apply, pairSection, spinorField, tripleField, FrameFields.coe_mk,
    extendedSection_apply, sectionSpinor_apply]
  simp [h0]

section Configurations

variable {δ : EReal → BlownUp Y} (hδ : ∀ a, IsConfiguration e.toFun (δ a))
  (hp : IsConvergingFamily hT fun a => pairSection e.isFrame (hδ a).1)
  (hρ : IsConverging fun a => (δ a).radius)

include hu hu0 hp

include hρ in
/-- The pairs below the points. -/
theorem isConvergingFamily_blowDown :
    IsConvergingFamily hT fun a => pairSection e.isFrame (x := (δ a).blowDown)
      ⟨(hδ a).1.1, ((δ a).radius • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp (hδ a).1.2⟩ := by
  have h0 : imQ (0 : Fin 3 → ℝ) = 0 := by simpa using SeibergWitten.imQ_smul 0 0
  convert hp.add ((isConvergingFamily_spinorField hu hu0 hδ hp).smul
    (hρ.sub (.const 1))) using 2 with a
  refine FrameFields.ext' (funext fun y => ?_)
  rw [FrameFields.coe_add, Pi.add_apply, FrameFields.coe_smul, Pi.smul_apply]
  simp only [pairSection, spinorField, tripleField, FrameFields.coe_mk, extendedSection_apply,
    BlownUp.blowDown]
  refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)
  · simp [h0]
  · simp
    module

variable [ConnectedSpace Y]

/-- The squares of the norms of the spinors. -/
theorem isConvergingFamily_norm_sq :
    IsConvergingFamily hT fun a => tripleField e (w := (fun y => ‖(δ a).spinor y‖ ^ 2, 0))
      ⟨(contDiff_norm_sq ℝ).contMDiff.comp (hδ a).1.2, contMDiff_const, contMDiff_const⟩ := by
  let σ : SpinorPair →L[ℝ] ℍ[ℝ] := ContinuousLinearMap.snd ℝ ℍ[ℝ] ℍ[ℝ] ∘L
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ] : SpinorPair →L[ℝ] ℍ[ℝ] × ℍ[ℝ])
  let κ : ℝ →L[ℝ] SpinorPair :=
    ContinuousLinearMap.toSpanSingleton ℝ (WithLp.toLp 2 ((-1 : ℍ[ℝ]), (0 : ℍ[ℝ])))
  have hf := isConvergingFamily_spinorField hu hu0 hδ hp
  convert IsConvergingFamily.bilin (isJetScale_freeOperator hu hu0 hn hT) hf hf
    (ContinuousLinearMap.compL ℝ SpinorPair ℝ SpinorPair κ ∘L (innerSL ℝ).bilinearComp σ σ)
    using 2 with a
  refine FrameFields.ext' (funext fun y => ?_)
  have h0 : imQ (0 : Fin 3 → ℝ) = 0 := by simpa using SeibergWitten.imQ_smul 0 0
  simp only [spinorField, tripleField, FrameFields.coe_mk, extendedSection_apply]
  refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_)
  · simp [σ, κ, h0, ← Quaternion.coe_mul_eq_smul]
  · simp [σ, κ]

/-- The terms of rank one in the operators. -/
theorem orbitTerm_mem_convergingTerms : (fun a => orbitTerm hn (hδ a)) ∈ convergingTerms hT := by
  obtain ⟨J, ⟨_, hJ, -⟩, -, -, hI⟩ := exists_extendedI_eq hu hu0 hn hT
  refine smulRight_mem_convergingTerms ?_ (isConvergingFamily_norm_sq hu hu0 hδ hp)
  convert (isConvergingFamily_spinorField hu hu0 hδ hp).map fun n => ⟨n, (hJ n).1⟩ using 2 with a
  refine FrameFields.ext' ((congrArg extendedSection ?_).trans
    (hI (0, 0, (δ a).spinor) (spinorField e (hδ a).1.2) rfl))
  refine Prod.ext (by ext; simp [extendedI]) (Prod.ext ?_ rfl)
  ext y k
  fin_cases k <;> simp [extendedI]

include hρ in
/-- The extended Hessians at the pairs below the points. -/
theorem pairTerm_mem_convergingTerms (hq : IsTame e.isFrame u q) :
    (fun a => pairTerm hn hq.isSmoothMap (pairSection e.isFrame (x := (δ a).blowDown)
      ⟨(hδ a).1.1, ((δ a).radius • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp (hδ a).1.2⟩)) ∈
        convergingTerms hT :=
  comp_mem_convergingTerms (isSmoothTerm_pairTerm hu hu0 hn hq hT)
    (isConvergingFamily_blowDown hu hu0 hδ hp hρ)

end Configurations

omit [T2Space Y] in
variable (hT) in
/-- The points `δ a` of the blow-up for `a` in `[-∞, ∞]` lie off the boundary and converge in every
order at both ends, as do the values of the vector field. -/
structure IsConvergingPoints (hq : IsSmoothMap q) (δ : EReal → BlownUp Y) : Prop where
  isConfiguration (a : EReal) : IsConfiguration e.toFun (δ a)
  radius_ne_zero (a : EReal) : (δ a).radius ≠ 0
  exists_le_radius : ∃ m > 0, ∀ t : ℝ, m ≤ (δ t).radius
  pairs : IsConvergingFamily hT fun a => pairSection e.isFrame (isConfiguration a).1
  radius : IsConverging fun a => (δ a).radius
  velocity : IsConvergingFamily hT fun a =>
    spinorField e (contMDiff_blownGradient hn hq (isConfiguration a) (radius_ne_zero a))
  slope : IsConverging fun a => (blownGradient e.isFrame u q (δ a)).2.1

omit [T2Space Y] in
/-- A single point is a converging family. -/
theorem isConvergingPoints_const {c : BlownUp Y} (hq : IsSmoothMap q)
    (hc : IsConfiguration e.toFun c) (hr : c.radius ≠ 0) : IsConvergingPoints hT hq fun _ => c :=
  ⟨fun _ => hc, fun _ => hr, ⟨c.radius, hc.2.1.lt_of_ne' hr, fun _ => le_rfl⟩, fun _ => .const _,
    .const _, fun _ => .const _, .const _⟩

namespace IsConvergingPoints

variable {δ : EReal → BlownUp Y} [ConnectedSpace Y]

include hu hu0

/-- **The operators of points that converge at both ends.** -/
theorem pointTerm_mem (hq : IsTame e.isFrame u q) (h : IsConvergingPoints hT hq.isSmoothMap δ) :
    (fun a => pointTerm hn hq.isSmoothMap (h.isConfiguration a) (h.radius_ne_zero a)) ∈
      convergingTerms hT := by
  have hf := isConvergingFamily_spinorField hu hu0 h.isConfiguration h.pairs
  obtain ⟨m, hm, hle⟩ := h.exists_le_radius
  have hi := stretch_mem_convergingTerms hu hu0 hf (h.radius.inv hm hle)
  simp only [pointTerm, mul_add_eq_of_mul_eq_one (stretch_inv_mul_stretch (h.isConfiguration _)
    (h.radius_ne_zero _))]
  refine add_mem (mul_mem hi (stretch_mul_sub_mem_convergingTerms hu hu0 hf h.radius)) (mul_mem hi
    (add_mem (mul_mem ?_ (stretch_mem_convergingTerms hu hu0 hf h.radius))
      (sub_mem (orbitTerm_mem_convergingTerms hu hu0 h.isConfiguration h.pairs)
        (stretchDeriv_mem_convergingTerms hu hu0 hf h.velocity h.radius h.slope))))
  convert pairTerm_mem_convergingTerms hu hu0 h.isConfiguration h.pairs h.radius hq
    using 2 with a
  have h1 := freeOperator_sub_pairTerm (he := e.isFrame) hn hq.isSmoothMap (x := (δ a).blowDown)
    ⟨(h.isConfiguration a).1.1, ((δ a).radius • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp
      (h.isConfiguration a).1.2⟩
  rw [← neg_inj, neg_neg, neg_sub] at h1
  rw [← h1, sub_add_cancel]

end IsConvergingPoints

section Line

variable {γ : ℝ → BlownUp Y}

omit [T2Space Y] in
/-- The velocity of the spinors along a path of the flow. -/
theorem hasDerivAt_spinorField (hq : IsSmoothMap q) (hγ : IsSmoothTangentPath (coordinates γ))
    (hc : ∀ t, IsConfiguration e.toFun (γ t)) (hr : ∀ t, (γ t).radius ≠ 0)
    (hflow : ∀ t, tangentTimeDeriv (coordinates γ) t = -blownGradient e.isFrame u q (γ t))
    (h : IsJetScale hT) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s => hT.embed n (spinorField e (hc s).1.2))
      (hT.embed n (-spinorField e (contMDiff_blownGradient hn hq (hc t) (hr t)))) t := by
  refine h.hasDerivAt_embed
    (isSmoothFamily_extendedSection_iff.2 ⟨contMDiff_const, contMDiff_const, hγ.1.2⟩)
      (fun y => ?_) n
  have h2 := (hasDerivAt_timeDeriv hγ.1 t y).2
  rw [timeDeriv_one] at h2
  have h3 := congrFun (congrArg (fun v : Tangent Y => v.2.2) (hflow t)) y
  have h4 := (extendedValue : ℝ × (Fin 3 → ℝ) × ℍ[ℝ] →L[ℝ] SpinorPair).hasFDerivAt
    (x := (0, 0, (γ t).spinor y))
  refine (h4.comp_hasDerivAt t ((hasDerivAt_const t (0 : ℝ)).prodMk
    ((hasDerivAt_const t (0 : Fin 3 → ℝ)).prodMk (h2.congr_deriv h3)))).congr_deriv ?_
  show extendedValue (0, 0, -(blownGradient e.isFrame u q (γ t)).2.2 y) =
    -extendedValue (0, 0, (blownGradient e.isFrame u q (γ t)).2.2 y)
  rw [← map_neg]
  simp

omit [T2Space Y] [CompactSpace Y] in
/-- The velocity of the radius along a path of the flow. -/
theorem hasDerivAt_radius (hγ : IsSmoothTangentPath (coordinates γ))
    (hflow : ∀ t, tangentTimeDeriv (coordinates γ) t = -blownGradient e.isFrame u q (γ t)) (t : ℝ) :
    HasDerivAt (fun s => (γ s).radius) (-(blownGradient e.isFrame u q (γ t)).2.1) t :=
  (hγ.2.differentiable (by simp) t).hasDerivAt.congr_deriv
    (congrArg (fun v : Tangent Y => v.2.1) (hflow t))

variable [ConnectedSpace Y]

/-- **Trajectories between irreducible critical points** with their ends. -/
theorem isConvergingPoints_of_isTrajectory (hu : ContMDiff (𝓡 3)
      ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)))
    (hu0 : ∀ x, u x ≠ 0) (hq : IsTame e.isFrame u q) {a b : CriticalClass e.isFrame u q}
    (hγ : IsTrajectory e.isFrame u q a b γ) {c c' : BlownUp Y}
    (hc : IsCriticalPoint e.isFrame u q c) (hc' : IsCriticalPoint e.isFrame u q c')
    (hr : c.radius ≠ 0) (hr' : c'.radius ≠ 0) (h₀ : TendsToPoint e.toFun atBot γ c)
    (h₁ : TendsToPoint e.toFun atTop γ c') :
    IsConvergingPoints hT hq.isSmoothMap fun a => EReal.rec c γ c' a := by
  obtain ⟨hp, hb, m, hm, hle⟩ :=
    isConvergingPath_of_isTrajectory hu hu0 hq hT hγ hc hc' hr hr' h₀ h₁
  let δ : EReal → BlownUp Y := fun a => EReal.rec c γ c' a
  have hδ : ∀ a, IsConfiguration e.toFun (δ a) := fun a => EReal.rec hc.1 hγ.2.1 hc'.1 a
  have hδr : ∀ a, (δ a).radius ≠ 0 := fun a =>
    EReal.rec hr (fun t => (hm.trans_le (hle t)).ne') hr' a
  have hp' : IsConvergingFamily hT fun a => pairSection e.isFrame (hδ a).1 := fun n =>
    ⟨hp.isBddFieldPath n, hp.tendsto_atBot n, hp.tendsto_atTop n⟩
  have hρ : IsConverging fun a => (δ a).radius := ⟨hb, h₀.2.1, h₁.2.1⟩
  have hX : IsConvergingFamily hT fun a =>
      spinorField e (contMDiff_blownGradient hn hq.isSmoothMap (hδ a) (hδr a)) := fun n => by
    have h0 : ∀ a, blownGradient e.isFrame u q (δ a) = 0 → hT.embed n
        (-spinorField e (contMDiff_blownGradient hn hq.isSmoothMap (hδ a) (hδr a))) = 0 :=
      fun a ha => by
        rw [show spinorField e _ = 0 from FrameFields.ext' ((congrArg (fun v : Tangent Y =>
          extendedSection (0, 0, v.2.2)) ha).trans (map_zero extendedSection)), neg_zero, map_zero]
    simpa using ((isConvergingFamily_spinorField hu hu0 hδ hp' n).deriv
      (f' := fun a => hT.embed n
        (-spinorField e (contMDiff_blownGradient hn hq.isSmoothMap (hδ a) (hδr a))))
      (hasDerivAt_spinorField hq.isSmoothMap hγ.1 hγ.2.1 (fun t => hδr t) hγ.2.2.1
        (isJetScale_freeOperator hu hu0 hn hT) n) (h0 ⊥ hc.2) (h0 ⊤ hc'.2)).map
          (-ContinuousLinearMap.id ℝ _)
  refine ⟨hδ, hδr, ⟨m, hm, hle⟩, hp', hρ, hX, ?_⟩
  simpa using (hρ.deriv (f' := fun a => -(blownGradient e.isFrame u q (δ a)).2.1)
    (hasDerivAt_radius hγ.1 hγ.2.2.1) ((congrArg (fun v : Tangent Y => -v.2.1) hc.2).trans neg_zero)
      ((congrArg (fun v : Tangent Y => -v.2.1) hc'.2).trans neg_zero)).map
        (-ContinuousLinearMap.id ℝ ℝ)

end Line

end Closed

section Trajectories

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)}
  (hT : SolvableOperator (freeOperator (he := he) hn)) {a b : CriticalClass he u q}
  {γ : ℝ → BlownUp Y} (hγ : IsTrajectory he u q a b γ) {c c' : BlownUp Y}
  (hc : IsCriticalPoint he u q c) (hc' : IsCriticalPoint he u q c') (hr : c.radius ≠ 0)
  (hr' : c'.radius ≠ 0) (h₀ : TendsToPoint e atBot γ c) (h₁ : TendsToPoint e atTop γ c')

include hu hu0 hq hγ hc hc' hr hr' h₀ h₁

/-- **The deformed operators along a trajectory** between irreducible critical points are `-T` plus
a converging term. -/
theorem exists_isConvergingTerm_deformedHessian {s : ℝ → ℝ} {s₀ s₁ : ℝ}
    (hs : ∀ j, IsBddSmooth j s) (hs₀ : Tendsto s atBot (𝓝 s₀)) (hs₁ : Tendsto s atTop (𝓝 s₁)) :
    ∃ (K₀ K₁ K₀' K₁' : End ℝ (FrameFields he SpinorPair))
      (K K' : ℝ → End ℝ (FrameFields he SpinorPair)), IsConvergingTerm hT K₀ K₁ K₀' K₁' K K' ∧
      ∀ v : FrameFields he SpinorPair,
        (∀ t, extendedSection (deformedHessian he u q (s t) (γ t) (extendedSection.symm ⇑v)) =
          ⇑(K t v - freeOperator hn v)) ∧
        extendedSection (deformedHessian he u q s₀ c (extendedSection.symm ⇑v)) =
          ⇑(K₀ v - freeOperator hn v) ∧
        extendedSection (deformedHessian he u q s₁ c' (extendedSection.symm ⇑v)) =
          ⇑(K₁ v - freeOperator hn v) := by
  obtain ⟨o, e, rfl⟩ := PropertyP.exists_orientedFrame he
  have h := isConvergingPoints_of_isTrajectory (hT := hT) hu hu0 hq hγ hc hc' hr hr' h₀ h₁
  have hB := h.pointTerm_mem hu hu0 hq
  obtain ⟨J, hJ, hJJ, hJT, hI⟩ := exists_extendedI_eq hu hu0 hn hT
  let s' : EReal → ℝ := fun a => EReal.rec s₀ s s₁ a
  have hs' : IsConverging s' := ⟨hs, hs₀, hs₁⟩
  have hJ' := const_mem_convergingTerms hJ
  obtain ⟨K', hK⟩ := add_mem hB (smul_mem_convergingTerms hs' (sub_mem hJ'
    ((convergingTerms hT).smul_mem (sub_mem (add_mem hB (mul_mem (mul_mem hJ' hB) hJ'))
      (mul_mem (const_mem_convergingTerms hJT) hJ')) (1 / 2 : ℝ))))
  have key := fun a => extendedSection_deformedHessian hn (fun _ _ =>
    extendedSection_extendedHessian hn hq.isSmoothMap (h.isConfiguration a) (h.radius_ne_zero a))
      hI hJJ (s' a)
  exact ⟨_, _, _, _, _, _, hK, fun v => ⟨fun t => key t v, key ⊥ v, key ⊤ v⟩⟩

end Trajectories

end FurtherProofs.MonopoleKnot
