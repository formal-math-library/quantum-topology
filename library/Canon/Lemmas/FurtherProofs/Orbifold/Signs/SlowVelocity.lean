/-
Framings of the linearised equation along a trajectory over an orbifold, on slow paths.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.PositiveBorders
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SlowBorders
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SwitchedHessians
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.TrajectoryOperators
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.ConstantSign
import Canon.Lemmas.FurtherProofs.Orbifold.WeightedSigns.EndSigns
import Canon.Lemmas.FurtherProofs.SingularSigns.PairLineForms
import Canon.Lemmas.FurtherProofs.SingularSigns.PathPairs

/-!
# Velocity framings on slow paths

The linearised equation along a trajectory of index one over a closed three-orbifold has framings on
slow paths by one equation which is positive on the velocity.  With a small weight they have the
sign of the linearised equation over the cylinder.

## Main result

* `FurtherProofs.Orbifold.SlowOperators.isPositiveFraming`: **framings which are positive on the
  velocity**.
-/

open scoped Manifold ContDiff Topology Quaternion BoundedContinuousFunction
open Set Filter Manifold MeasureTheory Module UniformSpace
open FarTopology.Excision (IsPositiveFraming)
open SingularInstanton (Border)
open SpectralFlow (SolvableOperator)

noncomputable section

namespace FurtherProofs.Orbifold

set_option maxSynthPendingDepth 3

open InstantonKnot
  (BorderFunction ImaginaryForm IsSlidingTerm IsSlowSpace OrientsMoving WeakSpaces corner diagonal
  hasRates_weightExponent hessianMap_hessianMap imaginaryPart inner_pairSymbol pairSymbol pathForm
  pathVelocity tendsto_coe_add_atBot tendsto_coe_add_atTop tendsto_diagonal weightedPaths
  weightedPaths_mono)
open SliceDatum (endLines)

section Decaying

variable {X : Type*} [AddCommGroup X] [Module ℝ X] {U : Submodule ℝ X}

/-- **Slow paths which decay** at both ends. -/
private theorem exists_isPathSpace {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {T : End ℝ S} {hT : SolvableOperator T} {Φ : U →ₗ[ℝ] ℝ → S} (h : IsSlowSpace hT Φ 0) :
    ∃ (U₁ : Submodule ℝ X) (hU : U₁ ≤ U), IsPathSpace hT (Φ ∘ₗ Submodule.inclusion hU)
      (fun (i : Ioi (0 : ℝ)) (_ : Unit) => -(i : ℝ)) fun i _ => (i : ℝ) := by
  have hd : Antitone fun r : Ioi (0 : ℝ) => (weightedPaths hT (-r) r).comap Φ := fun r s hrs =>
    Submodule.comap_mono (weightedPaths_mono (neg_le_neg hrs) hrs)
  refine ⟨(⨆ r : Ioi (0 : ℝ), (weightedPaths hT (-r) r).comap Φ).map U.subtype,
    Submodule.map_subtype_le _ _, h.injective.comp (Submodule.inclusion_injective _),
    fun p => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨_, u, hu, rfl⟩, rfl⟩
    obtain ⟨r, hr⟩ := (Submodule.mem_iSup_of_directed _ hd.directed_le).1 hu
    exact ⟨r, fun _ => hr⟩
  · rintro ⟨r, hr⟩
    obtain ⟨u, rfl⟩ := (h.mem_range_iff p).2 ⟨r, fun j =>
      weightedPaths_mono ((neg_lt_zero.2 r.2).trans j.2).le le_rfl (hr ())⟩
    exact ⟨⟨u, u, (Submodule.mem_iSup_of_directed _ hd.directed_le).2 ⟨r, hr ()⟩, rfl⟩, rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [OrbifoldSpace I N] [T2Space N] [CompactSpace N]
  [MeasurableSpace N] [BorelSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T}
  {Φ : U →ₗ[ℝ] ℝ → SmoothSection F.imaginaryPairs} {h0 : F.forms.IsSmooth 0}
  {hT : SolvableOperator (-F.hessian h0)}

/-- The path of a form over the cylinder which is a decaying path of pairs. -/
private theorem sliceEquiv_of_incl_eq
    (h : IsPathSpace hT Φ (fun (i : Ioi (0 : ℝ)) (_ : Unit) => -(i : ℝ)) fun i _ => (i : ℝ))
    {j : F.cylinder.imaginaryForms.jets} {u : U} (hu : h.formSpaces.incl j = h.formSpaces.value u) :
    F.imaginaryPairs.sliceEquiv (F.imaginaryPairs.cylinder.jetValue (F.toPairJets j)) =ᵐ[volume]
      fun t => (Φ u t : Completion (SmoothSection F.imaginaryPairs)) := by
  have h1 : F.imaginaryPairs.cylinder.jetValue (F.toPairJets j) =
      (h.weakSpaces (φ := 0) contDiff_const h.memLp).value u :=
    (WeakSpaces.apply_incl_congr j).symm.trans
      ((congrArg (toPairs T) hu).trans (WeakSpaces.apply_value_congr u))
  exact (EventuallyEq.of_eq (congrArg (fun f => ⇑(F.imaginaryPairs.sliceEquiv f)) h1)).trans
    (((h.isSquareSpace h.memLp).coeFn_sliceEquiv_value contDiff_const u).trans
      (.of_forall fun t => by simp))

end Decaying

variable {N : SliceDatum (𝓡 3)} {v : N.UnitForm}

private theorem one_sub_zero_smul_add {Z : Type*} [AddCommGroup Z] [Module ℝ Z] (x y : Z) :
    (1 - (0 : ℝ)) • x + (0 : ℝ) • y = x := by simp

private theorem sub_zero_smul {Z : Type*} [AddCommGroup Z] [Module ℝ Z] (x y : Z) :
    x - (0 : ℝ) • y = x := by simp

private theorem sub_const_zero_smul {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (c : ℝ →ᵇ Z) (y : Z) : c - .const ℝ ((0 : ℝ) • y) = c :=
  BoundedContinuousFunction.ext fun t => sub_zero_smul (c t) y

private theorem mem_lines_sub_zero_smul {K : N.bundle.cylinder.imaginaryForms.jets →L[ℝ]
    Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume} {β₁ β₀ : N.ZeroTerm}
    (h : K ∈ N.lines (-1) β₁ β₀) :
    K ∈ N.lines (-1) (β₁ - (0 : ℝ) • .id ℝ _) (β₀ - (0 : ℝ) • .id ℝ _) := by
  rwa [sub_zero_smul, sub_zero_smul]

namespace SlowOperators

variable {hv : v.IsSmooth} {X : Type*} [AddCommGroup X] [Module ℝ X] {𝒮 : SlowOperators hv X}
  {A B : {B // N.term.IsCritical B}} {a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- The velocity as a path of square integrable pairs. -/
private theorem sliceEquiv_velocity (ha : N.bundle.IsConnectionPath a)
    {j : N.bundle.cylinder.imaginaryForms.jets} (hj : N.bundle.cylinder.imaginaryForms.IsJet j.1
      fun p => imaginaryPart (pathForm (pathVelocity a) p)) {w : 𝒮.space}
    (hw : ∀ t x, (𝒮.path w t x).1 = WithLp.toLp 2 (0, pathVelocity a t x)) :
    N.bundle.imaginaryPairs.sliceEquiv (N.bundle.imaginaryPairs.cylinder.jetValue
      (N.bundle.toPairJets j)) =ᵐ[volume] fun t => (𝒮.path w t : Completion _) := by
  have h1 := QuaternionBundle.isJet_toPairJets hj
  refine (h1.isSmooth.coeFn_sliceEquiv h1.fst_ae_eq).trans (.of_forall fun t => congrArg _
    (DFunLike.ext _ _ fun x => Subtype.ext ?_))
  exact (imaginaryPair_pathForm (a := pathVelocity a) (p := (t, x))
    ((ha.velocity.isConnection t).2 x)).trans (hw t x).symm

variable (𝒮) in
/-- The linearised equation on slow paths. -/
private theorem pathOperator_top (Y Z : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) :
    𝒮.pathOperator Y Z a ⊤ 0 = 𝒮.operator a fun _ => 0 := by
  simp only [pathOperator, add_zero, EReal.coe_add_top]
  rfl

variable {l : Ultrafilter ℝ} (hl : (l : Filter ℝ) ≤ 𝓝[>] 0) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
  {ς : ℝ → N.EndLabel → N.EndLabel → BorderFunction N.bundle.cylinder.imaginaryForms.jets
    (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)} (hN : N.term.IsRegular)
  (ha : N.term.IsTrajectory A.1 B.1 a)

include hN ha

variable (𝒮) in
/-- **The linearised equation on decaying paths** is the operator over the cylinder. -/
private theorem realises {U₁ : Submodule ℝ X} {hU : U₁ ≤ 𝒮.space}
    (h₁ : IsPathSpace N.solvableOperator (𝒮.path ∘ₗ Submodule.inclusion hU)
      (fun (i : Ioi (0 : ℝ)) (_ : Unit) => -(i : ℝ)) fun i _ => (i : ℝ)) :
    h₁.formSpaces.Realises (𝒮.operator a fun _ => 0) (N.operator (pathForm a)) := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  obtain ⟨_, _, hT⟩ := QuaternionBundle.exists_isDirac_hessian N.bundle.isConnection_zero.1
  obtain ⟨C₀, hC₀⟩ := N.frame.exists_isSobolevPiece_cylinder
  have hC := N.bundle.cylinder.imaginaryForms.isEmbedded hC₀
  have hp := ha.isFlowLine.isConnectionPath
  have hA := SliceDatum.isField_pathForm hE ha
  obtain ⟨b, hb⟩ := N.term.exists_isOrderZero_hessian N.bundle.isConnection_zero hp
    (ha.exists_orderSize_path_le hE) (InstantonKnot.isDirac_neg hT)
  have hD := 𝒮.isPathOperator hp.isConnection fun _ => 0
  rw [SliceDatum.operator_eq hA hC]
  refine h₁.realises_sliceDeriv N.hasSmoothCore hp hb (fun u w h => ?_) A.2.1 B.2.1
    (ha.tendstoUniformly_ends hE).1 (ha.tendstoUniformly_ends hE).2 (hN _ A.2) (hN _ B.2) hA.1
      (fun _ => rfl) (fun _ => rfl) hA.2 hC
  exact hD (Submodule.inclusion hU u) (Submodule.inclusion hU w)
    (by simpa [complexHomotopy] using h)

/-- **The velocity** decays and solves the linearised equation. -/
private theorem exists_velocity {U₁ : Submodule ℝ X} {hU : U₁ ≤ 𝒮.space}
    (h₁ : IsPathSpace N.solvableOperator (𝒮.path ∘ₗ Submodule.inclusion hU)
      (fun (i : Ioi (0 : ℝ)) (_ : Unit) => -(i : ℝ)) fun i _ => (i : ℝ))
    {j : N.bundle.cylinder.imaginaryForms.jets}
    {S : N.bundle.cylinder.imaginaryForms.jets × (Fin 0 → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume × (Fin 1 → ℝ)}
    (hS : N.IsVelocityOperator a j S) {w : 𝒮.space}
    (hw : N.bundle.imaginaryPairs.sliceEquiv (N.bundle.imaginaryPairs.cylinder.jetValue
      (N.bundle.toPairJets j)) =ᵐ[volume] fun t => (𝒮.path w t : Completion _)) :
    ∃ u : U₁, (u : X) = w ∧ h₁.formSpaces.incl j = h₁.formSpaces.value u ∧
      𝒮.operator a (fun _ => 0) w = 0 := by
  have h2 : N.operator (pathForm a) j = h₁.formSpaces.value 0 := by
    rw [map_zero, ← hS.corner_eq]
    exact hS.apply_eq_zero
  obtain ⟨u, hu, hu'⟩ := (realises 𝒮 hN ha h₁).exists_good j 0 h2
  have h3 (u : 𝒮.space) := (IsSlowSpace.isSquareSpace (𝒮.isSlowSpace N.solvableOperator) one_pos
    (hasRates_weightExponent 1 0)).continuous u
  have h4 := (Continuous.ae_eq_iff_eq volume (h3 (Submodule.inclusion hU u)) (h3 w)).1
    ((sliceEquiv_of_incl_eq h₁ hu).symm.trans hw)
  have h5 : (u : X) = w := congrArg Subtype.val ((𝒮.isSlowSpace N.solvableOperator).injective
    (funext fun t => Completion.coe_injective _ (congrFun h4 t)) : Submodule.inclusion hU u = w)
  exact ⟨u, h5, hu, h5 ▸ hu'⟩

omit hN in
/-- The terms of the linearised equation. -/
private theorem diagonal_eq {K : C(EReal × EReal, N.ZeroTerm)} (hK : hv.IsTrajectoryTerm ha K)
    {c : ℝ →ᵇ N.ZeroTerm} (hc : ∀ t (h : N.bundle.IsConnection (a t)), c t = N.term.limitTerm h) :
    diagonal K ⊤ 0 = c := by
  have h1 (t : ℝ) {q : EReal} (hq : q = t) : K (⊤, q) = c t := by
    subst hq
    exact (hK.apply_eq ⊤ t).trans ((one_sub_zero_smul_add _ _).trans
      (hc t (ha.isConnection_withEnds t)).symm)
  exact BoundedContinuousFunction.ext fun t =>
    (congrArg (fun p => K (p, (t : EReal) + 0)) (EReal.coe_add_top t)).trans (h1 t (add_zero _))

omit hN in
/-- The linearised equation over the cylinder with a weight. -/
private theorem slidingOperator_top {K : C(EReal × EReal, N.ZeroTerm)}
    (hK : hv.IsTrajectoryTerm ha K) {c : ℝ →ᵇ N.ZeroTerm}
    (hc : ∀ t (h : N.bundle.IsConnection (a t)), c t = N.term.limitTerm h) (ε : ℝ) :
    slidingOperator pairSymbol K ε ⊤ 0 = N.pairLine (c - .const ℝ (ε • .id ℝ _)) := by
  rw [← diagonal_eq ha hK hc]
  exact slidingOperator_eq K ε ⊤ 0

variable {c₀ : ℝ →ᵇ N.ZeroTerm}
  (hc₀ : ∀ t (h : N.bundle.IsConnection (a t)), c₀ t = N.term.limitTerm h)
  (hς : ∃ D, OrientsMoving D (fun ε : Icc 0 ε₀ => endLines v ε (.inl B) (.inl A))
    fun ε => ς ε (.inl B) (.inl A)) {j : N.bundle.cylinder.imaginaryForms.jets}
  {S : N.bundle.cylinder.imaginaryForms.jets × (Fin 0 → ℝ) →L[ℝ]
    Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume × (Fin 1 → ℝ)}
  (hS : N.IsVelocityOperator a j S) {w : 𝒮.space}
  (hw : ∀ t x, (𝒮.path w t x).1 = WithLp.toLp 2 (0, pathVelocity a t x))

include hS hw

/-- **Framings which are positive on the velocity** exist. -/
private theorem exists_isPositiveFraming :
    ∃ e : Border X X, IsPositiveFraming e (𝒮.operator a fun _ => 0) 𝒮.space 𝒮.forms (w : X) := by
  obtain ⟨K, hK⟩ := hv.exists_isTrajectoryTerm ha
  obtain ⟨U₁, hU, h₁⟩ := exists_isPathSpace (𝒮.isSlowSpace N.solvableOperator)
  have hw' := sliceEquiv_velocity ha.isFlowLine.isConnectionPath hS.isJet hw
  obtain ⟨u, huw, hu, -⟩ := exists_velocity hN ha h₁ hS hw'
  have h0 := realises 𝒮 hN ha h₁
  rw [← hS.corner_eq, ← pathOperator_top 𝒮 A.1 B.1] at h0
  obtain ⟨b, hb, hm, hn, hbw⟩ := IsSlowSpace.exists_isFraming_isPositiveOn
    (𝒮.isSlowSpace N.solvableOperator) ⟨h₁.injective, h₁.mem_range_iff⟩ hU rfl N.hasSmoothCore
    (hK.isSlidingTerm.isOrderZero ⊤ 0) (𝒮.isPathOperator_pathOperator ha ⊤ 0)
    (tendsto_diagonal (by simp) (tendsto_coe_add_atBot (by simp)))
    (tendsto_diagonal (by simp) (tendsto_coe_add_atTop (by simp)))
    (hK.hasGap hN A.2) (hK.hasGap hN B.2) N.bundle.isParallelSymbol_imaginaryPairs
    inner_pairSymbol (fun i j p => Subtype.ext (hessianMap_hessianMap i j p.1))
    (by rw [QuaternionBundle.hessian_eq_operator]) h0 hS.isInvertible (x := fun _ => j)
    (w := fun _ => u) (fun _ => hu) (fun _ => hS.apply_eq_zero) (by simpa using hS.pos)
    (fun q hq => ((𝒮.isLinearMap hq).mk' _ ∘ₗ 𝒮.space.subtype).isLinear)
    (fun c q hq => 𝒮.smul_mem c hq) fun u hu => 𝒮.eq_zero hu
  rw [pathOperator_top] at hb
  refine ⟨b, hm, hn, hb, fun i => ?_⟩
  have h2 : b.Q u i = (Matrix.of fun i _ : Fin 1 => b.Q u (Fin.cast hn.symm i)).det := by
    rw [Matrix.det_fin_one]
    exact congrArg (b.Q u) (Fin.ext (by omega))
  rw [← huw, h2]
  exact hbw

omit hN hw in
/-- **Framings which are positive on the velocity** have the sign of the equation without a
weight. -/
private theorem eventually_hasSign {K : C(EReal × EReal, N.ZeroTerm)}
    (hK : hv.IsTrajectoryTerm ha K) {L 𝒟} {σ : N.WeightSigns}
    (hσ : OrientsMoving L 𝒟 fun ε : Icc 0 ε₀ => σ ε) (hL : ∀ ε : Icc 0 ε₀,
      (toPairs N.frame).toContinuousLinearMap ∘L L ε ∘L
        N.bundle.toPairJets.symm.toContinuousLinearMap = slidingOperator pairSymbol K ε ⊤ 0)
    (hSL : corner S = L ⟨0, left_mem_Icc.2 hε₀.le⟩)
    (hS𝒟 : corner S ∈ 𝒟 ⟨0, left_mem_Icc.2 hε₀.le⟩) (hw' : N.bundle.imaginaryPairs.sliceEquiv
      (N.bundle.imaginaryPairs.cylinder.jetValue (N.bundle.toPairJets j)) =ᵐ[volume]
        fun t => (𝒮.path w t : Completion _)) (hDw : 𝒮.pathOperator A.1 B.1 a ⊤ 0 w = 0)
    {e : Border X X} (he : e.IsFraming (𝒮.pathOperator A.1 B.1 a ⊤ 0) 𝒮.space 𝒮.space 𝒮.forms)
    (hm : e.m = 0) (hew : MonopoleFloer.IsPositiveOn e fun _ : Fin 1 => (w : X)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (hε : 0 < ε) (_ : ε ∈ Icc 0 ε₀),
      (IsSlowSpace.fasterSpaces (𝒮.isSlowSpace N.solvableOperator) hε).HasSign
        (slidingOperator pairSymbol K ε ⊤ 0)
        ((σ ε).carried N.bundle.toPairJets (toPairs N.frame)) e (σ 0 S) :=
  IsSlidingTerm.eventually_hasSign_of_isPositiveOn hK.isSlidingTerm hK.adjoint_coe
    N.hasSmoothCore (𝒮.isSlowSpace N.solvableOperator) (𝒮.isPathOperator_pathOperator ha)
    N.bundle.isParallelSymbol_imaginaryPairs inner_pairSymbol
    (fun i j p => Subtype.ext (hessianMap_hessianMap i j p.1))
    (by rw [QuaternionBundle.hessian_eq_operator]) hε₀ hσ hL hSL hS𝒟 hS.isInvertible
    (J := fun _ => j) (fun _ => hS.apply_eq_zero) (by simpa using hS.pos) (w := fun _ => w)
    (fun _ => hw') (fun _ => hDw) he hm hew

omit hN hw in
include hc₀ in
/-- The linearised equation without a weight. -/
private theorem corner_eq_line : corner S = N.line (c₀ - .const ℝ ((0 : ℝ) • .id ℝ _)) :=
  hS.corner_eq.trans ((SliceDatum.operator_eq_line ha.isFlowLine.isConnectionPath
    (SliceDatum.isField_pathForm finrank_euclideanSpace_fin ha) fun t => hc₀ t _).trans
      (congrArg N.line (sub_const_zero_smul _ _).symm))

omit hN hS hw in
include hl hε₀ hc₀ in
/-- Signs for all small weights. -/
private theorem hasSign_of_eventually {K : C(EReal × EReal, N.ZeroTerm)}
    (hK : hv.IsTrajectoryTerm ha K) {σ : N.WeightSigns} {e : Border X X} {s : ℤ}
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (hε : 0 < ε) (_ : ε ∈ Icc 0 ε₀),
      (IsSlowSpace.fasterSpaces (𝒮.isSlowSpace N.solvableOperator) hε).HasSign
        (slidingOperator pairSymbol K ε ⊤ 0)
        ((σ ε).carried N.bundle.toPairJets (toPairs N.frame)) e s) : 𝒮.HasSign l c₀ σ e s := by
  filter_upwards [hl h, hl (Ioc_mem_nhdsGT hε₀)] with ε h1 h2
  have h3 := h1 h2.1 ⟨h2.1.le, h2.2⟩
  rw [slidingOperator_top ha hK hc₀] at h3
  exact ⟨h2.1, h3⟩

include hl hε₀ hc₀ hς

/-- **Framings which are positive on the velocity** exist and have the sign of the linearised
equation without a weight. -/
theorem isPositiveFraming :
    (∃ e : Border X X, IsPositiveFraming e (𝒮.operator a fun _ => 0) 𝒮.space 𝒮.forms (w : X)) ∧
    ∀ e : Border X X, IsPositiveFraming e (𝒮.operator a fun _ => 0) 𝒮.space 𝒮.forms (w : X) →
      𝒮.HasSign l c₀ (fun ε => ς ε (.inl B) (.inl A)) e (ς 0 (.inl B) (.inl A) S) := by
  refine ⟨exists_isPositiveFraming hN ha hS hw, fun e ⟨hm, hn, he, hew⟩ => ?_⟩
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hp := ha.isFlowLine.isConnectionPath
  obtain ⟨K, hK⟩ := hv.exists_isTrajectoryTerm ha
  obtain ⟨c, hc, h₀, h₁⟩ := ha.exists_limitTerm hE hp.isConnection A.2.1 B.2.1
  obtain rfl : c₀ = c := BoundedContinuousFunction.ext fun t => (hc₀ t _).trans (hc t).symm
  obtain ⟨_, hς⟩ := hς
  have hw' := sliceEquiv_velocity hp hS.isJet hw
  obtain ⟨U₁, hU, hU₁⟩ := exists_isPathSpace (𝒮.isSlowSpace N.solvableOperator)
  obtain ⟨-, -, -, hDw⟩ := exists_velocity hN ha hU₁ hS hw'
  rw [← pathOperator_top 𝒮 A.1 B.1] at hDw he
  have h2 := SliceDatum.orientsMoving_line (σ := fun ε => ς ε (.inl B) (.inl A)) h₀ h₁ hς
  have h3 (ε : Icc 0 ε₀) : (toPairs N.frame).toContinuousLinearMap ∘L
      N.line (c₀ - .const ℝ ((ε : ℝ) • .id ℝ _)) ∘L
        N.bundle.toPairJets.symm.toContinuousLinearMap = slidingOperator pairSymbol K ε ⊤ 0 :=
    (SliceDatum.pairLine_eq _).symm.trans (slidingOperator_top ha hK hc₀ ε).symm
  exact hasSign_of_eventually hl hε₀ ha hc₀ hK (eventually_hasSign hε₀ ha hS hK
    (σ := fun ε => ς ε (.inl B) (.inl A)) h2 h3 (corner_eq_line ha hc₀ hS) (mem_lines_sub_zero_smul
      (mem_of_eq_of_mem hS.corner_eq (SliceDatum.operator_mem_lines hE ha))) hw' hDw he hm
        ⟨hn, by rw [Matrix.det_fin_one]; exact hew _⟩)

end SlowOperators

end FurtherProofs.Orbifold
