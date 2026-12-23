/-
Operators with degenerate ends on the sections of the orientations.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.SectionTransfer
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.MovingOrientation

/-!
# Operators with degenerate ends on the sections of the orientations

The sections of the orientations decay at some rate late and grow more slowly than every
exponential early.  An operator whose terms of order zero converge exponentially to ends with gaps
`(0, 2 γ)` of weights may have bounded solutions at either end, so no single weight gives these
sections.  They are the paths growing more slowly than the gap after the weight `γ`, with the
weights of their right hand sides: the kernel and the cokernel are finite dimensional.

## Main results

* `FarTopology.InstantonClosed.Cylinder.IsEndGap.shrink`: a gap `(0, 2 γ)` contains the smaller
  ones.
* `FarTopology.InstantonClosed.Cylinder.fredholm_slow`: the slow paths.
* `FarTopology.InstantonClosed.Cylinder.IsZeroOrderPath.exists_finite_orientation`: the sections.
-/

open Set Module Filter Topology Real UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

section Abstract

variable {S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {i A : S →ₗ[ℝ] H}

/-- A gap of weights beside zero contains the smaller ones. -/
theorem IsEndGap.shrink {B₀ : H →L[ℝ] H} {γ γ' : ℝ}
    (h : IsEndGap i A (B₀ - γ • ContinuousLinearMap.id ℝ H) γ) (hpos : 0 < γ') (hle : γ' ≤ γ) :
    IsEndGap i A (B₀ - γ' • ContinuousLinearMap.id ℝ H) γ' := by
  have hsh : ∀ τ : ℝ, |τ| < γ' → |τ + γ - γ'| < γ := fun τ hτ => by
    rw [abs_lt] at hτ ⊢
    constructor <;> linarith
  have heq : ∀ τ : ℝ, B₀ - γ' • ContinuousLinearMap.id ℝ H + τ • ContinuousLinearMap.id ℝ H =
      B₀ - γ • ContinuousLinearMap.id ℝ H + (τ + γ - γ') • ContinuousLinearMap.id ℝ H :=
    fun τ => by module
  refine ⟨hpos, fun τ hτ => ?_, fun τ σ hτ hσ g k v w hv hw hgk t => ?_⟩
  · rw [heq]
    exact h.exists_end _ (hsh τ hτ)
  · rw [heq] at hv hw
    have h' := h.eq_exp_smul _ _ (hsh τ hτ) (hsh σ hσ) g k v w hv hw
    simp only [show τ + γ - γ' - (σ + γ - γ') = τ - σ by ring] at h'
    exact h' hgk t

variable [CompleteSpace H] {B : ℝ → H →L[ℝ] H} {Bp Bm : H →L[ℝ] H} {γ κ K : ℝ}
  (hp : IsEndGap i A (Bp - γ • ContinuousLinearMap.id ℝ H) γ)
  (hm : IsEndGap i A (Bm - γ • ContinuousLinearMap.id ℝ H) γ) (hγκ : γ ≤ κ) (hB : Continuous B)
  (hKp : ∀ t, 0 ≤ t → ‖B t - Bp‖ ≤ K * exp (-κ * t))
  (hKm : ∀ t, t ≤ 0 → ‖B t - Bm‖ ≤ K * exp (κ * t))

include hp hm hγκ hB hKp hKm in
/-- **Slow paths.**  With ends with gaps `(0, 2 γ)` the slow paths after the weight `γ` have
homogeneous solutions of finite dimension and ranges with complements of finite dimension. -/
theorem fredholm_slow :
    (∃ W : Submodule ℝ (ℝ → H), FiniteDimensional ℝ W ∧
        ∀ x ∈ slowBounded (weightExponent γ γ) γ, IsWeak i A B 0 x → x ∈ W) ∧
      ∀ T₀ : Submodule ℝ (ℝ → H), T₀ ≤ slowBounded (weightExponent γ γ) γ →
        ∃ (n : ℕ) (z : Fin n → ℝ → H), (∀ j, z j ∈ T₀) ∧ ∀ f ∈ T₀, ∃ c : Fin n → ℝ,
          ∃ x ∈ slowBounded (weightExponent γ γ) γ, IsWeak i A B (f - ∑ j, c j • z j) x := by
  have hwin : ∀ t₀ ∈ Icc (- -1 : ℝ) (-1), ∃ η > 0, ∃ (A' : ℝ → S →ₗ[ℝ] H)
      (B' : ℝ →ᵇ (H →L[ℝ] H)) (G : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)),
      IsPathOperator i A' B' G ∧ ∀ t, |t - t₀| < η → A = A' t := fun t ht => by
    linarith [ht.1, ht.2]
  exact ⟨exists_finiteDimensional_slow_path (A := fun _ => A) (a := -1) (fun _ _ => rfl)
      (fun _ _ => rfl) hB hKp hKm hp hm hγκ (hwin := hwin),
    fun T₀ hT₀ => exists_slowComplement_path (A := fun _ => A) (a := -1) (fun _ _ => rfl)
      (fun _ _ => rfl) hB hKp hKm hp hm hγκ (hwin := hwin) hT₀⟩

omit [CompleteSpace H] in
include hp hm hγκ hB hKp hKm in
/-- A slow solution of a right hand side with the weights of the orientation sections has them. -/
theorem exists_decay_slow {f x : ℝ → H} (hweak : IsWeak i A B f x)
    (hx : x ∈ slowBounded (weightExponent γ γ) γ) {r : ℝ} (hr : 0 < r)
    (hf : ∀ η, 0 < η → f ∈ weightedBounded (weightExponent η r)) :
    ∃ r' > 0, ∀ η, 0 < η → x ∈ weightedBounded (weightExponent η r') :=
  exists_decay_slow_path (A := fun _ => A) (a := 0) (fun _ _ => rfl) (fun _ _ => rfl) hB hKp hKm
    hp hm hγκ hweak hx hr hf

end Abstract

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {A₀ : Form M} {hA₀ : IsConnection A₀}
  {K : ℝ → End ℝ (PairFields e)}
  {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  {Bp Bm : Completion (PairFields e) →L[ℝ] Completion (PairFields e)} {γp γm κ C : ℝ}
  {D : PairPath M → PairPath M}

/-- **Finite kernel and cokernel on the sections of the orientations.**  An operator
`d/dt - T + K(t)`, `T` the extended Hessian and `K` a path of order zero converging exponentially
to ends with gaps of weights beside zero, keeps the sections of the orientations and has finite
dimensional kernel and cokernel on them. -/
theorem IsZeroOrderPath.exists_finite_orientation [ConnectedSpace M]
    (hK : IsZeroOrderPath hA₀ K B)
    (hD : ∀ (u : smoothPaths M) t, D u t = timeDeriv (u : PairPath M) t +
      toPair (K t (smoothField e u t) - extendedHessianEnd hA₀ (smoothField e u t)))
    (hκ : 0 < κ) (hKp : ∀ t, 0 ≤ t → ‖B t - Bp‖ ≤ C * exp (-κ * t))
    (hKm : ∀ t, t ≤ 0 → ‖B t - Bm‖ ≤ C * exp (κ * t))
    (hp : IsEndGap toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA₀))
      (Bp - γp • ContinuousLinearMap.id ℝ (Completion (PairFields e))) γp)
    (hm : IsEndGap toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA₀))
      (Bm - γm • ContinuousLinearMap.id ℝ (Completion (PairFields e))) γm) :
    (∀ u ∈ orientationSubmodule e, D u ∈ orientationSubmodule e) ∧
      (∃ N : Submodule ℝ (PairPath M), FiniteDimensional ℝ N ∧
        ∀ u ∈ orientationSubmodule e, D u = 0 → u ∈ N) ∧
      ∃ V : Submodule ℝ (PairPath M), FiniteDimensional ℝ V ∧ V ≤ orientationSubmodule e ∧
        ∀ f ∈ orientationSubmodule e, ∃ u ∈ orientationSubmodule e, f - D u ∈ V := by
  have hppos : 0 < γp := hp.pos
  have hmpos : 0 < γm := hm.pos
  set γ := min (min γp γm) κ
  have hγ : 0 < γ := lt_min (lt_min hppos hmpos) hκ
  have hγp : γ ≤ γp := (min_le_left _ _).trans (min_le_left _ _)
  have hγm : γ ≤ γm := (min_le_left _ _).trans (min_le_right _ _)
  replace hp := hp.shrink hγ hγp
  replace hm := hm.shrink hγ hγm
  obtain ⟨hker, hcok⟩ := fredholm_slow hp hm (min_le_right _ _) B.continuous hKp hKm
  have hU : ∀ u, u ∈ orientationSubmodule e ↔ ∃ i : Ioi (0 : ℝ), ∀ j : Ioi (0 : ℝ),
      IsBddPairPath e fun t => Real.exp (weightExponent j.1 i.1 t) • u t := fun u => by
    rw [← SetLike.mem_coe, coe_orientationSubmodule, mem_orientationSections_iff]
    exact ⟨fun ⟨r, hr, h⟩ => ⟨⟨r, hr⟩, fun j => h _ j.2⟩,
      fun ⟨i, h⟩ => ⟨_, i.2, fun η hη => h ⟨η, hη⟩⟩⟩
  refine hK.exists_finite_kernel_cokernel hA₀ hD (U₀ := orientationSubmodule e)
    (lo := fun _ j => (j : Ioi (0 : ℝ)).1) (hi := fun i _ => (i : Ioi (0 : ℝ)).1) hU
    (P := slowBounded (weightExponent γ γ) γ) (fun i x hx => ?_) hker hcok
    fun i f x hf hx hw => ?_
  · exact mem_slowBounded_weightExponent hγ (by simp [hγ]) (by linarith [mem_Ioi.1 i.2])
      (hx ⟨γ, hγ⟩)
  obtain ⟨r, hr, hxr⟩ := exists_decay_slow hp hm (min_le_right _ _) B.continuous hKp hKm hw hx i.2
    fun η hη => hf ⟨η, hη⟩
  refine ⟨⟨min r i.1, lt_min hr i.2⟩, fun j => ⟨?_, j, le_rfl, min_le_right _ _⟩⟩
  exact weightedBounded_weightExponent_mono le_rfl (min_le_left _ _) (hxr _ j.2)

end FarTopology.InstantonClosed.Cylinder

end
