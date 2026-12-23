/-
The spectral flow of the shifted Hessians along paths of connections.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.ShiftedModel
import Canon.Lemmas.SpectralFlow.RegularHomotopy

/-!
# The spectral flow along a path of connections

Along a path of connections that is continuous in the supremum the shifted Hessians have a
spectral flow. Connections form an affine space, so the flow depends on the ends alone.

## Main results

* `FarTopology.InstantonClosed.exists_isSpectralFlow_shiftedHessian`: the flow exists.
* `FarTopology.InstantonClosed.isSpectralFlow_shiftedHessian_congr`: it depends on the ends alone.
-/

open Set Module MeasureTheory Filter Topology InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} (P : PerturbationFamily e)
  (π : P.Element) (δ : ℝ)

/-- A continuous family of connections gives operators continuous for relative bounds. -/
theorem eventually_norm_shiftedEnd_sub_le {X : Type*} [TopologicalSpace X] {B : X → Form M}
    (hB : ∀ t, IsConnection (B t)) (hc : ∀ a, Continuous fun p : X × M => B p.1 a p.2) (t : X)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ s in 𝓝 t, ∀ v,
      ‖shiftedEnd P π δ (hB s) v - shiftedEnd P π δ (hB t) v‖ ≤
        ε * (‖v‖ + ‖shiftedEnd P π δ (hB t) v‖) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_hessianEnd_sub_le P π
  have hρ : 0 < ε / (C + 1) := by positivity
  filter_upwards [eventually_forall_norm_sub_le hc t hρ] with s hs v
  rw [shiftedEnd, shiftedEnd, LinearMap.sub_apply, LinearMap.sub_apply, sub_sub_sub_cancel_right]
  refine (hC (hB t) (hB s) _ hρ hs v).trans ?_
  refine mul_le_mul ?_ (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _) hε.le
  rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
  nlinarith

omit [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- The form at a time of a path is jointly continuous. -/
theorem continuous_of_isPath {A A' : Form M} {B : ℝ → Form M} (hB : IsPath A A' B) (a : Fin 3) :
    Continuous fun p : ℝ × M => B p.1 a p.2 :=
  (hB.2.2.2 a).continuous

/-- **The spectral flow along a continuous family of connections exists.** -/
theorem exists_isSpectralFlow_connections {α β : ℝ} (hαβ : α ≤ β) {B : ℝ → Form M}
    (hB : ∀ t, IsConnection (B t)) (hc : ∀ a, Continuous fun p : ℝ × M => B p.1 a p.2) :
    ∃ n : ℤ, SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (B t)) α β n :=
  SpectralFlow.exists_isSpectralFlow_of_regularOperator hαβ toPair toPair_injective
    (T := fun t => shiftedEnd P π δ (hB t))
    (fun t _ μ => eigenspace_shiftedHessian P π δ (hB t) μ)
    (fun t _ => regularOperator_shiftedEnd P π δ (hB t))
    fun t _ _ hε => (eventually_norm_shiftedEnd_sub_le P π δ hB hc t hε).filter_mono
      nhdsWithin_le_nhds

/-- The spectral flow along a path exists. -/
theorem exists_isSpectralFlow_shiftedHessian {A A' : Form M} {B : ℝ → Form M}
    (hB : IsPath A A' B) :
    ∃ n : ℤ, SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (B t)) 0 1 n :=
  exists_isSpectralFlow_connections P π δ zero_le_one hB.2.2.1 (continuous_of_isPath hB)

/-- **The flow depends on the ends alone.** -/
theorem isSpectralFlow_connections_congr {α β : ℝ} (hαβ : α ≤ β) {B B' : ℝ → Form M}
    (hB : ∀ t, IsConnection (B t)) (hc : ∀ a, Continuous fun p : ℝ × M => B p.1 a p.2)
    (hB' : ∀ t, IsConnection (B' t)) (hc' : ∀ a, Continuous fun p : ℝ × M => B' p.1 a p.2)
    (hα : B α = B' α) (hβ : B β = B' β) {n : ℤ}
    (h : SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (B t)) α β n) :
    SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (B' t)) α β n := by
  set F : ℝ → ℝ → Form M := fun u t => (1 - u) • B t + u • B' t
  have hF : ∀ u t, IsConnection (F u t) := fun u t => ((hB t).smul _).add ((hB' t).smul _)
  have hFc : ∀ a, Continuous fun p : (ℝ × ℝ) × M => F p.1.1 p.1.2 a p.2 := fun a => by
    simp only [F, Pi.add_apply, Pi.smul_apply]
    have hp : Continuous fun p : (ℝ × ℝ) × M => (p.1.2, p.2) := by fun_prop
    exact ((continuous_const.sub continuous_fst.fst).smul ((hc a).comp hp)).add
        (continuous_fst.fst.smul ((hc' a).comp hp))
  have hend : ∀ t, B t = B' t → ∀ u, F u t = B t := fun t ht u => by
    simp [F, ← ht, sub_smul]
  have h0 : F 0 = B := funext fun t => by simp [F]
  have h1 : F 1 = B' := funext fun t => by simp [F]
  rw [← h1]
  refine SpectralFlow.isSpectralFlow_of_homotopy (γ := 0) (ν := 1) hαβ toPair
    toPair_injective (D := fun u t => shiftedHessian P π δ (F u t))
    (T := fun u t => shiftedEnd P π δ (hF u t))
    (fun u _ t _ μ => eigenspace_shiftedHessian P π δ (hF u t) μ)
    (fun u _ t _ => regularOperator_shiftedEnd P π δ (hF u t))
    (fun u _ t _ ε hε => (eventually_norm_shiftedEnd_sub_le P π δ
      (B := fun q : ℝ × ℝ => F q.1 q.2) (fun q => hF q.1 q.2) hFc (u, t) hε).filter_mono
        nhdsWithin_le_nhds)
    (fun u _ => ⟨by rw [hend α hα u, hend α hα 0], by rw [hend β hβ u, hend β hβ 0]⟩)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) ?_
  rwa [h0]

/-- The flows along paths with the same ends are equal. -/
theorem isSpectralFlow_shiftedHessian_congr {A A' : Form M} {B B' : ℝ → Form M}
    (hB : IsPath A A' B) (hB' : IsPath A A' B') {n : ℤ}
    (h : SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (B t)) 0 1 n) :
    SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (B' t)) 0 1 n :=
  isSpectralFlow_connections_congr P π δ zero_le_one hB.2.2.1 (continuous_of_isPath hB) hB'.2.2.1
    (continuous_of_isPath hB') (hB.1.trans hB'.1.symm) (hB.2.1.trans hB'.2.1.symm) h

/-- **The flows along successive paths add.** -/
theorem isSpectralFlow_shiftedHessian_add {A A' A'' : Form M} {B₁ B₂ B : ℝ → Form M}
    (hB₁ : IsPath A A' B₁) (hB₂ : IsPath A' A'' B₂) (hB : IsPath A A'' B) {n₁ n₂ : ℤ}
    (h₁ : SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (B₁ t)) 0 1 n₁)
    (h₂ : SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (B₂ t)) 0 1 n₂) :
    SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (B t)) 0 1 (n₁ + n₂) := by
  set W : ℝ → Form M := fun t => if t ≤ 1 then B₁ t else B₂ (t - 1)
  set V : ℝ → Form M := fun t => if t ≤ 1 then B t else A''
  have hW : ∀ t, IsConnection (W t) := fun t => by
    simp only [W]; split_ifs
    exacts [hB₁.2.2.1 t, hB₂.2.2.1 _]
  have hV : ∀ t, IsConnection (V t) := fun t => by
    simp only [V]; split_ifs
    exacts [hB.2.2.1 t, hB.2.1 ▸ hB.2.2.1 1]
  have hWc : ∀ a, Continuous fun p : ℝ × M => W p.1 a p.2 := fun a => by
    simp only [W, ite_apply]
    refine (continuous_of_isPath hB₁ a).if_le ((continuous_of_isPath hB₂ a).comp
      (by fun_prop : Continuous fun p : ℝ × M => (p.1 - 1, p.2))) continuous_fst continuous_const
      fun p hp => ?_
    simp [hp, hB₁.2.1, hB₂.1]
  have hVc : ∀ a, Continuous fun p : ℝ × M => V p.1 a p.2 := fun a => by
    simp only [V, ite_apply]
    refine (continuous_of_isPath hB a).if_le
      (((hB.2.1 ▸ hB.2.2.1 1 : IsConnection A'') a).1.continuous.comp continuous_snd)
      continuous_fst continuous_const fun p hp => ?_
    simp [hp, hB.2.1]
  obtain ⟨n, hn⟩ := exists_isSpectralFlow_shiftedHessian P π δ hB
  obtain ⟨z, hz⟩ := exists_isSpectralFlow_connections P π δ one_le_two hV hVc
  obtain rfl : z = 0 := by
    refine (hz.congr_family (D' := fun _ => shiftedHessian P π δ A'') fun t ht => ?_).eq_zero_of_constant
    by_cases h : t ≤ 1
    · simp [V, le_antisymm h ht.1, hB.2.1]
    · simp [V, h]
  have hV2 : SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (V t)) 0 2 (n + 0) :=
    (hn.congr_family fun t ht => by simp [V, ht.2]).append hz
  have hW2 : SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (W t)) 0 2 (n₁ + n₂) := by
    refine (h₁.congr_family fun t ht => by simp [W, ht.2]).append ?_
    have := SpectralFlow.IsSpectralFlow.shift (D := fun t => shiftedHessian P π δ (W t)) (α := 0)
      (β := 1) 1 (h₂.congr_family fun t ht => ?_)
    · norm_num at this
      exact this
    · by_cases h : t + 1 ≤ 1
      · obtain rfl : t = 0 := le_antisymm (by linarith) ht.1
        simp [W, hB₁.2.1, hB₂.1]
      · simp [W, show ¬ t + 1 ≤ 1 from h]
  have h := isSpectralFlow_connections_congr P π δ zero_le_two hV hVc hW hWc
    (by simp [V, W, hB.1, hB₁.1]) (by simp [V, W, show ¬(2:ℝ) ≤ 1 by norm_num,
      show (2:ℝ) - 1 = 1 by norm_num, hB₂.2.1]) hV2
  obtain rfl : n = n₁ + n₂ := by simpa using h.unique hW2
  exact hn

end FarTopology.InstantonClosed

end
