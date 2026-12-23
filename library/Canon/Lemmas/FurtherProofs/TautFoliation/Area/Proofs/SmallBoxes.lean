/-
The one-form of a flow with small boxes.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Proofs.Chords
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Proofs.ShortSystem
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Proofs.Vanish
import Canon.Lemmas.FurtherProofs.TautFoliation.Discs.Proofs.GenericDiscs
import Canon.Lemmas.FurtherProofs.TautFoliation.Flatten.Proofs.FatLines
import Canon.Lemmas.FurtherProofs.TautFoliation.TwoFlows.Proofs.CommonLines

/-!
# The one-form of a flow with small boxes

Let a one-form grow along a flow with small discs whose orbits return late, and let its differential
vanish on the field.  Then there is a form near it which is flattened near the rims, vanishes near
the zeros of the flow that is changed in thin boxes about the discs, and has the least integrals
along the short orbits in one direction.

## Main results

* `FurtherProofs.TautFoliation.exists_forall_flattened`
-/

noncomputable section

open Set Filter Topology Complex
open Canon Canon.MorseDynamics
open FurtherProofs.TautFoliation.RimField
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation

/-- Three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {M : Canon.ClosedOrientedManifold 3}

/-- Off the ends a line from disc to disc does not meet the insides of the boxes. -/
theorem RimField.FlowDiscs.IsLine.flow_notMem_insides {M : Type*} [TopologicalSpace M]
    [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M] [T2Space M] {N : ℕ} {D : FlowDiscs M N}
    {i j : Fin N} {x : M} {t : ℝ} (h : D.IsLine i j x t) {a u : ℝ} (ha : a ≤ D.halfHeight)
    (hu : u ∈ Icc a (t - a)) : D.flow u x ∉ D.insides a := by
  rintro ⟨k, h1, h2, h3⟩
  have h4 := abs_lt.1 h3
  obtain ⟨h5, h6⟩ := FlowDiscs.chart_flow h1 (by linarith) (h3.le.trans ha)
    (u := -D.chart k (D.flow u x) 2) (by simp [D.halfHeight_pos.le])
  rw [← D.isFlow.map_add] at h5 h6
  refine h.2.2.2 (-D.chart k (D.flow u x) 2 + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩ k
    ⟨h5, ?_, ?_⟩
  · rw [h6]
    simpa using h2.le
  · rw [h6]
    simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {e : M.carrier → E}

/-- **The form of a flow with small boxes**: it is flattened near the rims, it vanishes near the new
zeros, its differential does not vanish along some line whenever there is a line from disc to disc,
and the short orbits in one direction have the least integral. -/
theorem exists_forall_flattened (he : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ e)
    (hei : ∀ x, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, E) e x)) {k K L : ℝ}
    (hk : 0 < k) (hK : 0 < K) (hL : 0 < L) :
    ∃ C₀ > 0, ∀ {N : ℕ} (D : FlowDiscs M.carrier N) {r C : ℝ}, 0 < r → r ≤ 1 → D.halfHeight ≤ r →
      C₀ ≤ C →
      (∀ i, ∀ x ∈ (D.chart i).source, ∀ v : Space, ‖differential (𝓡 3) 𝓘(ℝ, E) e x v‖ ≤
        L * (r * ‖differential (𝓡 3) (𝓡 3) (D.chart i) x v‖ +
          |differential (𝓡 3) (𝓡 3) (D.chart i) x v 2|)) →
      D.HasLongReturns e (C * r) → D.HasHits →
      ∀ (b : Bool) {l : (x : M.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ},
      Manifold.IsSmoothForm (𝓡 3) l →
      (∀ x (w : Space), Manifold.extDeriv (𝓡 3) l x ![D.field x, w] = 0) →
      (∀ i, ∀ x ∈ (D.chart i).source, ∀ v w : Space,
        differential (𝓡 3) (𝓡 3) (D.chart i) x v = EuclideanSpace.single 0 1 →
        differential (𝓡 3) (𝓡 3) (D.chart i) x w = EuclideanSpace.single 1 1 →
        0 < side b * Manifold.extDeriv (𝓡 3) l x ![v, w]) →
      (∀ x (v : Space), |l x ![v]| ≤ K * ‖differential (𝓡 3) 𝓘(ℝ, E) e x v‖) →
      (∀ x, k * ‖differential (𝓡 3) 𝓘(ℝ, E) e x (D.field x)‖ ≤ l x ![D.field x]) →
      ∃ s ∈ Ioo (0 : ℝ) (1 / 2), ∀ B : FlowBoxes M.carrier N, B.toFlowDiscs = D →
        4 * B.thickness ≤ s → ∀ (h : B.Settles) (h' : B.reverse.Settles),
        ∃ l₁ : (x : M.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ, IsFlattened D l l₁ s ∧
          (∀ p ∈ B.newZeros, ∀ᶠ x in 𝓝 p, l₁ x = 0) ∧
          (∀ i j x t, D.IsLine i j x t → ∃ y τ, D.IsLine i j y τ ∧
            ∀ u ∈ Icc (3 / 4 * D.halfHeight) (τ - 3 / 4 * D.halfHeight),
              Manifold.extDeriv (𝓡 3) l₁ (D.flow u y) ≠ 0) ∧
          ∀ σ u, IsOrbitSystem (FlowBoxes.toLinearZeroFlow h h') σ u →
            (∀ w : RimSaddle B.turning,
              u (B.point w.1 (w.2, 0)) = B.point w.1 (shortOrbit (B.isTurning w.1) b w.2 0, 0)) →
            ∃ δ > 0, ∀ τ y, IsOrbitSystem (FlowBoxes.toLinearZeroFlow h h') τ y →
              (∀ q ∈ (FlowBoxes.toLinearZeroFlow h h').zeros 1,
                ∃ t, (FlowBoxes.toLinearZeroFlow h h').flow t (y q) = u q) ∨
              (∑ q ∈ (FlowBoxes.toLinearZeroFlow h h').zeros 1,
                orbitIntegral (FlowBoxes.toLinearZeroFlow h h') l₁ (u q)) + δ ≤
                ∑ q ∈ (FlowBoxes.toLinearZeroFlow h h').zeros 1,
                  orbitIntegral (FlowBoxes.toLinearZeroFlow h h') l₁ (y q) := by
  obtain ⟨C₀, hC₀, hchords⟩ := exists_add_le_sum_orbitIntegral he (k := k / 2) (K := 2 * (K + 1))
    (by positivity) (by positivity) hL
  refine ⟨C₀, hC₀, fun {N} D {r C} hr hr1 hDr hC hchart hlong hhits b {l} hl hker hpos hlK hlk =>
    ?_⟩
  have hh := D.halfHeight_pos
  have hc : side b * side b = 1 := by cases b <;> simp [side]
  have hb : |side b| = 1 := by cases b <;> simp [side]
  -- the form with a positive differential
  have hdl : ∀ (l : (x : M.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) x,
      Manifold.extDeriv (𝓡 3) (side b • l) x = side b • Manifold.extDeriv (𝓡 3) l x := fun l x =>
    congrFun (Manifold.extDeriv_smul (side b) l) x
  have hl' : Manifold.IsSmoothForm (𝓡 3) (side b • l) := hl.const_smul _
  have hpos' : ∀ i, ∀ x ∈ (D.chart i).source, ∀ v w : Space,
      differential (𝓡 3) (𝓡 3) (D.chart i) x v = EuclideanSpace.single 0 1 →
      differential (𝓡 3) (𝓡 3) (D.chart i) x w = EuclideanSpace.single 1 1 →
      0 < Manifold.extDeriv (𝓡 3) (side b • l) x ![v, w] := fun i x hx v w hv hw => by
    rw [hdl]
    exact hpos i x hx v w hv hw
  have hker' : ∀ x (w : Space), Manifold.extDeriv (𝓡 3) (side b • l) x ![D.field x, w] = 0 :=
    fun x w => by
      rw [hdl, ContinuousAlternatingMap.smul_apply, hker, smul_zero]
  obtain ⟨ε₁, hε₁, hrim⟩ := exists_forall_integral_onRim_pos (e := e) D hL.le hr.le hchart hl' hpos'
  obtain ⟨ε₂, hε₂, hlines⟩ := exists_forall_isLine_ne_zero D he hl' hker' hpos'
    (h := 3 / 4 * D.halfHeight) ⟨by positivity, by linarith⟩
  obtain ⟨ε, ⟨⟨h1, h2⟩, h3, h4⟩, hε⟩ : ∃ ε : ℝ, ((ε ≤ ε₁ ∧ ε ≤ ε₂) ∧ ε ≤ k / 2 ∧ ε ≤ 1) ∧ 0 < ε :=
    ((((eventually_le_nhds hε₁).and (eventually_le_nhds hε₂)).and ((eventually_le_nhds
      (half_pos hk)).and (eventually_le_nhds one_pos))).filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  obtain ⟨l₀, hnear, hu, s, hs, hflat⟩ := exists_isFlattened hl' hker' hpos' (fun x => (hhits x).1)
    (fun x => (hhits x).2) he hei hε
  have hle : ∀ {ε'}, ε ≤ ε' → ∀ x (v : Space), |l₀ x ![v] - side b * l x ![v]| ≤
      ε' * ‖differential (𝓡 3) 𝓘(ℝ, E) e x v‖ := fun h x v =>
    (hnear x v).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have hflat' : IsFlattened D l (side b • l₀) s := by
    refine ⟨hflat.isSmoothForm.const_smul _, fun i x hx h5 h6 => ?_, fun x hx => ?_⟩
    · rw [hdl, hflat.extDeriv_eq_zero i x hx h5 h6, smul_zero]
    · obtain ⟨u, hu, he⟩ := hflat.exists_smul x hx
      refine ⟨u, hu, ?_⟩
      rw [hdl, he, hdl, smul_comm, smul_smul, smul_smul, mul_assoc, hc, mul_one]
  refine ⟨s, hs, fun B hBD hBs h h' => ?_⟩
  subst hBD
  obtain ⟨l₁, hf1, hK1, hb1, hz1, hd1, hi1⟩ := hflat'.exists_eq_zero_near hs.2.le hBs he hei
    (K := K + 1) (by positivity) fun x v => by
      have h5 := abs_sub_abs_le_abs_sub (l₀ x ![v]) (side b * l x ![v])
      rw [abs_mul, hb, one_mul] at h5
      change |side b * l₀ x ![v]| ≤ _
      rw [abs_mul, hb, one_mul]
      linarith [hle h4 x v, hlK x v]
  refine ⟨l₁, hf1, hz1, fun i j x t hx => ?_, fun σ u hu' hub => ?_⟩
  · obtain ⟨y, τ, hy, hne⟩ := hlines l₀ hflat.isSmoothForm (hle h2) (fun x hx => by
      obtain ⟨c, -, hc⟩ := hu x fun ⟨i, h6, h7, h8⟩ => h7.not_ge (hx i h6 h8)
      exact ⟨c, hc⟩) i j x t hx
    refine ⟨y, τ, hy, fun u hu => ?_⟩
    rw [hd1 _ (hy.flow_notMem_insides (by linarith) hu), hdl]
    exact smul_ne_zero (left_ne_zero_of_mul_eq_one hc) (hne u hu)
  · refine hchords B h h' hr hr1 hDr hC hchart hlong l₁ hf1.isSmoothForm hK1 (fun x hx => ?_) hz1
      (side b) (fun i => ?_) σ u hu' fun q hq => ?_
    · rw [hb1 x hx]
      change _ ≤ side b * l₀ x ![B.field x]
      have h5 : |side b * (l₀ x ![B.field x] - side b * l x ![B.field x])| ≤
          k / 2 * ‖differential (𝓡 3) 𝓘(ℝ, E) e x (B.field x)‖ := by
        rw [abs_mul, hb, one_mul]
        exact hle h3 x (B.field x)
      rw [mul_sub, ← mul_assoc, hc, one_mul] at h5
      linarith [hlk x, (abs_le.1 h5).1]
    · rw [hi1]
      have h5 : ∫ θ in 0..2 * Real.pi, onRim B (side b • l₀) i θ =
          side b * ∫ θ in 0..2 * Real.pi, onRim B l₀ i θ := by
        rw [← intervalIntegral.integral_const_mul]
        rfl
      rw [h5, ← mul_assoc, hc, one_mul]
      exact hrim l₀ hflat.isSmoothForm (hle h1) B rfl i
    · obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 hq
      exact ⟨i, _, (isRimOrbit_shortOrbit (B.isTurning i) b ⟨w, hw⟩).norm_eq 0,
        side_mul_neg (B.isTurning i) b ⟨w, hw⟩, hub ⟨i, w, hw⟩⟩

end FurtherProofs.TautFoliation

end
