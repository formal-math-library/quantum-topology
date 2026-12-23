/-
The scalars of circles on the surface of a stage before and after a small finger move.
-/
import Canon.Lemmas.FloerApplications.Signs.Finger.Step
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Isotopy.GraphValue

/-!
# Fingers keep the scalar

A curve which touches the fixed circles is moved across them in two halves: the wave is split into
one part which vanishes near the angle `0` and one which vanishes near `π`, and each half moves
while the other stands still.

## Main results

* `signedArea_eq_zero_of_subset`, `not_subset_of_isTangencyAt`: at a tangency no fixed circle lies
  in the cores of the bands.
* `exists_waveSplit`: the two halves of a wave.
* `HasPairValue.eventually_finger`: the scalars before and after a small finger move agree.
-/

open Set Function Filter Topology CategoryTheory MonoidalCategory
open FloerAnalysis FloerAnalysis.Isotopy FloerAnalysis.MOV FarFloer.Signs
open scoped Manifold ContDiff Real

universe v u

namespace FurtherProofs.KuperbergFramed

section Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {n m : Type*}
  {G : n → ℝ × ℝ → S} {K K' : Set S} {a : m → ℝ → S}

/-- A curve inside the cores of bands does not cross them. -/
theorem signedArea_eq_zero_of_subset (hG : IsBandFamily K G) {γ : ℝ → S}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ γ) (hsub : range γ ⊆ ⋃ i, range fun u => G i (u, 0)) {i : n}
    {s u : ℝ} (h : γ s = G i (u, 0)) :
    signedArea (curveVelocity γ s) (curveVelocity (fun w => G i (w, 0)) u) = 0 := by
  obtain ⟨Φ, hu, heq⟩ := (hG.isBand i).isLocalDiffeomorphAt (u, 0) (by simp)
  set q : ℝ → ℝ × ℝ := fun t => Φ.symm (γ t)
  have hs : γ s ∈ Φ.target := by
    rw [h, heq hu]
    exact Φ.map_source hu
  have hq0 : q s = (u, 0) := by
    show Φ.symm (γ s) = _
    rw [h, heq hu]
    exact Φ.left_inv hu
  have hqc : ContDiffAt ℝ ∞ q s := ((Φ.contMDiffOn_invFun.contMDiffAt
    (Φ.open_target.mem_nhds hs)).comp s (hγ s)).contDiffAt
  have hev : γ =ᶠ[𝓝 s] G i ∘ q := by
    filter_upwards [hγ.continuous.continuousAt.eventually (Φ.open_target.mem_nhds hs)] with t ht
    exact ((heq (Φ.map_target ht)).trans (Φ.right_inv ht)).symm
  have hev2 : (fun t => (q t).2) =ᶠ[𝓝 s] fun _ => 0 := by
    have h1 : ∀ᶠ t in 𝓝 s, |(q t).2| < 1 :=
      (continuous_snd.continuousAt.comp hqc.continuousAt).abs.eventually_lt continuousAt_const
        (by simp [hq0])
    filter_upwards [hev, h1] with t ht ht1
    obtain ⟨i', w, hw⟩ := mem_iUnion.1 (hsub ⟨t, rfl⟩)
    have h2 : G i (q t) = G i' (w, 0) := ht.symm.trans hw.symm
    obtain rfl := hG.eq_of_apply_eq i i' _ _ ht1 (by simp) h2
    exact ((hG.isBand i).injective _ _ ht1 (by simp) h2).1
  have hd := (hqc.differentiableAt (by simp)).hasDerivAt
  have hd2 : (deriv q s).2 = 0 :=
    ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev2).unique (hd.snd) |>.symm
  show signedArea (curveVelocity γ s) (curveVelocity (G i ∘ fun w => (w, 0)) u) = 0
  rw [(hG.isBand i).curveVelocity_eq hd hev, (hG.isBand i).curveVelocity_eq (q := fun w => (w, 0))
    ((hasDerivAt_id u).prodMk (hasDerivAt_const u 0)) .rfl, hq0, signedArea_map, hd2]
  simp

/-- At a tangency no curve of the fixed system lies in the cores. -/
theorem not_subset_of_isTangencyAt (hG : IsBandFamily K G) (ha : IsCircleSystem K' a)
    {h : n → ℝ → ℝ} {i₀ : n} {u₀ ρ : ℝ} {q : ℝ → ℝ} (W : IsTangencyAt G h a i₀ u₀ q ρ) (j : m) :
    ¬range (a j) ⊆ ⋃ i, range fun u => G i (u, 0) := by
  intro hsub
  obtain ⟨s, hs⟩ : ∃ s, a j s ≠ G i₀ (u₀, 0) := by
    by_contra! h1
    obtain ⟨k, hk⟩ := ha.injective j π 0 ((h1 π).trans (h1 0).symm)
    have h2 : (1 : ℝ) = (2 * k : ℤ) := mul_left_cancel₀ Real.pi_pos.ne' (by
      push_cast
      linarith)
    have h3 : (1 : ℤ) = 2 * k := by exact_mod_cast h2
    omega
  obtain ⟨i, u, hu⟩ := mem_iUnion.1 (hsub ⟨s, rfl⟩)
  exact W.transverse i j s u hu.symm (hu.trans_ne hs)
    (signedArea_eq_zero_of_subset hG (ha.contMDiff j) hsub hu.symm)

variable [T2Space S] [Finite n] [Finite m] {h : ℝ → ℝ}

/-- **A split of a wave** off the curves at the angles `0` and `π`. -/
theorem exists_waveSplit (hG : IsBandFamily K G) (ha : IsCircleSystem K' a) (hh : ContDiff ℝ ∞ h)
    (hp : Periodic h (2 * π)) (h0 : ∀ i j s, a j s ≠ G i (0, 0)) :
    ∃ h₁ h₂ : ℝ → ℝ, ContDiff ℝ ∞ h₁ ∧ Periodic h₁ (2 * π) ∧ ContDiff ℝ ∞ h₂ ∧
      Periodic h₂ (2 * π) ∧ (∀ u, h₁ u + h₂ u = h u) ∧ (∀ᶠ u in 𝓝 0, h₁ u = 0) ∧
      (∀ᶠ u in 𝓝 π, h₂ u = 0) ∧ ∀ᶠ c in 𝓝 (0 : ℝ),
        IsTransverse a (fun i u => G i (u, c * h u)) →
        IsTransverse a (fun i u => G i (u, c * h₁ u + -c * h₂ u)) := by
  -- the angles at which the cores meet the curves
  have hrange : ∀ j, IsClosed (range (a j)) := fun j => ((ha.periodic j).compact_of_continuous
    Real.two_pi_pos.ne' (ha.contMDiff j).continuous).isClosed
  set D : Set ℝ := ⋃ i, ⋃ j, {u | G i (u, 0) ∈ range (a j)}
  have hD : IsClosed D := isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j =>
    (hrange j).preimage ((hG.isBand i).contMDiff.continuous.comp
      (continuous_id.prodMk continuous_const))
  have hDp : ∀ u (k : ℤ), u + k * (2 * π) ∈ D ↔ u ∈ D := fun u k => by
    simp only [D, mem_iUnion, mem_ofPred_eq, (hG.isBand _).periodic_int]
  obtain ⟨c₀, hc₀, hc₁, hcD⟩ : ∃ c₀ : ℝ, 0 ≤ c₀ ∧ c₀ < 1 ∧ ∀ u, c₀ ≤ Real.cos u → u ∉ D := by
    have hred : ∀ u ∈ D, ∃ v ∈ D ∩ Icc 0 (2 * π), Real.cos v = Real.cos u := fun u hu => by
      obtain ⟨v, hv, he⟩ := (show Periodic (fun u => (Real.cos u, u ∈ D)) (2 * π) from fun u =>
        Prod.ext (Real.cos_add_two_pi u) (by simpa using hDp u 1)).exists_mem_Ico₀ Real.two_pi_pos u
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
      exact ⟨v, ⟨h2.mp hu, Ico_subset_Icc_self hv⟩, h1.symm⟩
    rcases (D ∩ Icc 0 (2 * π)).eq_empty_or_nonempty with he | hne
    · refine ⟨0, le_rfl, one_pos, fun u _ hu => ?_⟩
      obtain ⟨v, hv, -⟩ := hred u hu
      exact (he ▸ hv : v ∈ (∅ : Set ℝ))
    · obtain ⟨w, ⟨hw, -⟩, hmax⟩ := (isCompact_Icc.inter_left hD).exists_isMaxOn hne
        Real.continuous_cos.continuousOn
      have hw1 : Real.cos w < 1 := (Real.cos_le_one w).lt_of_ne fun h1 => by
        obtain ⟨k, rfl⟩ := (Real.cos_eq_one_iff w).1 h1
        have h2 := (hDp 0 k).1 (by rwa [zero_add])
        simp only [D, mem_iUnion] at h2
        obtain ⟨i, j, s, hs⟩ := h2
        exact h0 i j s hs
      refine ⟨max 0 ((1 + Real.cos w) / 2), le_max_left _ _, max_lt one_pos (by linarith),
        fun u hu huD => ?_⟩
      obtain ⟨v, hv, hvu⟩ := hred u huD
      have h1 : Real.cos v ≤ Real.cos w := hmax hv
      linarith [(le_max_right _ _).trans hu]
  set ψ : ℝ → ℝ := fun u => Real.smoothTransition (2 * (Real.cos u - c₀) / (1 - c₀))
  have hψ : ContDiff ℝ ∞ ψ := Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (Real.contDiff_cos.sub contDiff_const)).div_const _)
  have hψp : Periodic ψ (2 * π) := fun u => by simp only [ψ, Real.cos_add_two_pi]
  have hψ0 : ∀ u, Real.cos u ≤ c₀ → ψ u = 0 := fun u hu => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hψ1 : ∀ u, (1 + c₀) / 2 ≤ Real.cos u → ψ u = 1 := fun u hu =>
    Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))
  refine ⟨fun u => (1 - ψ u) * h u, fun u => ψ u * h u, (contDiff_const.sub hψ).mul hh,
    fun u => by simp only [hψp u, hp u], hψ.mul hh, fun u => by simp only [hψp u, hp u],
    fun u => by ring, ?_, ?_, ?_⟩
  · have h1 : ∀ᶠ u in 𝓝 (0 : ℝ), (1 + c₀) / 2 < Real.cos u :=
      Real.continuous_cos.continuousAt.eventually (lt_mem_nhds (by rw [Real.cos_zero]; linarith))
    exact h1.mono fun u hu => by simp only [hψ1 u hu.le, sub_self, zero_mul]
  · have h1 : ∀ᶠ u in 𝓝 π, Real.cos u < c₀ :=
      Real.continuous_cos.continuousAt.eventually (gt_mem_nhds (by rw [Real.cos_pi]; linarith))
    exact h1.mono fun u hu => by simp only [hψ0 u hu.le, zero_mul]
  · have hcont : ∀ i, Continuous fun p : ℝ × ℝ =>
        G i (p.2, p.1 * ((1 - ψ p.2) * h p.2) + -p.1 * (ψ p.2 * h p.2)) := fun i => by
      have := hψ.continuous
      have := hh.continuous
      exact (hG.isBand i).contMDiff.continuous.comp (by fun_prop)
    have hev : ∀ᶠ c in 𝓝 (0 : ℝ), ∀ u ∈ Icc 0 (2 * π) ∩ {u | c₀ ≤ Real.cos u}, ∀ i j,
        G i (u, c * ((1 - ψ u) * h u) + -c * (ψ u * h u)) ∉ range (a j) :=
      (isCompact_Icc.inter_right (isClosed_le continuous_const Real.continuous_cos))
        |>.eventually_forall_of_forall_eventually fun u hu => eventually_all.2 fun i =>
          eventually_all.2 fun j => (hcont i).continuousAt.eventually
            ((hrange j).isOpen_compl.mem_nhds fun h1 => hcD u hu.2
              (mem_iUnion₂.2 ⟨i, j, by simpa using h1⟩))
    filter_upwards [hev] with c hc ht j i s u hsu
    rcases le_or_gt c₀ (Real.cos u) with hu | hu
    · obtain ⟨v, hv, he⟩ := (show Periodic (fun u => (Real.cos u,
        G i (u, c * ((1 - ψ u) * h u) + -c * (ψ u * h u)))) (2 * π) from fun u =>
          Prod.ext (Real.cos_add_two_pi u) (by simp only [hψp u, hp u, (hG.isBand i).periodic])
        ).exists_mem_Ico₀ Real.two_pi_pos u
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
      exact absurd ⟨s, hsu.trans h2⟩ (hc v ⟨Ico_subset_Icc_self hv, hu.trans h1.le⟩ i j)
    · have h1 : (fun u => G i (u, c * ((1 - ψ u) * h u) + -c * (ψ u * h u))) =ᶠ[𝓝 u]
          fun u => G i (u, c * h u) := by
        filter_upwards [Real.continuous_cos.continuousAt.eventually (gt_mem_nhds hu)] with w hw
        simp [hψ0 w hw.le]
      have h2 : curveVelocity (fun u => G i (u, c * ((1 - ψ u) * h u) + -c * (ψ u * h u))) u =
          curveVelocity (fun u => G i (u, c * h u)) u := by
        rw [curveVelocity, h1.mfderiv_eq]
        rfl
      exact h2 ▸ ht j i s u (hsu.trans h1.self_of_nhds)

end Surface

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {H L : C} [HopfObj H] {P : Kuperberg.TypedIntegrals H L}
  {X : Canon.ClosedOrientedManifold 3}
  {F : (p : X.carrier) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {A : Stage X}
  {H₁ H₂ : Set X.carrier}

/-- **Small fingers keep the scalar.** The scalar of the fixed circles and the graphs of a small
multiple of a wave is that of the fixed circles and the graphs of the opposite multiple. -/
theorem HasPairValue.eventually_finger (hside : IsSide A.side) {n : ℕ}
    {a : Fin n → ℝ → A.diagram.Surface} (ha : IsCircleSystem (range A.diagram.w) a)
    {G : Fin n → ℝ × ℝ → A.diagram.Surface} (hG : IsBandFamily (range A.diagram.w) G) {r : ℝ}
    {i₀ : Fin n} {u₀ ρ : ℝ} {q : ℝ → ℝ}
    (W : IsTangencyAt G (fun _ u => r * Real.sin u) a i₀ u₀ q ρ) :
    ∀ᶠ c in 𝓝 (0 : ℝ), ∀ z : End (𝟙_ C),
      IsTransverse a (fun i u => G i (u, c * (r * Real.sin u))) →
      IsTransverse a (fun i u => G i (u, -c * (r * Real.sin u))) →
      HasPairValue P F A H₁ H₂ (fun j => range (a j))
        (fun i => range fun u => G i (u, -c * (r * Real.sin u))) z →
      HasPairValue P F A H₁ H₂ (fun j => range (a j))
        (fun i => range fun u => G i (u, c * (r * Real.sin u))) z := by
  have hπ : ∀ i j s, a j s ≠ G i (π, 0) := fun i j s => W.ne_of_eq_zero i j s π (by simp)
  have h0 : ∀ i j s, a j s ≠ G i (0, 0) := fun i j s => W.ne_of_eq_zero i j s 0 (by simp)
  have hno := not_subset_of_isTangencyAt hG ha W
  obtain ⟨h₁, h₂, hh₁, hp₁, hh₂, hp₂, hsum, hz₁, hz₂, hmid⟩ := exists_waveSplit hG ha
    (contDiff_const.mul Real.contDiff_sin) (fun u => by simp) (h := fun u => r * Real.sin u) h0
  have h1 := HasPairValue.eventually_graph (P := P) (F := F) (H₁ := H₁) (H₂ := H₂) hside
    ha hG hh₁ hp₁ hh₂ hp₂ hz₁ h0 hno
  have h2 := HasPairValue.eventually_graph (P := P) (F := F) (H₁ := H₁) (H₂ := H₂) hside
    ha hG hh₂ hp₂ hh₁ hp₁ hz₂ hπ hno
  have hlim : ∀ f : ℝ → ℝ × ℝ × ℝ, Continuous f → f 0 = 0 → Tendsto f (𝓝 0) (𝓝 0) :=
    fun f hf h => by simpa only [h] using hf.tendsto 0
  filter_upwards [hmid,
    (hlim (fun c => (-c, c, -c)) (by fun_prop) (by simp only [neg_zero]; rfl)).eventually h1,
    (hlim (fun c => (-c, c, c)) (by fun_prop) (by simp only [neg_zero]; rfl)).eventually h2]
    with c hc hc1 hc2 z ht ht' hz
  have e1 : ∀ u, -c * h₁ u + -c * h₂ u = -c * (r * Real.sin u) := fun u => by rw [← mul_add, hsum]
  have e2 : ∀ u, -c * h₂ u + c * h₁ u = c * h₁ u + -c * h₂ u := fun u => add_comm _ _
  have e3 : ∀ u, c * h₂ u + c * h₁ u = c * (r * Real.sin u) := fun u => by
    rw [← mul_add, add_comm, hsum]
  simp only [e1] at hc1
  simp only [e2, e3] at hc2
  exact hc2 z (hc ht) ht (hc1 z ht' (hc ht) hz)

end FurtherProofs.KuperbergFramed
