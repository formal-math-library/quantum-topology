/-
Levels that cut curves over a page so that the legs which leave them there run to the binding.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.LegDirection
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.LegFoot
import Canon.Lemmas.FurtherProofs.ContactClass.Slabs.Exit
import Canon.Lemmas.FurtherProofs.ContactClass.Slabs.Levels

/-!
# Levels for legs

Finitely many Legendrian curves near a page of an open book, in general position, are cut by levels
into slabs.  The legs that leave the curves near a level are transverse to them, do not meet the
curves in the adjacent slabs, and end in the tubes about the binding.

## Main results

* `FurtherProofs.ContactClass.IsLegFlow.exists_levels`: the levels.
-/

open Set Function Filter Topology ContactClass Manifold3 GaugeAnalysis.ContactExistence
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

/-- A vector that is dual to a one-form is independent of each vector on which this form is not
zero. -/
theorem eq_zero_of_dual {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {D : E →L[ℝ] F} {η : F [⋀^Fin 2]→L[ℝ] ℝ}
    {ℓ : F [⋀^Fin 1]→L[ℝ] ℝ} {c : ℝ} (hc : c ≠ 0) {v w : E}
    (h : ∀ w, η ![D v, D w] = c * ℓ ![D w]) (hw : ℓ ![D w] ≠ 0) {a b : ℝ}
    (hab : a • w + b • v = 0) : a = 0 ∧ b = 0 := by
  have hv : ℓ ![D v] = 0 := by
    have h1 := h v
    rw [η.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by simp)] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left hc
  have ha : a = 0 := by
    have h1 := congrArg (fun x => GrayTrick.toLinear ℓ (D x)) hab
    simp only [map_add, map_smul, map_zero, GrayTrick.toLinear_apply, hv, smul_eq_mul, mul_zero,
      add_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_right hw
  refine ⟨ha, ?_⟩
  rw [ha, zero_smul, zero_add] at hab
  refine (smul_eq_zero.1 hab).resolve_right fun h0 => hw ?_
  have h1 := h w
  rw [h0, map_zero, η.map_coord_zero 0 rfl] at h1
  exact (mul_eq_zero.1 h1.symm).resolve_left hc

variable {M : Type} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n}
  {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P]
  {d : ℕ} {e : Fin d × Bool → Fin (2 * d)} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) M} {π : M → ℂ} {T : Knot.Tube L} {H : ℝ → M → M} {j : P → M}
  {B : BandedPlane e Y} {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ} {φ : P → Y}
  {V : (x : M) → TangentSpace (𝓡 3) x} {Φ : ℝ → M → M} {S : Set M} {r c : ℝ}

/-- A curve in the page on which the Liouville form is not zero is transverse to the legs. -/
theorem IsLegFlow.eq_zero_of_add_eq_zero (hΦ : IsLegFlow π T j B lam φ V Φ S r c)
    (h : IsBookPage o π T H j B lam φ) {p : ℝ → P} {u : ℝ}
    (hp : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) p u) (hS : j (p u) ∈ S)
    (hlam : lam (φ (p u)) ![mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (φ ∘ p) u (1 : ℝ)] ≠ 0) {a b : ℝ}
    (hab : a • (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (j ∘ p) u (1 : ℝ)) +
      b • (show EuclideanSpace ℝ (Fin 3) from V (j (p u))) = 0) : a = 0 ∧ b = 0 := by
  obtain ⟨v, hv, hlv⟩ := hΦ.liouville (p u) hS
  have hj := mfderiv_comp_apply u (h.contMDiff_page.mdifferentiable (by simp) (p u)) hp (1 : ℝ)
  have hφ := mfderiv_comp_apply u (h.contMDiff_coord.mdifferentiable (by simp) (p u)) hp (1 : ℝ)
  let J : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡∂ 2) (𝓡 3) j (p u)
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡∂ 2) (𝓡 2) φ (p u)
  let w : EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) p u (1 : ℝ)
  let v' : EuclideanSpace ℝ (Fin 2) := v
  have h1 : J (a • w + b • v') = 0 := by
    rw [map_add, map_smul, map_smul]
    exact (congrArg₂ (fun x y : EuclideanSpace ℝ (Fin 3) => a • x + b • y) hj.symm hv).trans hab
  refine eq_zero_of_dual (D := D) (w := w) (v := v') hΦ.factor_pos.ne' hlv ?_
    ((h.injective_mfderiv_page (p u)) (h1.trans (map_zero J).symm))
  exact fun h2 => hlam
    ((congrArg (fun x : EuclideanSpace ℝ (Fin 2) => lam (φ (p u)) ![x]) hφ).trans h2)

variable [T2Space M]

/-- **Legs.**  Finitely many Legendrian curves over a page, in general position, are cut by levels
so that the legs which leave the curves near a level are transverse to them, do not meet the curves
in the adjacent slabs, stay off the skeleton, and end in the tubes, where they move against the
height. -/
theorem IsLegFlow.exists_levels (hΦ : IsLegFlow π T j B lam φ V Φ S r c)
    (h : IsBookPage o π T H j B lam φ) {κ : Type} [Finite κ] {C η : ℝ} (hC : 0 < C) (hη : 0 < η)
    {p : κ → ℝ → P} (hp : ∀ k, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (p k)) {t : κ → ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hpt : IsGenericSystem B lam C η (fun k => φ ∘ p k) t a b)
    (hS : ∀ k, ∀ u ∈ Icc a b, j (p k u) ∈ S) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (l : ℕ → ℝ) (δ s₀ : ℝ), 0 < δ ∧ 0 ≤ s₀ ∧
      (∀ i < N, l i + 2 * δ < l (i + 1) ∧ l (i + 1) < l i + ε) ∧
      (∀ k, ∀ u ∈ Icc a b, t k u ∈ Ioo (l 0 + δ) (l N - δ)) ∧
      (∀ i ≤ N, ∀ k, ∀ u ∈ Icc a b, |t k u - l i| ≤ δ → u ∈ Ioo a b ∧ deriv (t k) u ≠ 0 ∧
        ∀ x y : ℝ, x • (show EuclideanSpace ℝ (Fin 3) from
          mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (j ∘ p k) u (1 : ℝ)) +
            y • (show EuclideanSpace ℝ (Fin 3) from V (j (p k u))) = 0 → x = 0 ∧ y = 0) ∧
      (∀ i < N, ∀ k k', ∀ u ∈ Icc a b, ∀ u' ∈ Icc a b, ∀ s, t k u ∈ Icc (l i - δ) (l (i + 1) + δ) →
        t k' u' ∈ Icc (l i - δ) (l (i + 1) + δ) → 0 ≤ s → (s ≠ 0 → ∃ m ≤ N, |t k u - l m| ≤ δ) →
          Φ s (j (p k u)) = j (p k' u') → s = 0 ∧ t k u = t k' u') ∧
      (∀ i ≤ N, ∀ k, ∀ u ∈ Icc a b, |t k u - l i| ≤ δ → ∀ s, 0 ≤ s → ∀ p', j p' ∈ S →
        Φ s (j (p k u)) = j p' → φ p' ∉ B.skeleton) ∧
      ∀ i ≤ N, ∀ k α β, α ≤ β → (∀ u ∈ Icc α β, u ∈ Icc a b ∧ |t k u - l i| ≤ δ) →
        ∃ (m : Fin n) (E R : ℝ → ℝ), ∀ u ∈ Icc α β, ContDiffAt ℝ ∞ E u ∧ ContDiffAt ℝ ∞ R u ∧
          deriv E u * deriv (t k) u < 0 ∧
          ∀ᶠ x in 𝓝 u, 0 < R x ∧ R x ≤ r ∧ Φ s₀ (j (p k x)) = T m (E x, -(R x : ℂ)) := by
  obtain ⟨N, l, δ, hδ, hl, hlt, hnear, hclear⟩ :=
    hpt.exists_levels h.isLiouville hC hη hab (lt_min (half_pos hη) hε)
  replace hlt : ∀ i < N, l i + 2 * δ < l (i + 1) ∧ l (i + 1) < l i + η / 2 ∧ l (i + 1) < l i + ε :=
    fun i hi => ⟨(hlt i hi).1, (hlt i hi).2.trans_le (by gcongr; exact min_le_left _ _),
      (hlt i hi).2.trans_le (by gcongr; exact min_le_right _ _)⟩
  have hleg : ∀ k, ∀ u ∈ Icc a b, C * deriv (t k) u =
      -lam (φ (p k u)) ![mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (φ ∘ p k) u (1 : ℝ)] := fun k u hu =>
    (hpt.legendrian k u hu).self_of_nhds
  have hlam : ∀ i ≤ N, ∀ k, ∀ u ∈ Icc a b, |t k u - l i| ≤ δ →
      lam (φ (p k u)) ![mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (φ ∘ p k) u (1 : ℝ)] ≠ 0 := by
    intro i hi k u hu hd h0
    have h1 := hleg k u hu
    rw [h0, neg_zero] at h1
    exact (hnear i hi k u hu hd).2.1 ((mul_eq_zero.1 h1).resolve_left hC.ne')
  have hmono : ∀ i k, i < k → k ≤ N → l i + 2 * δ < l k := fun i k hik => by
    induction k, hik using Nat.le_induction with
    | base => exact fun hk => (hlt i hk).1
    | succ k hik ih => exact fun hk => by linarith [ih (Nat.le_of_succ_le hk), (hlt k hk).1]
  -- the points near the levels
  let K : Set P := ⋃ i ∈ Iic N, ⋃ k, p k '' {u ∈ Icc a b | |t k u - l i| ≤ δ}
  have hK : IsCompact K := by
    refine (finite_Iic N).isCompact_biUnion fun i hi => isCompact_iUnion fun k => ?_
    refine IsCompact.image ?_ (hp k).continuous
    have hc : ContinuousOn (fun u => |t k u - l i|) (Icc a b) := fun u hu =>
      ((hpt.contDiffAt k u hu).continuousAt.sub continuousAt_const).abs.continuousWithinAt
    exact isCompact_Icc.of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨s₀, hs₀, hs₁⟩ := hΦ.exists_forall_mem_tube hK h.contMDiff_page.continuous fun q hq => by
    obtain ⟨i, hi, hq⟩ := mem_iUnion₂.1 hq
    obtain ⟨k, u, hu, rfl⟩ := mem_iUnion.1 hq
    obtain ⟨-, -, y, v, hd, hy⟩ := hnear i hi k u hu.1 hu.2
    exact fun h0 => hd.notMem_skeleton hy (Or.inl h0)
  refine ⟨N, l, δ, s₀, hδ, hs₀, fun i hi => ⟨(hlt i hi).1, (hlt i hi).2.2⟩, hl,
    fun i hi k u hu hd => ⟨(hnear i hi k u hu hd).1, (hnear i hi k u hu hd).2.1, fun x y =>
      hΦ.eq_zero_of_add_eq_zero h ((hp k).mdifferentiableAt (by simp)) (hS k u hu)
        (hlam i hi k u hu hd)⟩, fun i hi k k' u hu u' hu' s h1 h2 hs hsm hq => ?_,
    fun i hi k u hu hd s hs p' hp' hq h0 => ?_, fun i hi k α β hαβ hu => ?_⟩
  · by_cases hs0 : s = 0
    · refine ⟨hs0, ?_⟩
      rw [hs0, hΦ.zero] at hq
      refine hpt.eq_of_eq k k' u hu u' hu' (congrArg φ (h.injective_page hq)) ?_
      rw [abs_lt]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, (hlt i hi).1, (hlt i hi).2.1]
    · obtain ⟨m, hm, hd⟩ := hsm hs0
      obtain ⟨-, -, y, v, hyv, -⟩ := hnear m hm k u hu hd
      obtain ⟨y', v', hyv', hyy, hvv, hv0⟩ :=
        hΦ.exists_hasDirection h hs (hS k u hu) (hS k' u' hu') hq hyv
      have hmi : |t k u - l i| ≤ δ ∨ |t k u - l (i + 1)| ≤ δ := by
        have hd' := abs_le.1 hd
        rcases lt_trichotomy m i with hmi | rfl | hmi
        · linarith [hmono m i hmi hi.le, h1.1]
        · exact Or.inl hd
        · rcases (Nat.succ_le_of_lt hmi).eq_or_lt with rfl | hmi
          · exact Or.inr hd
          · linarith [hmono (i + 1) m hmi hm, h1.2]
      obtain ⟨rfl, rfl⟩ := hclear i hi k k' u hu u' hu' hmi h2 y y' v v' hyv hyv' hyy hvv
      exact absurd (hv0 (hyv.unique hyv').2.symm) hs0
  · obtain ⟨-, -, y, v, hyv, hy⟩ := hnear i hi k u hu hd
    obtain ⟨y', v', hyv', hyy, -⟩ := hΦ.exists_hasDirection h hs (hS k u hu) hp' hq hyv
    exact hyv'.notMem_skeleton (fun m => hyy ▸ hy m) (Or.inl h0)
  · obtain ⟨m, E, R, hER⟩ := hΦ.exists_foot h (hp k) hαβ (fun u hu' => hS k u (hu u hu').1)
      (fun u hu' => hs₁ s₀ le_rfl _ (mem_iUnion₂.2 ⟨i, hi, mem_iUnion.2 ⟨k, u, hu u hu', rfl⟩⟩))
      fun u hu' => hlam i hi k u (hu u hu').1 (hu u hu').2
    refine ⟨m, E, R, fun u hu' => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hER u hu'
    refine ⟨h1, h2, ?_, h4⟩
    have h5 := hleg k u (hu u hu').1
    have h6 : 0 < -(C * (deriv E u * deriv (t k) u)) := by
      rw [mul_left_comm, h5, mul_neg, neg_neg]
      exact h3
    exact neg_pos.1 (pos_of_mul_pos_right (by rwa [← mul_neg] at h6) hC.le)

end FurtherProofs.ContactClass
