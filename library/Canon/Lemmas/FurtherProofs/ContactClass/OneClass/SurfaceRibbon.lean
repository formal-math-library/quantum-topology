/-
Functions that measure the distance from loops on a surface.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.LoopSystem

/-!
# Functions about loops on a surface

Near some loops at a point of a closed surface there is a function that vanishes on them only and
has no critical points off them.

## Main definitions

* `FurtherProofs.ContactClass.IsSurfaceRibbon S Γ V ε ρ f`: the function `f` on the open set `V`
  about the loops `Γ`.

## Main results

* `FurtherProofs.ContactClass.IsLoopSystem.exists_isSurfaceRibbon`: the function.
-/

open Set Function Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.ContactClass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- On the open set `V` the function `f` measures how far a point of a surface is from the loops
`Γ`: it has no critical points near them off them, and it is the distance from the middle line in a
square of the strips `S i`. -/
structure IsSurfaceRibbon {κ : Type*} (S : κ → ℝ × ℝ → X) (Γ V : Set X) (ε ρ : ℝ) (f : X → ℝ) :
    Prop where
  isOpen : IsOpen V
  subset : Γ ⊆ V
  continuous : Continuous f
  nonneg : ∀ x, 0 ≤ f x
  eq_zero_iff : ∀ x ∈ V, f x = 0 ↔ x ∈ Γ
  isCompact : IsCompact {x ∈ V | f x ≤ ε}
  contMDiffAt : ∀ x ∈ V, 0 < f x → ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f x
  mfderiv_ne_zero : ∀ x ∈ V, 0 < f x → mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x ≠ 0
  apply_square : ∀ i, ∀ p ∈ Icc (1 / 2 - ρ) (1 / 2 + ρ) ×ˢ Icc (-ρ) ρ,
    S i p ∈ V ∧ f (S i p) = |p.1 - 1 / 2|

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The square root of a function that is positive and not critical. -/
theorem mfderiv_sqrt_ne_zero {F : X → ℝ} {z : X} (h0 : 0 < F z)
    (hF : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ F z) (h : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) F z ≠ 0) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun z => √(F z)) z ∧
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun z => √(F z)) z ≠ 0 := by
  have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun z => √(F z)) z :=
    ((Real.contDiffAt_sqrt h0.ne').contMDiffAt).comp z hF
  refine ⟨h1, fun hc => h ?_⟩
  have h2 : F =ᶠ[𝓝 z] (fun t : ℝ => t ^ 2) ∘ fun z => √(F z) := by
    filter_upwards [hF.continuousAt.eventually (lt_mem_nhds h0)] with y hy
    exact (Real.sq_sqrt hy.le).symm
  have h3 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t ^ 2) √(F z) :=
    (differentiableAt_pow 2).mdifferentiableAt
  have h4 := mfderiv_comp z h3 (h1.mdifferentiableAt (by simp))
  rw [hc] at h4
  exact h2.mfderiv_eq.trans (h4.trans (ContinuousLinearMap.comp_zero _))

/-- The squares about a point are small. -/
theorem eventually_square_subset {W : Set (ℝ × ℝ)} {c d : ℝ} (hW : W ∈ 𝓝 (c, d)) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), Icc (c - ρ) (c + ρ) ×ˢ Icc (d - ρ) (d + ρ) ⊆ W := by
  obtain ⟨r, hr, hrW⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hW
  filter_upwards [Ioc_mem_nhdsGT hr] with ρ hρ
  refine Subset.trans ?_ hrW
  rw [← closedBall_prod_same, Real.closedBall_eq_Icc, Real.closedBall_eq_Icc]
  exact prod_mono (Icc_subset_Icc (by linarith [hρ.2]) (by linarith [hρ.2]))
    (Icc_subset_Icc (by linarith [hρ.2]) (by linarith [hρ.2]))

namespace IsLoopSystem

variable {κ : Type*} [Finite κ] {w : X} {g : κ → ℝ → X} {χ : ℂ → X} {a : κ × Bool → ℂ}
  {S : κ → ℝ × ℝ → X} (h : IsLoopSystem (E := E) g w χ a S)
include h

/-- **Functions about loops on a surface.** -/
theorem exists_isSurfaceRibbon [FiniteDimensional ℝ E] [T2Space X] [CompactSpace X] [Nonempty κ]
    (hE : Module.finrank ℝ E = 2) {N : Set X} (hN : N ∈ 𝓝ˢ (⋃ i, g i '' Icc 0 1)) {ρ₀ : ℝ}
    (hρ₀ : 0 < ρ₀) : ∃ (V : Set X) (ε ρ : ℝ) (f : X → ℝ), V ⊆ N ∧ 0 < ε ∧ 0 < ρ ∧ ρ < ρ₀ ∧
      IsSurfaceRibbon (E := E) S (⋃ i, g i '' Icc 0 1) V ε ρ f := by
  obtain ⟨F, hFc, hF0, hFΓ, hF, hFS⟩ := h.exists_function hE
  set Γ := ⋃ i, g i '' Icc 0 1 with hΓ
  have hΓc : IsCompact Γ := isCompact_iUnion fun i =>
    isCompact_Icc.image (h.contMDiff i).continuous
  -- the neighbourhood
  obtain ⟨G, hG, hΓG, hGN⟩ := mem_nhdsSet_iff_exists.1 (inter_mem hN hF)
  obtain ⟨K, hK, hΓK, hKG⟩ := exists_compact_between hΓc hG hΓG
  set V := interior K
  have hVG : ∀ z ∈ K, z ∉ Γ → 0 < F z ∧ ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ F z ∧
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) F z ≠ 0 := fun z hz hzΓ => ((hGN (hKG hz)).2).resolve_left hzΓ
  let f : X → ℝ := fun z => √(F z)
  have hf : Continuous f := Real.continuous_sqrt.comp hFc
  have hf0 : ∀ z, 0 ≤ f z := fun z => Real.sqrt_nonneg _
  have hfΓ : ∀ z ∈ K, f z = 0 ↔ z ∈ Γ := fun z hz => by
    refine ⟨fun h1 => ?_, fun h1 => by simp [f, hFΓ z h1]⟩
    by_contra hzΓ
    exact (Real.sqrt_pos.2 (hVG z hz hzΓ).1).ne' h1
  have hreg : ∀ z ∈ K, 0 < f z → ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f z ∧
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f z ≠ 0 := fun z hz hz0 => by
    have h1 := hVG z hz fun hzΓ => hz0.ne' ((hfΓ z hz).2 hzΓ)
    exact mfderiv_sqrt_ne_zero h1.1 h1.2.1 h1.2.2
  -- the squares
  have hx : ∀ i, g i (1 / 2) = S i (1 / 2, 0) := fun i => by
    obtain ⟨c, -, hc⟩ := h.exists_apply_half i
    simpa using hc.self_of_nhds
  have hSV : ∀ i, ∀ᶠ p in 𝓝 ((1 / 2 : ℝ), (0 : ℝ)), S i p ∈ V := fun i =>
    (h.isLocalDiffeomorphAt_strip i).contMDiffAt.continuousAt.eventually
      (isOpen_interior.mem_nhds (hx i ▸ hΓK (mem_iUnion.2 ⟨i, 1 / 2, by norm_num, rfl⟩)))
  obtain ⟨ρ, ⟨hρS, hρ1⟩, hρ⟩ := ((eventually_all.2 fun i => eventually_square_subset
    ((hSV i).and (hFS i))).and (nhdsWithin_le_nhds (gt_mem_nhds hρ₀)) |>.and
      self_mem_nhdsWithin).exists
  -- the size of the neighbourhood
  obtain ⟨e, he, hKe⟩ := (hK.diff isOpen_interior).exists_forall_le' hf.continuousOn (a := 0)
    fun z hz => lt_of_le_of_ne (hf0 z) fun h0 => hz.2 (hΓK ((hfΓ z hz.1).1 h0.symm))
  have hVK : V ⊆ K := interior_subset
  have h1 : {z ∈ V | f z ≤ e / 2} = K ∩ f ⁻¹' Iic (e / 2) := by
    refine Subset.antisymm (fun z hz => ⟨hVK hz.1, hz.2⟩) fun z hz => ⟨?_, hz.2⟩
    by_contra hzV
    exact ((mem_Iic.1 hz.2).trans_lt (half_lt_self he)).not_ge (hKe z ⟨hz.1, hzV⟩)
  refine ⟨V, e / 2, ρ, f, fun z hz => (hGN (hKG (hVK hz))).1, half_pos he, hρ, hρ1,
    { isOpen := isOpen_interior
      subset := hΓK
      continuous := hf
      nonneg := hf0
      eq_zero_iff := fun z hz => hfΓ z (hVK hz)
      isCompact := h1 ▸ hK.inter_right (isClosed_Iic.preimage hf)
      contMDiffAt := fun z hz hz0 => (hreg z (hVK hz) hz0).1
      mfderiv_ne_zero := fun z hz hz0 => (hreg z (hVK hz) hz0).2
      apply_square := fun i p hp => ?_ }⟩
  have h2 := hρS i (by rwa [zero_sub, zero_add])
  exact ⟨h2.1, by rw [← Real.sqrt_sq_eq_abs, ← h2.2]⟩

end IsLoopSystem

end FurtherProofs.ContactClass
