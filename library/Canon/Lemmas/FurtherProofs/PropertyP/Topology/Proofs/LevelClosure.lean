/-
Closed surfaces that contain the level of a map to the circle away from a side.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.PairingTransfer
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CollarMaps
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.SlowFlow

/-!
# Closures of a level

A flow that turns a map `E` to the circle and stops at a side moves the fibre over `1` to a surface
that contains the level `-1` away from the side.  Upwards and downwards this gives two surfaces.
They have the level in common, and so do the pairings of maps to the circle on them, if one of the
maps is `1` next to the side.

## Main definitions

* `FurtherProofs.PropertyP.IsLevelClosure`

## Main results

* `FurtherProofs.PropertyP.IsSlowFlow.isLevelClosure`
* `FurtherProofs.PropertyP.IsLevelClosure.exists_curve`
* `FurtherProofs.PropertyP.IsLevelClosure.exists_sign`
-/

noncomputable section

open Set Filter Function Topology Complex
open scoped Manifold ContDiff ComplexConjugate

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  {H : N → ℝ} {E b : N → ℂ} {φ : ℝ → N → N} {J : S × ℝ → N} {ρ : ℝ} {j j' : S → N}

/-- An embedded surface that contains the level `-1` of the map `E` where the function `H` vanishes,
and is contained there in the level. -/
structure IsLevelClosure (H : N → ℝ) (E : N → ℂ) (j : S → N) : Prop where
  contMDiff : ContMDiff (𝓡 2) (𝓡 3) ∞ j
  exists_leftInverse : ∃ L : N → S, ∀ s, L (j s) = s ∧ ContMDiffAt (𝓡 3) (𝓡 2) ∞ L (j s)
  apply_eq : ∀ s, H (j s) = 0 → E (j s) = -1
  exists_eq : ∀ y, E y = -1 → H y = 0 → ∃ s, j s = y

/-- **The fibre over `1`, moved to the angle `π`, contains the level `-1`.** -/
theorem IsSlowFlow.isLevelClosure [Nonempty S] (hφ : IsSlowFlow H E φ) (hJ : IsCollar E J ρ)
    (hρ : ρ ≤ Real.pi) : IsLevelClosure H E fun s => φ Real.pi (J (s, 0)) := by
  have h0 : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨neg_lt_zero.2 hJ.pos, hJ.pos⟩
  have hE0 : ∀ s, E (J (s, 0)) = 1 := fun s => by simp [hJ.apply_eq s 0 h0]
  have hφs : ∀ t, ContMDiff (𝓡 3) (𝓡 3) ∞ (φ t) := fun t =>
    hφ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have hinv : ∀ t x, φ (-t) (φ t x) = x := fun t x => by
    rw [← hφ.add, neg_add_cancel, hφ.zero]
  obtain ⟨r, hrJ, hr⟩ := hJ.exists_projection hρ
  refine ⟨(hφs _).comp (hJ.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)),
    ⟨r ∘ φ (-Real.pi), fun s => ⟨?_, ?_⟩⟩, fun s hs => ?_, fun y hy hy0 => ?_⟩
  · rw [comp_apply, hinv, hrJ s 0 h0]
  · refine ContMDiffAt.comp _ ?_ (hφs _ _)
    rw [hinv]
    exact (hr _ (by rw [hE0, arg_one, abs_zero]; exact hJ.pos)).2
  · have h1 := hφ.arrive (x := J (s, 0)) (θ := 0) le_rfl Real.pi_pos.le (zero_add _).le
      (by rw [hE0]; simp) hs (right_mem_Icc.2 Real.pi_pos.le)
    rw [h1.2, zero_add, exp_pi_mul_I]
  · have h1 := hφ.reverse.leave (x := y) (by simp [hy]) hy0 (right_mem_Icc.2 Real.pi_pos.le)
    have h2 : E (φ (-Real.pi) y) = 1 := by
      rw [exp_pi_mul_I, neg_neg] at h1
      simpa using congrArg conj h1.2
    obtain ⟨s, hs⟩ := hJ.exists_eq (φ (-Real.pi) y) (by rw [h2, arg_one, abs_zero]; exact hJ.pos)
    rw [h2, arg_one] at hs
    refine ⟨s, ?_⟩
    simp only [hs]
    simpa using hinv (-Real.pi) y

namespace IsLevelClosure

/-- The level `-1` of the conjugate map is the same. -/
theorem of_conj (hj : IsLevelClosure H (fun x => conj (E x)) j) : IsLevelClosure H E j :=
  have h1 : ∀ x, conj (E x) = -1 ↔ E x = -1 := fun x => by
    rw [← (starRingEnd ℂ).injective.eq_iff (a := E x), map_neg, map_one]
  ⟨hj.contMDiff, hj.exists_leftInverse, fun s hs => (h1 _).1 (hj.apply_eq s hs),
    fun y hy => hj.exists_eq y ((h1 _).2 hy)⟩

/-- The surface is embedded. -/
theorem injective (hj : IsLevelClosure H E j) : Injective j := by
  obtain ⟨L, hL⟩ := hj.exists_leftInverse
  exact LeftInverse.injective (g := L) fun s => (hL s).1

/-- The surface is immersed. -/
theorem injective_mfderiv (hj : IsLevelClosure H E j) (s : S) :
    Injective (mfderiv (𝓡 2) (𝓡 3) j s) := by
  obtain ⟨L, hL⟩ := hj.exists_leftInverse
  have h1 := ((hL s).2.mdifferentiableAt (by simp)).hasMFDerivAt.comp s
    (hj.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 : HasMFDerivAt (𝓡 2) (𝓡 2) (L ∘ j) s
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) :=
    (hasMFDerivAt_id s).congr_of_eventuallyEq (.of_forall fun s => (hL s).1)
  exact LeftInverse.injective (g := mfderiv (𝓡 3) (𝓡 2) L (j s)) fun v =>
    DFunLike.congr_fun (hasMFDerivAt_unique h1 h2) v

/-- **The level of a second map.**  If a map `c` is `-1` inside the level along a closed curve, it
is so on the surface. -/
theorem exists_curve (hj : IsLevelClosure H E j) {c : N → ℂ} (hE : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ E)
    (hc : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ c) (hcH : ∀ y, c y = -1 → ∀ᶠ z in 𝓝 y, H z = 0)
    (hEc : ∀ x, E x = -1 → c x = -1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
      (fun y => ((E y).im, (c y).im)) x)) {β : ℝ → N}
    (hβ : IsClosedCurve {x | E x = -1 ∧ c x = -1} β) (hβi : InjOn β (Ico 0 1))
    (hβr : range β = {x | E x = -1 ∧ c x = -1}) {n : ℤ} (hβb : HasDegree b β n) :
    (∀ s, c (j s) = -1 → mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (c ∘ j) s ≠ 0) ∧
      ∃ γ : ℝ → S, IsClosedCurve {s | (c ∘ j) s = -1} γ ∧ InjOn γ (Ico 0 1) ∧
        range γ = {s | (c ∘ j) s = -1} ∧ HasDegree (b ∘ j) γ n := by
  obtain ⟨L, hL⟩ := hj.exists_leftInverse
  have hcE : ∀ s, c (j s) = -1 → E (j s) = -1 := fun s hs => hj.apply_eq s (hcH _ hs).self_of_nhds
  have hβj : ∀ t, j (L (β t)) = β t := fun t => by
    have h1 := hβ.mem t
    obtain ⟨s, hs⟩ := hj.exists_eq (β t) h1.1 (hcH _ h1.2).self_of_nhds
    rw [← hs, (hL s).1]
  refine ⟨fun s hs h0 => ?_, L ∘ β, ⟨?_, fun t => ?_, fun t => ?_⟩, fun t ht t' ht' h => ?_, ?_, ?_⟩
  · let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 2) (𝓡 3) j s
    let B : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ :=
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((E y).im, (c y).im)) (j s)
    have hBs : Surjective B := hEc _ (hcE s hs) hs
    have h1 : HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ((fun y => ((E y).im, (c y).im)) ∘ j) s (B.comp D) :=
      (((imCLM.contDiff.comp_contMDiff hE).prodMk_space (imCLM.contDiff.comp_contMDiff hc)
        |>.mdifferentiableAt (by simp)).hasMFDerivAt).comp s
        (hj.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 : HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ((fun y => ((E y).im, (c y).im)) ∘ j) s 0 := by
      have h3 : HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℂ) (c ∘ j) s 0 :=
        h0 ▸ ((hc.comp hj.contMDiff).mdifferentiableAt (by simp)).hasMFDerivAt
      have h4 := (((0 : ℂ →L[ℝ] ℝ).prod imCLM).hasMFDerivAt (x := (c ∘ j) s)).comp s h3
      refine (h4.congr_mfderiv (ContinuousLinearMap.comp_zero _)).congr_of_eventuallyEq ?_
      filter_upwards [hj.contMDiff.continuous.continuousAt.eventually (hcH _ hs)] with y hy
      simp [hj.apply_eq y hy]
    have h3 : LinearMap.range D.toLinearMap ≤ LinearMap.ker B.toLinearMap := by
      rintro _ ⟨v, rfl⟩
      exact DFunLike.congr_fun (hasMFDerivAt_unique h1 h2) v
    have h4 := Submodule.finrank_mono h3
    have h5 := LinearMap.finrank_range_add_finrank_ker B.toLinearMap
    have h6 : LinearMap.range B.toLinearMap = ⊤ := LinearMap.range_eq_top.2 hBs
    have h7 : Module.finrank ℝ (LinearMap.range D.toLinearMap) = 2 :=
      (LinearMap.finrank_range_of_inj (hj.injective_mfderiv s)).trans finrank_euclideanSpace_fin
    rw [h6, finrank_top, finrank_euclideanSpace_fin, Module.finrank_prod, Module.finrank_self] at h5
    omega
  · refine continuous_iff_continuousAt.2 fun t => ContinuousAt.comp ?_ hβ.continuous.continuousAt
    rw [← hβj t]
    exact (hL _).2.continuousAt
  · rw [comp_apply, hβ.periodic, comp_apply]
  · show c (j (L (β t))) = -1
    rw [hβj]
    exact (hβ.mem t).2
  · exact hβi ht ht' (by rw [← hβj t, ← hβj t', ← comp_apply (f := L), h, comp_apply])
  · ext s
    constructor
    · rintro ⟨t, rfl⟩
      show c (j (L (β t))) = -1
      rw [hβj]
      exact (hβ.mem t).2
    · intro hs
      obtain ⟨t, ht⟩ := hβr.ge ⟨hcE s hs, hs⟩
      exact ⟨t, by rw [comp_apply, ht, (hL s).1]⟩
  · obtain ⟨θ, h1, h2, h3⟩ := hβb
    exact ⟨θ, h1, h2, fun t => by rw [comp_apply, comp_apply, hβj, h3]⟩

variable [T2Space N] [CompactSpace S]

/-- A connected part of the level is connected on the surface. -/
theorem isPreconnected_preimage (hj : IsLevelClosure H E j) {W : Set N} (hW0 : ∀ y ∈ W, H y = 0)
    (hWc : IsPreconnected (W ∩ {y | E y = -1})) : IsPreconnected (j ⁻¹' W) := by
  refine (hj.contMDiff.continuous.isClosedEmbedding
    hj.injective).isInducing.isPreconnected_image.1 ?_
  convert hWc using 1
  ext y
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨hs, hj.apply_eq s (hW0 _ hs)⟩
  · rintro ⟨hy, hy1⟩
    obtain ⟨s, rfl⟩ := hj.exists_eq y hy1 (hW0 y hy)
    exact ⟨s, hy, rfl⟩

variable [IsManifold (𝓡 2) ∞ S] [T2Space S]

/-- **The pairings on two closures of a level agree up to a sign** if one of the maps is `1` outside
a closed part of the level that lies in a connected one. -/
theorem exists_sign (o : Manifold.Orientation (𝓡 2) S) (hj : IsLevelClosure H E j)
    (hj' : IsLevelClosure H E j') {W C : Set N} (hW : IsOpen W) (hW0 : ∀ y ∈ W, H y = 0)
    (hWc : IsPreconnected (W ∩ {y | E y = -1})) (hC : IsClosed C)
    (hC0 : ∀ y ∈ C, H y = 0 ∧ (E y = -1 → y ∈ W)) (hb : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ b)
    (hb1 : ∀ y, ‖b y‖ = 1) (hbC : ∀ y ∉ C, b =ᶠ[𝓝 y] fun _ => 1) :
    ∃ ε : ℝ, |ε| = 1 ∧ ∀ f : N → ℂ, ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ (f ∘ j) → (∀ s, ‖f (j s)‖ = 1) →
      ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ (f ∘ j') → (∀ s, ‖f (j' s)‖ = 1) →
      circlePairing o (f ∘ j) (b ∘ j) = ε * circlePairing o (f ∘ j') (b ∘ j') := by
  obtain ⟨L, hL⟩ := hj.exists_leftInverse
  obtain ⟨L', hL'⟩ := hj'.exists_leftInverse
  have hjc := hj.contMDiff.continuous
  have hjc' := hj'.contMDiff.continuous
  set m : S → S := L' ∘ j
  have hWE : ∀ s, j s ∈ W → E (j s) = -1 := fun s hs => hj.apply_eq s (hW0 _ hs)
  have hm : ∀ s, j s ∈ W → j' (m s) = j s := fun s hs => by
    obtain ⟨s', hs'⟩ := hj'.exists_eq (j s) (hWE s hs) (hW0 _ hs)
    simp only [m, comp_apply, ← hs', (hL' s').1]
  have hms : ∀ s, j s ∈ W → ContMDiffAt (𝓡 2) (𝓡 2) ∞ m s := fun s hs => by
    refine ContMDiffAt.comp s ?_ (hj.contMDiff s)
    rw [← hm s hs]
    exact (hL' _).2
  have hΩ : IsOpen (j ⁻¹' W) := hW.preimage hjc
  have hΩc := hj.isPreconnected_preimage hW0 hWc
  have hmd : ∀ s, j s ∈ W → IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ m s := fun s hs => by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (eventually_of_mem (hΩ.mem_nhds hs) hms) ?_
    let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡 2) (𝓡 2) m s
    let D' : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderiv (𝓡 2) (𝓡 2) (L ∘ j') (m s)
    have h1 : ContMDiffAt (𝓡 2) (𝓡 2) ∞ (L ∘ j') (m s) := by
      refine ContMDiffAt.comp _ ?_ (hj'.contMDiff _)
      rw [hm s hs]
      exact (hL s).2
    have h2 : HasMFDerivAt (𝓡 2) (𝓡 2) ((L ∘ j') ∘ m) s (D'.comp D) :=
      (h1.mdifferentiableAt (by simp)).hasMFDerivAt.comp s
        ((hms s hs).mdifferentiableAt (by simp)).hasMFDerivAt
    have h3 : HasMFDerivAt (𝓡 2) (𝓡 2) ((L ∘ j') ∘ m) s
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) := by
      refine (hasMFDerivAt_id s).congr_of_eventuallyEq ?_
      filter_upwards [hΩ.mem_nhds hs] with y hy
      simp only [comp_apply, hm y hy, (hL y).1, id_eq]
    have h4 : Injective D := LeftInverse.injective (g := D') fun v =>
      congrArg (fun A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => A v)
        (hasMFDerivAt_unique h2 h3)
    exact ⟨h4, LinearMap.injective_iff_surjective (f := D.toLinearMap).1 h4⟩
  obtain ⟨ε, hε, h⟩ := exists_sign_circlePairing o (K := j ⁻¹' C) hΩ hΩc hmd
    (fun s hs s' hs' h => hj.injective (by rw [← hm s hs, h, hm s' hs']))
    (hC.preimage hjc).isCompact fun s hs => (hC0 _ hs).2 (hj.apply_eq s (hC0 _ hs).1)
  refine ⟨ε, hε, fun f hf hf1 hf' hf1' => h hf hf1 (hb.comp hj.contMDiff) (fun s => hb1 _) hf' hf1'
    (hb.comp hj'.contMDiff) (fun s => hb1 _) (fun s hs => ?_)
    (fun s hs => hjc.continuousAt.eventually (hbC _ hs)) fun s hs =>
    hjc'.continuousAt.eventually (hbC _ fun hsC => hs ?_)⟩
  · simp only [comp_apply, hm s hs, and_self]
  · obtain ⟨s', hs'⟩ := hj.exists_eq (j' s) (hj'.apply_eq s (hC0 _ hsC).1) (hC0 _ hsC).1
    refine ⟨s', by rwa [mem_preimage, hs'], ?_⟩
    simp only [m, comp_apply, hs', (hL' s).1]

end IsLevelClosure

end FurtherProofs.PropertyP

end
