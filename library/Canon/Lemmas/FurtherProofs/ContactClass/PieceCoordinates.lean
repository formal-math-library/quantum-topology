/-
Coordinates of a three-manifold near pieces of the zero set of a complex function.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.TubeComparison
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Coordinates near pieces of a zero set

Let `s` be a complex function on a closed three-manifold without critical zeros.  Let some boxes of
`ℝ × ℂ` be embedded disjointly, so that `s` is on them a positive multiple of the second coordinate.
There is a map to `ℝ × ℂ` that inverts the boxes near given compact parts, and whose second
coordinate is everywhere a positive multiple of `s` and has no critical zeros.

## Main results

* `FurtherProofs.ContactClass.apply_axis_of_nonneg`: the differential of such a function on the
  axis of a box.
* `FurtherProofs.ContactClass.exists_coordinates`: the map.
-/

open Set Function
open scoped Manifold ContDiff Topology ComplexConjugate ComplexOrder

noncomputable section

namespace FurtherProofs.ContactClass

/-- The differential at a point of the axis of a submersion that is near this point a non-negative
multiple of the second coordinate. -/
theorem apply_axis_of_nonneg {φ : ℝ × ℂ → ℂ} {D : ℝ × ℂ →L[ℝ] ℂ} {u : ℝ}
    (hφ : HasFDerivAt φ D (u, 0)) (hD : Surjective D)
    (h : ∀ᶠ p in 𝓝 (u, (0 : ℂ)), ∃ c : ℝ, 0 ≤ c ∧ φ p = c • p.2) :
    D (1, 0) = 0 ∧ ∀ w : ℂ, w ≠ 0 → 0 < (D (0, w) * conj w).re := by
  classical
  let P (p : ℝ × ℂ) : Prop := ∃ c : ℝ, 0 ≤ c ∧ φ ((u, 0) + p) = c • p.2
  let ψ (p : ℝ × ℂ) : ℂ := if P p then φ ((u, 0) + p) else 0
  have ht : Filter.Tendsto (fun p : ℝ × ℂ => (u, (0 : ℂ)) + p) (𝓝 0) (𝓝 (u, 0)) := by
    simpa using (continuous_const_add (u, (0 : ℂ))).tendsto 0
  have hP : ∀ᶠ p in 𝓝 (0 : ℝ × ℂ), P p := by
    filter_upwards [ht.eventually h] with p hp
    simpa [P] using hp
  have hψ : HasFDerivAt ψ D 0 := by
    refine HasFDerivAt.congr_of_eventuallyEq (f := fun p => φ ((u, 0) + p)) ?_ ?_
    · exact (hasFDerivAt_comp_add_left _).2 (by simpa using hφ)
    · filter_upwards [hP] with p hp
      exact if_pos hp
  refine apply_core_of_nonneg hψ hD (fun t => ?_) fun w => ?_
  · by_cases hp : P (t, 0)
    · obtain ⟨c, -, hc⟩ := id hp
      rw [show ψ (t, 0) = φ ((u, 0) + (t, 0)) from if_pos hp, hc, smul_zero]
    · exact if_neg hp
  · by_cases hp : P (0, w)
    · obtain ⟨c, hc0, hc⟩ := id hp
      rw [show ψ (0, w) = φ ((u, 0) + (0, w)) from if_pos hp, hc, Complex.real_smul, mul_assoc,
        Complex.mul_conj]
      exact_mod_cast mul_nonneg hc0 (Complex.normSq_nonneg w)
    · rw [show ψ (0, w) = 0 from if_neg hp, zero_mul]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M]

/-- **Coordinates near the pieces.**  Let `s` be a positive multiple of the second coordinate on the
disjoint boxes `e k '' D k`.  There is a map `Φ` that inverts the boxes near their compact parts
`e k '' K k`, and whose second coordinate is a positive multiple of `s` without critical zeros. -/
theorem exists_coordinates {s : M → ℂ} (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ s)
    (hreg : ∀ x, s x = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) s x)) {κ : Type*} [Finite κ]
    {e : κ → ℝ × ℂ → M} {D K : κ → Set (ℝ × ℂ)} (hD : ∀ k, IsOpen (D k))
    (hK : ∀ k, IsCompact (K k)) (hKD : ∀ k, K k ⊆ D k)
    (he : ∀ k, ∀ p ∈ D k, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (e k) p)
    (hinj : ∀ k, InjOn (e k) (D k))
    (hdisj : Pairwise fun k l => Disjoint (e k '' D k) (e l '' D l))
    (hse : ∀ k, ∀ p ∈ D k, ∃ c : ℝ, 0 < c ∧ s (e k p) = c • p.2) :
    ∃ Φ : M → ℝ × ℂ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ Φ ∧
      (∀ x, ∃ c : ℝ, 0 < c ∧ (Φ x).2 = c • s x) ∧
      (∀ x, s x = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (fun x => (Φ x).2) x)) ∧
      ∀ k, ∀ p ∈ K k, ∀ᶠ r in 𝓝 p, Φ (e k r) = r := by
  let E (z : Σ k, D k) : M := e z.1 z.2
  have hE : Injective E := by
    rintro ⟨k, p⟩ ⟨l, r⟩ h
    obtain rfl : k = l := by
      by_contra hkl
      exact disjoint_left.1 (hdisj hkl) (mem_image_of_mem _ p.2) ⟨r, r.2, h.symm⟩
    exact congrArg (Sigma.mk k) (Subtype.ext (hinj k p.2 r.2 h))
  let q : M → ℝ × ℂ := extend E (fun z => z.2) 0
  have hq (k : κ) {p : ℝ × ℂ} (hp : p ∈ D k) : q (e k p) = p := hE.extend_apply _ _ ⟨k, p, hp⟩
  -- near a point of a piece the coordinates are smooth
  have hloc (k : κ) {p : ℝ × ℂ} (hp : p ∈ D k) :
      ∀ᶠ x in 𝓝 (e k p), x ∈ e k '' D k ∧ q x = (he k p hp).localInverse x := by
    have h1 := (he k p hp).localInverse_contMDiffAt.continuousAt.preimage_mem_nhds
      ((hD k).mem_nhds (by rwa [(he k p hp).localInverse_left_inv
        (he k p hp).localInverse_mem_target]))
    filter_upwards [h1, (he k p hp).localInverse_eventuallyEq_right] with x hx hx'
    have hx' : e k ((he k p hp).localInverse x) = x := hx'
    exact ⟨⟨_, hx, hx'⟩, by rw [← hq k hx, hx']⟩
  have hqs (k : κ) {p : ℝ × ℂ} (hp : p ∈ D k) :
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ q (e k p) :=
    (he k p hp).localInverse_contMDiffAt.congr_of_eventuallyEq ((hloc k hp).mono fun _ h => h.2)
  have hU : IsOpen (⋃ k, e k '' D k) := by
    refine isOpen_iUnion fun k => isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨p, hp, rfl⟩
    exact (hloc k hp).mono fun _ h => h.1
  have hA : IsCompact (⋃ k, e k '' K k) := isCompact_iUnion fun k =>
    (hK k).image_of_continuousOn fun p hp => (he k p (hKD k hp)).contMDiffAt.continuousAt
      |>.continuousWithinAt
  obtain ⟨L, hL, hAL, hLU⟩ := exists_compact_between hA hU
    (iUnion_mono fun k => image_mono (hKD k))
  obtain ⟨β, hβ1, hβ0, hβ⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡 3) (n := ⊤)
    hA.isClosed hAL
  let Φ (x : M) : ℝ × ℂ := β x • q x + (1 - β x) • ((0 : ℝ), s x)
  have hΦ (k : κ) {p : ℝ × ℂ} (hp : p ∈ D k) :
      (Φ (e k p)).2 = β (e k p) • p.2 + (1 - β (e k p)) • s (e k p) := by
    simp [Φ, hq k hp]
  have hΦL {x : M} (hx : x ∉ L) : Φ x = (0, s x) := by simp [Φ, hβ0 x hx]
  have hΦL' {x : M} (hx : x ∉ ⋃ k, e k '' D k) : Φ =ᶠ[𝓝 x] fun x => (0, s x) := by
    filter_upwards [hL.isClosed.isOpen_compl.mem_nhds fun h => hx (hLU h)] with y hy
    exact hΦL hy
  have hΦs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ Φ := by
    intro x
    have h0 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ (fun x => ((0 : ℝ), s x)) x :=
      contMDiffAt_const.prodMk_space (hs x)
    by_cases hx : x ∈ ⋃ k, e k '' D k
    · obtain ⟨k, p, hp, rfl⟩ := mem_iUnion.1 hx
      exact ((β.contMDiff _).smul (hqs k hp)).add ((contMDiffAt_const.sub (β.contMDiff _)).smul h0)
    · exact h0.congr_of_eventuallyEq (hΦL' hx)
  refine ⟨Φ, hΦs, fun x => ?_, fun x hx => ?_, fun k p hp => ?_⟩
  · by_cases hx : x ∈ ⋃ k, e k '' D k
    · obtain ⟨k, p, hp, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨c, hc, h⟩ := hse k p hp
      refine ⟨β (e k p) * c⁻¹ + (1 - β (e k p)), ?_, ?_⟩
      · rcases (hβ (e k p)).2.lt_or_eq with h1 | h1
        · have := mul_nonneg (hβ (e k p)).1 (inv_nonneg.2 hc.le)
          linarith
        · rw [h1]
          simpa using hc
      · rw [hΦ k hp, h, add_smul, mul_smul, inv_smul_smul₀ hc.ne']
    · exact ⟨1, one_pos, by rw [(hΦL' hx).eq_of_nhds, one_smul]⟩
  · by_cases hxU : x ∈ ⋃ k, e k '' D k
    · obtain ⟨k, p, hp, rfl⟩ := mem_iUnion.1 hxU
      obtain ⟨c, hc, h⟩ := hse k p hp
      obtain ⟨u, rfl⟩ : ∃ u, p = (u, 0) := ⟨p.1, Prod.ext rfl (by simpa [hx, hc.ne'] using h.symm)⟩
      let J : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (e k) (u, 0)
      have hJ : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (e k) (u, 0) J :=
        ((he k _ hp).mdifferentiableAt (by simp)).hasMFDerivAt
      have hJs : Surjective J := ((he k _ hp).mfderivToContinuousLinearEquiv (by simp)).surjective
      let S : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) s (e k (u, 0))
      have hS : HasFDerivAt (fun r => s (e k r)) (S ∘L J) (u, 0) :=
        ((hs.mdifferentiable (by simp) _).hasMFDerivAt.comp _ hJ).hasFDerivAt
      obtain ⟨-, hpos⟩ := apply_axis_of_nonneg hS ((hreg _ hx).comp hJs) (by
        filter_upwards [(hD k).mem_nhds hp] with r hr
        exact (hse k r hr).imp fun _ h => ⟨h.1.le, h.2⟩)
      let F : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
        mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (fun x => (Φ x).2) (e k (u, 0))
      have hF : HasFDerivAt (fun r => (Φ (e k r)).2) (F ∘L J) (u, 0) :=
        (((contDiff_snd.contMDiff.comp hΦs).mdifferentiable (by simp) _).hasMFDerivAt.comp _
          hJ).hasFDerivAt
      let B : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) β (e k (u, 0))
      have hB : HasFDerivAt (fun r => β (e k r)) (B ∘L J) (u, 0) :=
        ((β.contMDiff.mdifferentiable (by simp) _).hasMFDerivAt.comp _ hJ).hasFDerivAt
      have hF' := (hB.smul (hasFDerivAt_snd (𝕜 := ℝ) (p := (u, (0 : ℂ))))).add
        ((hB.const_sub 1).smul hS)
      have hFw (w : ℂ) : F (J (0, w)) =
          β (e k (u, 0)) • w + (1 - β (e k (u, 0))) • S (J (0, w)) := by
        have h1 := hF.unique (hF'.congr_of_eventuallyEq (by
          filter_upwards [(hD k).mem_nhds hp] with r hr
          exact hΦ k hr))
        have h2 := DFunLike.congr_fun h1 (0, w)
        simpa [hx] using h2
      have hinj : Injective ((F ∘L J) ∘L ContinuousLinearMap.inr ℝ ℝ ℂ) := by
        refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
        by_contra hw0
        have h1 := congrArg (fun z => (z * conj w).re) ((hFw w).symm.trans hw)
        simp only [add_mul, Complex.add_re, smul_mul_assoc, Complex.smul_re, Complex.mul_conj,
          Complex.ofReal_re, zero_mul, Complex.zero_re] at h1
        exact (convex_Ioi (0 : ℝ) (Complex.normSq_pos.2 hw0) (hpos w hw0) (hβ _).1
          (sub_nonneg.2 (hβ _).2) (add_sub_cancel _ _)).ne' h1
      exact .of_comp (g := J ∘ ContinuousLinearMap.inr ℝ ℝ ℂ)
        (LinearMap.surjective_of_injective hinj)
    · have h : (fun x => (Φ x).2) =ᶠ[𝓝 x] s := by
        filter_upwards [hΦL' hxU] with y hy
        rw [hy]
      rw [h.mfderiv_eq]
      exact hreg x hx
  · have h := (he k p (hKD k hp)).contMDiffAt.continuousAt.eventually
      (hβ1.filter_mono (nhds_le_nhdsSet (mem_iUnion.2 ⟨k, mem_image_of_mem _ hp⟩)))
    filter_upwards [h, (hD k).mem_nhds (hKD k hp)] with r hr hrD
    simp [Φ, hr, hq k hrD]

end FurtherProofs.ContactClass
