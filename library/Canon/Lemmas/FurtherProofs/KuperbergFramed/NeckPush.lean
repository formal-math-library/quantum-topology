/-
A handlebody without a new handle is pushed into the handlebody with the handle.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.FurtherProofs.KuperbergFramed.NeckCore
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The push into a handle

When a handle is attached to a handlebody in a chart, the handlebody without the handle is pushed
onto the new one without the middle disc of the handle.

## Main definitions

* `IsNeckChart h h' φ`: in the chart `φ` a handle is attached to the side `h ≤ 0` of the surface
  `h = 0`, and the side `h' ≤ 0` is the result.
* `neckPush φ J`: the push, for a stretch `J` of the ends of the neck.

## Main results

* `IsNeckChart.continuousOn_neckPush`, `IsNeckChart.bijective_mfderiv_neckPush`,
  `IsNeckChart.injOn_neckPush`, `IsNeckChart.image_neckPush`: the push is a diffeomorphism.
-/

open Set Filter
open scoped ContDiff Topology Manifold

noncomputable section

namespace FurtherProofs.KuperbergFramed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- In the chart `φ` a handle is attached to the side `h ≤ 0` of the surface `h = 0`, and the side
`h' ≤ 0` is the result. -/
structure IsNeckChart (h h' : M → ℝ) (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))) :
    Prop where
  mem_maximalAtlas : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M
  subset_target : neckBox ⊆ φ.target
  sign_cut : ∀ q ∈ neckBox, SignType.sign (h (φ.symm q)) = SignType.sign (neckCut q)
  sign_neck : ∀ q ∈ neckBox, SignType.sign (h' (φ.symm q)) = SignType.sign (neck q)
  sign_out : ∀ p ∉ φ.symm '' neckBox, SignType.sign (h' p) = SignType.sign (h p)

open Classical in
/-- The stretch `J` of the ends of a neck in the chart `φ`. -/
def neckPush (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (J : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (p : M) : M :=
  if p ∈ φ.symm '' neckBox then φ.symm (J (φ p)) else p

namespace IsNeckChart

variable {h h' : M → ℝ} {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))} {s : ℝ}
  {J : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- The push in the chart. -/
theorem neckPush_apply (hφ : IsNeckChart h h' φ) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ neckBox) : neckPush φ J (φ.symm q) = φ.symm (J q) := by
  rw [neckPush, if_pos (mem_image_of_mem _ hq), φ.right_inv (hφ.subset_target hq)]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
theorem neckPush_of_notMem {p : M} (hp : p ∉ φ.symm '' neckBox) : neckPush φ J p = p :=
  if_neg hp

theorem apply_nonpos_iff (hφ : IsNeckChart h h' φ) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ neckBox) : h (φ.symm q) ≤ 0 ↔ neckCut q ≤ 0 := by
  rw [← sign_nonpos_iff, hφ.sign_cut q hq, sign_nonpos_iff]

theorem apply_neg_iff (hφ : IsNeckChart h h' φ) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ neckBox) : h (φ.symm q) < 0 ↔ neckCut q < 0 := by
  rw [← sign_eq_neg_one_iff, hφ.sign_cut q hq, sign_eq_neg_one_iff]

/-- The surface changes in the core only. -/
theorem sign_eq (hφ : IsNeckChart h h' φ) (hs : 0 < s) {p : M} (hp : p ∉ φ.symm '' neckCore s) :
    SignType.sign (h' p) = SignType.sign (h p) := by
  by_cases hb : p ∈ φ.symm '' neckBox
  · obtain ⟨q, hq, rfl⟩ := hb
    rw [hφ.sign_cut q hq, hφ.sign_neck q hq]
    by_cases h1 : 1 / 2 ≤ |q 2|
    · rw [neckCut_eq_neck h1]
    · have h2 : 0 < neck q ∨ neckCut q < -s := by
        by_contra h2
        push Not at h2 h1
        exact hp (mem_image_of_mem _ ⟨h2.1, h2.2, h1.le.trans (by norm_num)⟩)
      have h3 := neck_le_neckCut q
      rcases h2 with h2 | h2
      · rw [sign_pos h2, sign_pos (h2.trans_le h3)]
      · rw [sign_neg (by linarith), sign_neg (by linarith)]
  · exact hφ.sign_out p hb

/-- A point of the handlebody is in the chart or stays. -/
theorem exists_of_neckPush_ne (hφ : IsNeckChart h h' φ) {p : M} (hp : h p ≤ 0)
    (hne : neckPush φ J p ≠ p) : ∃ q ∈ neckBox, neckCut q ≤ 0 ∧ φ.symm q = p := by
  by_contra hc
  refine hne (neckPush_of_notMem ?_)
  rintro ⟨q, hq, rfl⟩
  exact hc ⟨q, hq, (hφ.apply_nonpos_iff hq).1 hp, rfl⟩

/-- **A point of the handlebody stays or moves to a point of the core.** -/
theorem neckPush_eq_or_mem (hφ : IsNeckChart h h' φ) (hJ : IsNeckSqueeze s J) (hs : 0 < s) {p : M}
    (hp : h p ≤ 0) : neckPush φ J p = p ∨ neckPush φ J p ∈ φ.symm '' neckCore s := by
  by_contra hc
  push Not at hc
  obtain ⟨q, hq, hq0, rfl⟩ := hφ.exists_of_neckPush_ne hp hc.1
  rw [hφ.neckPush_apply hq] at hc
  exact (hJ.eq_or_mem_neckCore hs hq0).elim (fun e => hc.1 (congrArg φ.symm e))
    fun e => hc.2 (mem_image_of_mem _ e)

/-- A point of the handlebody off the core stays. -/
theorem neckPush_eq_self (hφ : IsNeckChart h h' φ) (hJ : IsNeckSqueeze s J) {p : M}
    (hp : h p ≤ 0) (hc : p ∉ φ.symm '' neckCore s) : neckPush φ J p = p := by
  by_contra hne
  obtain ⟨q, hq, hq0, rfl⟩ := hφ.exists_of_neckPush_ne hp hne
  rw [hφ.neckPush_apply hq, hJ.eq_self hq0 fun h => hc (mem_image_of_mem _ h)] at hne
  exact hne rfl

/-- The box in the chart is closed. -/
theorem isCompact_image [T2Space M] (hφ : IsNeckChart h h' φ) {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hK : IsClosed K) (hKb : K ⊆ neckBox) : IsCompact (φ.symm '' K) :=
  (isCompact_neckBox.of_isClosed_subset hK hKb).image_of_continuousOn
    (φ.continuousOn_symm.mono (hKb.trans hφ.subset_target))

/-- Points of the core are inner points of the box. -/
theorem image_neckBox_mem_nhds (hφ : IsNeckChart h h' φ) {p : M} (hp : p ∈ φ.symm '' neckCore s) :
    φ.symm '' neckBox ∈ 𝓝 p := by
  obtain ⟨q, hq, rfl⟩ := hp
  exact φ.symm.image_mem_nhds (hφ.subset_target (neckCore_subset s hq)) (neckBox_mem_nhds hq)

/-- Near a point of the handlebody off the core the push does nothing. -/
theorem eventually_neckPush_eq [T2Space M] (hφ : IsNeckChart h h' φ) (hJ : IsNeckSqueeze s J)
    {p : M} (hp : p ∉ φ.symm '' neckCore s) :
    ∀ᶠ p' in 𝓝 p, h p' ≤ 0 → neckPush φ J p' = p' := by
  have h1 := (hφ.isCompact_image (isClosed_neckCore s) (neckCore_subset s)).isClosed
  filter_upwards [h1.isOpen_compl.mem_nhds hp] with p' hb' hp' using hφ.neckPush_eq_self hJ hp' hb'

/-- **The push is continuous** on the handlebody. -/
theorem continuousOn_neckPush [T2Space M] (hφ : IsNeckChart h h' φ) (hJ : IsNeckSqueeze s J)
    (hs : 0 < s) : ContinuousOn (neckPush φ J) {p | h p ≤ 0} := by
  intro p hp
  by_cases hc : p ∈ φ.symm '' neckCore s
  · have hnhds := hφ.image_neckBox_mem_nhds hc
    obtain ⟨q, hq, rfl⟩ := hc
    have hqb := neckCore_subset s hq
    have hq0 := (hφ.apply_nonpos_iff hqb).1 hp
    have hqt := hφ.subset_target hqb
    have hq' : φ (φ.symm q) = q := φ.right_inv hqt
    have h2 : Tendsto (J ∘ φ) (𝓝[{p | h p ≤ 0}] (φ.symm q)) (𝓝 (J q)) := by
      refine Tendsto.comp (hJ.continuousOn q hq0) (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · have h1 := (φ.continuousAt (φ.map_target hqt)).tendsto
        rw [hq'] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hnhds] with p' hp' hb'
        obtain ⟨q', hq'b, rfl⟩ := hb'
        rw [φ.right_inv (hφ.subset_target hq'b)]
        exact (hφ.apply_nonpos_iff hq'b).1 hp'
    have h3 := (φ.continuousAt_symm (hφ.subset_target (hJ.mem_neckBox hs hq0 hqb))).tendsto.comp h2
    rw [ContinuousWithinAt, hφ.neckPush_apply hqb]
    refine h3.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds hnhds] with p' hb'
    rw [neckPush, if_pos hb']
    rfl
  · refine continuousWithinAt_id.congr_of_eventuallyEq ?_ (hφ.neckPush_eq_self hJ hp hc)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (hφ.eventually_neckPush_eq hJ hc)] with p' h1 h2 using h2 h1

/-- The push near an inner point of the core. -/
theorem neckPush_eventuallyEq (hφ : IsNeckChart h h' φ) {p : M} (hp : p ∈ φ.symm '' neckCore s) :
    neckPush φ J =ᶠ[𝓝 p] φ.symm ∘ J ∘ φ := by
  filter_upwards [hφ.image_neckBox_mem_nhds hp] with p' hb'
  rw [neckPush, if_pos hb']
  rfl

/-- **The push is a local diffeomorphism** inside the handlebody. -/
theorem bijective_mfderiv_neckPush [T2Space M] [IsManifold (𝓡 3) ∞ M] (hφ : IsNeckChart h h' φ)
    (hh : Continuous h) (hJ : IsNeckSqueeze s J) (hs : 0 < s) {p : M} (hp : h p < 0) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ (neckPush φ J) p ∧
      Function.Bijective (mfderiv (𝓡 3) (𝓡 3) (neckPush φ J) p) := by
  by_cases hc : p ∈ φ.symm '' neckCore s
  · have he := hφ.neckPush_eventuallyEq (J := J) hc
    obtain ⟨q, hq, rfl⟩ := hc
    have hqb := neckCore_subset s hq
    have hq0 := (hφ.apply_neg_iff hqb).1 hp
    have hqt := hφ.subset_target hqb
    have hq' : φ (φ.symm q) = q := φ.right_inv hqt
    have hJt := hφ.subset_target (hJ.mem_neckBox hs hq0.le hqb)
    have hs1 := contMDiffOn_of_mem_maximalAtlas hφ.mem_maximalAtlas
    have hs2 := contMDiffOn_symm_of_mem_maximalAtlas hφ.mem_maximalAtlas
    have h1 : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ (φ.symm q) :=
      Manifold.isLocalDiffeomorphAt_of_symm_contMDiffOn φ hs1 hs2 (φ.map_target hqt)
    have h2 : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ.symm (J (φ (φ.symm q))) :=
      hq'.symm ▸ Manifold.isLocalDiffeomorphAt_of_symm_contMDiffOn φ.symm hs2
        (by rwa [φ.symm_symm]) hJt
    obtain ⟨hJs, hJb⟩ := hJ.smooth _ (show neckCut (φ (φ.symm q)) < 0 by rwa [hq'])
    have h3 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (J ∘ φ) (φ.symm q) := hJs.contMDiffAt.comp _ h1.contMDiffAt
    refine ⟨(h2.contMDiffAt.comp (φ.symm q) h3).congr_of_eventuallyEq he, ?_⟩
    have hd := (((h2.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt).comp (φ.symm q)
      ((hJs.differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt.comp (φ.symm q)
        (h1.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt)).congr_of_eventuallyEq he
    rw [hd.mfderiv]
    exact (h2.mfderivToContinuousLinearEquiv (by simp)).bijective.comp
      (hJb.comp (h1.mfderivToContinuousLinearEquiv (by simp)).bijective)
  · have he : neckPush φ J =ᶠ[𝓝 p] id := by
      filter_upwards [hφ.eventually_neckPush_eq hJ hc, hh.continuousAt (gt_mem_nhds hp)]
        with p' h1 h2 using h1 (le_of_lt h2)
    refine ⟨contMDiffAt_id.congr_of_eventuallyEq he, ?_⟩
    rw [he.mfderiv_eq, mfderiv_id]
    exact Function.bijective_id

/-- **The push is injective** inside the handlebody. -/
theorem injOn_neckPush (hφ : IsNeckChart h h' φ) (hJ : IsNeckSqueeze s J) (hs : 0 < s) :
    InjOn (neckPush φ J) {p | h p < 0} := by
  have key : ∀ p p', h p < 0 → h p' < 0 → p ∈ φ.symm '' neckBox →
      neckPush φ J p = neckPush φ J p' → p = p' := fun p p' hp hp' hb he => by
    obtain ⟨q, hq, rfl⟩ := hb
    have hq0 := (hφ.apply_neg_iff hq).1 hp
    have hJq := hJ.mem_neckBox hs hq0.le hq
    rw [hφ.neckPush_apply hq] at he
    by_cases hb' : p' ∈ φ.symm '' neckBox
    · obtain ⟨q', hq', rfl⟩ := hb'
      have hq0' := (hφ.apply_neg_iff hq').1 hp'
      rw [hφ.neckPush_apply hq'] at he
      exact congrArg φ.symm (hJ.injOn hq0 hq0' (φ.symm.injOn (hφ.subset_target hJq)
        (hφ.subset_target (hJ.mem_neckBox hs hq0'.le hq')) he))
    · rw [neckPush_of_notMem hb'] at he
      exact absurd (he ▸ mem_image_of_mem _ hJq) hb'
  intro p hp p' hp' he
  by_cases hb : p ∈ φ.symm '' neckBox
  · exact key p p' hp hp' hb he
  · by_cases hb' : p' ∈ φ.symm '' neckBox
    · exact (key p' p hp' hp hb' he.symm).symm
    · rwa [neckPush_of_notMem hb, neckPush_of_notMem hb'] at he

/-- **The push is onto** the inside of the new handlebody without the middle disc. -/
theorem image_neckPush (hφ : IsNeckChart h h' φ) (hJ : IsNeckSqueeze s J) (hs : 0 < s) :
    neckPush φ J '' {p | h p < 0} = {p | h' p < 0} \ φ.symm '' {q | neck q ≤ 0 ∧ q 2 = 0} := by
  have hdisc : {q | neck q ≤ 0 ∧ q 2 = 0} ⊆ neckBox := by
    rintro q ⟨h1, h2⟩
    refine ⟨?_, by rw [h2, abs_zero]; norm_num⟩
    rw [neck, h2] at h1
    linarith
  have hneg : ∀ q ∈ neckBox, h' (φ.symm q) < 0 ↔ neck q < 0 := fun q hq => by
    rw [← sign_eq_neg_one_iff, hφ.sign_neck q hq, sign_eq_neg_one_iff]
  have hout : ∀ p ∉ φ.symm '' neckBox, h' p < 0 ↔ h p < 0 := fun p hp => by
    rw [← sign_eq_neg_one_iff, hφ.sign_out p hp, sign_eq_neg_one_iff]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨p, hp, rfl⟩
    by_cases hb : p ∈ φ.symm '' neckBox
    · obtain ⟨q, hq, rfl⟩ := hb
      have hq0 := (hφ.apply_neg_iff hq).1 hp
      have hJq := hJ.mem_neckBox hs hq0.le hq
      have h1 : J q ∈ {q | neck q < 0 ∧ q 2 ≠ 0} := hJ.image ▸ mem_image_of_mem J hq0
      rw [hφ.neckPush_apply hq]
      refine ⟨(hneg _ hJq).2 h1.1, ?_⟩
      rintro ⟨q', hq', he⟩
      rw [φ.symm.injOn (hφ.subset_target (hdisc hq')) (hφ.subset_target hJq) he] at hq'
      exact h1.2 hq'.2
    · rw [neckPush_of_notMem hb]
      exact ⟨(hout p hb).2 hp, fun h => hb (image_mono hdisc h)⟩
  · rintro p ⟨hp, hd⟩
    by_cases hb : p ∈ φ.symm '' neckBox
    · obtain ⟨q, hq, rfl⟩ := hb
      have hq0 := (hneg q hq).1 hp
      have h1 : q ∈ J '' {q | neckCut q < 0} :=
        hJ.image.symm ▸ ⟨hq0, fun h => hd (mem_image_of_mem _ ⟨hq0.le, h⟩)⟩
      obtain ⟨q', hq', rfl⟩ := h1
      have hq'b : q' ∈ neckBox := by
        by_cases hc : q' ∈ neckCore s
        · exact neckCore_subset s hc
        · exact hJ.eq_self (le_of_lt hq') hc ▸ hq
      exact ⟨φ.symm q', (hφ.apply_neg_iff hq'b).2 hq', hφ.neckPush_apply hq'b⟩
    · exact ⟨p, (hout p hb).1 hp, neckPush_of_notMem hb⟩

/-- The surface goes to the surface and to the disc. -/
theorem neckPush_of_eq_zero (hφ : IsNeckChart h h' φ) (hJ : IsNeckSqueeze s J) (hs : 0 < s) {p : M}
    (hp : h p = 0) : h' (neckPush φ J p) = 0 ∨
      neckPush φ J p ∈ φ.symm '' {q | neck q < 0 ∧ q 2 = 0} := by
  by_cases hb : p ∈ φ.symm '' neckBox
  · obtain ⟨q, hq, rfl⟩ := hb
    have hq0 : neckCut q = 0 := by
      rw [← sign_eq_zero_iff, ← hφ.sign_cut q hq, sign_eq_zero_iff, hp]
    rw [hφ.neckPush_apply hq]
    refine (hJ.wall q hq0).imp (fun h1 => ?_) fun h1 => mem_image_of_mem _ h1
    rw [← sign_eq_zero_iff, hφ.sign_neck _ (hJ.mem_neckBox hs hq0.le hq), sign_eq_zero_iff, h1]
  · rw [neckPush_of_notMem hb, ← sign_eq_zero_iff, hφ.sign_out p hb, sign_eq_zero_iff]
    exact .inl hp

end IsNeckChart

end FurtherProofs.KuperbergFramed

end
