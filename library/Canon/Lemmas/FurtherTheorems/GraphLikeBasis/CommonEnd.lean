/-
Rectangles of an oriented surface which run into a region from a common end.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.FlatBands

/-!
# Rectangles with a common end

Two rectangles of an oriented surface which run into a region from the same interval of its frontier
have the same sign.

## Main results

* `FurtherTheorems.GraphLikeBasis.RunsInto.preservesAt_of_common_end`
-/

open scoped Manifold ContDiff Topology
open Set Filter Skein FurtherTheory.ColouredRelExists

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

/-- A map of the plane which is the identity on the second axis and maps the half plane next to it
to itself is positive. -/
theorem eventually_preservesAt_plane {ψ : ℝ × ℝ → ℝ × ℝ} (hψ : ContDiffAt ℝ 1 ψ 0)
    (hinj : Function.Injective (fderiv ℝ ψ 0)) (h0 : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), q.1 = 0 → ψ q = q)
    (h1 : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), 0 < q.1 → 0 < (ψ q).1) :
    ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), stdPlane.PreservesAt stdPlane ψ q := by
  refine Manifold.Orientation.PreservesAt.eventually ?_ hψ.contMDiffAt
  rw [preservesAt_plane_iff]
  have hd : HasFDerivAt ψ (fderiv ℝ ψ 0) 0 := (hψ.differentiableAt (by simp)).hasFDerivAt
  set L := fderiv ℝ ψ 0
  have hL2 : L (0, 1) = (0, 1) := by
    have h2 : HasDerivAt (fun t : ℝ => ((0, t) : ℝ × ℝ)) (0, 1) 0 :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    refine (hd.comp_hasDerivAt (0 : ℝ) h2).unique (h2.congr_of_eventuallyEq ?_)
    have h3 : Tendsto (fun t : ℝ => ((0, t) : ℝ × ℝ)) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ rfl
    filter_upwards [h3.eventually h0] with t ht using ht rfl
  have hL1 : 0 ≤ (L (1, 0)).1 := by
    have h2 : HasDerivAt (fun t : ℝ => ((t, 0) : ℝ × ℝ)) (1, 0) 0 :=
      (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
    have h3 : HasDerivAt (fun t : ℝ => (ψ (t, 0)).1) (L (1, 0)).1 0 :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => ((t, 0) : ℝ × ℝ)) (0 : ℝ) hd h2)
    have h4 : Tendsto (fun t : ℝ => ((t, 0) : ℝ × ℝ)) (𝓝[>] 0) (𝓝 0) :=
      (Continuous.tendsto' (by fun_prop) _ _ rfl).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope_zero.1 h3).mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) fun t (ht : 0 < t) => ht.ne')) ?_
    filter_upwards [h4.eventually h1, self_mem_nhdsWithin] with t ht (ht' : 0 < t)
    have h5 : ψ (0, 0) = (0, 0) := h0.self_of_nhds rfl
    simp only [zero_add, h5, sub_zero, smul_eq_mul]
    exact mul_nonneg (inv_pos.2 ht').le (ht ht').le
  have hne : (L (1, 0)).1 ≠ 0 := fun h => by
    have h2 : L (1, 0) = L (0, (L (1, 0)).2) := by
      rw [show ((0, (L (1, 0)).2) : ℝ × ℝ) = (L (1, 0)).2 • ((0, 1) : ℝ × ℝ) by simp, map_smul,
        hL2]
      exact Prod.ext (by simpa using h) (by simp)
    have h3 := congrArg Prod.fst (hinj h2)
    simp at h3
  rw [area, hL2]
  simpa using lt_of_le_of_ne hL1 hne.symm

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] {ρ : F → ℝ} {S R : ℝ × ℝ → F}

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- A rectangle which runs into a region is smooth at its inner points. -/
theorem RunsInto.contMDiffAt (hR : RunsInto ρ R) {q : ℝ × ℝ}
    (hq : q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ R q :=
  hR.contMDiffOn.contMDiffAt (mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hq)
    (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- A rectangle which runs into a region is a local diffeomorphism to first order. -/
theorem RunsInto.bijective_mfderiv (hR : RunsInto ρ R) {q : ℝ × ℝ}
    (hq : q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) :
    Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) R q) := by
  have hsub := prod_mono (Ioo_subset_Icc_self (a := (0 : ℝ)) (b := 1))
    (Ioo_subset_Icc_self (a := (-1 : ℝ)) (b := 1))
  refine bijective_of_injective_mfderiv ?_
  rw [← mfderivWithin_of_mem_nhds (mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hq) hsub)]
  exact hR.immersed q (hsub hq)

omit [T2Space F] in
/-- A rectangle which runs into a region has one sign. -/
theorem RunsInto.preservesAt (hR : RunsInto ρ R) {o : Manifold.Orientation (𝓡 2) F} {z q : ℝ × ℝ}
    (hz : z ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) (h : stdPlane.PreservesAt o R z)
    (hq : q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) : stdPlane.PreservesAt o R q :=
  h.of_isPreconnected (isPreconnected_Ioo.prod isPreconnected_Ioo)
    (fun _ hp => (hR.contMDiffAt hp).of_le (by simp)) (fun _ hp => hR.bijective_mfderiv hp) hz hq

/-- Coordinates at the middle of the end of a rectangle which runs into a region. -/
theorem RunsInto.exists_planeChart (hS : RunsInto ρ S) (hρ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ)
    (hd : ∀ x, ρ x = 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ x ≠ 0) :
    ∃ E : OpenPartialHomeomorph F (ℝ × ℝ), ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ E E.source ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ E.symm E.target ∧ (0 : ℝ × ℝ) ∈ E.target ∧
      ∀ q ∈ E.target, (0 < ρ (E.symm q) ↔ 0 < q.1) ∧
        (0 ≤ q.1 → q ∈ bandRect ∧ E.symm q = S q) := by
  obtain ⟨E, hE, hE', hE0, -, hEz⟩ := hS.exists_sideChart hρ hd (y₀ := 0)
    (by norm_num) (P := fun _ => True) (Eventually.of_forall fun _ => trivial)
  let c : ℂ ≃L[ℝ] ℝ × ℝ :=
    Complex.equivRealProdCLM.trans ((ContinuousLinearEquiv.neg ℝ).prodCongr (.refl ℝ ℝ))
  have hc : ∀ q : ℝ × ℝ, (c.symm q).re = -q.1 ∧ (c.symm q).im = q.2 := fun q => ⟨by
    simp [c], by simp [c]⟩
  refine ⟨E.transHomeomorph c.toHomeomorph, c.contDiff.contMDiff.comp_contMDiffOn hE,
    hE'.comp c.symm.contDiff.contMDiff.contMDiffOn fun q hq => hq, ?_, fun q hq => ?_⟩
  · show c.symm 0 ∈ E.target
    rwa [map_zero]
  · have h1 := hEz (c.symm q) hq
    rw [(hc q).1, (hc q).2, neg_neg, zero_add, neg_lt_zero, neg_nonpos] at h1
    exact ⟨h1.2.1, h1.2.2.2⟩

/-- **Rectangles with a common end.**  Two rectangles which run into a region from the same interval
of its frontier have the same sign. -/
theorem RunsInto.preservesAt_of_common_end {o : Manifold.Orientation (𝓡 2) F} (hS : RunsInto ρ S)
    (hR : RunsInto ρ R) (hρ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ)
    (hd : ∀ x, ρ x = 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ x ≠ 0)
    (h : ∀ t ∈ Icc (-1 : ℝ) 1, R (0, t) = S (0, t))
    (ho : ∀ q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, stdPlane.PreservesAt o S q) {q : ℝ × ℝ}
    (hq : q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) : stdPlane.PreservesAt o R q := by
  set U : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1
  obtain ⟨E, hE, hE', hE0, hEq⟩ := hS.exists_planeChart hρ hd
  obtain ⟨E₁, hE₁, hE₁', hE₁0, hE₁q⟩ := hR.exists_planeChart hρ hd
  have e0 : E.symm 0 = E₁.symm 0 := by
    rw [((hEq 0 hE0).2 le_rfl).2, ((hE₁q 0 hE₁0).2 le_rfl).2]
    exact (h 0 (by norm_num)).symm
  -- the change of coordinates
  set ψ : ℝ × ℝ → ℝ × ℝ := E₁ ∘ E.symm
  have hψ0 : ψ 0 = 0 := by
    show E₁ (E.symm 0) = 0
    rw [e0, E₁.right_inv hE₁0]
  have hs₁ : E.symm 0 ∈ E₁.source := e0 ▸ E₁.map_target hE₁0
  have hs : E₁.symm 0 ∈ E.source := e0 ▸ E.map_target hE0
  have hψ : ContDiffAt ℝ ∞ ψ 0 := contMDiffAt_iff_contDiffAt.1
    ((hE₁.contMDiffAt (E₁.open_source.mem_nhds hs₁)).comp _
      (hE'.contMDiffAt (E.open_target.mem_nhds hE0)))
  have hψ' : ContDiffAt ℝ ∞ (E ∘ E₁.symm) 0 := contMDiffAt_iff_contDiffAt.1
    ((hE.contMDiffAt (E.open_source.mem_nhds hs)).comp _
      (hE₁'.contMDiffAt (E₁.open_target.mem_nhds hE₁0)))
  have ht : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), p ∈ E.target := E.open_target.mem_nhds hE0
  have hnear : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), p ∈ E.target ∧ E.symm p ∈ E₁.source :=
    ht.and ((E.continuousAt_symm hE0).eventually (E₁.open_source.mem_nhds hs₁))
  have hsymm : ∀ p, E.symm p ∈ E₁.source → E₁.symm (ψ p) = E.symm p := fun p hp => E₁.left_inv hp
  have hinj : Function.Injective (fderiv ℝ ψ 0) := by
    have h1 : HasFDerivAt ((E ∘ E₁.symm) ∘ ψ) ((fderiv ℝ (E ∘ E₁.symm) 0).comp (fderiv ℝ ψ 0)) 0 :=
      HasFDerivAt.comp _ (by rw [hψ0]; exact (hψ'.differentiableAt (by simp)).hasFDerivAt)
        (hψ.differentiableAt (by simp)).hasFDerivAt
    have h2 : (E ∘ E₁.symm) ∘ ψ =ᶠ[𝓝 0] id := by
      filter_upwards [hnear] with p hp
      show E (E₁.symm (ψ p)) = p
      rw [hsymm p hp.2, E.right_inv hp.1]
    have h3 := h1.unique ((hasFDerivAt_id _).congr_of_eventuallyEq h2)
    exact Function.LeftInverse.injective (g := fderiv ℝ (E ∘ E₁.symm) 0) fun v =>
      DFunLike.congr_fun h3 v
  have hcont : ContinuousAt ψ 0 := hψ.continuousAt
  have ht₁ : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), p ∈ E₁.target := E₁.open_target.mem_nhds hE₁0
  have key := eventually_preservesAt_plane (hψ.of_le (by simp)) hinj
    (by
      filter_upwards [hnear, ht₁] with p hp hp₁ hp0
      have h1 := (hEq p hp.1).2 hp0.ge
      have h2 := (hE₁q p hp₁).2 hp0.ge
      have h3 : E.symm p = E₁.symm p := by
        rw [h1.2, h2.2, show p = (0, p.2) from Prod.ext hp0 rfl]
        exact (h _ h1.1.2).symm
      show E₁ (E.symm p) = p
      rw [h3, E₁.right_inv hp₁])
    (by
      filter_upwards [hnear] with p hp hp0
      have h1 := (hEq p hp.1).1.2 hp0
      rw [← hsymm p hp.2] at h1
      exact (hE₁q _ (E₁.map_source hp.2)).1.1 h1)
  have hψU : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), p ∈ Iio (1 : ℝ) ×ˢ Ioo (-1 : ℝ) 1 ∧
      ψ p ∈ Iio (1 : ℝ) ×ˢ Ioo (-1 : ℝ) 1 := by
    have h1 : Iio (1 : ℝ) ×ˢ Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ × ℝ) :=
      (isOpen_Iio.prod isOpen_Ioo).mem_nhds (by norm_num)
    exact Eventually.and h1 (hcont.preimage_mem_nhds (by rwa [hψ0]))
  have h2 : Tendsto (fun t : ℝ => ((t, 0) : ℝ × ℝ)) (𝓝[>] 0) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) _ _ rfl).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ⟨⟨⟨h3, h4⟩, h5⟩, h6⟩, ht0⟩ := ((h2.eventually ((key.and
    ((hψ.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp))).and
      hnear.eventually_nhds |>.and hψU)).and self_mem_nhdsWithin).exists
  have hev : S =ᶠ[𝓝 ((t, 0) : ℝ × ℝ)] R ∘ ψ := by
    filter_upwards [h5, continuousAt_fst.eventually (Ioi_mem_nhds ht0)] with p hp (hp0 : 0 < p.1)
    have h7 := (hEq p hp.1).1.2 hp0
    rw [← hsymm p hp.2] at h7
    rw [← ((hEq p hp.1).2 hp0.le).2, ← hsymm p hp.2]
    have h8 := hE₁q _ (E₁.map_source hp.2)
    exact (h8.2 (h8.1.1 h7).le).2
  have hψt : 0 < (ψ (t, 0)).1 := by
    have h7 := (hEq _ h5.self_of_nhds.1).1.2 ht0
    rw [← hsymm _ h5.self_of_nhds.2] at h7
    exact (hE₁q _ (E₁.map_source h5.self_of_nhds.2)).1.1 h7
  have hψm : ψ (t, 0) ∈ U := ⟨⟨hψt, h6.2.1⟩, h6.2.2⟩
  exact hR.preservesAt hψm (h3.of_comp_right ((ho _ ⟨⟨ht0, h6.1.1⟩, h6.1.2⟩).congr_of_eventuallyEq
    hev) ((hR.contMDiffAt hψm).mdifferentiableAt (by simp))
      (h4.differentiableAt one_ne_zero).mdifferentiableAt) hq

end FurtherTheorems.GraphLikeBasis
