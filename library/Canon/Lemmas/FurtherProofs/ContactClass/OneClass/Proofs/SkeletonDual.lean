/-
The loops of the skeleton of a page are dual to its strips.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.DualLoops
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.LoopReach
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.PageInverse
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.SkeletonLoops
import Canon.Lemmas.FurtherProofs.ContactClass.SkeletonPages

/-!
# Loops dual to the strips

In explicit coordinates of a page, in which strips lie along the bands of a disc with bands, the
loops of the skeleton are dual to the strips.

## Main results

* `FurtherProofs.ContactClass.exists_isDualLoops_skeleton`: the loops.
-/

open Set Function Filter ContactClass Manifold3 Complex FarFloer.Contact.BandedDisc
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {T T' : Knot.Tube L} {H : ℝ → M → M} {P : Type}
  [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P] {j : P → M} {d : ℕ}
  {e : Fin d × Bool → Fin (2 * d)} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y] {B : BandedPlane e Y}
  {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ} {φ : P → Y} {δ : ℝ}
  {F : Fin d → ℝ × ℝ → M} {w : M}

/-- **The loops of the skeleton are dual to the strips** that lie along the bands. -/
theorem exists_isDualLoops_skeleton (h : IsBookPage o π T' H j B lam φ) (he : Injective e)
    (hB : IsStripBook o T π δ F) (hw : ∃ p, j p = w ∧ φ p = B.disc 0) {c : ℝ} (hc : 0 < c)
    (hFB : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ∀ σ ∈ Icc (-1 / 2 : ℝ) (1 / 2), ∀ p, j p = F i (s, σ) →
      ∃ x : ℝ, (x + (c * σ : ℝ) * I : ℂ) ∈ band d ∧ φ p = B.strip i (x + (c * σ : ℝ) * I) ∧
        (x = 0 ↔ s = 1 / 2)) :
    ∃ g : Fin d → ℝ → M, IsDualLoops π L F w g ∧
      ∀ i u, ∃ p, j p = g i u ∧ φ p = B.loop i (u - 1 / 2) := by
  obtain ⟨p₀, hp₀, hp₀B⟩ := hw
  have : Nonempty P := ⟨p₀⟩
  set Θ : Y → M := j ∘ invFun φ with hΘ
  have hΘφ : ∀ p, Θ (φ p) = j p := fun p => congrArg j (leftInverse_invFun h.injective_coord p)
  -- the open page
  have hpage : ∀ y, 0 < B.height y → ∃ p, φ p = y ∧ j p ∉ ⋃ i, range (L i) := fun y hy => by
    obtain ⟨p, rfl⟩ := h.range_coord.ge hy.le
    exact ⟨p, rfl, fun h0 => hy.ne' ((h.height_eq_zero_iff p).2 h0)⟩
  have hπ : ∀ y, 0 < B.height y → π (Θ y) = -1 ∧ Θ y ∉ ⋃ i, range (L i) := fun y hy => by
    obtain ⟨p, rfl, hp⟩ := hpage y hy
    rw [hΘφ]
    exact ⟨(h.range_page.subset ⟨p, rfl⟩).resolve_left hp, hp⟩
  have hsm : ∀ y, 0 < B.height y → ContMDiffAt (𝓡 2) (𝓡 3) ∞ Θ y ∧
      Injective (mfderiv (𝓡 2) (𝓡 3) Θ y) := fun y hy => by
    obtain ⟨p, rfl, hp⟩ := hpage y hy
    exact contMDiffAt_pagePoint h hp
  have hinj : ∀ y z, 0 < B.height y → 0 < B.height z → Θ y = Θ z → y = z := fun y z hy hz hyz => by
    obtain ⟨p, rfl, -⟩ := hpage y hy
    obtain ⟨q, rfl, -⟩ := hpage z hz
    rw [hΘφ, hΘφ] at hyz
    rw [h.injective_page hyz]
  set g : Fin d → ℝ → M := fun i u => Θ (B.loop i (u - 1 / 2)) with hg
  have hpos := fun i t => B.height_loop_pos i t
  have hg0 : ∀ i, g i 0 = w := fun i => by
    simp only [hg]
    rw [(B.loop_sub_half i (u := 0) (by norm_num)).1, ofReal_zero, zero_mul, ← hp₀B, hΘφ, hp₀]
  have hg1 : ∀ i, g i 1 = w := fun i => by
    have h1 := (B.loop_sub_half i (u := 0) (by norm_num)).2
    rw [sub_zero] at h1
    simp only [hg]
    rw [h1, ofReal_zero, zero_mul, ← hp₀B, hΘφ, hp₀]
  have hball : ∀ r > 0, ∀ᶠ u : ℝ in 𝓝 0, |u| < r := fun r hr =>
    continuous_abs.continuousAt.eventually (Iio_mem_nhds (by simpa using hr))
  have hdisc : ∀ᶠ z in 𝓝 (0 : ℂ), normSq z < 5 ∧ 0 < B.height (B.disc z) := by
    have h0 : 0 < profile d 0 := (rayProfile_zero_pos d).trans_le (rayProfile_le d 0)
    have h5 : normSq 0 < 5 := by simp
    filter_upwards [continuous_normSq.continuousAt.eventually (gt_mem_nhds h5),
      (contDiff_profile d).continuous.continuousAt.eventually (lt_mem_nhds h0)] with z h5 hz
    exact ⟨h5, (B.height_disc z h5).symm ▸ hz⟩
  have habs : ∀ u ∈ Icc (0 : ℝ) 1, |u - 1 / 2| ≤ 1 / 2 := fun u hu =>
    abs_le.2 ⟨by linarith [hu.1], sub_le_iff_le_add.2 (hu.2.trans (by norm_num))⟩
  have hgm : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (g i) := fun i u =>
    ContMDiffAt.comp (g := Θ) (f := fun u => B.loop i (u - 1 / 2)) u (hsm _ (hpos i _)).1
      ((B.contMDiff_loop i).comp (contDiff_id.sub contDiff_const).contMDiff u)
  have hgeq : ∀ i k, ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, g i u = g k v → i = k ∧ u = v := by
    intro i k u hu v hv huv
    obtain ⟨rfl, h1⟩ := B.eq_of_loop_eq he (abs_lt.2
        ⟨lt_sub_iff_add_lt.2 (lt_of_le_of_lt (by norm_num) hu.1), sub_lt_iff_lt_add.2
        (hu.2.trans_le (by norm_num))⟩)
      (habs v hv) (hinj _ _ (hpos i _) (hpos k _) huv)
    exact ⟨rfl, sub_left_injective h1⟩
  have hgF : ∀ i k, ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 / 2 : ℝ) (1 / 2),
      g i u = F k p → k = i ∧ p.1 = 1 / 2 := by
    intro i k u hu p hp h1
    obtain ⟨p', h2, -⟩ := hpage _ (hpos i (u - 1 / 2))
    obtain ⟨x, hx, h3, h4⟩ := hFB k p.1 hp.1 p.2 hp.2 p' (by
      rw [← hΘφ, h2]
      exact h1)
    have h5 : (x + (c * p.2 : ℝ) * I : ℂ).re = 0 := B.re_eq_zero_of_mem_skeleton hx (by
      rw [← h3, h2]
      exact B.loop_mem_skeleton i _)
    obtain ⟨t, ht, h6⟩ := B.exists_loop_eq_strip k hx h5
    exact ⟨(B.eq_of_loop_eq he ht (habs u hu) (h6.trans (h3.symm.trans h2))).1,
      h4.1 (by simpa using h5)⟩
  have hcross : ∀ i, ∀ᶠ u : ℝ in 𝓝 0, g i (1 / 2 + u) = F i (1 / 2, c⁻¹ * u) := fun i => by
    filter_upwards [hball (1 / 8) (by norm_num), hball (c / 2) (by positivity)] with u h1 h2
    have h3 : |c⁻¹ * u| < 1 / 2 := by
      rw [abs_mul, abs_of_pos (inv_pos.2 hc), inv_mul_lt_iff₀ hc]
      linarith
    have h4 := abs_lt.1 h3
    obtain ⟨p, hp⟩ := h.range_page.ge (.inr (hB.isStripSystem.mem_page i (1 / 2, c⁻¹ * u)
      ⟨by constructor <;> norm_num, le_trans (by norm_num) h4.1.le, h4.2.le.trans (by norm_num)⟩).1)
    obtain ⟨x, -, h5, h6⟩ := hFB i (1 / 2) (by constructor <;> norm_num) (c⁻¹ * u)
      ⟨le_trans (by norm_num) h4.1.le, h4.2.le⟩ p hp
    rw [h6.2 rfl, ofReal_zero, zero_add, mul_inv_cancel_left₀ hc.ne', ← B.loop_eq_strip i h1.le]
      at h5
    simp only [hg]
    rw [add_sub_cancel_left, ← h5, hΘφ, hp]
  refine ⟨g, ⟨hgm, fun i u => ?_, fun i u => hπ _ (hpos i _), hg0, hg1, hgeq,
    ⟨Θ ∘ B.disc, endRay e, ?_, ?_, hdisc.mono fun z hz => (hπ _ hz.2).1, injective_endRay he,
      norm_endRay, fun i => ?_⟩, hgF,
    fun i => ⟨c⁻¹, inv_pos.2 hc, hcross i⟩, ?_⟩, fun i u => ?_⟩
  · have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ => u - 1 / 2) u (.id ℝ ℝ) :=
      ((hasFDerivAt_id u).sub_const _).hasMFDerivAt
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (g i) u _ :=
      HasMFDerivAt.comp (g := Θ) (f := fun u => B.loop i (u - 1 / 2)) u
        ((hsm _ (hpos i (u - 1 / 2))).1.mdifferentiableAt (by simp)).hasMFDerivAt
        (((B.contMDiff_loop i _).mdifferentiableAt (by simp)).hasMFDerivAt.comp u h1)
    rw [h2.mfderiv]
    exact fun h0 => B.mfderiv_loop_ne_zero i _ ((hsm _ (hpos i _)).2 (h0.trans (map_zero _).symm))
  · exact hdisc.mono fun z hz => (hsm _ hz.2).1.comp z
      (B.isLocalDiffeomorphAt_disc z hz.1).contMDiffAt
  · have h1 := hdisc.self_of_nhds
    have h2 := B.isLocalDiffeomorphAt_disc 0 h1.1
    rw [mfderiv_comp 0 ((hsm _ h1.2).1.mdifferentiableAt (by simp))
      (h2.mdifferentiableAt (by simp))]
    exact (hsm _ h1.2).2.comp (h2.mfderivToContinuousLinearEquiv (by simp)).injective
  · filter_upwards [hball (1 / 4) (by norm_num)] with u hu
    exact ⟨congrArg Θ (B.loop_sub_half i hu).1, congrArg Θ (B.loop_sub_half i hu).2⟩
  · rcases isEmpty_or_nonempty (Fin d) with hd | hd
    · obtain ⟨Q, a, hQ⟩ := hB.exists_isPageCut
      obtain ⟨g', hg'⟩ := exists_isDualLoops o hB.isOpenBook hB.apply_tube hB.isStripSystem hQ
        (w := w) ⟨by
          rw [← hp₀, ← hΘφ, hp₀B]
          exact hπ _ hdisc.self_of_nhds.2, by simp⟩
      exact Subsingleton.elim g' g ▸ hg'.exists_reaching
    · exact fun x => hB.exists_reaching (fun i => (hgm i).continuous.continuousOn) hg0 hg1
        (fun i u _ => hπ _ (hpos i _)) hgeq hgF fun i => ⟨1 / 2, by constructor <;> norm_num,
          fun u => c⁻¹ * (u - 1 / 2), .of_forall fun u => by fun_prop, by simp,
          by simpa [deriv_const_mul_field] using hc,
          (((continuous_sub_right (1 / 2 : ℝ)).tendsto' (1 / 2) 0 (by simp)).eventually
            (hcross i)).mono fun u hu => by rwa [add_sub_cancel] at hu⟩
  · obtain ⟨p, h1, -⟩ := hpage _ (hpos i (u - 1 / 2))
    exact ⟨p, by rw [← hΘφ, h1], h1⟩

end FurtherProofs.ContactClass
