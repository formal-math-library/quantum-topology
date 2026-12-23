/-
Changing functions with a regular zero set in a coordinate box.
-/
import Canon.Lemmas.Manifold.RegularLevelTube.LevelSet
import Canon.Lemmas.Manifold.EmbeddedPushforward

/-!
# Changing a regular zero set in a box

Functions on a manifold that cut out a submanifold are changed in a compact part of the image of a
local diffeomorphism, where they are given in coordinates.

## Main result

* `Manifold.IsRegularZeroSet.exists_replace`
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [BoundarylessManifold I M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {j k : ℕ} {f : Fin j → M → ℝ}

/-- Functions that cut out a submanifold may be changed in a compact part of a coordinate box to
functions given there in coordinates. -/
theorem IsRegularZeroSet.exists_replace (h : IsRegularZeroSet I k f) {Φ : W → M} {U : Set W}
    (hU : IsOpen U) (hΦ : ∀ w ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, W) I ∞ Φ w) (hi : InjOn Φ U)
    {K : Set W} (hK : IsCompact K) (hKU : K ⊆ U) {g : W → Fin j → ℝ} (hg : ContDiff ℝ ∞ g)
    (hgf : ∀ w ∈ U, w ∉ K → ∀ l, g w l = f l (Φ w))
    (hs : ∀ w ∈ K, g w = 0 → Surjective (fderiv ℝ g w)) :
    ∃ f' : Fin j → M → ℝ, IsRegularZeroSet I k f' ∧ (∀ w ∈ U, ∀ l, f' l (Φ w) = g w l) ∧
      ∀ x ∉ Φ '' K, ∀ l, f' l x = f l x := by
  classical
  have hne : ∀ {x : M}, x ∈ Φ '' K → Nonempty W := fun ⟨w, _⟩ => ⟨w⟩
  let f' : Fin j → M → ℝ := fun l x => if hx : x ∈ Φ '' K then g hx.choose l else f l x
  have hin : ∀ w ∈ U, ∀ l, f' l (Φ w) = g w l := fun w hw l => by
    by_cases hx : Φ w ∈ Φ '' K
    · have h1 : hx.choose = w := hi (hKU hx.choose_spec.1) hw hx.choose_spec.2
      rw [show f' l (Φ w) = g hx.choose l from dif_pos hx, h1]
    · rw [show f' l (Φ w) = f l (Φ w) from dif_neg hx, hgf w hw fun h => hx (mem_image_of_mem _ h)]
  have hout : ∀ x ∉ Φ '' K, ∀ l, f' l x = f l x := fun x hx l => dif_neg hx
  have hc : IsClosed (Φ '' K) :=
    (hK.image_of_continuousOn fun w hw =>
      (hΦ w (hKU hw)).contMDiffAt.continuousAt.continuousWithinAt).isClosed
  have hnear : ∀ x ∉ Φ '' K, ∀ l, f' l =ᶠ[𝓝 x] f l := fun x hx l => by
    filter_upwards [hc.isOpen_compl.mem_nhds hx] with y hy using hout y hy l
  have hloc : ∀ w (hw : w ∈ U) l, f' l =ᶠ[𝓝 (Φ w)] (fun z => g z l) ∘ (hΦ w hw).localInverse :=
    fun w hw l => by
    have h1 := (hΦ w hw).localInverse_contMDiffAt.continuousAt
    have h2 : (hΦ w hw).localInverse (Φ w) = w := (hΦ w hw).localInverse_left_inv
      (hΦ w hw).localInverse_mem_target
    rw [ContinuousAt, h2] at h1
    filter_upwards [(hΦ w hw).localInverse.open_source.mem_nhds (hΦ w hw).localInverse_mem_source,
      h1.eventually_mem (hU.mem_nhds hw)] with y hy hyU
    conv_lhs => rw [← (hΦ w hw).localInverse_right_inv hy]
    exact hin _ hyU l
  have hgl : ∀ l, ContDiff ℝ ∞ fun z => g z l := fun l => contDiff_pi.1 hg l
  have hsm : ∀ l, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f' l) := fun l x => by
    by_cases hx : x ∈ Φ '' K
    · obtain ⟨w, hw, rfl⟩ := hx
      exact ((hgl l).contMDiff.contMDiffAt.comp (Φ w)
        (hΦ w (hKU hw)).localInverse_contMDiffAt).congr_of_eventuallyEq (hloc w (hKU hw) l)
    · exact (h.contMDiff l x).congr_of_eventuallyEq (hnear x hx l)
  refine ⟨f', ⟨hsm, fun _ _ => BoundarylessManifold.isInteriorPoint, h.finrank_eq,
    fun x hx v => ?_⟩, hin, hout⟩
  by_cases hxK : x ∈ Φ '' K
  · obtain ⟨w, hw, rfl⟩ := hxK
    have hw0 : g w = 0 := funext fun l => (hin w (hKU hw) l).symm.trans (hx l)
    obtain ⟨u, hu⟩ := hs w hw hw0 v
    refine ⟨mfderiv 𝓘(ℝ, W) I Φ w u, fun l => ?_⟩
    have h1 : (f' l) ∘ Φ =ᶠ[𝓝 w] fun z => g z l := by
      filter_upwards [hU.mem_nhds (hKU hw)] with z hz using hin z hz l
    have h2 := mfderiv_comp w ((hsm l).mdifferentiableAt (by simp))
      ((hΦ w (hKU hw)).contMDiffAt.mdifferentiableAt (by simp))
    rw [h1.mfderiv_eq, mfderiv_eq_fderiv] at h2
    have h3 : fderiv ℝ (fun z => g z l) w u = v l := by
      rw [← hu, (hasFDerivAt_pi'.1 (hg.differentiable (by simp) w).hasFDerivAt l).fderiv]
      rfl
    exact (congr($h2 u)).symm.trans h3
  · have h0 : x ∈ zeroSet f := fun l => (hout x hxK l).symm.trans (hx l)
    obtain ⟨u, hu⟩ := h.surjective x h0 v
    exact ⟨u, fun l => by rw [(hnear x hxK l).mfderiv_eq]; exact hu l⟩

end Manifold
