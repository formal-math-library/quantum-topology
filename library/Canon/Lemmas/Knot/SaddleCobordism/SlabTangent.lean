/-
Tangent planes of smooth surfaces in the slab of Euclidean 3-space.
-/
import Canon.Lemmas.Knot.SaddleCobordism.SlabSurface
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Tangent planes of surfaces in the slab

## Main results

* `Knot.IsSlabSurface.exists_tangentPlane`: the directions in which points of a smooth surface in
  the slab approach one of its points lie in one plane.
* `Knot.IsSlabSurface.exists_height_pos`: near a point at the height `0` a smooth surface in the
  slab
  has points at positive heights.
-/

open Set Filter Topology Asymptotics
open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-- A map of the plane into `ℝ³ × ℝ` that is smooth with injective manifold differential has an
injective differential. -/
theorem injective_fderiv_of_slabChart {ψ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ} {W :
    Set (ℝ × ℝ)} (hW : IsOpen W)
    (hs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞ ψ W) {q : ℝ × ℝ} (hq : q ∈ W)
    (hi : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ψ q)) :
    DifferentiableAt ℝ ψ q ∧ Function.Injective (fderiv ℝ ψ q) := by
  have hm : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ψ q :=
    (hs.contMDiffAt (hW.mem_nhds hq)).mdifferentiableAt (by simp)
  have h1 : DifferentiableAt ℝ (fun p => (ψ p).1) q :=
    mdifferentiableAt_iff_differentiableAt.1 hm.fst
  have h2 : DifferentiableAt ℝ (fun p => (ψ p).2) q :=
    mdifferentiableAt_iff_differentiableAt.1 hm.snd
  refine ⟨h1.prodMk h2, ?_⟩
  have e1 : mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ψ q =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (fun p => (ψ p).1) q).prod
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (fun p => (ψ p).2) q) :=
    mfderiv_prodMk h1.mdifferentiableAt h2.mdifferentiableAt
  have e2 : fderiv ℝ ψ q = (fderiv ℝ (fun p => (ψ p).1) q).prod (fderiv ℝ (fun p => (ψ p).2) q) :=
    h1.fderiv_prodMk h2
  rw [e1, mfderiv_eq_fderiv, mfderiv_eq_fderiv] at hi
  rw [e2]
  exact hi

/-- **The tangent plane.**  At a point `p` of a smooth surface in the slab there is a subspace of
`ℝ³ × ℝ` of dimension at most two that contains every limit of quotients `(Pₙ - p) / sₙ`, for
points `Pₙ` of the surface and numbers `sₙ > 0` that tend to `0`. -/
theorem IsSlabSurface.exists_tangentPlane {S : Set (EuclideanSpace ℝ (Fin 3) × ℝ)} (h :
    IsSlabSurface (𝓡 3) S)
    {p : EuclideanSpace ℝ (Fin 3) × ℝ} (hp : p ∈ S) :
    ∃ T : Submodule ℝ (EuclideanSpace ℝ (Fin 3) × ℝ), Module.finrank ℝ T ≤ 2 ∧
      ∀ (P : ℕ → EuclideanSpace ℝ (Fin 3) × ℝ) (s : ℕ → ℝ) (v :
          EuclideanSpace ℝ (Fin 3) × ℝ), (∀ᶠ n in atTop, P n ∈ S) → (∀ n, 0 < s n) →
        Tendsto s atTop (𝓝 0) → Tendsto (fun n => (s n)⁻¹ • (P n - p)) atTop (𝓝 v) → v ∈ T := by
  obtain ⟨W, ψ, hW, ⟨q₀, hq₀, rfl⟩, hinj, hsm, him, -, hop⟩ := h.2 p hp
  obtain ⟨hd, hL⟩ := injective_fderiv_of_slabChart hW hsm hq₀ (him q₀ hq₀)
  set L := fderiv ℝ ψ q₀ with hLdef
  set T := LinearMap.range (L : (ℝ × ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 3)) × ℝ) with hT
  refine ⟨T, ?_, fun P s v hP hs hs0 hv => ?_⟩
  · calc Module.finrank ℝ T ≤ Module.finrank ℝ (ℝ × ℝ) := LinearMap.finrank_range_le _
      _ = 2 := by simp
  have hPp : Tendsto P atTop (𝓝 (ψ q₀)) := by
    have h1 := (hs0.smul hv).add_const (ψ q₀)
    rw [zero_smul, zero_add] at h1
    refine h1.congr fun n => ?_
    rw [smul_smul, mul_inv_cancel₀ (hs n).ne', one_smul, sub_add_cancel]
  set q : ℕ → ℝ × ℝ := fun n => Function.invFunOn ψ W (P n) with hq
  have hnear : ∀ W' ⊆ W, IsOpen W' → q₀ ∈ W' →
      ∀ᶠ n in atTop, q n ∈ W' ∧ ψ (q n) = P n := by
    intro W' hW' ho h0
    obtain ⟨U, hU, e⟩ := hop W' hW' ho
    have hpU : ψ q₀ ∈ U := ((Set.ext_iff.1 e _).1 ⟨⟨q₀, h0, rfl⟩, h.1 hp⟩).2
    filter_upwards [hP, hPp.eventually (hU.mem_nhds hpU)] with n hn hnU
    obtain ⟨⟨a, ha, hae⟩, -⟩ := (Set.ext_iff.1 e (P n)).2 ⟨hn, hnU⟩
    have ex : ∃ a ∈ W, ψ a = P n := ⟨a, hW' ha, hae⟩
    have hqa : q n = a :=
      hinj (Function.invFunOn_mem ex) (hW' ha) ((Function.invFunOn_eq ex).trans hae.symm)
    exact ⟨hqa ▸ ha, hqa ▸ hae⟩
  have hq0 : Tendsto q atTop (𝓝 q₀) := by
    rw [tendsto_nhds]
    intro V hV hqV
    filter_upwards [hnear (V ∩ W) inter_subset_right (hV.inter hW) ⟨hqV, hq₀⟩] with n hn
    exact hn.1.1
  have hval : ∀ᶠ n in atTop, ψ (q n) = P n :=
    (hnear W Subset.rfl hW hq₀).mono fun n hn => hn.2
  have hr : (fun n => ψ (q n) - ψ q₀ - L (q n - q₀)) =o[atTop] fun n => q n - q₀ :=
    (hd.hasFDerivAt.isLittleO).comp_tendsto hq0
  obtain ⟨c, hc, hcL⟩ := (L : (ℝ × ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 3)) × ℝ).exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 hL)
  have hbig : (fun n => q n - q₀) =O[atTop] fun n => L (q n - q₀) := by
    refine IsBigO.of_bound (c : ℝ) (Eventually.of_forall fun n => ?_)
    have := hcL.le_mul_dist (q n - q₀) 0
    simpa [dist_eq_norm] using this
  have hΔs : (fun n => ψ (q n) - ψ q₀) =O[atTop] s := by
    have h1 : (fun n => (s n)⁻¹ • (P n - ψ q₀)) =O[atTop] fun _ => (1 : ℝ) := hv.isBigO_one ℝ
    have h2 := (isBigO_refl s atTop).smul h1
    refine (h2.congr' ?_ ?_)
    · filter_upwards [hval] with n hn
      rw [smul_smul, mul_inv_cancel₀ (hs n).ne', one_smul, hn]
    · exact Eventually.of_forall fun n => by simp
  have hdq : (fun n => q n - q₀) =O[atTop] s := by
    have h1 : (fun n => L (q n - q₀)) =O[atTop] fun n => ψ (q n) - ψ q₀ := by
      have h2 := (hr.trans_isBigO hbig).right_isBigO_add
      simpa using h2
    exact hbig.trans (h1.trans hΔs)
  have hlim : Tendsto (fun n => L ((s n)⁻¹ • (q n - q₀))) atTop (𝓝 v) := by
    have h1 : Tendsto (fun n => (s n)⁻¹ • (ψ (q n) - ψ q₀ - L (q n - q₀))) atTop (𝓝 0) := by
      have h2 := hr.trans_isBigO hdq
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h3 := h2.norm_norm.tendsto_div_nhds_zero
      refine h3.congr fun n => ?_
      rw [norm_smul, norm_inv, div_eq_inv_mul]
    have h4 := hv.sub h1
    rw [sub_zero] at h4
    refine h4.congr' ?_
    filter_upwards [hval] with n hn
    rw [map_smul, hn, ← smul_sub, sub_sub_cancel]
  exact (Submodule.closed_of_finiteDimensional T).mem_of_tendsto hlim
    (Eventually.of_forall fun n => ⟨_, rfl⟩)

/-- Near a point at the height `0` a smooth surface in the slab has points at positive heights. -/
theorem IsSlabSurface.exists_height_pos {M : Type*} [TopologicalSpace M] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H M] {S : Set (M × ℝ)} (h : IsSlabSurface I S)
    {p : M × ℝ} (hp : p ∈ S) (h0 : p.2 = 0) : ∃ p' ∈ S, 0 < p'.2 := by
  obtain ⟨W, ψ, hW, ⟨q₀, hq₀, rfl⟩, -, hsm, -, htr, hop⟩ := h.2 p hp
  set g : ℝ × ℝ → ℝ := fun q => (ψ q).2 with hg
  have hne : fderiv ℝ g q₀ ≠ 0 := htr q₀ hq₀ (Or.inl h0)
  have hd : DifferentiableAt ℝ g q₀ := by
    by_contra hd
    exact hne (fderiv_zero_of_not_differentiableAt hd)
  obtain ⟨v, hv⟩ : ∃ v, 0 < fderiv ℝ g q₀ v := by
    by_contra hc
    push Not at hc
    refine hne (ContinuousLinearMap.ext fun v => le_antisymm (hc v) ?_)
    have := hc (-v)
    rw [map_neg] at this
    simpa using this
  have hl : HasDerivAt (fun r : ℝ => g (q₀ + r • v)) (fderiv ℝ g q₀ v) 0 := by
    have hline : HasDerivAt (fun r : ℝ => q₀ + r • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q₀
    exact HasFDerivAt.comp_hasDerivAt (l := g) 0 (by simpa using hd.hasFDerivAt) hline
  have hs := (hasDerivAt_iff_tendsto_slope.1 hl).mono_left
    (nhdsWithin_mono (0 : ℝ) fun r (hr : r ∈ Ioi (0 : ℝ)) => ne_of_gt hr)
  have hg0 : g q₀ = 0 := h0
  have hc : Tendsto (fun r : ℝ => q₀ + r • v) (𝓝[>] 0) (𝓝 q₀) := by
    have : Continuous fun r : ℝ => q₀ + r • v := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), g (q₀ + r • v) < 1 := by
    have := hd.continuousAt.tendsto.comp hc
    rw [hg0] at this
    exact this.eventually (gt_mem_nhds one_pos)
  obtain ⟨r, hr, hrW, hr1, hr0⟩ := ((hs.eventually (lt_mem_nhds hv)).and
    ((hc.eventually (hW.mem_nhds hq₀)).and (h1.and self_mem_nhdsWithin))).exists
  obtain ⟨U, -, e⟩ := hop W Subset.rfl hW
  have hpos : 0 < g (q₀ + r • v) := by
    rw [slope_def_field, zero_smul, add_zero, hg0, sub_zero, sub_zero] at hr
    exact (div_pos_iff_of_pos_right hr0).1 hr
  refine ⟨ψ (q₀ + r • v), ((Set.ext_iff.1 e _).1
    ⟨⟨_, hrW, rfl⟩, mem_univ _, hpos.le, hr1.le⟩).1, hpos⟩

end Knot
