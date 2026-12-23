/-
An arc of a Kirby tangle is moved inside a piece of a surface.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.DrawnStack
import Canon.Lemmas.Kirby.EmbeddedTangle.GraphIsotopy
import Canon.Lemmas.Kirby.EmbeddedTangle.Heights
import Canon.Lemmas.Tangle.OpenArc

/-!
# Moving an arc of a Kirby tangle

A Kirby tangle meets a piece of a surface in the graph of a function.  This arc is moved to the
graph of another function by an isotopy which moves nothing else of the tangle.

## Main results

* `Kirby.CubeTangle.exists_isSupportedFamily_strip`: the isotopy.
* `Kirby.CubeTangle.exists_isSupportedFamily_arc`: the isotopy for arcs in the image of a square.
-/

open Set Function Filter Metric Topology Manifold TangleB
open scoped ContDiff

noncomputable section

namespace Kirby.CubeTangle

variable {X Y : Finset ℝ} {K : CubeTangle X Y} {A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {f h : ℝ → ℝ}

/-- **Moving an arc.**  In the coordinates `(x, y, z)` of a slab a Kirby tangle meets a piece of the
plane `y = 0` in the graph of `f`.  This arc is moved to the graph of `h`, along `z`, by an isotopy
with support in a given neighbourhood `N` of the strip that it sweeps out.  Nothing else of the
tangle is moved.  The coordinate `x` is kept, and with it the sets that consist of its levels in
`N`. -/
theorem exists_isSupportedFamily_strip {R : Set (ℝ × ℝ)} {α β : ℝ} (hαβ : α < β)
    (hA : IsSlab A R) (hAb : ∀ q ∈ R, A (q.1, 0, q.2) ∈ openBox 1 1) (hf : ContDiff ℝ ∞ f)
    (hh : ContDiff ℝ ∞ h) (hfh : graphStrip f h (Icc α β) ⊆ R)
    (hK : K.undotted ∩ (fun q => A (q.1, 0, q.2)) '' R = (fun x => A (x, 0, f x)) '' Icc α β)
    {J : Set ℝ} (hJ : IsClosed J) (hJI : J ⊆ Ioo α β) (hfh' : ∀ x ∉ J, f x = h x)
    {N : Set (ℝ × ℝ × ℝ)} (hN : IsOpen N) (hAN : ∀ q ∈ graphStrip f h J, (q.1, 0, q.2) ∈ N) :
    ∃ Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, IsSupportedFamily (A '' N ∩ openBox 1 1) Θ ∧
      (∀ x ∈ Icc α β, ∀ᶠ q in 𝓝 (x, 0, f x),
        Θ 1 (A q) = A (q.1, q.2.1, q.2.2 + (h q.1 - f q.1))) ∧
      (∀ q ∈ K.undotted, q ∉ (fun x => A (x, 0, f x)) '' J → Θ 1 =ᶠ[𝓝 q] id) ∧
      ∀ Δ : Set (ℝ × ℝ × ℝ), (∀ q ∈ N, ∀ q' ∈ N, q.1 = q'.1 → A q ∈ Δ → A q' ∈ Δ) →
        Θ 1 '' Δ = Δ := by
  have hfR : ∀ x ∈ Icc α β, (x, f x) ∈ R := fun x hx => hfh ⟨hx, left_mem_uIcc⟩
  let γ : ℝ → ℝ × ℝ × ℝ := fun x => A (x, 0, f x)
  have hγ : Continuous γ :=
    hA.1.continuous.comp (continuous_id.prodMk (continuous_const.prodMk hf.continuous))
  have hγi : InjOn γ (Icc α β) := fun x hx y hy e =>
    congrArg Prod.fst (hA.2.1 (hfR x hx) (hfR y hy) e)
  have hS : IsClosed (K.undotted \ γ '' Ioo α β) := by
    refine K.toKirbyTangle.toTangleB.isClosed_carrier_sdiff hαβ hγ.continuousOn hγi
      (hK.superset.trans inter_subset_left) fun x hx => ?_
    rw [K.width_eq, K.height_eq]
    exact hAb _ (hfR x hx)
  obtain ⟨Θ, hΘ, hΘe, hΘl⟩ := exists_isSupportedFamily_levels hf hh
    (isCompact_Icc (a := α) (b := β)) hJ hfh' (hA.mono hfh)
    (hN.inter (((isOpen_openBox 1 1).inter hS.isOpen_compl).preimage hA.1.continuous))
    fun q hq => by
      have hq' := hfh ⟨hq.1.1, hq.2⟩
      refine ⟨hAN q ⟨hq.1.2, hq.2⟩, hAb q hq', fun h' => ?_⟩
      obtain ⟨x, hx, e⟩ := hK.subset ⟨h'.1, mem_image_of_mem _ hq'⟩
      obtain rfl : (x, f x) = q := hA.2.1 (hfR x hx) hq' e
      exact h'.2 ⟨x, hJI hq.1.2, rfl⟩
  refine ⟨Θ, hΘ.mono ?_, hΘe, fun q hq hqJ => ?_, fun Δ hΔ =>
    hΘl Δ fun q hq q' hq' => hΔ q hq.1 q' hq'.1⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨mem_image_of_mem _ hv.1, hv.2.1⟩
  · by_cases h' : q ∈ γ '' Ioo α β
    · obtain ⟨x, hx, rfl⟩ := h'
      have hxJ : x ∉ J := fun h => hqJ ⟨x, h, rfl⟩
      have hxI := Ioo_subset_Icc_self hx
      have hmap : map A (𝓝 (x, 0, f x)) = 𝓝 (γ x) :=
        (hA.1.contDiffAt.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj (LinearMap.range_eq_top.2
          (LinearMap.equivOfDetNeZero _ (hA.2.2 _ (hfR x hxI))).surjective)
      rw [← hmap, EventuallyEq, eventually_map]
      have hJ' : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 (x, 0, f x), q.1 ∉ J :=
        (hJ.isOpen_compl.preimage continuous_fst).mem_nhds hxJ
      filter_upwards [hΘe x hxI, hJ'] with q h1 h2
      rw [h1, hfh' _ h2, sub_self, add_zero]
      rfl
    · refine hΘ.eventually_eq 1 ?_
      rintro ⟨v, hv, rfl⟩
      exact hv.2.2 ⟨hq, h'⟩

/-- **Moving an arc** in the image of a square, with support in an open set.  The blackboard framing
is kept. -/
theorem exists_isSupportedFamily_arc {p : ℝ × ℝ → ℝ × ℝ × ℝ} (hp : IsFlatPiece p (Icc (-1) 1))
    (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h)
    (hK : K.undotted ∩ p '' Icc (-1) 1 = p '' graphOver 1 f)
    (hfh : ∀ x ∈ Icc (-1 : ℝ) 1, f x ∈ Icc (-1) 1 ∧ h x ∈ Icc (-1) 1) {J : Set ℝ} (hJ : IsClosed J)
    (hJI : J ⊆ Ioo (-1) 1) (hfh' : ∀ x ∉ J, f x = h x) {O : Set (ℝ × ℝ × ℝ)} (hO : IsOpen O)
    (hpO : MapsTo p (graphStrip f h J) O) :
    ∃ Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, IsSupportedFamily (O ∩ openBox 1 1) Θ ∧
      (∀ x ∈ Icc (-1 : ℝ) 1, Θ 1 (p (x, f x)) = p (x, h x)) ∧
      (∀ q ∈ K.undotted, q ∉ (fun x => p (x, f x)) '' J → Θ 1 =ᶠ[𝓝 q] id) ∧
        ∀ q ∈ K.undotted, fderiv ℝ (Θ 1) q (0, 1, 0) = (0, 1, 0) := by
  have h0 : ∀ x z : ℝ, pieceSlab p (x, 0, z) = p (x, z) := fun x z => by simp [pieceSlab]
  have h0' : ∀ x z : ℝ, fderiv ℝ (pieceSlab p) (x, 0, z) (0, 1, 0) = (0, 1, 0) := fun x z => by
    rw [fderiv_pieceSlab hp.1]
    simp [Prod.mk_zero_zero]
  obtain ⟨Θ, hΘ, h1, h2, -⟩ := exists_isSupportedFamily_strip (K := K) (by norm_num)
    (isSlab_pieceSlab hp.1 hp.2.1 hp.2.2.2) (fun q hq => (h0 q.1 q.2).symm ▸ hp.2.2.1 hq) hf hh
    (fun q hq => by
      have h' := uIcc_subset_Icc (hfh _ hq.1).1 (hfh _ hq.1).2 hq.2
      exact ⟨⟨hq.1.1, h'.1⟩, hq.1.2, h'.2⟩) (by
      simp only [h0]
      exact hK.trans (image_image _ _ _)) hJ hJI hfh'
    (hO.preimage (contDiff_pieceSlab hp.1).continuous) fun q hq => by
      rw [mem_preimage, h0]
      exact hpO hq
  have hΘd : Differentiable ℝ (Θ 1) := (hΘ.contDiff 1).differentiable (by simp)
  have h3 := fun x hx => fderiv_of_eventuallyEq_slab (contDiff_pieceSlab hp.1) hf hh hΘd (h1 x hx)
  simp only [h0, h0'] at h2 h3
  refine ⟨Θ, hΘ.mono (inter_subset_inter_left _ (image_preimage_subset _ _)),
    fun x hx => (h3 x hx).1, h2, fun q hq => ?_⟩
  by_cases h' : q ∈ (fun x => p (x, f x)) '' J
  · obtain ⟨x, hx, rfl⟩ := h'
    exact (h3 x (Ioo_subset_Icc_self (hJI hx))).2.1
  · rw [(h2 q hq h').fderiv_eq, fderiv_id]
    rfl

end Kirby.CubeTangle

end
