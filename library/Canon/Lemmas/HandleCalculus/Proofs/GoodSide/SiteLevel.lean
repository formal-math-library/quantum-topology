/-
The good side of a slide of nodes.
-/
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.Site
import Canon.Lemmas.Manifold.ImmersionFactor
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# The good side of a slide of nodes

A slide of nodes, seen in a copy of the level, is a slide site. So the copy has a side which is
good for the tubes of both nodes and contains the part of the level in which the slide happens.

## Main results

* `HandleCalculus.Site.exists_isSlideSite_of_isSlideAlong`;
* `HandleCalculus.Site.exists_isGoodSide_of_isSlideAlong`.
-/

noncomputable section

open Set Filter Function Metric Real TopologicalSpace
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Site

open Canon Cerf

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M]
  {L : Type*} [TopologicalSpace L] [ChartedSpace E3 L] [IsManifold (𝓡 3) ∞ L]
  [CompactSpace L] {κ : L → M}

/-- A map from an open set of a normed space into the range of an embedded compact three-manifold
is smooth as a map into that manifold. -/
theorem exists_lift_of_mapsTo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nonempty L]
    (hκ : ContMDiff (𝓡 3) (𝓡 4) ∞ κ) (hinj : Injective κ)
    (himm : ∀ q, Injective (mfderiv (𝓡 3) (𝓡 4) κ q)) {V : Set E} (hV : IsOpen V) {Φ : E → M}
    (hΦ : ContMDiffOn 𝓘(ℝ, E) (𝓡 4) ∞ Φ V) (hmaps : MapsTo Φ V (range κ)) :
    ∃ Ψ : E → L, ContMDiffOn 𝓘(ℝ, E) (𝓡 3) ∞ Ψ V ∧ ∀ z ∈ V, κ (Ψ z) = Φ z := by
  obtain ⟨n, j, hj, hjemb, hjd⟩ :=
    exists_embedding_euclidean_of_compact (I := 𝓡 4) (M := M)
  let U : Opens E := ⟨V, hV⟩
  refine ⟨invFun κ ∘ Φ, ?_, fun z hz => invFun_eq (hmaps hz)⟩
  have hres : ContMDiff 𝓘(ℝ, E) (𝓡 4) ∞ fun z : U => Φ z := fun z =>
    contMDiffAt_subtype_iff.2 (hΦ.contMDiffAt (hV.mem_nhds z.2))
  have hd : ∀ q, Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (j ∘ κ) q) := fun q => by
    rw [mfderiv_comp q (hj.mdifferentiableAt (by simp)) (hκ.mdifferentiableAt (by simp))]
    exact (hjd (κ q)).comp (himm q)
  have hs : ContMDiff 𝓘(ℝ, E) (𝓡 3) ∞ fun z : U => invFun κ (Φ z) :=
    Manifold.contMDiff_of_comp_eq_of_injective_mfderiv (hj.comp hκ)
      (hjemb.injective.comp hinj) hd (hj.comp hres)
      fun z => congrArg j (invFun_eq (hmaps z.2))
  exact fun z hz => ((contMDiffAt_subtype_iff (f := invFun κ ∘ Φ) (x := (⟨z, hz⟩ : U))).1
    (hs ⟨z, hz⟩)).contMDiffWithinAt

variable {N N' : Node M} {e : Fin N.count ≃ Fin N'.count} {i j : Fin N.count}
  {Φ : ℂ × ℝ → M} {S S' : Fin N.count → ℝ × ℂ → L}

/-- A slide of nodes is a slide site in every copy of the level. -/
theorem exists_isSlideSite_of_isSlideAlong (hκ : ContMDiff (𝓡 3) (𝓡 4) ∞ κ) (hinj : Injective κ)
    (himm : ∀ q, Injective (mfderiv (𝓡 3) (𝓡 4) κ q)) (hrange : range κ = N.level)
    (h : N.IsSlideAlong N' e i j Φ) (hS : IsTubes S) (hS' : IsTubes S')
    (hST : ∀ k p, κ (S k p) = N.tube k p) (hST' : ∀ k p, κ (S' k p) = N'.tube (e k) p) :
    ∃ Ψ : ℂ × ℝ → L, IsSlideSite S S' i j Ψ ∧ ∀ z ∈ slideDomain, κ (Ψ z) = Φ z := by
  obtain ⟨hij, hΦ, hΦinj, hΦd, hΦmem, hdis, heq, hplanar, hmem, hline, haway⟩ := h
  have hne : Nonempty L := ⟨S i (0, 0)⟩
  obtain ⟨Ψ, hΨ, hκΨ⟩ := exists_lift_of_mapsTo hκ hinj himm isOpen_slideDomain hΦ
    (hrange ▸ hΦmem)
  have back : ∀ {q : L} {z : ℂ × ℝ}, z ∈ slideDomain → κ q = Φ z → q = Ψ z := fun hz e' =>
    hinj (e'.trans (hκΨ _ hz).symm)
  refine ⟨Ψ, ⟨hS, hS', hij, hΨ, fun a ha c hc e' => hΦinj ha hc ?_, fun p hp => ?_,
    fun k hki hkj s w hw ⟨z, hz, e'⟩ => ?_, fun k hk => funext fun p => hinj ?_,
    fun s w hw => ?_, fun s w hw ⟨z, hz, e'⟩ => ?_, fun x w hx hw => ?_,
    fun s w hw hk => hinj ?_⟩, hκΨ⟩
  · rw [← hκΨ a ha, ← hκΨ c hc, e']
  · have hd : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) Ψ p :=
      (hΨ.contMDiffAt (isOpen_slideDomain.mem_nhds hp)).mdifferentiableAt (by simp)
    have hev : κ ∘ Ψ =ᶠ[𝓝 p] Φ :=
      eventually_of_mem (isOpen_slideDomain.mem_nhds hp) hκΨ
    have h1 := hΦd p hp
    rw [← hev.mfderiv_eq, mfderiv_comp p (hκ.mdifferentiableAt (by simp)) hd] at h1
    let A : ℂ × ℝ →ₗ[ℝ] E3 := (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) Ψ p).toLinearMap
    have h2 : Injective A :=
      Injective.of_comp (f := mfderiv (𝓡 3) (𝓡 4) κ (Ψ p)) h1
    exact ⟨h2, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := A)
      (by simp [Module.finrank_prod, Complex.finrank_real_complex])).1 h2⟩
  · exact Set.disjoint_left.1 (hdis k hki hkj) ⟨z, hz, by rw [← hST, ← e', hκΨ z hz]⟩
      ⟨(s, w), ⟨trivial, mem_closedBall_zero_iff.2 hw⟩, rfl⟩
  · rw [hST', hST, heq k hk]
  · obtain ⟨hre, him⟩ := And.intro (abs_le.1 ((Complex.abs_re_le_norm w).trans hw))
      (abs_le.1 ((Complex.abs_im_le_norm w).trans hw))
    have hn : ‖(planarTube s w).1‖ = 1 + w.re / 8 := by
      simp only [planarTube, Complex.norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_eq_abs]
      exact abs_of_pos (by linarith)
    refine back ⟨by linarith, by linarith [(Complex.abs_re_le_norm _).trans hn.le],
      by linarith [(Complex.abs_im_le_norm _).trans hn.le],
      abs_lt.2 ⟨by show _ < w.im / 8; linarith, by show w.im / 8 < _; linarith⟩⟩ ?_
    rw [hST, hplanar s w hw]
  · exact hmem s w hw ⟨z, hz, by rw [← hST, ← e', hκΨ z hz]⟩
  · have hre := abs_le.1 ((Complex.abs_re_le_norm w).trans hw)
    have him := abs_le.1 ((Complex.abs_im_le_norm w).trans hw)
    have him2 : |w.im / 8| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
    have hgm := isSiteGraph_slideGraph.mem x
    have key : ∀ c : ℝ, (c = -3 ∨ c = slideGraph x) →
        ((⟨x, c + w.re / 8⟩ : ℂ), w.im / 8) ∈ slideDomain := by
      intro c hc
      have hc' : -3 ≤ c ∧ c ≤ 3 := by
        rcases hc with rfl | rfl
        · norm_num
        · exact hgm
      have hnorm : 1 / 2 < ‖(⟨x, c + w.re / 8⟩ : ℂ)‖ := by
        rcases hc with rfl | rfl
        · have := Complex.abs_im_le_norm (⟨x, -3 + w.re / 8⟩ : ℂ)
          have : -(-3 + w.re / 8) ≤ |(-3 + w.re / 8 : ℝ)| := neg_le_abs _
          linarith
        · rcases le_or_gt |x| 2 with hx2 | hx2
          · have e3 : slideGraph x = 3 := by
              have := isSiteGraph_slideGraph.inner x hx2
              rw [this, slideGraph, smoothTransition.one_of_one_le (by norm_num)]
              norm_num
            have := Complex.abs_im_le_norm (⟨x, slideGraph x + w.re / 8⟩ : ℂ)
            have : slideGraph x + w.re / 8 ≤ |slideGraph x + w.re / 8| := le_abs_self _
            linarith
          · have := Complex.abs_re_le_norm (⟨x, slideGraph x + w.re / 8⟩ : ℂ)
            linarith
      exact ⟨hnorm, hx, abs_lt.2 ⟨by show _ < c + w.re / 8; linarith,
        by show c + w.re / 8 < _; linarith⟩, him2⟩
    obtain ⟨h1, h2⟩ := hline x w hx hw
    exact ⟨back (key (-3) (Or.inl rfl)) ((hST _ _).trans h1),
      back (key (slideGraph x) (Or.inr rfl)) ((hST' _ _).trans h2)⟩
  · rw [hST', hST, haway s w hw hk]

/-- **One side of the level of a slide of nodes is good for the tubes of both nodes** and contains
a given compact part of the slide and the first tubes of any given radius below one. -/
theorem exists_isGoodSide_of_isSlideAlong [T2Space L] (hκ : ContMDiff (𝓡 3) (𝓡 4) ∞ κ)
    (hinj : Injective κ) (himm : ∀ q, Injective (mfderiv (𝓡 3) (𝓡 4) κ q))
    (hrange : range κ = N.level) (h : N.IsSlideAlong N' e i j Φ) (hS : IsTubes S)
    (hS' : IsTubes S') (hST : ∀ k p, κ (S k p) = N.tube k p)
    (hST' : ∀ k p, κ (S' k p) = N'.tube (e k) p) {C : Set (ℂ × ℝ)} (hC : IsCompact C)
    (hCd : C ⊆ slideDomain) {r : ℝ} (hr : r < 1) {ρ : ℝ} (hρ : ρ ∈ Ioo (1 / 2 : ℝ) 1) :
    ∃ U : Set L, (⋃ l, N.tube l '' (univ ×ˢ closedBall (0 : ℂ) r)) ∪ Φ '' C ⊆ κ '' U ∧
      ∀ g g', IsTubeFun S ρ g → IsTubeFun S' ρ g' →
        IsGoodSide g (tubeDomain S ρ) U ∧ IsGoodSide g' (tubeDomain S' ρ) U := by
  obtain ⟨Ψ, hΨ, hκΨ⟩ :=
    exists_isSlideSite_of_isSlideAlong hκ hinj himm hrange h hS hS' hST hST'
  obtain ⟨U, hsub, hgood⟩ := hΨ.exists_isGoodSide hC hCd hr hρ
  refine ⟨U, union_subset ?_ ?_, hgood⟩
  · refine iUnion_subset fun l => ?_
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨S l p, hsub (Or.inl (mem_iUnion.2 ⟨l, p, hp, rfl⟩)), hST l p⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨Ψ z, hsub (Or.inr ⟨z, hz, rfl⟩), hκΨ z (hCd hz)⟩

end HandleCalculus.Site

end
