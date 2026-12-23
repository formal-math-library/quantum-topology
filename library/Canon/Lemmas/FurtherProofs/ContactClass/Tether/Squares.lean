/-
Diffeotopies that fix the tether of a frame and keep a set along it keep the squares.
-/
import Canon.Lemmas.FloerAnalysis.ISO.Fingers
import Canon.Lemmas.FurtherProofs.ContactClass.Tether.Frame

/-!
# Squares kept by diffeotopies

A diffeotopy that fixes the tether of a frame and keeps a set which follows the frame keeps the part
of the set in each square, because the set leaves the square only through the tether.

## Main results

* `FurtherProofs.ContactClass.Follows.map_mem_square_iff`: the points in a square.
-/

open Set Filter Metric Topology HeegaardFloer Manifold3
open Complex (I)
open scoped Manifold

noncomputable section

namespace FurtherProofs.ContactClass

open FloerAnalysis.Isotopy

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] {κ : Type*} {Z C : Set S}
  {Ψ : κ → OpenPartialHomeomorph S ℂ} {ω : ℂ} {j : κ} {p : S}

/-- The times at which a point is in the square form an open and closed set. -/
private theorem Follows.map_mem_square (h : Follows Z Ψ ω C) (hω : ω ^ 4 = 1)
    (hΨ : (Ψ j).target = ball 0 1) (Φ : AmbientIsotopy 𝓘(ℝ, ℂ) (tether Z Ψ ω))
    (hC : ∀ t, Φ.map t p ∈ C) {s : ℝ} (hs : Φ.map s p ∈ square (Ψ j)) (t : ℝ) :
    Φ.map t p ∈ square (Ψ j) := by
  obtain ⟨r, g, hr, -, hg⟩ := h.exists_isGraphOn j
  have hω1 : ‖ω‖ = 1 := by
    have := congrArg norm hω
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg ω) (by norm_num)).1 this
  have hball : ∀ w : ℂ, |w.re| ≤ 1 / 2 → |w.im| ≤ 1 / 2 → ω * w ∈ (Ψ j).symm.source := by
    intro w h1 h2
    show _ ∈ (Ψ j).target
    rw [hΨ, ← Complex.re_add_im w]
    exact mem_ball_of_abs_le hω1 (h1.trans (by norm_num)) (h2.trans (by norm_num))
  have hsq : square (Ψ j) = (fun w => (Ψ j).symm (ω * w)) '' (Icc (-(1 / 2)) (1 / 2) ×ℂ
      Icc (-(1 / 2)) (1 / 2)) := by
    ext q
    rw [mem_square_iff hω]
    constructor
    · rintro ⟨x, y, hx, hy, rfl⟩
      exact ⟨⟨x, y⟩, ⟨abs_le.1 hx, abs_le.1 hy⟩, by rw [Complex.mk_eq_add_mul_I]⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w.re, w.im, abs_le.2 hw.1, abs_le.2 hw.2, by rw [Complex.re_add_im]⟩
  have hcl : IsClosed (square (Ψ j)) := hsq ▸
    ((isCompact_Icc.reProdIm isCompact_Icc).image_of_continuousOn ((Ψ j).continuousOn_symm.comp
      (by fun_prop) fun w hw => hball w (abs_le.2 hw.1) (abs_le.2 hw.2))).isClosed
  have hc : Continuous fun t : ℝ => Φ.map t p :=
    Φ.contMDiff_map.continuous.comp (continuous_id.prodMk continuous_const)
  refine ((IsClopen.eq_univ ⟨hcl.preimage hc, isOpen_iff_mem_nhds.2 fun t ht => ?_⟩ ⟨s, hs⟩).ge
    (mem_univ t) :)
  obtain ⟨x, y, hx, hy, e⟩ := (mem_square_iff hω).1 ht
  rcases hx.lt_or_eq with hx' | hx'
  · have hxr := abs_le.1 (hx.trans hr.le)
    obtain rfl := (hg.mem_iff x hxr y (abs_le.1 (hy.trans hr.le))).1 (e ▸ hC t)
    have hy' := (hg.abs_lt x hxr).trans (by norm_num : (1 : ℝ) / 4 < 1 / 2)
    have hV : IsOpen (Ioo (-(1 / 2) : ℝ) (1 / 2) ×ℂ Ioo (-(1 / 2) : ℝ) (1 / 2)) :=
      isOpen_Ioo.reProdIm isOpen_Ioo
    have hω0 : ω ≠ 0 := fun h0 => by simp [h0] at hω1
    refine hc.continuousAt.preimage_mem_nhds (mem_of_superset
      (((Ψ j).symm.isOpen_image_of_subset_source ((Homeomorph.mulLeft₀ ω hω0).isOpenMap _ hV)
        ?_).mem_nhds ⟨_, ⟨⟨x, g x⟩, ⟨abs_lt.1 hx', abs_lt.1 hy'⟩, rfl⟩, ?_⟩) ?_)
    · rintro _ ⟨w, hw, rfl⟩
      exact hball w (abs_lt.2 hw.1).le (abs_lt.2 hw.2).le
    · exact (congrArg _ (congrArg _ (Complex.mk_eq_add_mul_I x (g x)))).trans e
    · rw [hsq, image_image]
      exact image_mono (Complex.reProdIm_subset_iff.2 (prod_mono Ioo_subset_Icc_self
        Ioo_subset_Icc_self))
  · have hq : Φ.map t p ∈ tether Z Ψ ω := .inr ⟨j, x, y, hx', hy, e⟩
    have hp : Φ.map t p = p := (Φ.map t).injective (Φ.map_eq_self t _ hq)
    refine univ_mem' fun t' => ?_
    show Φ.map t' p ∈ square (Ψ j)
    rw [Φ.map_eq_self t' p (hp ▸ hq), ← hp]
    exact ht

/-- **Squares are kept**: a diffeotopy that fixes the tether and keeps the point `p` on a set along
the frame does not move it into or out of a square. -/
theorem Follows.map_mem_square_iff (h : Follows Z Ψ ω C) (hω : ω ^ 4 = 1)
    (hΨ : (Ψ j).target = ball 0 1) (Φ : AmbientIsotopy 𝓘(ℝ, ℂ) (tether Z Ψ ω))
    (hC : ∀ t, Φ.map t p ∈ C) (t : ℝ) : Φ.map t p ∈ square (Ψ j) ↔ p ∈ square (Ψ j) :=
  ⟨fun ht => Φ.map_zero p ▸ h.map_mem_square hω hΨ Φ hC ht 0,
    fun hp => h.map_mem_square hω hΨ Φ hC (s := 0) (by rwa [Φ.map_zero]) t⟩

end FurtherProofs.ContactClass

end
