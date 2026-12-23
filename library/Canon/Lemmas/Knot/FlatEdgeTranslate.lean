/-
Moving a flat edge along a free segment.
-/
import Canon.Lemmas.Knot.TranslationFamily

/-!
# Moving a flat edge along a free segment

Let the closed set `F` have a flat edge at `c`, and let the segment from `c` to `c + d` meet `F`
only in `c`.  A translation move supported in a thin neighbourhood of the segment carries the
flat edge to `c + d`: a small ball about `c` is translated by `d`, and the part of `F` in the
neighbourhood lies in the half-plane of the edge, so that the image of `F` lies in `F` and in
the region swept by the half-plane.

## Main results

* `Knot.sub_mem_halfPlane_iff`: the half-plane through `c + d` is a translate of the one
  through `c`.
* `Knot.IsFlatEdge.exists_translate`: a flat edge is moved along a free segment by a smooth
  family of diffeomorphisms supported near the segment.
-/

open Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace Knot

variable {n : ℕ}

/-! ### The translate of a flat edge -/

/-- The half-plane through `c + d` is the translate by `d` of the half-plane through `c`. -/
theorem sub_mem_halfPlane_iff {c T W d y : EuclideanSpace ℝ (Fin 3)} :
    y - d ∈ halfPlane c T W ↔ y ∈ halfPlane (c + d) T W := by
  constructor
  · rintro ⟨a, b, ha, hy⟩
    exact ⟨a, b, ha, by rw [eq_add_of_sub_eq hy]; abel⟩
  · rintro ⟨a, b, ha, rfl⟩
    exact ⟨a, b, ha, by abel⟩

/-- Moving a flat edge along a free segment: if the segment from the centre `c` of a flat edge
of the closed set `F` to `c + d` meets `F` only in `c` and lies in the open set `N`, then a
smooth family of diffeomorphisms which ends at a diffeomorphism fixing the points off `N` moves
the flat edge to `c + d`, with the same directions, and moves `F` into the union of `F` and the
region swept by the half-plane of the edge. -/
theorem IsFlatEdge.exists_translate {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {F : Set (EuclideanSpace ℝ (Fin 3))} {j : Fin n}
    {c T W : EuclideanSpace ℝ (Fin 3)} {ρ : ℝ} (h : IsFlatEdge L F j c T W ρ) (hF : IsClosed F)
        (d : EuclideanSpace ℝ (Fin 3))
    (hfree : ∀ τ ∈ Ioc (0 : ℝ) 1, c + τ • d ∉ F) {N : Set (EuclideanSpace ℝ (Fin 3))}
        (hN : IsOpen N)
    (hseg : ∀ τ ∈ Icc (0 : ℝ) 1, c + τ • d ∈ N) :
    ∃ (ψ : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)) (ρ' : ℝ),
        IsDiffeoFamily ψ ∧ (∀ x ∉ N, ψ 1 x = x) ∧
      IsFlatEdge (L.mapDiffeo (ψ 1)) (ψ 1 '' F) j (c + d) T W ρ' ∧
      ψ 1 '' F ⊆ F ∪ {y | ∃ a b σ : ℝ, 0 ≤ a ∧ 0 ≤ σ ∧ y = c + d + a • W + b • T - σ • d} := by
  -- the segment, and a radius `r` of a neighbourhood of it
  obtain ⟨seg, hsegdef⟩ : ∃ seg : Set (EuclideanSpace ℝ (Fin 3)), seg = (fun τ : ℝ => c + τ • d) ''
      Icc 0 1 := ⟨_, rfl⟩
  have hsegc : IsCompact seg := by
    rw [hsegdef]
    exact isCompact_Icc.image (by fun_prop)
  have hsegN : seg ⊆ N := by
    rw [hsegdef]
    rintro _ ⟨τ, hτ, rfl⟩
    exact hseg τ hτ
  obtain ⟨δ₁, hδ₁, hthN⟩ := hsegc.exists_thickening_subset_open hN hsegN
  have hseg'F : seg \ ball c (ρ / 2) ⊆ Fᶜ := by
    rw [hsegdef]
    rintro _ ⟨⟨τ, hτ, rfl⟩, hnb⟩ hF'
    have hτ0 : τ ≠ 0 := by
      rintro rfl
      exact hnb (by simpa using half_pos h.pos)
    exact hfree τ ⟨lt_of_le_of_ne hτ.1 (Ne.symm hτ0), hτ.2⟩ hF'
  obtain ⟨δ₂, hδ₂, hthF⟩ :=
    (hsegc.diff isOpen_ball).exists_thickening_subset_open hF.isOpen_compl hseg'F
  obtain ⟨r, hr, hr1, hr2, hr3⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ δ₁ ∧ r ≤ δ₂ ∧ r ≤ ρ / 2 :=
    ⟨min (min δ₁ δ₂) (ρ / 2), lt_min (lt_min hδ₁ hδ₂) (half_pos h.pos),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      min_le_right _ _⟩
  have hr' : 0 < r / 2 := by positivity
  -- the neighbourhood lies in `N`, and it meets `F` inside the half-plane of the edge
  have hUN : thickening r seg ⊆ N := (thickening_mono hr1 _).trans hthN
  have hFU : ∀ x ∈ F, x ∈ thickening r seg → x ∈ halfPlane c T W := by
    intro x hxF hxU
    obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.1 hxU
    by_cases hyb : y ∈ ball c (ρ / 2)
    · have hxb : x ∈ ball c ρ := by
        rw [mem_ball] at hyb ⊢
        calc dist x c ≤ dist x y + dist y c := dist_triangle _ _ _
          _ < r + ρ / 2 := add_lt_add hxy hyb
          _ ≤ ρ := by linarith
      have hx : x ∈ F ∩ ball c ρ := ⟨hxF, hxb⟩
      rw [h.surface] at hx
      exact hx.1
    · exact absurd hxF
        (hthF (thickening_mono hr2 _ (mem_thickening_iff.2 ⟨y, ⟨hy, hyb⟩, hxy⟩)))
  -- the translation move of a small ball about `c`
  have hKU : ∀ x ∈ closedBall c (r / 2), ∀ τ ∈ Icc (0 : ℝ) 1,
      x + τ • d ∈ thickening r seg := by
    intro x hx τ hτ
    refine mem_thickening_iff.2 ⟨c + τ • d, hsegdef ▸ ⟨τ, hτ, rfl⟩, ?_⟩
    rw [dist_add_right]
    exact lt_of_le_of_lt (mem_closedBall.1 hx) (by linarith)
  obtain ⟨ψ, hψ, hoff, hK, hpath⟩ :=
    exists_translation_family d (isCompact_closedBall c (r / 2)) isOpen_thickening hKU
  refine ⟨ψ, r / 2, hψ, fun x hx => hoff x fun hxU => hx (hUN hxU), ?_, ?_⟩
  · -- in the small ball about `c + d` the image of a set is its translate
    have hdist : ∀ y : EuclideanSpace ℝ (Fin 3), dist (y - d) c = dist y (c + d) := by
      intro y
      rw [dist_eq_norm, dist_eq_norm]
      congr 1
      abel
    have himg : ∀ (S : Set (EuclideanSpace ℝ (Fin 3))) (y : EuclideanSpace ℝ (Fin 3)), y ∈ ball
        (c + d) (r / 2) →
        (y ∈ ψ 1 '' S ↔ y - d ∈ S) := by
      intro S y hy
      have hyK : y - d ∈ closedBall c (r / 2) := by
        rw [mem_closedBall, hdist]
        exact (mem_ball.1 hy).le
      have hΦ : ψ 1 (y - d) = y := by rw [hK _ hyK, sub_add_cancel]
      constructor
      · rintro ⟨x, hx, hxy⟩
        have hxy' : x = y - d := (ψ 1).injective (hxy.trans hΦ.symm)
        rw [← hxy']
        exact hx
      · intro hS
        exact ⟨y - d, hS, hΦ⟩
    have hball : ∀ y : EuclideanSpace ℝ (Fin 3), y ∈ ball (c + d) (r / 2) → y - d ∈ ball c ρ := by
      intro y hy
      rw [mem_ball] at hy ⊢
      rw [hdist]
      linarith
    exact
      { pos := hr'
        norm_T := h.norm_T
        norm_W := h.norm_W
        inner_TW := h.inner_TW
        surface := by
          ext y
          constructor
          · rintro ⟨hy1, hy2⟩
            have h1 : y - d ∈ F ∩ ball c ρ := ⟨(himg F y hy2).1 hy1, hball y hy2⟩
            rw [h.surface] at h1
            exact ⟨sub_mem_halfPlane_iff.1 h1.1, hy2⟩
          · rintro ⟨hy1, hy2⟩
            have h1 : y - d ∈ halfPlane c T W ∩ ball c ρ :=
              ⟨sub_mem_halfPlane_iff.2 hy1, hball y hy2⟩
            rw [← h.surface] at h1
            exact ⟨(himg F y hy2).2 h1.1, hy2⟩
        carrier := by
          rw [Link.carrier_mapDiffeo]
          ext y
          constructor
          · rintro ⟨hy1, hy2⟩
            have h1 : y - d ∈ L.carrier ∩ ball c ρ := ⟨(himg _ y hy2).1 hy1, hball y hy2⟩
            rw [h.carrier] at h1
            obtain ⟨b, hb⟩ := h1.1
            exact ⟨⟨b, by rw [eq_add_of_sub_eq hb]; abel⟩, hy2⟩
          · rintro ⟨⟨b, rfl⟩, hy2⟩
            have h1 : c + d + b • T - d ∈ {x | ∃ b : ℝ, x = c + b • T} ∩ ball c ρ :=
              ⟨⟨b, by abel⟩, hball _ hy2⟩
            rw [← h.carrier] at h1
            exact ⟨(himg _ _ hy2).2 h1.1, hy2⟩
        through := by
          obtain ⟨t₀, κ, hκ, ht₀, hderiv⟩ := h.through
          refine ⟨t₀, κ, hκ, ?_, ?_⟩
          · show ψ 1 (L j t₀) = c + d
            rw [ht₀, hK c (mem_closedBall_self hr'.le)]
          · have hev : (L.mapDiffeo (ψ 1)) j =ᶠ[nhds t₀] fun t => L j t + d := by
              have hcont : ContinuousAt (L j) t₀ := (L.contMDiff j).continuous.continuousAt
              have hnhds : L j ⁻¹' ball c (r / 2) ∈ nhds t₀ :=
                hcont.preimage_mem_nhds (by rw [ht₀]; exact ball_mem_nhds c hr')
              filter_upwards [hnhds] with t ht
              exact hK _ (ball_subset_closedBall ht)
            rw [hev.deriv_eq, deriv_add_const]
            exact hderiv }
  · -- the image of the surface
    rintro y ⟨x, hxF, rfl⟩
    by_cases hxU : x ∈ thickening r seg
    · right
      obtain ⟨a, b, ha, hx⟩ := hFU x hxF hxU
      obtain ⟨τ, hτ, hτx⟩ := hpath x
      refine ⟨a, b, 1 - τ, ha, by linarith [hτ.2], ?_⟩
      rw [hτx, hx, sub_smul, one_smul]
      abel
    · left
      rw [hoff x hxU]
      exact hxF

end Knot
