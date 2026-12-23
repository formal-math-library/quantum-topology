/-
Flat pieces of surfaces are carried to the plane of the diagram.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.DepthShift
import Canon.Lemmas.Kirby.EmbeddedTangle.PieceMotion
import Canon.Lemmas.FurtherNotions.KirbySlide.StandardGerm

/-!
# Flat pieces of surfaces in boxes

Consider a piece of a surface to which the blackboard framing is normal.  If it lies in a plane
parallel to the plane of the diagram near one of its points, then an isotopy of the cube carries the
most part of it to a small rectangle in the plane of the diagram.  A Kirby tangle that is contained
in the piece near its interior is carried to the plane of the diagram there.

## Main results

* `Kirby.CubeTangle.IsFlatPiece.exists_slab`: a slab around the piece.
* `Kirby.CubeTangle.IsFlatPiece.exists_box`: the isotopy.
-/

open Set Filter Manifold TangleB Metric
open scoped ContDiff Topology

noncomputable section

namespace Kirby.CubeTangle

variable {b : ℝ × ℝ → ℝ × ℝ × ℝ} {R P S : Set (ℝ × ℝ)} {F : Set (ℝ × ℝ × ℝ)}

/-- **The slab around a flat piece** meets the set `F` only in the piece, if near the interior of
the piece this set lies in the piece. -/
theorem IsFlatPiece.exists_slab (hb : IsFlatPiece b R) (hR : IsCompact R) (hPR : P ⊆ R)
    (hS : IsCompact S) (hSP : S ⊆ P) (hF : IsClosed (F \ b '' P)) :
    ∃ s > 0, ∀ q ∈ S, ∀ y, |y| < s → b q + (0, y, 0) ∈ F → y = 0 := by
  let ι : ℝ × ℝ → ℝ × ℝ × ℝ := fun q => (q.1, 0, q.2)
  have hι : Continuous ι := by fun_prop
  have hbι : ∀ q, pieceSlab b (ι q) = b q := fun q => by simp [pieceSlab, ι]
  obtain ⟨Ω, hΩ, hRΩ, hΩi, -, -⟩ := exists_isOpen_embedded (contDiff_pieceSlab hb.1) (hR.image hι)
    isOpen_univ (by
      rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ e
      rw [hbι, hbι] at e
      rw [hb.2.1 hq hq' e]) (fun _ _ => mem_univ _) (by
      rintro _ ⟨q, hq, rfl⟩
      exact det_fderiv_pieceSlab_ne_zero hb.1 (hb.2.2.2 q hq))
  have h1 : ∀ᶠ y in 𝓝 (0 : ℝ), ∀ q ∈ S, (q.1, y, q.2) ∈ Ω ∧ b q + (0, y, 0) ∉ F \ b '' P := by
    refine hS.eventually_forall_of_forall_eventually fun q hq => ?_
    have hc : Continuous fun z : ℝ × ℝ × ℝ => (z.2.1, z.1, z.2.2) := by fun_prop
    have hc' : Continuous fun z : ℝ × ℝ × ℝ => b z.2 + (0, z.1, 0) :=
      (hb.1.continuous.comp continuous_snd).add (by fun_prop)
    refine (hc.continuousAt.eventually (hΩ.mem_nhds (hRΩ ⟨q, hPR (hSP hq), rfl⟩))).and
      (hc'.continuousAt.eventually (hF.isOpen_compl.mem_nhds ?_))
    have h2 : b q + (0, 0, 0) = b q := by simp
    simp only [h2]
    exact fun h3 => h3.2 ⟨q, hSP hq, rfl⟩
  obtain ⟨s, hs, h2⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨s, hs, fun q hq y hy hF' => ?_⟩
  obtain ⟨h3, h4⟩ := h2 (by simpa using hy) q hq
  obtain ⟨q', hq', e⟩ : b q + (0, y, 0) ∈ b '' P := by_contra fun h5 => h4 ⟨hF', h5⟩
  have h5 := hΩi (hRΩ ⟨q', hPR hq', rfl⟩) h3 (by rw [hbι, e]; rfl)
  exact (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h5).symm

/-- **Flat pieces in boxes.**  If a flat piece lies in a plane near the point `0`, then an isotopy
of the cube carries its part over `S` to a small copy of `S` in the plane of the diagram.  It keeps
the direction of the blackboard framing along a set `F` that is contained in the piece near its
interior. -/
theorem IsFlatPiece.exists_box (hb : IsFlatPiece b R) (hR : IsCompact R) (hP : IsOpen P)
    (hPR : P ⊆ R) (hPs : StarConvex ℝ 0 P) (hS : IsCompact S) (hSP : S ⊆ P) (h0 : 0 ∈ S)
    (hg : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), b q = b 0 + (q.1, 0, q.2)) (hF : IsClosed (F \ b '' P)) :
    ∃ (H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (c d r s : ℝ), IsSupportedFamily (openBox 1 1) H ∧
      0 < r ∧ 0 < s ∧ (∀ q ∈ S, ∀ y, |y| < s → (b q + (0, y, 0) ∈ F → y = 0) ∧
        H 1 (b q + (0, y, 0)) = (c + r * q.1, y, d + r * q.2) ∧
          (c + r * q.1, y, d + r * q.2) ∈ openBox 1 1) ∧
      ∀ p ∈ F, ∃ k : ℝ, 0 < k ∧ fderiv ℝ (H 1) p (0, 1, 0) = (0, k, 0) := by
  obtain ⟨hbs, hbi, hbm, hbd⟩ := id hb
  obtain ⟨Ψ, hΨ, hΨf, hΨ0⟩ := exists_isSupportedFamily_depth (hbm (hPR (hSP h0)))
  obtain ⟨ε, hε, hΨε⟩ := Metric.eventually_nhds_iff_ball.1 hΨ0
  -- the piece is contracted
  obtain ⟨r, hr, θ, hθ, hθS⟩ := FurtherNotions.KirbySlide.exists_isSupportedFamily_smul hS hP hPs hSP
    (hg.and (ball_mem_nhds 0 hε))
  obtain ⟨Θ, s₁, hs₁, hΘ, hΘb, hΘF⟩ := exists_isSupportedFamily_piece hb hR hP hPR hθ hF
    isOpen_univ fun _ _ => mem_univ _
  obtain ⟨s₂, hs₂, hF0⟩ := hb.exists_slab hR hPR hS hSP hF
  refine ⟨fun t p => Ψ t (Θ t p), (b 0).1, (b 0).2.2, r, min (min s₁ s₂) (min ε 1),
    hΨ.comp (hΘ.mono inter_subset_right), hr, lt_min (lt_min hs₁ hs₂) (lt_min hε one_pos),
    fun q hq y hy => ?_, fun p hp => ?_⟩
  · simp only [lt_min_iff] at hy
    obtain ⟨⟨hy₁, hy₂⟩, hyε, hy1⟩ := hy
    obtain ⟨h1, h2, h3⟩ := hθS q hq
    have h4 : b (r • q) + (0, y, 0) = ((b 0).1 + r * q.1, (b 0).2.1 + y, (b 0).2.2 + r * q.2) := by
      rw [h2]
      ext <;> simp
    refine ⟨hF0 q hq y hy₂, ?_, ?_⟩
    · have h5 : Ψ 1 (b (r • q) + (0, y, 0)) = b (r • q) + (0, y, 0) - (0, (b 0).2.1, 0) := by
        refine hΨε _ ?_
        rw [h2, add_assoc, mem_ball_iff_norm, add_sub_cancel_left]
        have h6 := mem_ball_zero_iff.1 h3
        refine max_lt ?_ (max_lt ?_ ?_)
        · simpa using (norm_fst_le (r • q)).trans_lt h6
        · simpa using hyε
        · simpa using (norm_snd_le (r • q)).trans_lt h6
      change Ψ 1 (Θ 1 _) = _
      rw [hΘb q (hSP hq) y hy₁, h1, h5, h4]
      ext <;> simp
    · obtain ⟨h5, h6⟩ := abs_lt.1 hy1
      have h7 : b (r • q) ∈ openBox 1 1 := hbm (hPR (h1 ▸ hθ.mapsTo 1 (hSP hq)))
      rw [h2] at h7
      exact ⟨h7.1, h7.2.1, h5, h6, by simpa using h7.2.2.2.2⟩
  · obtain ⟨k, hk, e⟩ := hΨf (Θ 1 p)
    refine ⟨k, hk, ?_⟩
    have hΘd := (hΘ.contDiff 1).differentiable (by simp) p
    have h1 : fderiv ℝ (Θ 1) p (0, 1, 0) = (0, 1, 0) := by
      by_cases h2 : p ∈ b '' P
      · obtain ⟨q, hq, rfl⟩ := h2
        have h3 : ∀ v : ℝ × ℝ × ℝ, HasDerivAt (fun y : ℝ => v + (0, y, 0)) (0, 1, 0) 0 := fun v =>
          ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
            ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))).const_add v
        have h4 : HasFDerivAt (Θ 1) (fderiv ℝ (Θ 1) (b q)) (b q + (0, 0, 0)) := by
          rw [show ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = 0 from rfl, add_zero]
          exact hΘd.hasFDerivAt
        refine (h4.comp_hasDerivAt 0 (h3 (b q))).unique
          ((h3 (b (θ 1 q))).congr_of_eventuallyEq ?_)
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hs₁] with y hy
        exact hΘb q hq y (by simpa using hy)
      · rw [(hΘF p ⟨hp, h2⟩).fderiv_eq, fderiv_id]
        rfl
    change fderiv ℝ (Ψ 1 ∘ Θ 1) p _ = _
    rw [fderiv_comp _ ((hΨ.contDiff 1).differentiable (by simp) _) hΘd,
      ContinuousLinearMap.comp_apply, h1, e]

end Kirby.CubeTangle

end
