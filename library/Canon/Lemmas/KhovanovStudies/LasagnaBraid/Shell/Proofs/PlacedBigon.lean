/-
A parallel second move redrawn over a dilated standard bigon.
-/
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Switch.BigonModel

/-!
# Parallel second moves placed over the standard bigon

The two sides of a parallel second move in a round disc can be redrawn such that inside a disc they
are the standard strands and the standard bigon of the sign of the first crossing, moved by one
orientation preserving affine map.

## Main results

* `KhovanovStudies.LasagnaBraid.exists_placedBigon`: **the placed bigon.**
-/

noncomputable section

open Set GlFoam FoamCat FloerLinks FloerLinks.MovePlacement
open FurtherProofs.LasagnaBraid
open scoped Manifold

namespace KhovanovStudies.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {D D' : DrawnDiagram} {c : ℝ × ℝ} {R : ℝ} {m : ℕ}

/-- The standard bigon dilated into a disc has its type there. -/
theorem hasBigonType_dilation (c : ℝ × ℝ) {r : ℝ} (hr : 0 < r) (pos : Bool) :
    HasBigonType
      ((dilation ((12 : ℝ), (16 : ℝ)) c (by norm_num : (0 : ℝ) < 20) hr).diagram
        (StandardBigon.bigon pos)) (roundDisc c r) 0 true pos := by
  have himg : (dilation ((12 : ℝ), (16 : ℝ)) c (by norm_num : (0 : ℝ) < 20) hr).map ''
      StandardBigon.disc = roundDisc c r := image_dilation _ hr
  rw [← himg]
  intro u v hu hv hne hp
  rw [precedes_diagram] at hp ⊢
  rw [OrientedAffine.isPositive_diagram]
  exact StandardBigon.hasBigonType pos u v hu hv hne hp

/-- **The placed bigon.**  Two diagrams that differ in a round disc by a parallel second move, the
crossings in the first one, are redrawn as the moved standard bigon and strands. -/
theorem exists_placedBigon (hR : 0 < R)
    (hag : AgreeOutside D D' (roundDisc c R) m) (hap : CrossingsApart D)
    (hap' : CrossingsApart D') (hclean : IsCleanRim D (roundDisc c R))
    (ht : TouchesRimAtEnds D (roundDisc c R)) (ht' : TouchesRimAtEnds D' (roundDisc c R))
    (hk : IsMoveShape D (roundDisc c R) m 2 2) (hk' : IsMoveShape D' (roundDisc c R) m 2 0)
    (hj : ∀ p q, Joins D (roundDisc c R) p q ↔ Joins D' (roundDisc c R) p q)
    (hover : ∀ u v : Fin D.numCrossings, m ≤ (u : ℕ) → m ≤ (v : ℕ) →
      SameArc D (roundDisc c R) (D.overEdge u) (D.overEdge v))
    (hpar : ∀ u v : Fin D.numCrossings, m ≤ (u : ℕ) → m ≤ (v : ℕ) → u ≠ v →
      Precedes D (roundDisc c R) (D.overEdge u) (D.overEdge v) →
      Precedes D (roundDisc c R) (D.underEdge u) (D.underEdge v)) :
    ∃ (E E' : DrawnDiagram) (ρ : ℝ) (H H' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (A : OrientedAffine)
      (pos : Bool), 0 < ρ ∧ (CrossingsApart E ∧ CrossingsApart E') ∧
      (∀ {n : ℕ} (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
        (χ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)), Draws D L χ → Draws E L (H.trans χ)) ∧
      (∀ {n : ℕ} (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
        (χ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)), Draws D' L χ → Draws E' L (H'.trans χ)) ∧
      EqOn H H' (interior (roundDisc c ρ))ᶜ ∧ H '' roundDisc c ρ = roundDisc c R ∧
      A.map '' StandardBigon.disc = roundDisc c ρ ∧ AgreeOutside E' E (roundDisc c ρ) m ∧
      SameInside (A.diagram StandardBigon.strands) E' (roundDisc c ρ) 0 m ∧
      SameInside (A.diagram (StandardBigon.bigon pos)) E (roundDisc c ρ) 0 m ∧
      E'.numCrossings = m ∧ E.numCrossings = m + 2 := by
  classical
  have hr : 0 < R / 2 := half_pos hR
  obtain ⟨L, g, h, L', g', h', x, y, s, t, hB, hE, hrim⟩ :=
    exists_bigonSides hR hag ht ht' hk hk' hj hover
  set pos := decide (D.IsPositive x) with hposdef
  set A := dilation ((12 : ℝ), (16 : ℝ)) c (by norm_num : (0 : ℝ) < 20) hr
  have hM : IsMoveModel 2 (A.diagram StandardBigon.strands) (A.diagram (StandardBigon.bigon pos))
      c (R / 2) := (StandardBigon.isMoveModel 2 pos).moved hr
  have himg : A.map '' StandardBigon.disc = roundDisc c (R / 2) := image_dilation _ hr
  have hS₁ : IsMoveShape (A.diagram StandardBigon.strands) (roundDisc c (R / 2)) 0 2 0 :=
    himg ▸ A.isMoveShape_diagram StandardBigon.isMoveShape_strands
  have hS₂ : IsMoveShape (A.diagram (StandardBigon.bigon pos)) (roundDisc c (R / 2)) 0 2 2 :=
    himg ▸ A.isMoveShape_diagram (StandardBigon.isMoveShape_bigon pos)
  obtain ⟨a, k₁, k₂, -, hsh₁, -, hjS, h₂, -⟩ := hM.shape
  obtain rfl : a = 2 := hsh₁.2.1.symm.trans hS₁.2.1
  obtain ⟨LS', gS', hS', LS, gS, hS, u, v, sS, tS, hBS, hES, hrimS⟩ :=
    exists_bigonSides hr hM.agree.symm hM.touches' hM.touches hS₂ hS₁
      (fun p q => (hjS p q).symm) ((h₂ rfl).2)
  obtain ⟨hpos, hparS⟩ :=
    hasBigonType_dilation c hr pos u v hBS.le.1 hBS.le.2.1 hBS.le.2.2 hBS.first
  have hord : HaveSameOrder c c R (R / 2) h.rimPoint hS'.rimPoint := by
    obtain ⟨n, f, θ, θ', hf, hθ, hθ', hfθ⟩ :=
      haveSameOrder_bigon (c := c) (c' := c) hB.lt hBS.lt hB.arcs hBS.arcs
        (by rw [hB.turn, hBS.turn, hpos, hposdef, decide_eq_true_iff])
        (iff_of_true (hB.order.1 (hpar x y hB.le.1 hB.le.2.1 hB.le.2.2 hB.first))
          (hBS.order.1 (hparS.2 rfl)))
    refine ⟨n, f, θ, θ', hf, hθ, hθ', fun i => ?_⟩
    rw [← h.arcEnd_chain, ← hS'.arcEnd_chain]
    exact hfθ i
  have hm' : HasMatching hS' h := by
    refine hasMatching_of_carries hr hR hM.agree.2.2.2.2.2.2.1 hM.touches' hag.2.2.2.2.2.1 ht
      (first := true) ?_ ?_ fun T hdisc _ hends =>
        exists_homeomorph_bigon hBS.lt hB.lt hBS.arcs hB.arcs hdisc hends
    all_goals intro q hq
    · rw [hBS.times] at hq
      rcases hq with rfl | rfl <;> exact .inl (by simp)
    · rw [hB.times] at hq
      rcases hq with rfl | rfl <;> exact .inl (by simp)
  have hm : HasMatching hS h' := by
    refine hasMatching_of_carries hr hR hM.agree.2.2.2.2.2.1 hM.touches hag.2.2.2.2.2.2.1 ht'
      (first := true) ?_ ?_ fun T hdisc _ hends => exists_homeomorph_simple hES.1 hE.1 hdisc hends
    all_goals intro q hq
    · rw [hES.2] at hq; exact hq.elim
    · rw [hE.2] at hq; exact hq.elim
  obtain ⟨E, E', H, H', hEE', ⟨hin, hin'⟩, hapart, -, hdraw, hdraw', heq, himgH, -⟩ :=
    exists_redrawn_of_matching two_pos hr (half_lt_self hR) hag hap hap' hclean h h' 1
      (fun _ => rfl) (fun w => (hrim w).symm) hM.agree.symm hM.apart' hM.apart hM.touches'
      hM.touches hS' hS (fun w => (hrimS w).symm) hord hm' hm
  refine ⟨E, E', R / 2, H, H', A, pos, hr, hapart, hdraw, hdraw', heq, himgH, himg, hEE'.symm,
    hin', hin, ?_, ?_⟩
  · have : (0 : ℕ) + m = E'.numCrossings + 0 := hin'.2.1
    omega
  · have : (2 : ℕ) + m = E.numCrossings + 0 := hin.2.1
    omega

end KhovanovStudies.LasagnaBraid

end
