/-
Twin second moves over the standard parallel bigons.
-/
import Canon.Lemmas.FloerLinks.MoveStep.Placement.BigonMove
import Canon.Lemmas.FloerLinks.Reidemeister.BigonModels
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Switch.Agree

/-!
# Twin second moves

The standard parallel bigon switched at both crossings is the standard parallel bigon with the
other strand on top.  So the two sides of a parallel second move can be redrawn once such that the
side without crossings has maps of a move both to the other side and to this side switched at its
two crossings in the disc.

## Main definitions

* `FurtherProofs.LasagnaBraid.innerCrossings`: the crossings numbered inside.

## Main results

* `FurtherProofs.LasagnaBraid.exists_twinRedrawn_bigon`: the redrawn twin moves.
-/

noncomputable section

open Set GlFoam FoamCat FloerLinks FloerLinks.MovePlacement
open scoped Manifold

namespace FurtherProofs.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {D D' : DrawnDiagram} {c : ℝ × ℝ} {R : ℝ} {m : ℕ}

/-- The crossings numbered from `m` on. -/
def innerCrossings (D : DrawnDiagram) (m : ℕ) : Finset (Fin D.numCrossings) :=
  Finset.univ.filter fun c => m ≤ (c : ℕ)

theorem mem_innerCrossings {x : Fin D.numCrossings} : x ∈ innerCrossings D m ↔ m ≤ (x : ℕ) := by
  simp [innerCrossings]

/-- Where two crossings are inside, they are all crossings inside. -/
theorem innerCrossings_eq_pair (hD : D.numCrossings = m + 2) {x y : Fin D.numCrossings}
    (hx : m ≤ (x : ℕ)) (hy : m ≤ (y : ℕ)) (hne : x ≠ y) : innerCrossings D m = {x, y} := by
  ext z
  simp only [mem_innerCrossings, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun hz => ?_, by rintro (rfl | rfl) <;> assumption⟩
  simp only [Fin.ext_iff] at hne ⊢
  omega

/-- What is a parallel bigon inside is, switched inside, the bigon with the other strand on top. -/
theorem sameInside_switchAt_bigon (A : OrientedAffine) {pos : Bool} {U : Set (ℝ × ℝ)}
    (h : SameInside (A.diagram (StandardBigon.bigon pos)) D U 0 m) :
    SameInside (A.diagram (StandardBigon.bigon (!pos))) (switchAt D (innerCrossings D m)) U 0 m
      := by
  obtain ⟨hseg, hnum, hin⟩ := h
  refine ⟨hseg, hnum, fun x x' hx he => ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hin x x' hx he
  have hmem : x' ∈ innerCrossings D m := mem_innerCrossings.2 (by omega)
  rw [(switchAt_of_mem hmem).1, (switchAt_of_mem hmem).2]
  cases pos <;> exact ⟨h₃, h₄, h₁, h₂⟩

/-- **Twin second moves.**  Two diagrams that differ in a round disc by a parallel second move,
the crossings in the first one, are redrawn with maps of a move from the second one to the first
and to the first switched at its crossings in the disc. -/
theorem exists_twinRedrawn_bigon (N : ℕ) (hR : 0 < R)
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
    ∃ (E E' : DrawnDiagram) (ρ : ℝ) (H H' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)),
      0 < ρ ∧ (CrossingsApart E ∧ CrossingsApart E') ∧
      (∀ {n : ℕ} (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
        (χ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)), Draws D L χ → Draws E L (H.trans χ)) ∧
      (∀ {n : ℕ} (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
        (χ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)), Draws D' L χ → Draws E' L (H'.trans χ)) ∧
      EqOn H H' (interior (roundDisc c ρ))ᶜ ∧ H '' roundDisc c ρ = roundDisc c R ∧
      AgreeOutside E' E (roundDisc c ρ) m ∧ E'.numCrossings = m ∧ E.numCrossings = m + 2 ∧
      (∃ f : GradedChainMap N E' E 0, IsReidemeisterMap (roundDisc c ρ) f) ∧
      ∃ g : GradedChainMap N E' (switchAt E (innerCrossings E m)) 0,
        IsReidemeisterMap (roundDisc c ρ) g := by
  classical
  have hr : 0 < R / 2 := half_pos hR
  obtain ⟨L, g, h, L', g', h', x, y, s, t, hB, hE, hrim⟩ :=
    exists_bigonSides hR hag ht ht' hk hk' hj hover
  have hDf : FitsDisc D (roundDisc c R) m := hag.2.2.2.2.2.1
  have hD'f : FitsDisc D' (roundDisc c R) m := hag.2.2.2.2.2.2.1
  have ht01 : t 0 < t 1 := hB.order.1 (hpar x y hB.le.1 hB.le.2.1 hB.le.2.2 hB.first)
  -- the model of the same sign
  have h20 : (0 : ℝ) < 20 := by norm_num
  set pos := decide (D.IsPositive x) with hposdef
  set A := dilation ((12 : ℝ), (16 : ℝ)) c h20 hr with hA
  have hM : IsMoveModel N (A.diagram StandardBigon.strands) (A.diagram (StandardBigon.bigon pos))
      c (R / 2) := (StandardBigon.isMoveModel N pos).moved hr
  have himg : A.map '' StandardBigon.disc = roundDisc c (R / 2) := image_dilation h20 hr
  have hS₁ : IsMoveShape (A.diagram StandardBigon.strands) (roundDisc c (R / 2)) 0 2 0 :=
    himg ▸ A.isMoveShape_diagram StandardBigon.isMoveShape_strands
  have hS₂ : IsMoveShape (A.diagram (StandardBigon.bigon pos)) (roundDisc c (R / 2)) 0 2 2 :=
    himg ▸ A.isMoveShape_diagram (StandardBigon.isMoveShape_bigon pos)
  have hty : HasBigonType (A.diagram (StandardBigon.bigon pos)) (roundDisc c (R / 2)) 0 true
      pos := by
    rw [← himg]
    intro u v hu hv hne hp
    rw [precedes_diagram] at hp ⊢
    rw [OrientedAffine.isPositive_diagram]
    exact StandardBigon.hasBigonType pos u v hu hv hne hp
  obtain ⟨a, k₁, k₂, -, hsh₁, hsh₂, hjS, h₂, -⟩ := hM.shape
  obtain rfl : a = 2 := hsh₁.2.1.symm.trans hS₁.2.1
  obtain ⟨LS', gS', hS', LS, gS, hS, u, v, sS, tS, hBS, hES, hrimS⟩ :=
    exists_bigonSides hr hM.agree.symm hM.touches' hM.touches hS₂ hS₁
      (fun p q => (hjS p q).symm) ((h₂ rfl).2)
  obtain ⟨hpos, hparS⟩ := hty u v hBS.le.1 hBS.le.2.1 hBS.le.2.2 hBS.first
  have hordS : t 0 < t 1 ↔ tS 0 < tS 1 :=
    iff_of_true ht01 (hBS.order.1 (hparS.2 rfl))
  have hturn : IsLeftTurn (fun i => (h.chain i).path) ((0, s 0), 1, t 0) ↔
      IsLeftTurn (fun i => (hS'.chain i).path) ((0, sS 0), 1, tS 0) := by
    rw [hB.turn, hBS.turn, hpos, hposdef, decide_eq_true_iff]
  have hord : HaveSameOrder c c R (R / 2) h.rimPoint hS'.rimPoint := by
    obtain ⟨n, f, θ, θ', hf, hθ, hθ', hfθ⟩ :=
      haveSameOrder_bigon (c := c) (c' := c) hB.lt hBS.lt hB.arcs hBS.arcs hturn hordS
    refine ⟨n, f, θ, θ', hf, hθ, hθ', fun i => ?_⟩
    rw [← h.arcEnd_chain, ← hS'.arcEnd_chain]
    exact hfθ i
  have hm' : HasMatching hS' h := by
    refine hasMatching_of_carries hr hR hM.agree.2.2.2.2.2.2.1 hM.touches' hDf ht (first := true)
      ?_ ?_ fun T hdisc _ hends =>
        exists_homeomorph_bigon hBS.lt hB.lt hBS.arcs hB.arcs hdisc hends
    all_goals intro q hq
    · rw [hBS.times] at hq
      rcases hq with rfl | rfl <;> exact .inl (by simp)
    · rw [hB.times] at hq
      rcases hq with rfl | rfl <;> exact .inl (by simp)
  have hm : HasMatching hS h' := by
    refine hasMatching_of_carries hr hR hM.agree.2.2.2.2.2.1 hM.touches hD'f ht' (first := true)
      ?_ ?_ fun T hdisc _ hends => exists_homeomorph_simple hES.1 hE.1 hdisc hends
    all_goals intro q hq
    · rw [hES.2] at hq; exact hq.elim
    · rw [hE.2] at hq; exact hq.elim
  obtain ⟨E, E', H, H', hEE', ⟨hin, hin'⟩, hapart, -, hdraw, hdraw', heq, himgH, -⟩ :=
    exists_redrawn_of_matching two_pos hr (half_lt_self hR) hag hap hap' hclean h h' 1
      (fun _ => rfl) (fun w => (hrim w).symm) hM.agree.symm hM.apart' hM.apart hM.touches'
      hM.touches hS' hS (fun w => (hrimS w).symm) hord hm' hm
  obtain ⟨f, hf⟩ := hM.maps E' E m hEE'.symm hin' hin
  have hswitch : AgreeOutside E' (switchAt E (innerCrossings E m)) (roundDisc c (R / 2)) m := by
    have := agreeOutside_switchAt hEE'.symm (P := (∅ : Finset (Fin E'.numCrossings)))
      (P' := innerCrossings E m) fun a b hab hlt =>
        iff_of_false (Finset.notMem_empty a) fun hb => by
          rw [mem_innerCrossings] at hb
          omega
    rwa [switchAt_empty] at this
  have hmodel : HasLocalMaps N (A.diagram StandardBigon.strands)
      (A.diagram (StandardBigon.bigon (!pos))) (roundDisc c (R / 2)) :=
    himg ▸ HasLocalMaps.moved A (StandardBigon.hasLocalMaps N (!pos)).1
  obtain ⟨f', hf'⟩ := hmodel E' _ m hswitch hin' (sameInside_switchAt_bigon A hin)
  refine ⟨E, E', R / 2, H, H', hr, hapart, hdraw, hdraw', heq, himgH, hEE'.symm, ?_, ?_, ⟨f, hf⟩,
    f', hf'⟩
  · have : (0 : ℕ) + m = E'.numCrossings + 0 := hin'.2.1
    omega
  · have : (2 : ℕ) + m = E.numCrossings + 0 := hin.2.1
    omega

end FurtherProofs.LasagnaBraid

end
