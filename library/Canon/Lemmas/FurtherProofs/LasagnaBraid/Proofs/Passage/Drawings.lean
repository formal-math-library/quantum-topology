/-
The drawings of a layered triangle over a standard third move.
-/
import Canon.FoamCategories.Ball.Proofs.MorseGenerators
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Move
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.Passage.Relayered
import Canon.Lemmas.FurtherProofs.StagedLoops.StandingArcs

/-!
# Drawing a layered triangle

Layered links over the shadow of a triangle are drawn by two diagrams that are the sides of a
standard positive third move in a small disc, whose image is the disc of the triangle, and agree
outside.  The crossing at each place inside is over the meeting of a pair of arcs known from the
place and the side.

## Main definitions and results

* `FurtherProofs.LasagnaBraid.pairPoint`: the meeting of the pair of arcs without a given one.
* `FurtherProofs.LasagnaBraid.sidePair`: the arc left out at each place of a standard side.
* `FurtherProofs.LasagnaBraid.exists_drawings_triangle`: the drawings.
-/

noncomputable section

open Set GlFoam FoamCat
open Diagram (SameParam PlaneDiagram vertProj)
open FloerLinks FloerLinks.MoveStep FloerLinks.MovePlacement FloerLinks.ThirdMove
open FloerLinks.StagedLoops
open FloerLinks.Picture (toPlane IsDrawable)
open Knot (Link)
open scoped Manifold

namespace FurtherProofs.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {D : Fin 2 → PlaneDiagram n}
  {I : Fin 3 → Fin n} {lo hi : Fin 3 → ℝ} {pt : Fin 2 → Fin 3 → Fin 3 → ℝ}

/-- The meeting of the two arcs other than `z`. -/
def pairPoint (D : Fin 2 → PlaneDiagram n) (I : Fin 3 → Fin n) (pt : Fin 2 → Fin 3 → Fin 3 → ℝ)
    (e : Fin 2) (z : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  D e (I (z + 1)) (pt e (z + 1) (z + 2))

/-- The arc left out by the crossing at a place of a standard side. -/
def sidePair (l : Bool) (v : Fin 3) : Fin 3 :=
  bif l then Fin.rev v else v

/-- Different pairs of arcs meet at different points. -/
theorem IsShadowTriangle.pairPoint_injective (h : IsShadowTriangle D c r I lo hi pt) (e : Fin 2) :
    Function.Injective (pairPoint D I pt e) := fun z z' he => by
  rcases h.eq_of_apply_eq ((add_right_injective z).ne (by decide))
      ((add_right_injective z').ne (by decide)) he with ⟨e₁, -⟩ | ⟨e₁, e₂⟩
  · exact add_right_cancel e₁
  · clear he
    revert z z'
    decide

set_option maxHeartbeats 1000000 in
-- the drawing, redrawing and the crossings at both ends are put together
/-- **The drawings of a layered triangle.** -/
theorem exists_drawings_triangle (h : IsShadowTriangle D c r I lo hi pt)
    {L : Fin 2 → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {P : Fin 2 → PlaneDiagram n}
    (hP : ∀ e, (P e).IsProjectionOf (L e)) (hPD : ∀ e i s, P e i s = D e i s)
    (hlay : ∀ e v w, v < w → L e (I w) (pt e w v) 2 < L e (I v) (pt e v w) 2)
    (hA : IsMoveArcs P c r I lo hi)
    (htr : ∀ e v, EntersTransversally (D e (I v)) c (lo v) ∧
      LeavesTransversally (D e (I v)) c (hi v)) :
    ∃ (ρ : ℝ) (A : OrientedAffine) (l : Bool) (m : ℕ) (a : SameLink.Drawing (L 0))
      (b : SameLink.Drawing (L 1)), 0 < ρ ∧
      A.map '' disc = roundDisc (toPlane c) ρ ∧
      AgreeOutside a.diagram b.diagram (roundDisc (toPlane c) ρ) m ∧
      TouchesRimAtEnds a.diagram (roundDisc (toPlane c) ρ) ∧
      TouchesRimAtEnds b.diagram (roundDisc (toPlane c) ρ) ∧
      a.chart '' roundDisc (toPlane c) ρ = roundDisc (toPlane c) r ∧
      b.chart '' roundDisc (toPlane c) ρ = roundDisc (toPlane c) r ∧
      EqOn a.chart b.chart (interior (roundDisc (toPlane c) ρ))ᶜ ∧
      SameInside (A.diagram (side l)) a.diagram (roundDisc (toPlane c) ρ) 0 m ∧
      SameInside (A.diagram (side (!l))) b.diagram (roundDisc (toPlane c) ρ) 0 m ∧
      (∀ (k : Fin a.diagram.numCrossings) (v : Fin 3), (k : ℕ) = m + v → ∀ p,
        Placement.IsCrossPoint a.diagram k p →
          a.chart p = toPlane (pairPoint D I pt 0 (sidePair l v))) ∧
      ∀ (k : Fin b.diagram.numCrossings) (v : Fin 3), (k : ℕ) = m + v → ∀ p,
        Placement.IsCrossPoint b.diagram k p →
          b.chart p = toPlane (pairPoint D I pt 1 (sidePair (!l) v)) := by
  have hr := h.pos
  obtain ⟨φ, hφ, K₀, lo'', hi'', hA'', hnod, htr'⟩ := hA.exists_nodal
  have hPR : ∀ e, (reparamDiagram (P e) φ hφ).IsProjectionOf (reparamLink (L e) φ hφ) :=
    fun e => isProjectionOf_reparamLink (hP e) φ hφ
  have hfun : ∀ e i, ⇑(P e) i = D e i := fun e i => funext (hPD e i)
  -- the standing crossings after the change of parameters
  have hstand : ∀ e, IsStanding false (reparamDiagram (P e) φ hφ) I lo'' hi''
        (pairPoint D I pt e 2) ∧
      IsStanding true (reparamDiagram (P e) φ hφ) I lo'' hi'' (pairPoint D I pt e 0) := by
    intro e
    have hmem : ∀ v w, v < w → ((v, pt e v w), w, pt e w v) ∈ arcCrossings (P e) I lo hi := by
      intro v w hvw
      obtain ⟨h₁, h₂, h₃⟩ := h.mem_meet e hvw.ne
      refine ⟨h₁, h₂, by rw [hPD, hPD, h₃], h.ne e v w hvw.ne, ?_⟩
      exact ((hP e).2 _ _ _ _ (by rw [hPD, hPD, h₃]) (h.ne e v w hvw.ne)).2 (hlay e v w hvw)
    have hs : ∀ top : Bool, IsStanding top (P e) I lo hi
        (pairPoint D I pt e (bif top then 0 else 2)) := fun top =>
      ⟨_, hmem 0 1 (by decide), _, hmem 1 2 (by decide), rfl, by
        cases top <;> exact hPD e _ _⟩
    have hgo : ∀ {top p}, IsStanding top (P e) I lo hi p →
        IsStanding top (reparamDiagram (P e) φ hφ) I lo'' hi'' p := fun {top p} hp =>
      hp.transfer (e := e) hA.pair hA''.pair (fun _ _ => rfl) (fun _ _ => rfl)
        (g := id) (ψ := φ) (fun i => ⟨(hφ i).strictMono, (hφ i).surjective⟩)
        (fun _ hy => hy) (fun _ _ => rfl) (fun _ _ h => h)
        fun _ _ _ _ h => (Diagram.sameParam_reparam_iff hφ).2 h
    exact ⟨hgo (hs false), hgo (hs true)⟩
  obtain ⟨M, v, hrim⟩ := exists_isRimPolygon hA'' hPR (fun e q =>
    ⟨(htr' e q).1 (hfun e (I q) ▸ (htr e q).1), (htr' e q).2 (hfun e (I q) ▸ (htr e q).2)⟩) hnod
  choose m₀ M₀ δ ε ρ d T using hrim.tight
  have hv : ∀ e, IsDrawable (m := fun _ : Fin n => M) (v e) := fun e => (T e).isDrawable
  obtain ⟨σ, m, hag, hclean, hm⟩ := hrim.exists_numbering hA'' hPR hv
  obtain ⟨ψ, hψ, hψeq, hψimg⟩ := hrim.exists_charts hA'' hPR
  have hdraw : ∀ e, Draws (renumber (hv e).drawing (σ e)) (L e) ((ψ e).toFun 1) := fun e =>
    draws_renumber ((T e).draws (L := L e) (hP e) (τ := φ) (fun i => (hφ i).1.continuous)
      (fun i => (hφ i).strictMono) (fun i => (hφ i).2.1) (ψ e) fun i θ => by
        rw [hψ, ← PlanarStep.planeHomeo_vertProj]
        exact congrArg toPlane ((hPR e).1 i θ)) (σ e)
  have hle : ∀ e, m ≤ (hv e).drawing.numCrossings :=
    Fin.forall_fin_two.2 ⟨hag.2.2.2.2.2.1.1, hag.2.2.2.2.2.2.1.1⟩
  obtain ⟨na, κ, κ', hkind, hD, hD', hj, -, h₃⟩ := hrim.isStepShape hA'' hPR hag hm
  obtain rfl : na = 3 := hD.2.1.symm.trans (hrim.isMoveShape hA'' hPR (hle 0) (hm 0)).2.1
  obtain ⟨rfl, rfl⟩ : κ = 3 ∧ κ' = 3 := by
    rcases hkind with h | h | h | h | h <;> obtain ⟨h₁, h₂, h₃⟩ := h <;>
      first | exact ⟨h₂, h₃⟩ | exact absurd h₁ (by norm_num)
  obtain ⟨x, y, z, x', y', z', hl, hl', s₁, s₂, s₃, hpos, o₁, -, -⟩ := h₃ rfl
  -- the standard move in the disc
  have hr₂ : 0 < r / 2 := half_pos hr
  set A := dilation ((4, 12) : ℝ × ℝ) (toPlane c) (show (0 : ℝ) < 13 by norm_num) hr₂
  have himgA : A.map '' disc = roundDisc (toPlane c) (r / 2) := image_dilation _ hr₂
  obtain ⟨a', κ, κ', hkind', hS₁, hS₂, hjS, -, hs₃⟩ := isStepShape_diagram A isStepShape_side
  obtain rfl : a' = 3 := hS₁.2.1.symm.trans (A.isMoveShape_diagram (isMoveShape_side true)).2.1
  obtain ⟨rfl, rfl⟩ : κ = 3 ∧ κ' = 3 := by
    rcases hkind' with h | h | h | h | h <;> obtain ⟨h₁, h₂, h₃⟩ := h <;>
      first | exact ⟨h₂, h₃⟩ | exact absurd h₁ (by norm_num)
  obtain ⟨u₁, u₂, u₃, u₁', u₂', u₃', hlS, hlS', q₁, q₂, q₃, -, oS, -, -⟩ := hs₃ rfl
  have hu := eq_layerCrossing ((isLayered_diagram A _ _ _).1 hlS)
  have hu' := eq_layerCrossing ((isLayered_diagram A _ _ _).1 hlS')
  have hag₀ := A.agreeOutside_diagram agreeOutside_side
  have hty : HasTriangleType (A.diagram (side true)) (A.map '' disc) 0 true true true := by
    intro x y z hl
    rw [precedes_diagram, OrientedAffine.isPositive_diagram, OrientedAffine.isPositive_diagram,
      OrientedAffine.isPositive_diagram]
    exact hasTriangleType_side x y z ((isLayered_diagram _ _ _ _).1 hl)
  have hts := touchesRimAtEnds_diagram A (touchesRimAtEnds_side true)
  have hts' := touchesRimAtEnds_diagram A (touchesRimAtEnds_side false)
  rw [himgA] at hag₀ hty hts hts' hS₁ hS₂ hjS hlS hlS' q₁ q₂ q₃ oS
  obtain ⟨E, E', H, H', hagE, ⟨hap, hap'⟩, ⟨hrimE, hrimE'⟩, hd, hd', heq, himg, -, hside⟩ :=
    exists_redrawn_triangle hr₂ (half_lt_self hr) hag
      (crossingsApart_renumber (hv 0).drawing_apart _)
      (crossingsApart_renumber (hv 1).drawing_apart _) (hclean 0)
      (hrim.touchesRimAtEnds_drawing hA'' (hv 0)) (hrim.touchesRimAtEnds_drawing hA'' (hv 1))
      hD hD' hj hl hl' s₁ s₂ s₃ hpos o₁ hag₀
      (crossingsApart_diagram A (crossingsApart_side true))
      (crossingsApart_diagram A (crossingsApart_side false)) hts hts' hS₁ hS₂ hjS hty hlS hlS'
      q₁ q₂ q₃ oS
  obtain ⟨l, hin, hin', hto, hto'⟩ : ∃ l : Bool,
      SameInside (A.diagram (side l)) E (roundDisc (toPlane c) (r / 2)) 0 m ∧
      SameInside (A.diagram (side (!l))) E' (roundDisc (toPlane c) (r / 2)) 0 m ∧
      (∀ i, ∀ k : Fin E.numCrossings, (k : ℕ) = m + layerCrossing l i → ∀ p,
        Placement.IsCrossPoint E k p →
          Placement.IsCrossPoint (renumber (hv 0).drawing (σ 0)) (![x, y, z] i) (H p)) ∧
      ∀ i, ∀ k : Fin E'.numCrossings, (k : ℕ) = m + layerCrossing (!l) i → ∀ p,
        Placement.IsCrossPoint E' k p →
          Placement.IsCrossPoint (renumber (hv 1).drawing (σ 1)) (![x', y', z'] i) (H' p) := by
    rcases hside with ⟨hin, hin', hto⟩ | ⟨hin, hin', hto⟩
    · exact ⟨true, hin, hin', fun i k hk => (hto i).1 k (hk.trans (congrArg (m + ·) (hu i).symm)),
        fun i k hk => (hto i).2 k (hk.trans (congrArg (m + ·) (hu' i).symm))⟩
    · exact ⟨false, hin, hin', fun i k hk => (hto i).1 k (hk.trans (congrArg (m + ·) (hu' i).symm)),
        fun i k hk => (hto i).2 k (hk.trans (congrArg (m + ·) (hu i).symm))⟩
  obtain ⟨-, -, -, huE, huE', hfit, hfit', -, -⟩ := id hagE
  have hψimg' : (ψ 1).toFun 1 '' roundDisc (toPlane c) r = roundDisc (toPlane c) r :=
    (LocalMaps.image_eq_of_eqOn_compl hψeq).symm.trans hψimg
  have himg' : H' '' roundDisc (toPlane c) (r / 2) = roundDisc (toPlane c) r :=
    (LocalMaps.image_eq_of_eqOn_compl heq).symm.trans himg
  -- each place inside is that of a pair of arcs
  have hplaces : ∀ (e : Fin 2) {F : DrawnDiagram} {χ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (j : Bool),
      Draws F (L e) χ → FitsDisc F (roundDisc (toPlane c) (r / 2)) m →
      SameInside (A.diagram (side j)) F (roundDisc (toPlane c) (r / 2)) 0 m →
      χ '' roundDisc (toPlane c) (r / 2) = roundDisc (toPlane c) r →
      (∀ k : Fin F.numCrossings, (k : ℕ) = m + layerCrossing j 0 → ∀ p,
        Placement.IsCrossPoint F k p → χ p = toPlane (pairPoint D I pt e 2)) →
      (∀ k : Fin F.numCrossings, (k : ℕ) = m + layerCrossing j 2 → ∀ p,
        Placement.IsCrossPoint F k p → χ p = toPlane (pairPoint D I pt e 0)) →
      ∀ (k : Fin F.numCrossings) (v : Fin 3), (k : ℕ) = m + v → ∀ p,
        Placement.IsCrossPoint F k p → χ p = toPlane (pairPoint D I pt e (sidePair j v)) := by
    intro e F χ j hF hfF hsame hχ h0 h2
    -- the pair without the middle arc crosses at one of the places
    set w := pairPoint D I pt e 1
    have hball : w ∈ Metric.ball c r := h.inside e _ _ (by decide)
    have hproj : ∀ i s, planeProj (L e i s) = toPlane (D e i s) := fun i s => by
      rw [← hPD, (hP e).1, ← PlanarStep.planeHomeo_vertProj]
      rfl
    have hmeet := (h.mem_meet e (show (2 : Fin 3) ≠ 0 by decide)).2.2
    obtain ⟨k, hk⟩ := Placement.exists_crossPoint_of_double hF
      (mem_iUnion.2 ⟨I 2, pt e 2 0, rfl⟩) (mem_iUnion.2 ⟨I 0, pt e 0 2, rfl⟩)
      (fun he => h.ne e 2 0 (by decide) ((L e).injective he))
      (by rw [hproj, hproj, hmeet])
    rw [hproj] at hk
    have hkm : m ≤ (k : ℕ) := by
      by_contra hlt
      have hint : χ.symm (toPlane w) ∈ interior (roundDisc (toPlane c) (r / 2)) := by
        have := (toPlane_mem_roundDisc hr).2.2 (Metric.mem_ball.1 hball)
        rw [← hχ, ← χ.image_interior] at this
        obtain ⟨y, hy, hyw⟩ := this
        rwa [← hyw, χ.symm_apply_apply]
      refine Set.eq_empty_iff_forall_notMem.1 (hfF.2.2.1 k (not_le.1 hlt)) _ ⟨?_, hint⟩
      exact (convex_convexHull ℝ _).segment_subset
        (subset_convexHull ℝ _ (by simp [corners]))
        (subset_convexHull ℝ _ (by simp [corners])) hk.1
    have hnum : F.numCrossings = m + 3 := by
      have h₁ := hsame.2.1
      have h₂ : (A.diagram (side j)).numCrossings = 3 := by cases j <;> rfl
      omega
    have hmid : (k : ℕ) = m + 1 := by
      have hne : ∀ z, z ≠ 1 →
          χ (χ.symm (toPlane w)) ≠ toPlane (pairPoint D I pt e z) := fun z hz he => by
        rw [χ.apply_symm_apply] at he
        exact hz (h.pairPoint_injective e (Picture.toPlane_injective he)).symm
      have h₀ : (k : ℕ) ≠ m + layerCrossing j 0 := fun hk' => hne 2 (by decide) (h0 k hk' _ hk)
      have h₂ : (k : ℕ) ≠ m + layerCrossing j 2 := fun hk' => hne 0 (by decide) (h2 k hk' _ hk)
      cases j <;> simp [layerCrossing] at h₀ h₂ <;> omega
    intro k' v' hk' p hp
    cases j <;> fin_cases v'
    all_goals first
      | exact h0 k' (by simpa [layerCrossing] using hk') p hp
      | exact h2 k' (by simpa [layerCrossing] using hk') p hp
      | (obtain rfl : k' = k := Fin.ext (by simp at hk'; omega)
         rw [Placement.crossPoint_unique hp hk, Homeomorph.apply_symm_apply]
         rfl)
  refine ⟨r / 2, A, l, m, ⟨E, H.trans ((ψ 0).toFun 1), huE, hap, hd _ _ (hdraw 0)⟩,
    ⟨E', H'.trans ((ψ 1).toFun 1), huE', hap', hd' _ _ (hdraw 1)⟩, hr₂, himgA, hagE, hrimE,
    hrimE', ?_, ?_, fun q hq => ?_, hin, hin', ?_, ?_⟩
  · show (fun q => (ψ 0).toFun 1 (H q)) '' _ = _
    rw [← image_image, himg, hψimg]
  · show (fun q => (ψ 1).toFun 1 (H' q)) '' _ = _
    rw [← image_image, himg', hψimg']
  · have hxh : H q ∉ interior (roundDisc (toPlane c) r) := fun hi => hq <| by
      rw [← himg, ← H.image_interior] at hi
      exact H.injective.mem_set_image.1 hi
    show (ψ 0).toFun 1 (H q) = (ψ 1).toFun 1 (H' q)
    rw [← heq hq, hψeq hxh]
  · refine hplaces 0 l (hd _ _ (hdraw 0)) hfit hin (by
      show (fun q => (ψ 0).toFun 1 (H q)) '' _ = _
      rw [← image_image, himg, hψimg]) (fun k hk p hp => ?_) fun k hk p hp => ?_
    · exact apply_crossPoint_standing hrim hA'' hPR (hle 0) (hm 0) hl (hψ 0) (top := false)
        (hstand 0).1 (hto 0 k hk p hp)
    · exact apply_crossPoint_standing hrim hA'' hPR (hle 0) (hm 0) hl (hψ 0) (top := true)
        (hstand 0).2 (hto 2 k hk p hp)
  · refine hplaces 1 (!l) (hd' _ _ (hdraw 1)) hfit' hin' (by
      show (fun q => (ψ 1).toFun 1 (H' q)) '' _ = _
      rw [← image_image, himg', hψimg']) (fun k hk p hp => ?_) fun k hk p hp => ?_
    · exact apply_crossPoint_standing hrim hA'' hPR (hle 1) (hm 1) hl' (hψ 1) (top := false)
        (hstand 1).1 (hto' 0 k hk p hp)
    · exact apply_crossPoint_standing hrim hA'' hPR (hle 1) (hm 1) hl' (hψ 1) (top := true)
        (hstand 1).2 (hto' 2 k hk p hp)

end FurtherProofs.LasagnaBraid

end
