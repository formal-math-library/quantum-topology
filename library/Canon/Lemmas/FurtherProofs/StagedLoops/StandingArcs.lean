/-
The crossing of the standing strands on the arcs of a third move.
-/
import Canon.Lemmas.FloerLinks.MoveStep.StepShape
import Canon.Lemmas.FurtherProofs.StagedLoops.StandingRedrawn

/-!
# The crossing of the standing strands on arcs

In a third move the middle strand alone passes under one crossing and over another, so the pair of
crossings at which one arc is under and then over is that of the top with the middle and of the
middle with the bottom strand.  This description of the crossing of the standing strands stays
when the disc is shrunk and the parameters are changed, and finds the crossing in a drawing of
the arcs.

## Main definitions and results

* `FloerLinks.StagedLoops.IsStanding`: the point of that crossing.
* `FloerLinks.StagedLoops.IsStanding.transfer`: it stays when the arcs are changed.
* `FloerLinks.StagedLoops.isStanding_of_side`: the standing strands cross there.
* `FloerLinks.StagedLoops.apply_crossPoint_standing`: the crossing of the drawing is there.
-/

noncomputable section

open Set GlFoam FoamCat
open scoped Topology Manifold

open Diagram (SameParam PlaneDiagram)
open Diagram.PlaneDiagram (OnArc onArc_of_mem)
open FloerLinks.Picture (toPlane IsDrawable polygonShadows)
open FloerLinks.Picture.IsDrawable (edgeAt)
open FloerLinks.MoveStep

namespace FloerLinks.StagedLoops

variable {n a : ℕ} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {I : Fin a → Fin n}
  {lo hi lo' hi' : Fin a → ℝ}

/-- The point is that of the crossing at which the middle arc is over, if `top`, or under. -/
def IsStanding (top : Bool) (D : PlaneDiagram n) (I : Fin a → Fin n) (lo hi : Fin a → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ y ∈ arcCrossings D I lo hi, ∃ y' ∈ arcCrossings D I lo hi, y.2.1 = y'.1.1 ∧
    D (I (bif top then y' else y).1.1) (bif top then y' else y).1.2 = p

/-- An interval of parameters in the closed disc lies on one arc. -/
theorem exists_onArc_Icc {f : Fin 2 → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)}
    (h : IsArcPair f c r I lo hi) (e : Fin 2) {j : Fin n} {A B : ℝ} (hAB : A ≤ B)
    (hin : ∀ u ∈ Icc A B, dist (f e j u) c ≤ r) :
    ∃ q, ∀ u ∈ Icc A B, OnArc (I q) (lo q) (hi q) j u := by
  classical
  choose q hq using fun u : Icc A B => (h.closed_iff e j u).1 (hin u u.2)
  have hc : IsLocallyConstant q := (IsLocallyConstant.iff_eventually_eq q).2 fun u => by
    have hev : ∀ᶠ v in 𝓝 (u : ℝ), ∀ p, p ≠ q u → ¬ OnArc (I p) (lo p) (hi p) j v := by
      refine Filter.eventually_all.2 fun p => ?_
      by_cases hp : p = q u
      · exact .of_forall fun v hne => absurd hp hne
      · exact (eventually_not_onArc fun ho => hp (h.disjoint p (q u) j u ho (hq u))).mono
          fun v hv _ => hv
    filter_upwards [continuous_subtype_val.continuousAt.eventually hev] with v hv
    by_contra hne
    exact hv (q v) hne (hq v)
  have := Subtype.preconnectedSpace (isPreconnected_Icc (a := A) (b := B))
  exact ⟨q ⟨A, le_rfl, hAB⟩, fun u hu =>
    hc.apply_eq_of_preconnectedSpace ⟨A, le_rfl, hAB⟩ ⟨u, hu⟩ ▸ hq ⟨u, hu⟩⟩

/-- **The crossing stays when the arcs are changed**: the plane is moved into the disc and the
parameters are changed increasingly, the sides being kept. -/
theorem IsStanding.transfer {f f' : Fin 2 → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)}
    {D D' : PlaneDiagram n} {e : Fin 2} (hpair : IsArcPair f c r I lo hi)
    (hpair' : IsArcPair f' c r I lo' hi') (hD : ∀ i u, f e i u = D i u)
    (hD' : ∀ i u, f' e i u = D' i u) {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {ψ : Fin n → ℝ → ℝ} (hψ : ∀ i, StrictMono (ψ i) ∧ Function.Surjective (ψ i))
    (hg : ∀ y, dist y c ≤ r → dist (g y) c ≤ r) (hval : ∀ i u, D' i u = g (D i (ψ i u)))
    (hover : ∀ i u, D.IsOver i (ψ i u) → D'.IsOver i u)
    (hsame : ∀ i j u v, SameParam i j u v → SameParam i j (ψ i u) (ψ j v)) {top : Bool}
    {p : EuclideanSpace ℝ (Fin 2)} (h : IsStanding top D I lo hi p) :
    IsStanding top D' I lo' hi' (g p) := by
  choose A hA using fun q => (hψ (I q)).2 (lo q)
  choose B hB using fun q => (hψ (I q)).2 (hi q)
  have hAB : ∀ q, A q ≤ B q := fun q =>
    (hψ (I q)).1.le_iff_le.1 (by rw [hA, hB]; exact (hpair.lt q).le)
  have hmem : ∀ q u, u ∈ Icc (A q) (B q) ↔ ψ (I q) u ∈ Icc (lo q) (hi q) := fun q u => by
    rw [← hA q, ← hB q, mem_Icc, mem_Icc, (hψ (I q)).1.le_iff_le, (hψ (I q)).1.le_iff_le]
  choose σ hσ using fun q => exists_onArc_Icc hpair' e (hAB q) (j := I q) fun u hu => by
    rw [hD', hval]
    refine hg _ ?_
    rw [← hD]
    exact (hpair.closed_iff e _ _).2 ⟨q, onArc_of_mem ((hmem q u).1 hu)⟩
  -- each crossing goes to one on the arcs in which its arcs lie
  have hgo : ∀ y ∈ arcCrossings D I lo hi, ∃ z ∈ arcCrossings D' I lo' hi',
      z.1.1 = σ y.1.1 ∧ z.2.1 = σ y.2.1 ∧ D' (I z.1.1) z.1.2 = g (D (I y.1.1) y.1.2) := by
    rintro ⟨⟨q, s⟩, q', t⟩ ⟨hs, ht, heq, hne, ho⟩
    obtain ⟨u, rfl⟩ := (hψ (I q)).2 s
    obtain ⟨w, rfl⟩ := (hψ (I q')).2 t
    obtain ⟨u', hu', hu⟩ := (hσ q u ((hmem q u).2 hs)).exists_sameParam
    obtain ⟨w', hw', hw⟩ := (hσ q' w ((hmem q' w).2 ht)).exists_sameParam
    have eu : D' (I (σ q)) u' = D' (I q) u := (D'.apply_eq_of_sameParam hu).symm
    have ew : D' (I (σ q')) w' = D' (I q') w := (D'.apply_eq_of_sameParam hw).symm
    refine ⟨((σ q, u'), σ q', w'), ⟨hu', hw', ?_, fun hs' => hne ?_, ?_⟩, rfl, rfl,
      eu.trans (hval _ _)⟩
    · rw [eu, ew, hval, hval]
      exact congrArg g heq
    · exact hsame _ _ _ _ (hu.trans (hs'.trans hw.symm))
    · exact (D'.over_iff_of_sameParam hu).1 (hover _ _ ho)
  obtain ⟨y, hy, y', hy', he, rfl⟩ := h
  obtain ⟨z, hz, -, hz₂, hzp⟩ := hgo y hy
  obtain ⟨z', hz', hz₁', -, hzp'⟩ := hgo y' hy'
  exact ⟨z, hz, z', hz', hz₂.trans ((congrArg σ he).trans hz₁'.symm),
    by cases top; exacts [hzp, hzp']⟩

/-- The middle arc alone is under at one crossing and over at another. -/
theorem eq_of_under_over {T M B : Fin a} {X Y Z : ℝ × ℝ} (hTM : T ≠ M) (hTB : T ≠ B) (hMB : M ≠ B)
    {y y' : (Fin a × ℝ) × Fin a × ℝ}
    (hy : y ∈ ({((T, X.1), M, X.2), ((T, Y.1), B, Y.2), ((M, Z.1), B, Z.2)} : Set _))
    (hy' : y' ∈ ({((T, X.1), M, X.2), ((T, Y.1), B, Y.2), ((M, Z.1), B, Z.2)} : Set _))
    (h : y.2.1 = y'.1.1) : y = ((T, X.1), M, X.2) ∧ y' = ((M, Z.1), B, Z.2) := by
  rcases hy with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl <;>
    first
      | exact ⟨rfl, rfl⟩
      | exact absurd h hTM
      | exact absurd h hTM.symm
      | exact absurd h hTB.symm
      | exact absurd h hMB.symm

/-- **The standing strands cross at their crossing**: the moving arc is over at none of the
crossings, or under at none. -/
theorem isStanding_of_side {P : Fin 2 → PlaneDiagram n} {I : Fin 3 → Fin n}
    {lo hi : Fin 3 → ℝ} (hA : IsMoveArcs P c r I lo hi) {top : Bool}
    (hside : ∀ z ∈ arcCrossings (P 0) I lo hi, (bif top then z.2.1 else z.1.1) ≠ 2) {θ κ : ℝ}
    (hθ : θ ∈ Icc (lo 0) (hi 0)) (hκ : κ ∈ Icc (lo 1) (hi 1)) (e : Fin 2)
    (hmeet : P e (I 0) θ = P e (I 1) κ) : IsStanding top (P e) I lo hi (P e (I 0) θ) := by
  obtain ⟨T, M, B, X, Y, Z, n1, n2, n3, hset, -⟩ := hA.third rfl
  have hne : ¬ SameParam (I 0) (I 1) θ κ := fun h =>
    absurd (hA.pair.disjoint 0 1 (I 0) θ (onArc_of_mem hθ)
      ⟨h.1, let ⟨k, hk⟩ := h.2; ⟨-k, by convert hκ using 1; push_cast; linarith⟩⟩) (by decide)
  obtain ⟨y, hy, hpt, hidx⟩ : ∃ y ∈ arcCrossings (P e) I lo hi,
      P e (I y.1.1) y.1.2 = P e (I 0) θ ∧ y.1.1 ≠ 2 ∧ y.2.1 ≠ 2 := by
    by_cases ho : (P e).IsOver (I 0) θ
    · exact ⟨((0, θ), 1, κ), ⟨hθ, hκ, hmeet, hne, ho⟩, rfl, by simp, by simp⟩
    · exact ⟨((1, κ), 0, θ), ⟨hκ, hθ, hmeet.symm, fun h => hne h.symm,
        not_not.1 fun hn => ho (((P e).isOver_xor hmeet hne).2 hn)⟩, hmeet.symm,
        by simp, by simp⟩
  rw [hset e] at hy
  refine ⟨((T, (X e).1), M, (X e).2), by simp [hset e], ((M, (Z e).1), B, (Z e).2),
    by simp [hset e], rfl, ?_⟩
  cases top
  · have hT : T ≠ 2 := hside ((T, (X 0).1), M, (X 0).2) (by simp [hset 0])
    have hM : M ≠ 2 := hside ((M, (Z 0).1), B, (Z 0).2) (by simp [hset 0])
    have hB : B = 2 := by omega
    rcases hy with rfl | rfl | rfl
    exacts [hpt, absurd hB hidx.2, absurd hB hidx.2]
  · have hM : M ≠ 2 := hside ((T, (X 0).1), M, (X 0).2) (by simp [hset 0])
    have hB : B ≠ 2 := hside ((M, (Z 0).1), B, (Z 0).2) (by simp [hset 0])
    have hT : T = 2 := by omega
    rcases hy with rfl | rfl | rfl
    exacts [absurd hT hidx.1, absurd hT hidx.1, hpt]

variable {N : ℕ} {D : Fin 2 → PlaneDiagram n}
  {L : Fin 2 → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {v : Fin 2 → Fin n → Fin (N + 1) → EuclideanSpace ℝ (Fin 3)} {e : Fin 2}
  {hv : IsDrawable (m := fun _ : Fin n => N) (v e)}

/-- A crossing of the drawing at a crossing on the arcs is at its point. -/
theorem apply_crossPoint_of_crossesAt {x : Fin hv.drawing.numCrossings}
    {y : (Fin a × ℝ) × Fin a × ℝ} (hy : CrossesAt I lo hi hv x y)
    {ψ : ℝ × ℝ → ℝ × ℝ}
    (hψ : ∀ j θ, ψ (toPlane (polygonShadows (v e) j θ)) = toPlane (D e j θ)) {q : ℝ × ℝ}
    (hq : Placement.IsCrossPoint hv.drawing x q) : ψ q = toPlane (D e (I y.1.1) y.1.2) := by
  obtain ⟨z, z', s, s', hov, hz, hy1, -, -⟩ := hy
  obtain ⟨hs, hs', -, hmeet⟩ := hov
  set E := edgeAt (fun _ : Fin n => N) (hv.drawing.overEdge x)
  have hp : Placement.IsCrossPoint hv.drawing x
      (Diagram.polygonShadow (Diagram.polygonPoint (m := fun _ => N) (v e) (E, s))) := by
    constructor
    · rw [segment_eq_image_lineMap, Picture.shadow_polygonPoint]
      exact ⟨s, ⟨hs.1, hs.2.le⟩, rfl⟩
    · rw [hmeet, segment_eq_image_lineMap, Picture.shadow_polygonPoint]
      exact ⟨s', ⟨hs'.1, hs'.2.le⟩, rfl⟩
  obtain ⟨w, hw⟩ := exists_angleOf_edgeFrom (N := N) (I y.1.1) z s
  rw [← hz.2.2] at hw
  rw [Placement.crossPoint_unique hq hp, Picture.polygonShadow_polygonPoint _ ⟨hs.1, hs.2.le⟩,
    hψ, hw, show E.1 = I y.1.1 from congrArg Sigma.fst hz.2.2, hy1]
  exact congrArg toPlane (((D e).periodic (I y.1.1)).int_mul w _)

/-- **The crossing of the drawing is at the crossing of the standing strands.** -/
theorem apply_crossPoint_standing {I : Fin 3 → Fin n} {lo hi : Fin 3 → ℝ}
    (h : IsRimPolygon D L c r I lo hi v) (hA : IsMoveArcs D c r I lo hi)
    (hP : ∀ e, (D e).IsProjectionOf (L e)) {σ : Equiv.Perm (Fin hv.drawing.numCrossings)} {m : ℕ}
    (hle : m ≤ hv.drawing.numCrossings)
    (hm : ∀ x, m ≤ (σ x : ℕ) ↔
      IsArcEdge I lo hi (edgeAt (fun _ : Fin n => N) (hv.drawing.overEdge x)))
    {x y z : Fin hv.drawing.numCrossings}
    (hl : MovePlacement.IsLayered (renumber hv.drawing σ) (roundDisc (toPlane c) r) m x y z)
    {ψ : ℝ × ℝ → ℝ × ℝ}
    (hψ : ∀ j θ, ψ (toPlane (polygonShadows (v e) j θ)) = toPlane (D e j θ))
    {top : Bool} {p : EuclideanSpace ℝ (Fin 2)} (hp : IsStanding top (D e) I lo hi p)
    {q : ℝ × ℝ} (hq : Placement.IsCrossPoint (renumber hv.drawing σ)
      (![x, y, z] (standingLayer top)) q) : ψ q = toPlane p := by
  obtain ⟨⟨hxm, -, hzm⟩, -, -, -, -, hxz, -⟩ := hl
  obtain ⟨-, hin, -⟩ := h.crossings_inside hA hP hle hm
  obtain ⟨yx, hyx, hcx⟩ := hin x hxm
  obtain ⟨yz, hyz, hcz⟩ := hin z hzm
  have hcon : yx.2.1 = yz.1.1 := by
    obtain ⟨_, _, _, _, -, -, -, u₁, -⟩ := id hcx
    obtain ⟨_, _, _, _, -, o₂, -, -, -⟩ := id hcz
    exact (h.sameArc_iff hv hA u₁ o₂).1 hxz
  obtain ⟨T, M, B, X, Y, Z, n1, n2, n3, hset, -⟩ := hA.third rfl
  obtain ⟨w, hw, w', hw', hww, rfl⟩ := hp
  rw [hset e] at hyx hyz hw hw'
  obtain ⟨rfl, rfl⟩ := eq_of_under_over n1 n2 n3 hyx hyz hcon
  obtain ⟨rfl, rfl⟩ := eq_of_under_over n1 n2 n3 hw hw' hww
  cases top
  · exact apply_crossPoint_of_crossesAt hcx hψ (x := σ.symm x) hq
  · exact apply_crossPoint_of_crossesAt hcz hψ (x := σ.symm z) hq

end FloerLinks.StagedLoops
