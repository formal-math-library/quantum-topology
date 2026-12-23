/-
Drawings of a parallel second move with twin maps.
-/
import Canon.FoamCategories.Ball.Proofs.StagedLoops.ShrunkDisc
import Canon.Lemmas.FurtherProofs.LasagnaBraid.ParallelPair
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Switch.BigonModel

/-!
# Drawings of a parallel second move with twin maps

Two links whose diagrams differ by the arcs of a second move, the second with a parallel pair over
the disc, are drawn with maps of a move from the drawing of the first to that of the second and to
that one switched at its two crossings in the window.

## Main results

* `FurtherProofs.LasagnaBraid.precedes_of_isParallelPair`: the order in the drawing.
* `FurtherProofs.LasagnaBraid.exists_twinDraws`: **the drawings with the twin maps.**
-/

noncomputable section

open GlFoam FoamCat Knot Set
open Diagram (PlaneDiagram vertProj)
open FloerLinks FloerLinks.MoveStep
open FloerLinks.Picture (toPlane IsDrawable)
open FloerLinks.Picture.IsDrawable (edgeAt)
open scoped Manifold

namespace FurtherProofs.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- Homeomorphisms that agree off the interior of a set take it to one set. -/
theorem image_eq_of_eqOn_compl {X : Type*} [TopologicalSpace X] {U : Set X} {f g : X ≃ₜ X}
    (h : EqOn f g (interior U)ᶜ) : f '' U = g '' U := by
  apply compl_injective
  rw [← image_compl_eq f.bijective, ← image_compl_eq g.bijective]
  exact image_congr fun x (hx : x ∈ Uᶜ) => h fun hi => hx (interior_subset hi)

variable {n M : ℕ} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {P : Fin 2 → PlaneDiagram n}
  {L : Fin 2 → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {I : Fin 2 → Fin n} {lo hi : Fin 2 → ℝ}
  {v : Fin 2 → Fin n → Fin (M + 1) → EuclideanSpace ℝ (Fin 3)}

/-- In the drawing of a side with a parallel pair the crossings in the disc come in one order
along the arc over and along the arc under. -/
theorem precedes_of_isParallelPair (h : IsRimPolygon P L c r I lo hi v)
    (hA : IsMoveArcs P c r I lo hi) (hP : ∀ e, (P e).IsProjectionOf (L e))
    (hpar : IsParallelPair (P 1) c r) (hcard : (arcCrossings (P 1) I lo hi).ncard = 2)
    {hv : IsDrawable (m := fun _ : Fin n => M) (v 1)}
    {σ : Equiv.Perm (Fin hv.drawing.numCrossings)} {m : ℕ} (hle : m ≤ hv.drawing.numCrossings)
    (hm : ∀ x, m ≤ (σ x : ℕ) ↔
      IsArcEdge I lo hi (edgeAt (fun _ : Fin n => M) (hv.drawing.overEdge x)))
    (j k : Fin (renumber hv.drawing σ).numCrossings) (hj : m ≤ (j : ℕ)) (hk : m ≤ (k : ℕ))
    (hjk : j ≠ k)
    (hp : MovePlacement.Precedes (renumber hv.drawing σ) (roundDisc (toPlane c) r)
      ((renumber hv.drawing σ).overEdge j) ((renumber hv.drawing σ).overEdge k)) :
    MovePlacement.Precedes (renumber hv.drawing σ) (roundDisc (toPlane c) r)
      ((renumber hv.drawing σ).underEdge j) ((renumber hv.drawing σ).underEdge k) := by
  obtain ⟨-, hin, -⟩ := h.crossings_inside hA hP hle hm
  obtain ⟨y, hy, z, w, s, s', hov, lo₁, eo₁, lu₁, eu₁⟩ := hin j hj
  obtain ⟨y', hy', z', w', t, t', hov', lo₂, eo₂, lu₂, eu₂⟩ := hin k hk
  have hne : σ.symm j ≠ σ.symm k := fun he => hjk (σ.symm.injective he)
  have hq : y.1.1 = y'.1.1 := hA.second rfl 1 y hy y' hy'
  rw [← hq] at lo₂
  have hlt :=
    (h.precedes_iff_lt hA (IsRimPolygon.branch_ne hne true true) lo₁ lo₂ hov.1 hov'.1).1 hp
  rw [← eo₁, ← eo₂] at hlt
  obtain ⟨hq', hlt'⟩ := hpar.lt_of_mem hA hcard hy hy' hlt
  rw [← hq'] at lu₂
  refine (h.precedes_iff_lt hA (IsRimPolygon.branch_ne hne false false) lu₁ lu₂ hov.2.1
    hov'.2.1).2 ?_
  rwa [← eu₁, ← eu₂]

/-- **The drawings of a parallel second move with twin maps.** -/
theorem exists_twinDraws (N : ℕ) (hP : ∀ e, (P e).IsProjectionOf (L e))
    (hA : IsMoveArcs P c r I lo hi) (hpar : IsParallelPair (P 1) c r) :
    ∃ (a : SameLink.Drawing (L 0)) (b : SameLink.Drawing (L 1)) (U : Set (ℝ × ℝ)) (m : ℕ),
      AgreeOutside a.diagram b.diagram U m ∧ a.diagram.numCrossings = m ∧
      b.diagram.numCrossings = m + 2 ∧ EqOn a.chart b.chart (interior U)ᶜ ∧
      roundDisc (toPlane c) r ⊆ b.chart '' U ∧
      (∀ i s, P 0 i s ∉ Metric.closedBall c r → toPlane (P 0 i s) ∈ a.chart '' U →
        ∃ v, toPlane (P 0 i v) ∉ a.chart '' U ∧ ∀ u ∈ uIcc s v,
          P 0 i u ∉ Metric.closedBall c r ∧ IsSimpleAt (fun e => ⇑(P e)) i u) ∧
      (∃ f : GradedChainMap N a.diagram b.diagram 0, IsReidemeisterMap U f) ∧
      ∃ g : GradedChainMap N a.diagram (switchAt b.diagram (innerCrossings b.diagram m)) 0,
        IsReidemeisterMap U g := by
  obtain ⟨K, lo', hi', hA', htr, hexit⟩ := Sweep.exists_transversal_exit hA
  obtain ⟨φ, hφ, K₀, lo'', hi'', hA'', hnod, htr'⟩ := hA'.exists_nodal
  have hPR : ∀ e, (reparamDiagram (K.diagram (P e)) φ hφ).IsProjectionOf
      (reparamLink (K.link (hP e)) φ hφ) := fun e =>
    isProjectionOf_reparamLink (K.isProjectionOf_link (hP e)) φ hφ
  -- the counts survive
  have hcard'' : (arcCrossings (reparamDiagram (K.diagram (P 0)) φ hφ) I lo'' hi'').ncard = 0 ∧
      (arcCrossings (reparamDiagram (K.diagram (P 1)) φ hφ) I lo'' hi'').ncard = 2 := by
    obtain ⟨i, j, o, u, ho, hu, hio, hju, hx, hne⟩ := (hpar.moved K).reparam hφ
    obtain ⟨q, z, rfl, hq₀, -⟩ := exists_arc_of_interval hA''.pair 1 ho.le hio
    obtain ⟨q', z', rfl, hq₀', -⟩ := exists_arc_of_interval hA''.pair 1 hu.le hju
    have hpos : (arcCrossings (reparamDiagram (K.diagram (P 1)) φ hφ) I lo'' hi'').Nonempty := by
      obtain ⟨h1, h2, h3⟩ := hx 0
      have hper : Function.Periodic ((reparamDiagram (K.diagram (P 1)) φ hφ).IsOver (I q))
          (2 * Real.pi) := fun v => propext (PlaneDiagram.isOver_periodic' _ (I q) v)
      refine ⟨((q, o 0 + z * (2 * Real.pi)), q', u 0 + z' * (2 * Real.pi)), hq₀, hq₀', ?_, ?_,
        (hper.int_mul z _).mpr h3⟩
      · exact ((PlaneDiagram.periodic _ (I q)).int_mul z _).trans
          (h1.trans ((PlaneDiagram.periodic _ (I q')).int_mul z' _).symm)
      · rintro ⟨hqq, k, hk⟩
        exact h2 ⟨hqq, k - z + z', by push_cast; linarith⟩
    have hne0 := ((ncard_pos (hA''.finite 1)).2 hpos).ne'
    rcases hA''.kind with h | h | h | h | h
    · exact absurd h.1 (by norm_num)
    · exact absurd h.1 (by norm_num)
    · exact absurd h.2.2 hne0
    · exact h.2
    · exact absurd h.1 (by norm_num)
  have hpar'' : IsParallelPair (reparamDiagram (K.diagram (P 1)) φ hφ) c r :=
    (hpar.moved K).reparam hφ
  obtain ⟨M, v, hrim⟩ := exists_isRimPolygon hA'' hPR (fun e q =>
    ⟨(htr' e q).1 (htr q e).1, (htr' e q).2 (htr q e).2⟩) hnod
  choose m₀ M₀ δ ε ρ d T using hrim.tight
  have hv : ∀ e, IsDrawable (m := fun _ : Fin n => M) (v e) := fun e => (T e).isDrawable
  obtain ⟨σ, m, hag, hclean, hm⟩ := hrim.exists_numbering hA'' hPR hv
  obtain ⟨ψ, hψ, hψeq, hψimg⟩ := hrim.exists_charts hA'' hPR
  have hdraw : ∀ e, Draws (renumber (hv e).drawing (σ e)) (K.link (hP e))
      ((ψ e).toFun 1) := fun e =>
    draws_renumber ((T e).draws (L := K.link (hP e)) (K.isProjectionOf_link (hP e))
      (τ := φ) (fun i => (hφ i).1.continuous) (fun i => (hφ i).strictMono) (fun i => (hφ i).2.1)
      (ψ e) fun i θ => by
        rw [hψ, ← PlanarStep.planeHomeo_vertProj]
        exact congrArg toPlane ((hPR e).1 i θ)) (σ e)
  have hr := hA.pair.pos
  have hle : ∀ e, m ≤ (hv e).drawing.numCrossings :=
    Fin.forall_fin_two.2 ⟨hag.2.2.2.2.2.1.1, hag.2.2.2.2.2.2.1.1⟩
  have hD : IsMoveShape (renumber (hv 0).drawing (σ 0)) (roundDisc (toPlane c) r) m 2 0 :=
    hcard''.1 ▸ hrim.isMoveShape hA'' hPR (hle 0) (hm 0)
  have hD' : IsMoveShape (renumber (hv 1).drawing (σ 1)) (roundDisc (toPlane c) r) m 2 2 := by
    have := hrim.isMoveShape hA'' hPR (hle 1) (hm 1)
    rwa [hcard''.2] at this
  obtain ⟨na, κ, κ', -, hsh, -, hj, h₂, -⟩ := hrim.isStepShape hA'' hPR hag hm
  obtain rfl : na = 2 := hsh.2.1.symm.trans hD.2.1
  obtain ⟨E, E', ρ', h, h', -, ⟨hap, hap'⟩, hE, hE', hhh, himg, hagE, hnum', hnum, ⟨f, hf⟩,
      hg⟩ :=
    exists_twinRedrawn_bigon N hr hag.symm
      (crossingsApart_renumber (hv 1).drawing_apart _)
      (crossingsApart_renumber (hv 0).drawing_apart _) (hclean 1)
      (hrim.touchesRimAtEnds_drawing hA'' (hv 1)) (hrim.touchesRimAtEnds_drawing hA'' (hv 0))
      hD' hD (fun p q => (hj p q).symm) (h₂ rfl).2 fun j k hj hk hjk hp =>
        precedes_of_isParallelPair hrim hA'' hPR hpar'' hcard''.2 (hle 1) (hm 1) j k hj hk hjk hp
  refine ⟨⟨E', (h'.trans ((ψ 0).toFun 1)).trans K.back, hagE.2.2.2.1, hap',
      K.draws_back (hP 0) (hE' _ _ (hdraw 0))⟩,
    ⟨E, (h.trans ((ψ 1).toFun 1)).trans K.back, hagE.2.2.2.2.1, hap,
      K.draws_back (hP 1) (hE _ _ (hdraw 1))⟩,
    roundDisc (toPlane c) ρ', m, hagE, hnum', hnum, fun q hq => ?_, fun q hq => ?_, ?_, ⟨f, hf⟩, hg⟩
  · have hxh : h q ∉ interior (roundDisc (toPlane c) r) := fun hi => hq <| by
      rw [← himg, ← h.image_interior] at hi
      exact h.injective.mem_set_image.1 hi
    show K.back ((ψ 0).toFun 1 (h' q)) = K.back ((ψ 1).toFun 1 (h q))
    rw [← hhh hq, hψeq hxh]
  · obtain ⟨w, hw, rfl⟩ := K.roundDisc_subset_image_back hr hq
    have hψimg' : (ψ 1).toFun 1 '' roundDisc (toPlane c) r = roundDisc (toPlane c) r :=
      (image_eq_of_eqOn_compl hψeq).symm.trans hψimg
    rw [← hψimg'] at hw
    obtain ⟨w, hw, rfl⟩ := hw
    obtain ⟨x, hx, rfl⟩ := himg.ge hw
    exact ⟨x, hx, rfl⟩
  · have hmem : ∀ y, toPlane y ∈ ((h'.trans ((ψ 0).toFun 1)).trans K.back) ''
        roundDisc (toPlane c) ρ' ↔ K.map y ∈ Metric.closedBall c r := fun y => by
      rw [show toPlane y = K.back (toPlane (K.map y)) by
          rw [K.back_toPlane, Homeomorph.symm_apply_apply],
        show ⇑((h'.trans ((ψ 0).toFun 1)).trans K.back) =
          ⇑K.back ∘ ⇑((ψ 0).toFun 1) ∘ ⇑h' from rfl,
        image_comp, image_comp, (image_eq_of_eqOn_compl hhh).symm.trans himg, hψimg,
        K.back.injective.mem_set_image]
      exact toPlane_mem_roundDisc hr |>.1
    intro i s hs hin
    obtain ⟨w, hw, hrun⟩ := hexit i s hs ((hmem _).1 hin)
    exact ⟨w, fun h => hw ((hmem _).1 h), hrun⟩

end FurtherProofs.LasagnaBraid

end
