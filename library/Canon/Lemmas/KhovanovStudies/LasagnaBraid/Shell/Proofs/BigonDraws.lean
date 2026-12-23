/-
Drawings of a parallel second move over the standard bigon.
-/
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Shell.Proofs.PlacedBigon
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.TwinMove

/-!
# Drawings over the standard bigon

Two links whose diagrams differ by the arcs of a second move, the second with a parallel pair over
the disc, have drawings that are, inside one window, the moved standard strands and standard bigon.

## Main results

* `KhovanovStudies.LasagnaBraid.ncard_arcCrossings_eq_two`: the crossings of the arcs.
* `KhovanovStudies.LasagnaBraid.exists_bigonDraws`: **the drawings.**
-/

noncomputable section

open GlFoam FoamCat Knot Set
open Diagram (PlaneDiagram vertProj)
open FloerLinks FloerLinks.MoveStep FurtherProofs.LasagnaBraid
open FloerLinks.Picture (toPlane IsDrawable)
open scoped Manifold

namespace KhovanovStudies.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {I : Fin 2 → Fin n}
  {lo hi : Fin 2 → ℝ}

/-- Two arcs of a move with a parallel pair on the second side have no crossing on the first side
and two on the second. -/
theorem ncard_arcCrossings_eq_two {D : Fin 2 → PlaneDiagram n}
    (hA : IsMoveArcs D c r I lo hi) (hpar : IsParallelPair (D 1) c r) :
    (arcCrossings (D 0) I lo hi).ncard = 0 ∧ (arcCrossings (D 1) I lo hi).ncard = 2 := by
  obtain ⟨i, j, o, u, ho, hu, hio, hju, hx, -⟩ := hpar
  obtain ⟨q, z, rfl, hq₀, -⟩ := exists_arc_of_interval hA.pair 1 ho.le hio
  obtain ⟨q', z', rfl, hq₀', -⟩ := exists_arc_of_interval hA.pair 1 hu.le hju
  obtain ⟨h1, h2, h3⟩ := hx 0
  have hper : Function.Periodic ((D 1).IsOver (I q)) (2 * Real.pi) := fun v =>
    propext ((D 1).isOver_periodic' (I q) v)
  have hpos : (arcCrossings (D 1) I lo hi).Nonempty :=
    ⟨((q, o 0 + z * (2 * Real.pi)), q', u 0 + z' * (2 * Real.pi)), hq₀, hq₀',
      ((PlaneDiagram.periodic _ (I q)).int_mul z _).trans
        (h1.trans ((PlaneDiagram.periodic _ (I q')).int_mul z' _).symm),
      fun ⟨hqq, k, hk⟩ => h2 ⟨hqq, k - z + z', by push_cast; linarith⟩,
      (hper.int_mul z _).mpr h3⟩
  have hne0 := ((ncard_pos (hA.finite 1)).2 hpos).ne'
  rcases hA.kind with h | h | h | h | h
  · exact absurd h.1 (by norm_num)
  · exact absurd h.1 (by norm_num)
  · exact absurd h.2.2 hne0
  · exact h.2
  · exact absurd h.1 (by norm_num)

variable {P : Fin 2 → PlaneDiagram n}
  {L : Fin 2 → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

set_option maxHeartbeats 1000000 in
-- the rim polygon carries large types to unify
/-- **The drawings of a parallel second move** over the moved standard strands and bigon. -/
theorem exists_bigonDraws (hP : ∀ e, (P e).IsProjectionOf (L e))
    (hA : IsMoveArcs P c r I lo hi) (hpar : IsParallelPair (P 1) c r) :
    ∃ (a : SameLink.Drawing (L 0)) (b : SameLink.Drawing (L 1)) (A : OrientedAffine)
      (pos : Bool) (m : ℕ),
      AgreeOutside a.diagram b.diagram (A.map '' StandardBigon.disc) m ∧
      SameInside (A.diagram StandardBigon.strands) a.diagram
        (A.map '' StandardBigon.disc) 0 m ∧
      SameInside (A.diagram (StandardBigon.bigon pos)) b.diagram
        (A.map '' StandardBigon.disc) 0 m ∧
      a.diagram.numCrossings = m ∧ b.diagram.numCrossings = m + 2 ∧
      EqOn a.chart b.chart (interior (A.map '' StandardBigon.disc))ᶜ ∧
      roundDisc (toPlane c) r ⊆ b.chart '' (A.map '' StandardBigon.disc) ∧
      ∀ i s, P 0 i s ∉ Metric.closedBall c r →
        toPlane (P 0 i s) ∈ a.chart '' (A.map '' StandardBigon.disc) →
        ∃ v, toPlane (P 0 i v) ∉ a.chart '' (A.map '' StandardBigon.disc) ∧ ∀ u ∈ uIcc s v,
          P 0 i u ∉ Metric.closedBall c r ∧ IsSimpleAt (fun e => ⇑(P e)) i u := by
  obtain ⟨K, lo', hi', hA', htr, hexit⟩ := Sweep.exists_transversal_exit hA
  obtain ⟨φ, hφ, K₀, lo'', hi'', hA'', hnod, htr'⟩ := hA'.exists_nodal
  have hPR : ∀ e, (reparamDiagram (K.diagram (P e)) φ hφ).IsProjectionOf
      (reparamLink (K.link (hP e)) φ hφ) := fun e =>
    isProjectionOf_reparamLink (K.isProjectionOf_link (hP e)) φ hφ
  have hpar'' : IsParallelPair (reparamDiagram (K.diagram (P 1)) φ hφ) c r :=
    (hpar.moved K).reparam hφ
  have hcard'' := ncard_arcCrossings_eq_two hA'' hpar''
  obtain ⟨M, v, hrim⟩ := exists_isRimPolygon hA'' hPR (fun e q =>
    ⟨(htr' e q).1 (htr q e).1, (htr' e q).2 (htr q e).2⟩) hnod
  choose m₀ M₀ δ ε ρ d T using hrim.tight
  have hv : ∀ e, IsDrawable (m := fun _ : Fin n => M) (v e) := fun e => (T e).isDrawable
  obtain ⟨σ, m, hag, hclean, hm⟩ := hrim.exists_numbering hA'' hPR hv
  obtain ⟨ψ, hψ, hψeq, hψimg⟩ := hrim.exists_charts hA'' hPR
  have hdraw : ∀ e, Draws (renumber (hv e).drawing (σ e)) (K.link (hP e)) ((ψ e).toFun 1) :=
    fun e => draws_renumber ((T e).draws (L := K.link (hP e)) (K.isProjectionOf_link (hP e))
      (τ := φ) (fun i => (hφ i).1.continuous) (fun i => (hφ i).strictMono) (fun i => (hφ i).2.1)
      (ψ e) fun i θ => by
        rw [hψ, ← PlanarStep.planeHomeo_vertProj]
        exact congrArg toPlane ((hPR e).1 i θ)) (σ e)
  have hr := hA.pair.pos
  have hle : ∀ e, m ≤ (hv e).drawing.numCrossings :=
    Fin.forall_fin_two.2 ⟨hag.2.2.2.2.2.1.1, hag.2.2.2.2.2.2.1.1⟩
  have hD : IsMoveShape (renumber (hv 0).drawing (σ 0)) (roundDisc (toPlane c) r) m 2 0 := by
    have h := hrim.isMoveShape hA'' hPR (hle 0) (hm 0)
    rwa [hcard''.1] at h
  have hD' : IsMoveShape (renumber (hv 1).drawing (σ 1)) (roundDisc (toPlane c) r) m 2 2 := by
    have h := hrim.isMoveShape hA'' hPR (hle 1) (hm 1)
    rwa [hcard''.2] at h
  obtain ⟨na, κ, κ', -, hsh, -, hj, h₂, -⟩ := hrim.isStepShape hA'' hPR hag hm
  obtain rfl : na = 2 := hsh.2.1.symm.trans hD.2.1
  obtain ⟨E, E', ρ', h, h', A, pos, -, ⟨hap, hap'⟩, hE, hE', hhh, himg, hAU, hagE, hin', hin,
      hnum', hnum⟩ :=
    exists_placedBigon hr hag.symm (crossingsApart_renumber (hv 1).drawing_apart _)
      (crossingsApart_renumber (hv 0).drawing_apart _) (hclean 1)
      (hrim.touchesRimAtEnds_drawing hA'' (hv 1)) (hrim.touchesRimAtEnds_drawing hA'' (hv 0))
      hD' hD (fun p q => (hj p q).symm) (h₂ rfl).2 fun j k hj hk hjk hp =>
        precedes_of_isParallelPair hrim hA'' hPR hpar'' hcard''.2 (hle 1) (hm 1) j k hj hk hjk hp
  have hψimg' : (ψ 1).toFun 1 '' roundDisc (toPlane c) r = roundDisc (toPlane c) r :=
    (image_eq_of_eqOn_compl hψeq).symm.trans hψimg
  refine ⟨⟨E', (h'.trans ((ψ 0).toFun 1)).trans K.back, hagE.2.2.2.1, hap',
      K.draws_back (hP 0) (hE' _ _ (hdraw 0))⟩,
    ⟨E, (h.trans ((ψ 1).toFun 1)).trans K.back, hagE.2.2.2.2.1, hap,
      K.draws_back (hP 1) (hE _ _ (hdraw 1))⟩, A, pos, m, ?_⟩
  rw [hAU]
  refine ⟨hagE, hin', hin, hnum', hnum, fun q hq => ?_, fun q hq => ?_, ?_⟩
  · show K.back ((ψ 0).toFun 1 (h' q)) = K.back ((ψ 1).toFun 1 (h q))
    rw [← hhh hq, hψeq fun hi => hq ?_]
    rw [← himg, ← h.image_interior] at hi
    exact h.injective.mem_set_image.1 hi
  · obtain ⟨w, hw, rfl⟩ := K.roundDisc_subset_image_back hr hq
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
    intro i s hs hin₀
    obtain ⟨w, hw, hrun⟩ := hexit i s hs ((hmem _).1 hin₀)
    exact ⟨w, fun h => hw ((hmem _).1 h), hrun⟩

end KhovanovStudies.LasagnaBraid

end
