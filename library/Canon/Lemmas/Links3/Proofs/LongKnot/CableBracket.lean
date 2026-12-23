/-
The state sum of the cable of a cut diagram, and the bracket of the parallel of a long knot diagram.
-/
import Canon.Lemmas.Links3.Proofs.LongKnot.CutDiagram
import Canon.Lemmas.Links3.Proofs.TemperleyLieb.Algebra
import Canon.Lemmas.Links3.Proofs.VirtualTangle.Cable
import Canon.Lemmas.Links3.Proofs.VirtualTangle.State
import Canon.Lemmas.Links3.VirtualTangle.CloseUpStates
import Canon.Published3.LongKnot.CableBracket

/-!
# The state sum of a cable with a box

A knot diagram cut open at one place, `Canon.CutDiagram`, is a long knot diagram.  Its `N`-cable
leaves a place for a box with `N` bottom and `N` top ends, and `Canon.CutDiagram.eval` is the state
sum as a linear function of what fills the box.  For the weights of the Kauffman bracket this is the
official bracket of the `N`-parallel with a box at the cut.

## Main results

* `Published3.Links.CableBracket.eval_eq_cableBracket`
-/

namespace Published3.Links.CableBracket

open BarNatan VirtualTangleDiagram TemperleyLiebB

variable (K : Canon.CutDiagram)

/-- The long knot diagram of a cut diagram, whose ends are numbered as round the disc outside the
cut. -/
def longKnot : LongKnotDiagram where
  toVirtualTangleDiagram := CutCable.diagram K
  skeleton_loops := by
    refine (skeleton_loops_eq_zero_iff _).2 ⟨rfl, fun x => ?_⟩
    obtain ⟨x, rfl⟩ := (CutCable.endEquiv _).surjective x
    obtain ⟨n, q, h⟩ := CutDiagram.exists_iterate_eq_inr K x
    have hs (x) : (CutCable.diagram K).straightOn (CutCable.endEquiv _ x) =
        CutCable.endEquiv _ (K.edge (K.straight x)) := by
      rcases x with x | e
      · rfl
      · exact congrArg (fun y => CutCable.endEquiv _ (K.edge y))
          ((CutCable.endEquiv _).symm_apply_apply (.inr e))
    refine ⟨n, q.rev, ?_⟩
    have h1 := Function.Semiconj.iterate_right (f := CutCable.endEquiv _) (fun x => (hs x).symm) n
    exact (h1 x).symm.trans (congrArg (CutCable.endEquiv _) h)

variable {N : ℕ} (E : TemperleyLiebB.Diagram N N)

/-- The ends of the box, as ends of the parallel. -/
theorem rimIndex_eq (v : Fin N ⊕ Fin N) :
    finCongr (Nat.two_mul N).symm (Canon.CutDiagram.rimIndex N v) = boxEnd N v := by
  refine Fin.ext ?_
  rcases v with p | p
  · refine (Canon.CutDiagram.rimIndex_inl p).trans ?_
    simp [boxEnd, Fin.val_rev]
    omega
  · refine (Canon.CutDiagram.rimIndex_inr p).trans ?_
    simp [boxEnd]

/-- **The circles of a state** of the cable with a planar matching in the box are the circles made
of the arcs of the parallel, the smoothings and the arcs through the box. -/
theorem numCircles_eq_circles (s : Fin ((longKnot K).cable N).numCrossings → Bool) :
    StateCircles.numCircles ((longKnot K).cable N).arcs.pair
        (Sum.map (fun q => boxEnd N (E.1 ((boxEnd N).symm q))) (Sigma.map id fun c =>
          (crossingSmoothing (((longKnot K).cable N).oddOver c) (s c)).pair)) =
      Canon.BoxSum.circles (K.cableEdge N)
        (fun c => if s (CutCable.crossingEquiv K.numCrossings N c) then 1 else 0) id
          (Diagram.toMatching E).partner := by
  refine (Nat.card_congr (Quotient.congr (CutCable.pointEquiv K N) fun x y =>
    VirtualTangleCode.generatedSetoid_iff_circleSetoid (CutCable.pointEquiv K N)
      (CutCable.pair_pointEquiv K) ?_ x y)).symm
  rintro ((⟨y, p⟩ | e) | v)
  · have hs : ∀ (a : Bool) (p : Fin 4), (crossingSmoothing true a).pair p =
        Canon.UnorientedDiagram.pairing (if a then 1 else 0) p := by decide
    exact congrArg (fun p => (Sum.inr ⟨CutCable.crossingEquiv K.numCrossings N y, p⟩ :
      ArcEnd (Fin (∑ _ : Fin K.numCrossings, N * N)) (fun _ => 4) (2 * N))) (hs _ p)
  · exact e.elim
  · have h1 : (boxEnd N).symm (finCongr (Nat.two_mul N).symm (Canon.CutDiagram.rimIndex N v)) = v :=
      (Equiv.symm_apply_eq _).2 (rimIndex_eq v)
    exact congrArg Sum.inl ((congrArg (fun v => boxEnd N (E.1 v)) h1).trans (rimIndex_eq _).symm)

/-- The state sum of a picture with a box, as a sum over the functions that pick a smoothing for
every crossing. -/
theorem boxSum_empty {C Q P : Type*} [Fintype C] [DecidableEq C] {m : ℕ} (e : C ≃ Fin m)
    {R : Type*} [CommRing R] (a b d : R)
    (f : ((C × Fin 4) ⊕ Q) ⊕ P → ((C × Fin 4) ⊕ Q) ⊕ P) (π₀ : Q → Q) (π : P → P) :
    Canon.BoxSum.boxSum a b d f ∅ π₀ π =
      ∑ s : Fin m → Bool, a ^ (Finset.univ.filter fun c => s c = false).card *
        b ^ (Finset.univ.filter fun c => s c = true).card *
          d ^ Canon.BoxSum.circles f (fun c => if s (e c) then 1 else 0) π₀ π := by
  rw [Canon.BoxSum.boxSum, Finset.compl_empty, Finset.powerset_univ]
  refine Finset.sum_nbij' (fun B c => decide (e.symm c ∈ B))
    (fun s => Finset.univ.filter fun c => s (e c) = true) (fun _ _ => Finset.mem_univ _)
    (fun _ _ => Finset.mem_univ _) (fun B _ => by ext; simp) (fun s _ => by ext; simp)
    fun B _ => ?_
  have h1 : (Finset.univ.filter fun c => decide (e.symm c ∈ B) = true) = B.map e.toEmbedding := by
    ext
    simp
  have h0 : (Finset.univ.filter fun c => decide (e.symm c ∈ B) = false) =
      Bᶜ.map e.toEmbedding := by
    ext
    simp
  have hσ : Canon.BoxSum.stateMark ∅ B =
      fun c => if decide (e.symm (e c) ∈ B) then 1 else 0 := by
    funext c
    simp [Canon.BoxSum.stateMark]
  rw [h0, h1, hσ, Finset.card_map, Finset.card_map, Finset.card_compl, Finset.card_univ]

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- **The state sum of a cable with a box.**  For the weights `A` and `A⁻¹` of the two smoothings
and `-A ^ 2 - A ^ (-2)` of a circle, the state sum of the `N`-cable of a cut diagram, as a function
of what fills the box, is the official bracket of the `N`-parallel with a box at the cut. -/
theorem eval_eq_cableBracket (N : ℕ) (x : TL R (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) N) :
    K.eval (A : R) (↑A⁻¹ : R) (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) N (TemperleyLieb.algEquiv _ N x) =
      (longKnot K).cableBracket N A x := by
  refine LinearMap.congr_fun (f := K.eval (A : R) (↑A⁻¹ : R) _ N ∘ₗ
    (TemperleyLieb.algEquiv (-(A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) N).toLinearMap)
      (g := (longKnot K).cableBracket N A) ((TL.basis R _ N).ext fun E => ?_) x
  have h1 : (longKnot K).cableBracket N A (TL.basis R _ N E) = _ :=
    (TL.basis R _ N).constr_basis R _ E
  have h2 : ((longKnot K).cable N).arcs.loops = 0 := cable_loops _ N
  rw [h1]
  refine Eq.trans ?_ (sum_stateWeight_closeUp ((longKnot K).cable N) _ _ _ _ _).symm
  refine (congrArg (K.eval (A : R) (↑A⁻¹ : R) _ N) (TemperleyLieb.algEquiv_basis _ E)).trans ?_
  refine (Canon.BoxSum.boxEval_diagram _ _ _ _ _ _ _).trans ?_
  refine (boxSum_empty (CutCable.crossingEquiv K.numCrossings N) _ _ _ _ _ _).trans ?_
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [h2, Nat.zero_add]
  exact congrArg _ (congrArg _ (numCircles_eq_circles K E s).symm)

end Published3.Links.CableBracket
