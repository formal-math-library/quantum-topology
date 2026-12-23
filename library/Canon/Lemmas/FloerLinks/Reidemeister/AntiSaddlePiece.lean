/-
The saddle of a standard antiparallel bigon, and the cup after it, as one piece of foam each.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.AntiPieces
import Canon.Lemmas.FloerLinks.Reidemeister.AntiSaddle

/-!
# The saddle at a standard antiparallel bigon as a piece

The saddle is seen whole from the middle of the disc, so in every surrounding its map is that of
one fan about the middle with walls outside; followed by the cup of the circle it is one stack.

* `FloerLinks.StandardAntiBigon.saddleMap`: the map of the saddle.
* `FloerLinks.StandardAntiBigon.isPieceSum_saddle`: the piece.
* `FloerLinks.StandardAntiBigon.isPieceSum_saddleCup`: the stack with the cup.
-/

open GlFoam GlFoam.Witness GlFoam.DrawnDiagram LinkPoly.FoamEvaluation

namespace FloerLinks

attribute [local instance 5000] QuickDecide.existsFin QuickDecide.forallBool QuickDecide.forallFin

open FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

namespace StandardAntiBigon

open FoamCat.StandardBigon (disc InRound intPoint_mem_disc)

variable {N : ℕ} {l : Bool}

/-- The ends of the segments in the disc before and after the saddle, either way round. -/
def saddleEnds (l : Bool) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  (Finset.univ.filter fun e : Fin 18 => strandWeight l e ≠ 0 ∨
    (strandWeight l + cycleWeight (saddlePoints l)) e ≠ 0).biUnion fun e =>
      {frameEdge e, (frameEdge e).swap}

/-- The saddle is seen whole from the middle. -/
theorem isStarred_saddle : ∀ l : Bool,
    IsStarred l (saddlePoints l).get (saddleEnds l) := by
  have swap (C : ℕ × ℕ) (y t : (ℕ × ℕ) × ℕ × ℕ) : isClear C (y.2, y.1) t = isClear C y t := by
    simp only [isClear, List.all_cons, List.all_nil, Bool.and_true]
    grind
  have key : ∀ l : Bool, isFan (quarters centre) (List.ofFn (polygonSide l (saddlePoints l).get)) =
      true ∧ (∀ k, (((saddlePoints l).get k).1 - 12) ^ 2 + (((saddlePoints l).get k).2 - 16) ^ 2 <
        400 ∧ (-16, -16) ≤ (saddlePoints l).get k) ∧ ∀ e : Fin 18,
      strandWeight l e ≠ 0 ∨ (strandWeight l + cycleWeight (saddlePoints l)) e ≠ 0 →
        (centre ≠ (frameEdge e).1 ∧ centre ≠ (frameEdge e).2) ∧
          ((-16, -16) ≤ (frameEdge e).1 ∧ (-16, -16) ≤ (frameEdge e).2) ∧
          (List.ofFn (polygonSide l (saddlePoints l).get)).all (isClear (quarters centre)
            (quarters (frameEdge e).1, quarters (frameEdge e).2)) = true := by
    decide +kernel
  refine fun l => ⟨(key l).1, (key l).2.1, fun s hs => ?_⟩
  rw [saddleEnds, Finset.mem_biUnion] at hs
  obtain ⟨e, he, hs⟩ := hs
  have h := (key l).2.2 e (Finset.mem_filter.1 he).2
  rw [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl
  · exact h
  · exact ⟨h.1.symm, h.2.1.symm, List.all_eq_true.2 fun t ht =>
      (swap _ (_, _) t).trans (List.all_eq_true.1 h.2.2 t ht)⟩

/-- Flow along the frame is seen at the ends of one of its segments. -/
theorem exists_ends_of_frameFlow {w : Fin 18 → ℤ} {p q : ℝ × ℝ} (h : frameFlow w p q ≠ 0) :
    ∃ e, w e ≠ 0 ∧ ∃ z ∈ ({frameEdge e, (frameEdge e).swap} : Finset ((ℤ × ℤ) × (ℤ × ℤ))),
      p = intPoint z.1 ∧ q = intPoint z.2 := by
  obtain ⟨e, -, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨e, left_ne_zero_of_mul he, ?_⟩
  by_contra hno
  simp only [not_exists, not_and, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
    forall_eq, Prod.fst_swap, Prod.snd_swap] at hno
  refine he ?_
  rw [if_neg fun k => hno.1 k.1.symm k.2.symm, if_neg fun k => hno.2 k.2.symm k.1.symm, sub_zero,
    mul_zero]

/-- The segments inside before and after the saddle have these ends. -/
theorem hasEnds_saddle (i : Surrounding l) :
    HasEnds i.straight (saddleEnds l) ∧ HasEnds i.circle (saddleEnds l) := by
  have ends : ∀ (Γ : PlaneWeb) (w : Fin 18 → ℤ),
      (∀ e, w e ≠ 0 → strandWeight l e ≠ 0 ∨
        (strandWeight l + cycleWeight (saddlePoints l)) e ≠ 0) →
      (∀ p q, p ∈ disc → q ∈ disc → Γ.netFlow p q = frameFlow w p q) →
      HasEnds Γ (saddleEnds l) := by
    rintro Γ w hw hflow _ ⟨x, ht, hh, rfl⟩
    obtain ⟨e, he, z, hz, hp, hq⟩ := exists_ends_of_frameFlow (w := w)
      (p := Γ.tail x) (q := Γ.head x) (by
        rw [← hflow _ _ ht hh, PlaneWeb.netFlow_eq rfl rfl]
        exact_mod_cast (Γ.thickness_pos x).ne')
    exact ⟨z, Finset.mem_biUnion.2 ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, hw e he⟩, hz⟩,
      hp, hq⟩
  have strandsFlow := fun p q (hp : p ∈ disc) (hq : q ∈ disc) =>
    netFlow_strands_inner i.inside i.agree.2.2.2.2.2.1 i.agree.2.2.2.1
      (AntiSquare.straightChoice i.straightened i.uncoloured i.choices) hp hq
  refine ⟨ends _ _ (fun _ h => .inl h) strandsFlow,
    ends _ _ (fun _ h => .inr h) fun p q hp hq => ?_⟩
  rw [netFlow_circleWeb i.agree i.inside i.inside' i.choices,
    polygonTurns_eq_frameFlow (cycle_table l).2.2, frameFlow_add]
  exact congrArg (· + _) (strandsFlow p q hp hq)

/-- One side of the saddle is clear of the straight strands. -/
theorem saddle_side_table : ∀ l : Bool, ∃ j : Fin (saddlePoints l).length,
    (saddlePoints l).get j ∈ saddlePoints true ∧
      intFlowAt (strandWeight l) (fun e => (frameEdge e).1) (fun e => (frameEdge e).2)
        ((saddlePoints l).get j) ((saddlePoints l).get (j + 1)) = 0 := by
  decide +kernel

/-- No circle closes up along the saddle. -/
theorem hasExits_saddle (i : Surrounding l) :
    HasExits i.straight i.circle (fun j => intPoint ((saddlePoints l).get j)) := by
  obtain ⟨j, hj, h0⟩ := saddle_side_table l
  have hflow : i.straight.netFlow (intPoint ((saddlePoints l).get j))
      (intPoint ((saddlePoints l).get (j + 1))) = 0 := by
    rw [netFlow_strands_corner i.inside i.agree.2.2.2.2.2.1 i.agree.2.2.2.1 _ hj, ← h0]
    exact intFlow_intPoint ..
  exact (isCycleStep_saddle i.agree i.inside i.inside' i.choices).hasExits_of_bottom
    ⟨j, hflow.le⟩ ⟨j, hflow.ge⟩

/-- The map of the saddle, from the straight strands to the web without the circle. -/
noncomputable def saddleMap (N : ℕ) (i : Surrounding l) :
    StateSpace N ℤ i.straight →ₗ[SymPoly N ℤ] StateSpace N ℤ i.circle :=
  ((isCycleStep_saddle i.agree i.inside i.inside' i.choices).slab 1).map
    (i.bottom.isDualWeb_resolution N _) (isDualWeb_pieceWeb _ N)

/-- No dots give the decoration one. -/
theorem noDots_spec :
    (∀ k : Fin ([] : List (((ℝ × ℝ) × ℝ) × ℕ)).length,
      ([] : List (((ℝ × ℝ) × ℝ) × ℕ))[k].1 = (intPoint centre, 1 / 2)) ∧
    (1 : MvPolynomial.symmetricSubalgebra (Fin 1) ℤ).1 =
      ∏ k : Fin ([] : List (((ℝ × ℝ) × ℝ) × ℕ)).length,
        MvPolynomial.esymm (Fin 1) ℤ ([] : List (((ℝ × ℝ) × ℝ) × ℕ))[k].2 :=
  ⟨fun k => k.elim0, by simp⟩

/-- A foam of the saddle. -/
theorem exists_saddleFoam (i : Surrounding l) : ∃ W₀ : FoamBetween i.straight i.circle,
    IsPolygonShaped W₀ (fun k => intPoint ((saddlePoints l).get k)) (intPoint centre) 1 := by
  obtain ⟨W, hW, -⟩ := exists_starredFoam (isStarred_saddle l) rfl (fun _ => rfl)
    (isCycleStep_saddle i.agree i.inside i.inside' i.choices) (hasExits_saddle i) i.clear_straight
    i.clear_circle (hasEnds_saddle i).1 (hasEnds_saddle i).2 1 [] noDots_spec.1 noDots_spec.2
  exact ⟨W, hW⟩

/-- **The saddle is one piece**, that of any foam shaped like it between the standard webs. -/
theorem isPieceSum_saddle (i : Surrounding l)
    {W₀ : FoamBetween (standard l).straight (standard l).circle}
    (hW₀ : IsPolygonShaped W₀ (fun k => intPoint ((saddlePoints l).get k)) (intPoint centre) 1) :
    IsPieceSum disc [starTerm N W₀ []] (saddleMap N i) :=
  isPieceSum_starTerm (isStarred_saddle l) rfl (fun _ => rfl)
    (isCycleStep_saddle i.agree i.inside i.inside' i.choices) (hasExits_saddle i) i.clear_straight
    i.clear_circle (hasEnds_saddle i).1 (hasEnds_saddle i).2 1 [] noDots_spec.1 noDots_spec.2 hW₀
    (standard l).clear_straight (standard l).clear_circle (innerSegments_congr _ i).2.2
    (innerSegments_congr _ i).2.1
    (outerSegments_circleWeb i.agree i.inside i.inside' i.choices).symm _ _

/-- **The saddle and the cup after it are one stack.** -/
theorem isPieceSum_saddleCup (i : Surrounding l)
    {W₁ : FoamBetween (standard l).straight (standard l).circle}
    (hW₁ : IsPolygonShaped W₁ (fun k => intPoint ((saddlePoints l).get k)) (intPoint centre) 1)
    {W₀ : FoamBetween (standard l).circle ((standard l).web ![0, 0])}
    (hW₀ : IsPolygonShaped W₀ (fun k => intPoint ((loopPoints l false).get k))
      (intPoint centre) 1) :
    IsPieceSum disc [stackTerm (starTerm N W₁ []) (starTerm N W₀ (centreDots 0))]
      ((AntiSquare.circleCup N i.straightened i.uncoloured 0 i.choices).comp (saddleMap N i)) :=
  (isPieceSum_saddle i hW₁).comp (isPieceSum_circleCup i 0 hW₀)
    (webSupport_eq i.agree i.inside i.inside' i.choices).2

end StandardAntiBigon

end FloerLinks
