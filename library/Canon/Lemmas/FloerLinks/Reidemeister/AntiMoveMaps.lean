/-
The map into both crossings smoothed of an antiparallel second move, and its model diagrams.
-/
import Canon.Lemmas.FloerLinks.MoveStep.LocalMaps
import Canon.Lemmas.FloerLinks.Reidemeister.AntiChain
import Canon.Lemmas.FloerLinks.Reidemeister.AntiPieces

/-!
# The map of an antiparallel second move into both crossings smoothed

It is a saddle with a cup above it, as soon as the step up, followed by the membrane down, is the
membrane up after them.

* `FloerLinks.StandardAntiBigon.incl₁_eq`: the map into both crossings smoothed.
* `FloerLinks.StandardAntiBigon.touchesRimAtEnds_strands`,
  `FloerLinks.StandardAntiBigon.touchesRimAtEnds_bigon`,
  `FloerLinks.StandardAntiBigon.crossingsApart_strands`,
  `FloerLinks.StandardAntiBigon.crossingsApart_bigon`: the two model diagrams.
-/

open GlFoam GlFoam.Witness GlFoam.DrawnDiagram

namespace FloerLinks

open FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

namespace StandardAntiBigon

open FoamCat.StandardBigon (disc bigonNext strandNext intPoint_mem_interior)

variable {N : ℕ} {l : Bool}

/-- **Into both crossings smoothed the inclusion is the cup after the saddle.** -/
theorem incl₁_eq (hN : 2 ≤ N) (i : Surrounding l)
    (m' : CurlMaps N (AntiSquare.circleTransition N i.straightened i.uncoloured)
      (fun o o' => splitTransition i.uncoloured i.straightened.split N ℤ (o, ![0, 0]) (o', ![0, 0]))
      fun o o' => splitTransition i.uncoloured i.straightened.split N ℤ (o, ![1, 0]) (o', ![1, 0]))
    (K : i.straightened.LocalSquares i.uncoloured N) (o : Fin i.bottom.numCrossings → Fin 2)
    (saddle : StateSpace N ℤ
        (i.bottom.resolution (AntiSquare.straightChoice i.straightened i.uncoloured o))
      →ₗ[SymPoly N ℤ] StateSpace N ℤ (AntiSquare.circleWeb i.straightened i.uncoloured o))
    (hb : (K.corners o).back₂ = m'.backRight o)
    (hl : (K.corners o).last₂ = -fallMap N
      (AntiSquare.choice_thick i.straightened i.uncoloured o).2.1
      (AntiSquare.choice_thick i.straightened i.uncoloured o).2.2)
    (hinto : (K.corners o).into =
      AntiSquare.straightUp N i.straightened i.uncoloured (stepThick i) o)
    (hcup : m'.cup = AntiSquare.circleCup N i.straightened i.uncoloured)
    (hup : m'.up o = riseMap N
      (AntiSquare.choice_corner i.straightened i.uncoloured IsAntiBigon.corner_negative o).1
      (AntiSquare.choice_corner i.straightened i.uncoloured IsAntiBigon.corner_negative o).2)
    (hnormal : (fallMap N (AntiSquare.choice_thick i.straightened i.uncoloured o).2.1
        (AntiSquare.choice_thick i.straightened i.uncoloured o).2.2).comp
          (AntiSquare.straightUp N i.straightened i.uncoloured (stepThick i) o) =
      (riseMap N
        (AntiSquare.choice_corner i.straightened i.uncoloured IsAntiBigon.corner_negative o).1
        (AntiSquare.choice_corner i.straightened i.uncoloured IsAntiBigon.corner_negative o).2).comp
          ((AntiSquare.circleCup N i.straightened i.uncoloured 0 o).comp saddle)) :
    (K.corners o).incl₁ = (AntiSquare.circleCup N i.straightened i.uncoloured 0 o).comp saddle := by
  refine LinearMap.ext fun x => ?_
  have key := LinearMap.congr_fun hnormal x
  simp only [LinearMap.comp_apply] at key
  rw [← hup, ← hcup] at key
  simp only [BigonSquare.incl₁, LinearMap.comp_apply, LinearMap.neg_apply, hb, hl, hinto, map_neg,
    neg_neg, key, CurlMaps.backRight, LinearMap.sum_apply]
  rw [← hcup]
  refine (Finset.sum_eq_single 0 (fun a _ ha => ?_)
    (fun h => absurd (Finset.mem_range.2 (by omega)) h)).trans ?_
  · rw [m'.quadCapComb_up_cup hN (show 0 < N - 1 by omega), if_neg ha, map_zero]
  · rw [m'.quadCapComb_up_cup hN (show 0 < N - 1 by omega), if_pos rfl]

/-- The straight strands reach the rim only where a segment outside goes on. -/
theorem touchesRimAtEnds_strands (l : Bool) : TouchesRimAtEnds (strands l) disc := by
  have key : ∀ (l : Bool) (e : Fin 18), e ∉ ([7, 8, 16, 17] : List (Fin 18)) →
      ((((strandPoints l e).1 - 12) ^ 2 + ((strandPoints l e).2 - 16) ^ 2 < 400) ∨
        ∃ f : Fin 18, f ∈ ([7, 8, 16, 17] : List (Fin 18)) ∧
          strandPoints l (strandNext f) = strandPoints l e) ∧
      ((((strandPoints l (strandNext e)).1 - 12) ^ 2 +
          ((strandPoints l (strandNext e)).2 - 16) ^ 2 < 400) ∨
        ∃ f : Fin 18, f ∈ ([7, 8, 16, 17] : List (Fin 18)) ∧
          strandPoints l f = strandPoints l (strandNext e)) := by
    decide +kernel
  intro e he
  obtain ⟨h₁, h₂⟩ := key l e ((inDisc_strands l e).1 he)
  exact ⟨h₁.imp intPoint_mem_interior fun ⟨f, hf, e₁⟩ =>
      ⟨f, fun hd => (inDisc_strands l f).1 hd hf, congrArg intPoint e₁⟩,
    h₂.imp intPoint_mem_interior fun ⟨f, hf, e₁⟩ =>
      ⟨f, fun hd => (inDisc_strands l f).1 hd hf, congrArg intPoint e₁⟩⟩

/-- The bigon reaches the rim only where a segment outside goes on. -/
theorem touchesRimAtEnds_bigon (l swap : Bool) : TouchesRimAtEnds (bigon l swap) disc := by
  have key : ∀ (l : Bool) (e : Fin 10), e ∈ ([0, 1, 2, 5, 6, 7] : List (Fin 10)) →
      ((((bigonPoints l e).1 - 12) ^ 2 + ((bigonPoints l e).2 - 16) ^ 2 < 400) ∨
        ∃ f : Fin 10, f ∉ ([0, 1, 2, 5, 6, 7] : List (Fin 10)) ∧
          bigonPoints l (bigonNext f) = bigonPoints l e) ∧
      ((((bigonPoints l (bigonNext e)).1 - 12) ^ 2 +
          ((bigonPoints l (bigonNext e)).2 - 16) ^ 2 < 400) ∨
        ∃ f : Fin 10, f ∉ ([0, 1, 2, 5, 6, 7] : List (Fin 10)) ∧
          bigonPoints l f = bigonPoints l (bigonNext e)) := by
    decide +kernel
  intro e he
  obtain ⟨h₁, h₂⟩ := key l e ((inDisc_bigon l swap e).1 he)
  exact ⟨h₁.imp intPoint_mem_interior fun ⟨f, hf, e₁⟩ =>
      ⟨f, fun hd => hf ((inDisc_bigon l swap f).1 hd), congrArg intPoint e₁⟩,
    h₂.imp intPoint_mem_interior fun ⟨f, hf, e₁⟩ =>
      ⟨f, fun hd => hf ((inDisc_bigon l swap f).1 hd), congrArg intPoint e₁⟩⟩

/-- The straight strands have no crossings. -/
theorem crossingsApart_strands (l : Bool) : CrossingsApart (strands l) :=
  fun _ _ _ => .inl fun c => c.elim0

/-- The two crossings of the bigon have a plain segment between them. -/
theorem crossingsApart_bigon (l swap : Bool) : CrossingsApart (bigon l swap) := by
  have key : ∀ (l swap : Bool) (e e' : Fin 10), bigonPoints l e' = bigonPoints l (bigonNext e) →
      (∀ c : Fin 2, overIndex l swap c ≠ e ∧ underIndex l swap c ≠ e) ∨
        ∀ c : Fin 2, overIndex l swap c ≠ e' ∧ underIndex l swap c ≠ e' := by
    decide +kernel
  exact fun e e' h => key l swap e e' (intPoint_injective h)

end StandardAntiBigon

end FloerLinks
