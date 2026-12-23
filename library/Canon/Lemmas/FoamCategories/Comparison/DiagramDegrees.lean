/-
The degrees of the states of a stage against those of its diagram.
-/
import Canon.Lemmas.FoamCategories.Comparison.DiagramWords
import Canon.Lemmas.FoamCategories.Comparison.StageFamily

/-!
# The degrees of a tuple of states at a stage

The crossings of a stage are those of the diagram, so the shifts of a tuple of states of the stage
differ from the degree of the tuple of the diagram by constants of the diagram.

* `FoamCat.sum_stageStatesAppend`: sums over a concatenation of layers.
* `FoamCat.diagramConstants`: the constants, sums over the layers of the diagram.
* `FoamCat.diagramShifts`: **the three shifts**.
-/

noncomputable section

namespace FoamCat

open Diagram.Layered
open ColouredKR (signOf stateDegree commonColour)

variable {n : ℕ}

section Sums

variable {M : Type*} [AddCommMonoid M]

/-- A sum over a concatenation of layers is that over the two parts. -/
theorem sum_stageStatesAppend (f : ∀ l : TokenLayer n, TokenLayer.State l → M) :
    ∀ (ls ls' : List (TokenLayer n)) (τ : StageStates (ls ++ ls')),
      ∑ i, f _ (τ i) = (∑ i, f _ ((stageStatesAppend ls ls' τ).1 i)) +
        ∑ i, f _ ((stageStatesAppend ls ls' τ).2 i)
  | [], ls', τ => by
    refine Eq.trans ?_ (congrArg (· + _) (Finset.sum_eq_zero fun i _ => i.elim0).symm)
    rw [zero_add]
    rfl
  | l :: ls, ls', τ => by
    refine (Fin.sum_univ_succ fun i : Fin ((ls ++ ls').length + 1) => f _ (τ i)).trans ?_
    refine Eq.trans ?_ (congrArg (· + _) (Fin.sum_univ_succ fun i : Fin (ls.length + 1) =>
      f _ ((stageStatesAppend (l :: ls) ls' τ).1 i)).symm)
    rw [add_assoc]
    exact congrArg _ (sum_stageStatesAppend f ls ls' fun i => τ i.succ)

variable (f : ∀ l : TokenLayer n, TokenLayer.State l → M)
  (hcup : ∀ p z q t, f (p, Piece.cup z, q) t = 0) (hcap : ∀ p z q t, f (p, Piece.cap z, q) t = 0)
include hcup hcap

/-- A sum that sees crossings only vanishes on a passage to the front. -/
theorem sum_passLeft : ∀ (q : List (Strand n)) (pre post : List (Option (Strand n)))
    (τ : StageStates (passLeft pre q post)), ∑ i, f _ (τ i) = 0
  | [], _, _, _ => Finset.sum_eq_zero fun i _ => i.elim0
  | z :: q, pre, post, τ => by
    refine (sum_stageStatesAppend f (passLeft (pre ++ [some z]) q post) _ τ).trans ?_
    rw [sum_passLeft q, zero_add]
    exact Finset.sum_eq_zero fun i _ => match i with
      | ⟨0, _⟩ => hcup _ _ _ _
      | ⟨1, _⟩ => hcap _ _ _ _

/-- A sum that sees crossings only vanishes on a passage to the back. -/
theorem sum_passRight : ∀ (q : List (Strand n)) (pre post : List (Option (Strand n)))
    (τ : StageStates (passRight pre q post)), ∑ i, f _ (τ i) = 0
  | [], _, _, _ => Finset.sum_eq_zero fun i _ => i.elim0
  | z :: q, pre, post, τ => by
    refine (sum_stageStatesAppend f [((pre, Piece.cup z, some z :: q.map some ++ post) :
      TokenLayer n), (pre ++ [some z], Piece.cap z, q.map some ++ post)] _ τ).trans ?_
    rw [sum_passRight q, add_zero]
    exact Finset.sum_eq_zero fun i _ => match i with
      | ⟨0, _⟩ => hcup _ _ _ _
      | ⟨1, _⟩ => hcap _ _ _ _

/-- A sum that sees crossings only is, on the tokens of a layer, its term at the crossing. -/
theorem sum_layerStateEquiv (s : ℕ) : ∀ (l : LinkLayer n) (t : LayerState l),
    ∑ i, f _ (layerStateEquiv s l t i) = match l, t with
      | (p, .inr (.inr (.inr (x, y, over))), q), t =>
        f (p.map some, .inr (.inr (.inr (x, y, over))),
          q.map some ++ List.replicate (s - (p.length + 2 + q.length) / 2) none) t
      | (_, .inl _, _), _ => 0
      | (_, .inr (.inl _), _), _ => 0
      | (_, .inr (.inr (.inl _)), _), _ => 0
  | (_, .inl g, _), _ => g.elim
  | (p, .inr (.inl x), q), t => by
    refine (Fin.sum_univ_succ fun i : Fin ((passRight (p.map some) q
      (List.replicate (s - (p.length + q.length) / 2 - 1) none)).length + 1) =>
        f _ (layerStateEquiv s (p, .inr (.inl x), q) t i)).trans ?_
    refine (congrArg₂ (· + ·) (hcap _ _ _ _) ?_).trans (add_zero 0)
    exact sum_passRight f hcup hcap q _ _
      fun i => layerStateEquiv s (p, .inr (.inl x), q) t i.succ
  | (p, .inr (.inr (.inl x)), q), t => by
    refine (sum_stageStatesAppend f
      (passLeft (p.map some) q (List.replicate (s - (p.length + q.length) / 2 - 1) none)) _ _).trans
      ?_
    rw [sum_passLeft f hcup hcap, zero_add]
    exact Finset.sum_eq_zero fun i _ => match i with | ⟨0, _⟩ => hcup _ _ _ _
  | (_, .inr (.inr (.inr (_, _, _))), _), _ => by
    refine (Fin.sum_univ_one (fun i : Fin 1 => f _ _)).trans rfl

end Sums

/-- The constants of a layer in the homological degree, the quantum degree and the parity: those
of its crossing. -/
def layerConstants (N : ℕ) : LinkLayer n → ℤ × ℤ × ZMod 2
  | (_, .inr (.inr (.inr (x, y, over))), _) =>
    (-(strandCrossingSign x y over * (commonColour y.colour x.colour : ℤ)),
      strandCrossingSign x y over * ((commonColour y.colour x.colour : ℤ) *
        (N + 1 - commonColour y.colour x.colour)),
      (commonColour y.colour x.colour : ZMod 2))
  | (_, .inl _, _) => 0
  | (_, .inr (.inl _), _) => 0
  | (_, .inr (.inr (.inl _)), _) => 0

/-- The constants of a diagram: the sums of those of its layers. -/
def diagramConstants (N : ℕ) (ls : List (LinkLayer n)) : ℤ × ℤ × ZMod 2 :=
  (ls.map (layerConstants N)).sum

/-- The shifts of the tokens of a layer at a state. -/
theorem sum_layerShifts (N : ℕ) (l : LinkLayer n) (hl : IsForwardLayer l) (s : ℕ)
    (t : LayerState l) :
    (∑ i, TokenLayer.crossingDegree _ (layerStateEquiv s l t i)) =
        -layerDegree l t + (layerConstants N l).1 ∧
      (∑ i, TokenLayer.crossingQShift N _ (layerStateEquiv s l t i)) =
        layerDegree l t + (layerConstants N l).2.1 ∧
      ∑ i : Fin (layerTokens s l).length, TokenLayer.crossingParity (layerTokens s l)[(i : ℕ)] =
        (layerConstants N l).2.2 := by
  rw [sum_layerStateEquiv TokenLayer.crossingDegree (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl,
    sum_layerStateEquiv (TokenLayer.crossingQShift N) (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl]
  have hpar := sum_layerStateEquiv (fun l _ => TokenLayer.crossingParity l) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl) s l t
  obtain ⟨p, g | z | z | ⟨x, y, over⟩, q⟩ := l
  · exact g.elim
  · exact ⟨rfl, rfl, hpar⟩
  · exact ⟨rfl, rfl, hpar⟩
  · refine ⟨?_, ?_, hpar⟩
    · cases over <;> simp [TokenLayer.crossingDegree, layerDegree, layerConstants, stateDegree,
        strandCrossingSign, hl.1, hl.2, signOf] <;> ring
    · cases over <;> simp [TokenLayer.crossingQShift, layerDegree, layerConstants,
        strandCrossingSign, hl.1, hl.2, signOf] <;> ring

/-- **The shifts of a tuple of states at a stage** are the degree of the tuple of the diagram, up
to a sign and the constants of the diagram. -/
theorem diagramShifts (N s : ℕ) : ∀ (ls : List (LinkLayer n)),
    (∀ l ∈ ls, IsForwardLayer l) → ∀ σ : PathState ls,
    (∑ i, TokenLayer.crossingDegree _ (diagramStateEquiv s ls σ i)) =
        -pathDegree σ + (diagramConstants N ls).1 ∧
      (∑ i, TokenLayer.crossingQShift N _ (diagramStateEquiv s ls σ i)) =
        pathDegree σ + (diagramConstants N ls).2.1 ∧
      ∑ i : Fin (stageLayers s ls).length,
        TokenLayer.crossingParity (stageLayers s ls)[(i : ℕ)] = (diagramConstants N ls).2.2
  | [], _, σ => by
    refine ⟨(Finset.sum_eq_zero fun i _ => i.elim0).trans ?_,
      (Finset.sum_eq_zero fun i _ => i.elim0).trans ?_,
      (Finset.sum_eq_zero fun i _ => i.elim0).trans ?_⟩ <;> simp [pathDegree, diagramConstants]
  | l :: ls, hf, σ => by
    have e : stageStatesAppend (layerTokens s l) (stageLayers s ls)
        (diagramStateEquiv s (l :: ls) σ) =
        (layerStateEquiv s l (σ ⟨0, Nat.succ_pos _⟩),
          diagramStateEquiv s ls fun i => σ i.succ) :=
      Equiv.apply_symm_apply _ _
    have hd : pathDegree σ =
        layerDegree l (σ ⟨0, Nat.succ_pos _⟩) + pathDegree fun i => σ i.succ :=
      Fin.sum_univ_succ fun i : Fin (ls.length + 1) => layerDegree _ (σ i)
    have hc : diagramConstants N (l :: ls) = layerConstants N l + diagramConstants N ls :=
      List.sum_cons
    obtain ⟨h₁, h₂, h₃⟩ :=
      sum_layerShifts N l (hf l List.mem_cons_self) s (σ ⟨0, Nat.succ_pos _⟩)
    obtain ⟨k₁, k₂, k₃⟩ := diagramShifts N s ls (fun l' h' => hf l' (List.mem_cons_of_mem l h'))
      fun i => σ i.succ
    rw [hd, hc]
    refine ⟨?_, ?_, ?_⟩
    · refine (sum_stageStatesAppend TokenLayer.crossingDegree (layerTokens s l)
        (stageLayers s ls) _).trans ?_
      rw [e, h₁, k₁, Prod.fst_add]
      ring
    · refine (sum_stageStatesAppend (TokenLayer.crossingQShift N) (layerTokens s l)
        (stageLayers s ls) _).trans ?_
      rw [e, h₂, k₂, Prod.snd_add, Prod.fst_add]
      ring
    · refine (sum_stageStatesAppend (fun l _ => TokenLayer.crossingParity l) (layerTokens s l)
        (stageLayers s ls) (diagramStateEquiv s (l :: ls) σ)).trans ?_
      rw [Prod.snd_add, Prod.snd_add, ← h₃, ← k₃]

end FoamCat

end
