/-
The invariance under an antiparallel second move.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BigonStraightenCode
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondAntiContraction
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondParallelFamily
import Canon.Lemmas.LinkPoly.FoamEvaluation.SameCode

/-!
# Invariance under the antiparallel second move

With the two crossings of the bigon local, a contraction of the square to the bigon pulled
straight makes the complex of the diagram with the bigon that of the straightened one, whose code
is that of the diagram without the bigon.

* `GlFoam.DrawnDiagram.BigonStraightening.HasContraction`: the contraction exists.
* `GlFoam.DrawnDiagram.BigonStraightening.gradedHomotopyEquivalent`: so the complexes agree.
* `GlFoam.DrawnDiagram.SecondAntiMatch.gradedHomotopyEquivalent`: invariance under the move.
* `GlFoam.gradedHomotopyEquivalent_of_secondAnti`: the move read on codes.
-/

open Diagram

namespace GlFoam

set_option maxSynthPendingDepth 3

/-- In a family given by components the differential of a single local state is the component at
that state. -/
theorem StateFamily.diff_ofMatrix_eq_zero {k R : Type} [CommRing k] [CommRing R] {O Λ : Type}
    [Fintype Λ] [Subsingleton Λ] {M : O → Λ → Type} [∀ o l, AddCommGroup (M o l)]
    [∀ o l, Module R (M o l)] [∀ o l, Module k (M o l)] {deg : Λ → ℤ}
    {part : ∀ o l, ℤ → Submodule k (M o l)} {s : O → ℤ}
    {T : ∀ x y : O × Λ, M x.1 x.2 →ₗ[R] M y.1 y.2} (hT : ∀ x, T x x = 0) (o : O)
    (v : ∀ l, M o l) : (StateFamily.ofMatrix deg part s T).diff o v = 0 := by
  funext l
  rw [StateFamily.diff_ofMatrix_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  obtain rfl := Subsingleton.elim m l
  simp [hT]

namespace DrawnDiagram

/-- A family with one local state has no differential. -/
theorem localFamily_diff_one {D : DrawnDiagram} (hD : ∀ x, D.colour x = 1) {p : ℕ}
    (e : Fin p ⊕ Fin 0 ≃ Fin D.numCrossings) (N : ℕ) (o : Fin p → Fin 2)
    (v : ∀ l, StateSpace N ℤ (D.resolution (splitState hD e (o, l)))) :
    (localFamily hD e N ℤ).diff o v = 0 := by
  unfold localFamily
  exact StateFamily.diff_ofMatrix_eq_zero
    (M := fun o l => StateSpace N ℤ (D.resolution (splitState hD e (o, l))))
    (fun x => splitTransition_eq_zero hD e fun c hc => (splitState_step hD e hc).2 rfl) o v

namespace BigonStraightening

variable {E D : DrawnDiagram} {A B : Fin D.numCrossings} {l : Bool}
  (S : BigonStraightening E D A B l)

/-- The square at the bigon, from the thick edge at `B` alone to the one at `A` alone, contracts to
the straightened diagram. -/
def HasContraction (hD : ∀ x, D.colour x = 1) (N : ℕ) : Prop :=
  Nonempty (StateFamily.BigonContraction (localFamily hD S.split N ℤ)
    (localFamily (S.colour_eq hD) (Equiv.sumEmpty _ (Fin 0)) N ℤ)
    ![0, 1] ![0, 0] ![1, 1] ![1, 0] Fin.elim0)

variable {S} {hD : ∀ x, D.colour x = 1} {N : ℕ}

/-- The degree of a local choice at the bigon. -/
theorem localFamily_deg_split (m : Fin 2 → Fin 2) :
    (localFamily hD S.split N ℤ).deg m = ((m 0 : Fin 2) : ℤ) - ((m 1 : Fin 2) : ℤ) := by
  rw [IsParallelBigon.localFamily_deg (N := N) hD S.split (ip := 1) (iq := 0) (by decide)
    S.bigon.positive S.bigon.negative]

/-- **A contraction gives the equivalence** with the straightened diagram. -/
theorem gradedHomotopyEquivalent (h : S.HasContraction hD N) :
    GradedHomotopyEquivalent N ℤ D E := by
  classical
  obtain ⟨K⟩ := h
  have heq := K.equivalent (isNaturalComplex_localFamily hD S.split (D.isComplex N ℤ)) (by decide)
    (by decide) (fun _ => Subsingleton.elim _ _)
    (by rw [localFamily_deg_split, localFamily_deg_split]; decide)
    (by rw [localFamily_deg_split, localFamily_deg_split]; decide)
    (by rw [localFamily_deg_split, localFamily_deg_split]; decide)
    (localFamily_diff_one _ _ N)
  exact gradedHomotopyEquivalent_of_localFamily hD S.split (S.colour_eq hD)
    (Equiv.sumEmpty _ (Fin 0)) (fun c => (S.positive_iff c).symm) heq

end BigonStraightening

/-- **Invariance under the antiparallel second move.**  If the square at the bigon contracts to the
bigon pulled straight, two uncoloured diagrams that differ by the move have complexes that are
homotopy equivalent keeping the degrees. -/
theorem SecondAntiMatch.gradedHomotopyEquivalent {D D' : DrawnDiagram} (m : SecondAntiMatch D D')
    (hD : ∀ x, D.colour x = 1) (hD' : ∀ x, D'.colour x = 1) {N : ℕ}
    (h : m.bigon.straightening.HasContraction hD' N) : GradedHomotopyEquivalent N ℤ D D' := by
  obtain ⟨M⟩ := m.exists_codeMatch
  exact (M.gradedHomotopyEquivalent_of_one hD (m.bigon.straightening.colour_eq hD') N).trans
    (BigonStraightening.gradedHomotopyEquivalent h).symm

end DrawnDiagram

/-- Diagrams whose codes differ by an antiparallel second move are homotopy equivalent keeping the
degrees, given the contractions of the squares at the bigons. -/
theorem gradedHomotopyEquivalent_of_secondAnti (N : ℕ)
    (hcon : ∀ (D : DrawnDiagram) (A B : Fin D.numCrossings) (l : Bool)
      (h : D.IsAntiBigon A B l) (hD : ∀ x, D.colour x = 1), h.straightening.HasContraction hD N)
    {D D' : DrawnDiagram} {P P' : PD} {o : P.Orientation} {o' : P'.Orientation}
    {firstPositive : Bool} (hD : ∀ e, D.colour e = 1) (hD' : ∀ e, D'.colour e = 1)
    (hP : D.IsCodedBy P o) (hP' : D'.IsCodedBy P' o')
    (hm : PD.IsOrientedMove (.inr (.inl (false, firstPositive))) ⟨P, o⟩ ⟨P', o'⟩) :
    DrawnDiagram.GradedHomotopyEquivalent N ℤ D D' := by
  obtain ⟨m⟩ := DrawnDiagram.IsCodedBy.exists_secondAntiMatch (X := ⟨P, o⟩) (Y := ⟨P', o'⟩)
    hP hP' hm.1
  exact m.gradedHomotopyEquivalent hD hD' (hcon _ _ _ _ m.bigon hD')

end GlFoam
