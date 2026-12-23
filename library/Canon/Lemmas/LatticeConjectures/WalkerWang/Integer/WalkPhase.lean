import Canon.Lemmas.LatticeConjectures.WalkerWang.Integer.LoopPhase
import Canon.Lemmas.LatticeConjectures.WalkerWang.Integer.SelfLinking
import Canon.Lemmas.LatticeConjectures.WalkerWang.Integer.StepPhase

/-!
# The phase of the steps of a plaquette

The chords of a curve pair the string with the flows and with the string itself. By the linking
of the curve with itself the product of all the phases of the steps is the integer phase of the
plaquette.

## Main results

* `LatticeConjectures.PointedLift.ofMul_walkPhase_eq_phase`: this equality.
-/

namespace LatticeConjectures.PointedLift

open CombinatorialMapB PhaseForm Function

universe u

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {B : T.Braiding}
  {A : Type*} [AddCommGroup A] (K : PointedLift B A)
  {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*} [DecidableEq V] [Fintype E]
  [DecidableEq E] {Γ : CombinatorialMapB D V E F} {P : Type*} [Fintype P] [DecidableEq P]
  (L : PlaquetteCurves Γ P) (b : {dir : E → D // Γ.IsBranching dir}) (r : V → D)

/-- **The phase of the steps of a plaquette**: on balanced lifted labels the product of the
phases of the steps along the curve of `p` is the integer phase of the string at `p`. -/
theorem ofMul_walkPhase_eq_phase (hr : ∀ v, Γ.vert (r v) = v) (p : P) (s : A) (lam : E → A)
    {ℓ : D → A}
    (hz : ∀ d, edgeFlow Γ b.1 lam d + edgeFlow Γ b.1 lam (Γ.rot d) +
      edgeFlow Γ b.1 lam (Γ.rot (Γ.rot d)) = 0)
    (hℓ : ∀ d, flow Γ b.1 d (ℓ d) = edgeFlow Γ b.1 lam d) :
    Additive.ofMul (K.walkPhase Γ b.1 s (L.loopSteps b p) ℓ) =
      phase K.bichar (fun q => edgeChain Γ b.1 (L.flux q))
        (fun q => ribbonRow Γ r b.1 (L.flux q)) (fun q => topRow Γ r b.1 (L.flux q))
        (Pi.single p s) lam := by
  rw [K.ofMul_walkPhase_loopSteps L b r s hr p hz hℓ, Finset.sum_add_distrib,
    ← L.sum_chords_eq_phase K r b.1 b.2 p s lam (L.selfCrossing r b.1 p)
      (∑ k ∈ Finset.range (minimalPeriod L.next (L.start p)),
        L.passSign b p (L.next^[k] (L.start p))) ?_, Finset.sum_smul]
  · congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp only [sheetPairing]
      split_ifs <;> simp
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp only [PlaquetteCurves.passSign]
      split_ifs <;> simp
  · rw [eq_neg_iff_add_eq_zero]
    refine Eq.trans ?_ (L.sum_selfCrossing b r hr p)
    rw [Finset.sum_add_distrib]
    congr 2
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp

end LatticeConjectures.PointedLift
