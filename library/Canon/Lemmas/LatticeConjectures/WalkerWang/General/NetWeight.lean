/-
The weight of a root between the rings of its edges.
-/
import Canon.Lemmas.LatticeConjectures.Modular.SheetValue
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetTrace

/-!
# The weight of a root

Between rings on its three edges the open vertex of a root is, up to `D⁴`, a sum over chains on
its three corners in the two sheets.  Each term has the chord weights of the two matched words of
the root, the couplings of the junctions across the corners, the dimension of the outer gap
squared over the square roots of the dimensions of the six rim gaps, and a twist at each ring:
conjugate for the root, plain for the legs.

## Main definitions

* `LatticeConjectures.Modular.CornerChains`: chains on the corners of a root.
* `LatticeConjectures.Modular.netWeight`: the weight.
-/

open CategoryTheory MonoidalCategory FusionTheory CombinatorialMapB

universe u w

namespace LatticeConjectures.Modular

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- The product of the couplings of two chains on the two sides of a word. -/
noncomputable def couplingProduct {α : Type w} [DecidableEq α] {pt : α → M × Bool} (ρ : α → α)
    (u : Junction T → Junction T → ℂ) (l : List α) {l' : List α} {g h g' h' : M}
    (cb : Chain T pt l g h) (ct : Chain T pt l' g' h') : ℂ :=
  (l.map fun x =>
    match junctionAt cb x, junctionAt ct (ρ x) with
    | some a, some c => u a c
    | _, _ => 0).prod

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} (L : PlaquetteCurves Γ P) (act : P → Bool) (dir : E → D) (lab : P → M)
  (r : D) (out : Bool) (σ : ∀ e, NetRingIndex L act dir T lab e)

/-- The chains on one corner of a root in the two sheets, between gaps `g` and `h`, dual in the
bottom sheet. -/
abbrev CornerPair (i : Fin 3) (g h : M) : Type u :=
  Chain T (pointLabel L lab) (cornerSheet L act r out i false) (T.dual g) (T.dual h) ×
    Chain T (pointLabel L lab) (cornerSheet L act r out i true) g h

/-- The chains on the three corners of a root between the rings of its edges. -/
abbrev CornerChains : Type u :=
  CornerPair (T := T) L act lab r out 0 (σ (Γ.edge r)).1 (σ (Γ.edge (Γ.firstLeg dir r))).1 ×
    CornerPair (T := T) L act lab r out 1 (σ (Γ.edge (Γ.firstLeg dir r))).2.1
        (σ (Γ.edge (Γ.secondLeg dir r))).1 ×
      CornerPair (T := T) L act lab r out 2 (σ (Γ.edge (Γ.secondLeg dir r))).2.1
        (σ (Γ.edge r)).2.1

/-- The chain round the root in the bottom sheet. -/
noncomputable def bottomWordChain (χ : CornerChains L act dir lab r out σ) :
    Chain T (pointLabel L lab) (vertexWord L act dir r out false) (T.dual (σ (Γ.edge r)).2.1)
      (T.dual (σ (Γ.edge r)).2.1) :=
  sheetChain (pointLabel_joinPoint (L := L) lab) (σ (Γ.edge r)).2.2.1 χ.1.1
    (σ (Γ.edge (Γ.firstLeg dir r))).2.2.1 χ.2.1.1 (σ (Γ.edge (Γ.secondLeg dir r))).2.2.1 χ.2.2.1

/-- The chain round the root in the top sheet. -/
noncomputable def topWordChain (χ : CornerChains L act dir lab r out σ) :
    Chain T (pointLabel L lab) (vertexWord L act dir r out true) (σ (Γ.edge r)).2.1
      (σ (Γ.edge r)).2.1 :=
  sheetChain (pointLabel_joinPoint (L := L) lab) (σ (Γ.edge r)).2.2.2 χ.1.2
    (σ (Γ.edge (Γ.firstLeg dir r))).2.2.2 χ.2.1.2 (σ (Γ.edge (Γ.secondLeg dir r))).2.2.2 χ.2.2.2

/-- The square of the dimension of the outer gap of a root over the roots of those of the six rim
gaps. -/
noncomputable def rimFactor : ℝ :=
  let sR := σ (Γ.edge r)
  let sA := σ (Γ.edge (Γ.firstLeg dir r))
  let sB := σ (Γ.edge (Γ.secondLeg dir r))
  T.qdim sR.2.1 ^ 2 / √(T.qdim sR.1 * T.qdim sR.2.1 *
    (T.qdim sA.1 * T.qdim sA.2.1) * (T.qdim sB.1 * T.qdim sB.2.1))

/-- The twists of the rims at a root. -/
noncomputable def rimPhase (B : T.Braiding) : ℂ :=
  star (T.topologicalSpin B (σ (Γ.edge r)).1) *
    (T.topologicalSpin B (σ (Γ.edge (Γ.firstLeg dir r))).1 *
      T.topologicalSpin B (σ (Γ.edge (Γ.secondLeg dir r))).1)

open Classical in
/-- **The weight of a root.** The sum over chains on its corners of chord weights, couplings, the
rim factor and the twists. -/
noncomputable def netWeight (B : T.Braiding) (u : Junction T → Junction T → ℂ) : ℂ :=
  (rimFactor L act dir lab r σ : ℂ) * rimPhase L act dir lab r σ B *
    ∑ χ : CornerChains L act dir lab r out σ,
      (if Matched (vertexChord L out) (bottomWordChain L act dir lab r out σ χ) ∧
          Matched (vertexChord L out) (topWordChain L act dir lab r out σ χ)
        then (chordWeight (vertexChord L out) (bottomWordChain L act dir lab r out σ χ) : ℂ) *
          (chordWeight (vertexChord L out) (topWordChain L act dir lab r out σ χ) : ℂ)
        else 0) *
      (couplingProduct joinPoint u (cornerSheet L act r out 0 false) χ.1.1 χ.1.2 *
        couplingProduct joinPoint u (cornerSheet L act r out 1 false) χ.2.1.1 χ.2.1.2 *
        couplingProduct joinPoint u (cornerSheet L act r out 2 false) χ.2.2.1 χ.2.2.2)

end LatticeConjectures.Modular
