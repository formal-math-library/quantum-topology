/-
Reduction of a move on the dart wiring of a tangle diagram to the local wiring of the crossings
of the move, in frame coordinates.
-/
import Canon.Lemmas.KhovanovRozansky.Moves.FrameWiring
import Canon.Lemmas.KhovanovRozansky.Moves.LocalInner
import Canon.Lemmas.KhovanovRozansky.Moves.MultiContract
import Canon.Lemmas.KhovanovRozansky.Moves.Shift

/-!
# Reduction of a move to the local wiring of its crossings

An equivalence of the complex of the local wiring of some crossings of an oriented tangle
diagram, over an interface, with the complex of another list of codes on the same local darts
gives an equivalence of the complexes of the two wirings of the diagram
(`KhovanovRozansky.complexEquiv_dartComplex_of_frame`).  When the other list consists of the arcs
through the crossings, the second wiring is the dart wiring with these crossings pulled straight
(`KhovanovRozansky.complexEquiv_dartComplex_erased_of_frame`).

The locality of the complexes of wirings and the calculus of wirings are hypotheses here
(`KhovanovRozansky.WiringLocality`, `KhovanovRozansky.WiringCalculus`).
-/

open MatrixFactorization

namespace KhovanovRozansky

variable {a b : ℕ} {n : ℕ}

section

variable (H : WiringLocality n) (C : WiringCalculus n) (D : TangleB.RawPD a b) (o : D.Orientation)
  {k : ℕ} {cs : Fin k → D.Crossing} (hcs : Function.Injective cs)
  {es : List ((Fin k × ZMod 4) × (Fin k × ZMod 4))}
  (hes : ∀ p ∈ es, o.out (frameDart D o cs p.1) = true ∧
    D.edge (frameDart D o cs p.1) = frameDart D o cs p.2)
  (hnd : (es.map Prod.fst).Nodup)
  (ε : Fin a ⊕ Fin b → Bool) (hε : ∀ p, o.out (Sum.inr p) = ε p)
  {μ : Type} (jμ : μ → Fin k × ZMod 4) (hjμ : Function.Injective jμ)
  (hμ : ∀ x, (∀ p ∈ es, x ≠ p.1 ∧ x ≠ p.2) → x ∈ Set.range jμ)
  (w₁ : MvPolynomial μ ℚ)
  (hw₁ : (wiringPiece n (frameCodes (fun i => Raw.isPositive D o (cs i)) es)).1 =
    MvPolynomial.rename jμ w₁)

include H C hcs hes hnd hε hjμ hμ hw₁

/-- **Reduction of a move to the local wiring.**  Let `es` be edges of an oriented tangle
diagram between darts of the crossings `cs`, and let the interface `jμ` contain every dart of
these crossings at which no edge of `es` starts or ends.  If the complex of the local wiring of
`cs` and `es`, over the interface, is equivalent up to `s` shifts to the complex of another list
`l'` of codes on the same local darts, then the complex of the dart wiring of the diagram is
equivalent up to `s` shifts to the complex of the wiring in which the local wiring is replaced
by `l'`. -/
theorem complexEquiv_dartComplex_of_frame (l' : List (PieceCode (Fin k × ZMod 4))) (s : ℕ)
    (hl' : (wiringPiece n l').1 = MvPolynomial.rename jμ w₁)
    (hloc : ComplexEquiv
      (wiringComplex n (frameCodes (fun i => Raw.isPositive D o (cs i)) es) jμ w₁)
      (shiftIter s (wiringComplex n l' jμ w₁))) :
    ComplexEquiv (Raw.dartComplex n D o ε)
      (shiftIter s (wiringComplex n
        (l'.map (PieceCode.map (frameDart D o cs)) ++ frameRest D o cs es)
        (Sum.inr : Fin a ⊕ Fin b → D.Dart) (boundaryPotential n ε))) := by
  have hperm := perm_dartCodes_frameCodes D o hcs hes hnd
  have hw : (wiringPiece n ((frameCodes (fun i => Raw.isPositive D o (cs i)) es).map
      (PieceCode.map (frameDart D o cs)) ++ frameRest D o cs es)).1
      = MvPolynomial.rename (Sum.inr : Fin a ⊕ Fin b → D.Dart) (boundaryPotential n ε) := by
    rw [← wiringPiece_fst_of_perm hperm]
    exact wiringPiece_dartCodes_fst D o ε hε
  have key := H.inner (frameDart D o cs) (frameDart_injective D o hcs) jμ hjμ
    (frameCodes (fun i => Raw.isPositive D o (cs i)) es) l' (frameRest D o cs es)
    (Sum.inr : Fin a ⊕ Fin b → D.Dart) Sum.inr_injective
    (fun p hp d hd v hv => hμ v (forall_vars_frameRest D o hes p hp d hd v hv))
    (fun x v hv => by simp [frameDart] at hv) w₁ (boundaryPotential n ε) s hw₁ hl' hw hloc
  exact (C.perm hperm _ _).trans key

/-- **Reduction of pulling crossings straight to the local wiring.**  If the complex of the local
wiring of the crossings `cs` and the edges `es`, over the interface, is equivalent up to `s`
shifts to the complex of the arcs through the crossings and along the edges, then the complex of
the dart wiring of the diagram is equivalent up to `s` shifts to the complex of the dart wiring
with the crossings `cs` pulled straight. -/
theorem complexEquiv_dartComplex_erased_of_frame {l : List D.Crossing}
    (hl : ∀ c, c ∈ l ↔ ∃ i, cs i = c) (s : ℕ)
    (hloc : ComplexEquiv
      (wiringComplex n (frameCodes (fun i => Raw.isPositive D o (cs i)) es) jμ w₁)
      (shiftIter s (wiringComplex n (frameCodesErased es) jμ w₁))) :
    ComplexEquiv (Raw.dartComplex n D o ε)
      (shiftIter s (wiringComplex n (Raw.dartCodesErased D o l)
        (Sum.inr : Fin a ⊕ Fin b → D.Dart) (boundaryPotential n ε))) := by
  have key := complexEquiv_dartComplex_of_frame H C D o hcs hes hnd ε hε jμ hjμ hμ w₁ hw₁
    (frameCodesErased es) s ((wiringPiece_frameCodesErased_fst n _ es).trans hw₁) hloc
  exact key.trans
    ((C.perm (perm_dartCodesErased_frame D o hcs hes hnd hl).symm _ _).shiftIter s)

end

end KhovanovRozansky
