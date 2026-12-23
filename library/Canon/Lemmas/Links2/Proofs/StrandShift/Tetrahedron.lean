import Canon.Bridge.Proofs.TuraevViro.StateSum
import Canon.Lemmas.Links2.Proofs.QuantumGroup.SixJ
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.TetrahedralNet
import Canon.TuraevViro.Coefficient

/-!
# The closed trihedral and tetrahedral networks and their coefficients

In an algebra with a strand shift the proofs close a tetrahedral network of Jones–Wenzl idempotents
to an element `Canon.StrandShift.netClosure`. For admissible colours it is the tetrahedral
coefficient `TuraevViro.tet` times the unit. In the same way the closed trihedral network, the theta
graph, is the trihedral coefficient `TuraevViro.theta` times the unit.
-/

namespace Published2.Links.StrandShift

variable {K : Type*} [Field K] {δ : K} {A : Type*} [Ring A] [Algebra K A]

/-- The closed trihedral network of Jones–Wenzl idempotents, the theta graph with the colours `a`,
`b`, `c` on its edges, has the trihedral coefficient as its value. This holds in every algebra with
a strand shift whose loop value is `-[2]` at `q = t ^ 2`, if the three colours are admissible at a
level `r` below which no quantum integer vanishes. -/
theorem thetaClosure_eq_theta (S : Canon.StrandShift δ A) {t : Kˣ}
    (hδ : δ = -QuantumGroup.qInt (t ^ 2) 2) {r : ℕ}
    (hq : ∀ d : ℕ, 0 < d → d < r → QuantumGroup.qInt (t ^ 2) d ≠ 0) {a b c : ℕ}
    (h : TuraevViro.Admissible r a b c) :
    S.arcCap c * (S.mergeOf (t ^ 2) a b c * S.forkOf (t ^ 2) a b c) * S.arcCup c =
      TuraevViro.theta t a b c • 1 := by
  have hr : 2 ≤ r := by have := h.1; omega
  have hq' (d : ℕ) : QuantumGroup.qInt (t ^ 2) d = Canon.qInt (t ^ 2) d :=
    TuraevViro.qInt_natCast_eq_other _ d
  rw [← Published2.Links.QuantumGroup.thetaCoefficient_eq]
  exact S.thetaClosure_eq_thetaCoefficient (hδ.trans (congrArg _ (hq' 2)))
    (fun d h0 h => hq' d ▸ hq d h0 h) hr ((TuraevViro.admissible_iff_other hr ..).1 h)

/-- The closed tetrahedral network with the edges `i`, `j`, `k`, `l`, `m`, `n` has the official
tetrahedral coefficient as its value. This holds in every algebra with a strand shift whose loop
value is `-[2]` at `q = t ^ 2`, if the four triples of colours at the vertices are admissible at a
level `r` below which no quantum integer vanishes. -/
theorem netClosure_eq_tet (S : Canon.StrandShift δ A) {t : Kˣ}
    (hδ : δ = -QuantumGroup.qInt (t ^ 2) 2) {r : ℕ}
    (hq : ∀ d : ℕ, 0 < d → d < r → QuantumGroup.qInt (t ^ 2) d ≠ 0) {i j k l m n : ℕ}
    (h₁ : TuraevViro.Admissible r i j k) (h₂ : TuraevViro.Admissible r j l n)
    (h₃ : TuraevViro.Admissible r i m n) (h₄ : TuraevViro.Admissible r k l m) :
    S.netClosure (t ^ 2) i j k l m n = TuraevViro.tet t i j k l m n • 1 := by
  have hr : 2 ≤ r := by have := h₁.1; omega
  have hq' (d : ℕ) : QuantumGroup.qInt (t ^ 2) d = Canon.qInt (t ^ 2) d :=
    TuraevViro.qInt_natCast_eq_other _ d
  rw [TuraevViro.tet_eq_other]
  refine S.netClosure_eq_tetrahedralCoefficient (hδ.trans (congrArg _ (hq' 2)))
    (fun d h0 h => hq' d ▸ hq d h0 h) hr ⟨?_, ?_, ?_, ?_⟩
  · exact (TuraevViro.admissible_iff_other hr ..).1 h₁
  · exact (TuraevViro.admissible_iff_other hr ..).1 h₂
  · exact (TuraevViro.admissible_iff_other hr ..).1 h₃
  · exact (TuraevViro.admissible_iff_other hr ..).1 h₄

end Published2.Links.StrandShift
