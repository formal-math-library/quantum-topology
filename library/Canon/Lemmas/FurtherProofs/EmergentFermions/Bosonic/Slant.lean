import Canon.Lemmas.FurtherProofs.EmergentFermions.Bosonic.Normal
import Canon.Lemmas.FurtherProofs.EmergentFermions.Bosonic.Shuffle

/-!
# Slant products of families of supercohomology cocycles
-/

open StatementNotions Supercocycle Supersimplex

namespace FurtherProofs.EmergentFermions

namespace Pairing

variable {ι : Type} (γ : Pairing ι)

theorem twist_self (i j : ι) : twist γ.val i i j = 0 ∧ twist γ.val i j i = 0 ∧
    twist γ.val i j j = 0 :=
  have h := twist_symm γ.self γ.symm i j
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm⟩

theorem twist_triangle (a : ZMod 2) : twist (triangle a).val 0 1 2 = a := by
  revert a
  decide

theorem twist_tetrahedron (a b c : ZMod 2) : twist (tetrahedron a b c).val 0 1 2 = a ∧
    twist (tetrahedron a b c).val 0 1 3 = b ∧ twist (tetrahedron a b c).val 0 2 3 = c ∧
    twist (tetrahedron a b c).val 1 2 3 = a + b + c := by
  revert a b c
  decide

end Pairing

namespace Family

variable {V ι : Type} (Φ : Family V)

/-- The cocycle of the family on a product of vertices with the set `V`. -/
def over (γ : Pairing ι) : Supersimplex (ι × V) := Φ.val (γ.comp Prod.fst) Prod.snd

/-- The phases of the cocycle on a product. -/
def phaseOver (γ : Pairing ι) (a b c d e : ι × V) : Additive ℂˣ :=
  .ofMul ((Φ.over γ).phase a b c d e)

/-- The value of the fermion layer on the product of an edge and a triangle with a given twist. -/
def slantOne (a : ZMod 2) (x y : V) : ZMod 2 :=
  shuffleTwoOne (Φ.over (.triangle a)).fermion 0 1 2 x y

variable {Φ}

theorem majorana_over (γ : Pairing ι) (a b c : ι × V) : (Φ.over γ).majorana a b c =
    Φ.majorana (twist γ.val a.1 b.1 c.1) a.2 b.2 c.2 := majorana_eq a b c

theorem fermion_over (γ : Pairing ι) (a b c d : ι × V) : (Φ.over γ).fermion a b c d =
    Φ.fermion (twist γ.val a.1 b.1 c.1) (twist γ.val a.1 b.1 d.1) (twist γ.val a.1 c.1 d.1)
      a.2 b.2 c.2 d.2 := fermion_eq a b c d

theorem phaseOver_eq (γ : Pairing ι) (a b c d e : ι × V) : Φ.phaseOver γ a b c d e =
    Φ.phase (edges (twist γ.val) a.1 b.1 c.1 d.1 e.1) a.2 b.2 c.2 d.2 e.2 := phase_eq a b c d e

theorem shuffleTwoOne_over (γ : Pairing ι) (i j k : ι) (x y : V) :
    shuffleTwoOne (Φ.over γ).fermion i j k x y = Φ.slantOne (twist γ.val i j k) x y := by
  simp only [slantOne, shuffleTwoOne, fermion_over, Pairing.twist_self, Pairing.twist_triangle]

end Family

end FurtherProofs.EmergentFermions
