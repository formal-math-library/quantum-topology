import Canon.Lemmas.FurtherProofs.EmergentFermions.Bosonic.Slant

/-!
# The Majorana layer of a family

The Majorana layer of a normalised family does not depend on the twist, and it is the coboundary of
the slant product of the fermion layer with a triangle of the twist.  The stack with the coboundary
of the slant product makes both vanish.
-/

open StatementNotions Supercocycle Supersimplex

namespace FurtherProofs.EmergentFermions.Family

variable {V : Type} {Φ : Family V}

namespace IsNormal

/-- The Majorana layer does not depend on the twist. -/
theorem majorana_eq (h : Φ.IsNormal) (a : ZMod 2) (x y z : V) :
    Φ.majorana a x y z = Φ.majorana 0 x y z := by
  have h1 (a b c : ZMod 2) (x y z u : V) : Φ.majorana (a + b + c) y z u + Φ.majorana c x z u +
      Φ.majorana b x y u + Φ.majorana a x y z = 0 := by
    have h1 := (Φ.val (.tetrahedron a b c) ![x, y, z, u]).majorana_coboundary 0 1 2 3
    simp only [Family.majorana_eq, Pairing.twist_tetrahedron] at h1
    exact h1
  have h2 (x y z u : V) : Φ.majorana 1 y z u + Φ.majorana 0 y z u =
      Φ.majorana 1 x y z + Φ.majorana 0 x y z := by
    have h3 : (2 : ZMod 2) = 0 := rfl
    have h4 := h1 1 0 0 x y z u
    have h5 := h1 0 0 0 x y z u
    simp only [add_zero] at h4 h5
    linear_combination h4 + h5 - (Φ.majorana 0 x z u + Φ.majorana 0 x y u + Φ.majorana 1 x y z +
      Φ.majorana 0 x y z) * h3
  have h3 (a : ZMod 2) : Φ.majorana a x x x = 0 := by
    have h4 : ![x, x, x] = fun _ => x := by
      funext i
      fin_cases i <;> rfl
    rw [Family.majorana, h4, h.val_const]
    rfl
  have h4 : Φ.majorana 1 x y z = Φ.majorana 0 x y z := by
    refine CharTwo.add_eq_zero.1 ?_
    rw [← h2 x y z x, ← h2 y z x x, ← h2 z x x x, h3, h3, add_zero]
  have h5 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases h5 a with rfl | rfl
  exacts [rfl, h4]

theorem majorana_self (h : Φ.IsNormal) (a : ZMod 2) (x y : V) :
    Φ.majorana a x x y = 0 ∧ Φ.majorana a x y y = 0 := by
  have h1 := (h.isNormalised (.triangle 0) ![x, y, y]).majorana 0 1
  simp only [Family.majorana_eq, Pairing.twist_self] at h1
  rw [h.majorana_eq, h.majorana_eq a]
  exact h1

theorem fermion_self (h : Φ.IsNormal) (a : ZMod 2) (x y z : V) :
    Φ.fermion 0 0 a x x y z = 0 ∧ Φ.fermion 0 a a x y y z = 0 ∧ Φ.fermion a a 0 x y z z = 0 := by
  have h1 := (h.isNormalised (.triangle a) ![x, y, z]).fermion 0 1 2
  simp only [Family.fermion_eq, Pairing.twist_self, Pairing.twist_triangle] at h1
  exact h1

theorem slantOne_self (h : Φ.IsNormal) (a : ZMod 2) (x : V) : Φ.slantOne a x x = 0 := by
  simp only [slantOne, shuffleTwoOne, fermion_over, Pairing.twist_self, Pairing.twist_triangle,
    h.fermion_self, sub_self, add_zero]

theorem slantOne_zero (h : Φ.IsNormal) (x y : V) : Φ.slantOne 0 x y = 0 := by
  simp only [slantOne, shuffleTwoOne, fermion_over, Pairing.twist_self, Pairing.twist_triangle,
    h.fermion_self, sub_self, add_zero]

theorem shuffleOneTwo_over (h : Φ.IsNormal) {ι : Type} (γ : Pairing ι) (i j : ι) (x y z : V) :
    shuffleOneTwo (Φ.over γ).fermion i j x y z = 0 := by
  simp only [shuffleOneTwo, fermion_over, Pairing.twist_self, h.fermion_self, sub_self, add_zero]

end IsNormal

theorem deltaThree_fermion {ι : Type} (x : Supersimplex ι) (a b c d e : ι) :
    deltaThree x.fermion a b c d e =
      fermionCoboundary (twist x.parity) x.majorana a b c d e := by
  rw [← x.coboundary_fermion]
  simp only [deltaThree, CharTwo.sub_eq_add]

theorem twist_over {ι : Type} (γ : Pairing ι) (a b c : ι × V) :
    twist (Φ.over γ).parity a b c = twist γ.val a.1 b.1 c.1 := by
  rw [over, Φ.parity_eq]
  rfl

/-- The slant product bounds the Majorana layer. -/
theorem IsNormal.twist_slantOne (h : Φ.IsNormal) (x y z : V) :
    twist (Φ.slantOne 1) x y z = Φ.majorana 0 x y z := by
  have h1 := shuffle_deltaThree (Φ.over (.triangle 1)).fermion 0 1 2 x y z
  simp only [deltaThree_fermion, fermionCoboundary, majorana_over, twist_over, Pairing.twist_self,
    Pairing.twist_triangle, h.majorana_self, shuffleTwoOne_over, h.shuffleOneTwo_over, mul_zero,
    add_zero, one_mul, sub_self, zero_add, CharTwo.sub_eq_add] at h1
  exact h1.symm

variable (Φ) in
/-- The family with trivial Majorana layer. -/
noncomputable def killMajorana : Family V := Φ.stackBoundary (Φ.slantOne 1)

theorem IsNormal.majorana_killMajorana (h : Φ.IsNormal) (a : ZMod 2) (x y z : V) :
    Φ.killMajorana.majorana a x y z = 0 := by
  refine Eq.trans ?_ (CharTwo.add_self_eq_zero (Φ.majorana 0 x y z))
  exact congrArg₂ (· + ·) (h.majorana_eq a x y z) (h.twist_slantOne x y z)

theorem IsNormal.fermion_killMajorana (h : Φ.IsNormal) (a b c : ZMod 2) (x y z u : V) :
    Φ.killMajorana.fermion a b c x y z u = Φ.fermion a b c x y z u +
      (a + Φ.majorana 0 x y z) * Φ.slantOne 1 z u +
        (Φ.majorana 0 x z u * Φ.majorana 0 x y z + Φ.majorana 0 x y u * Φ.majorana 0 y z u) := by
  let X := Φ.val (.tetrahedron a b c) ![x, y, z, u]
  let s := Φ.slantOne 1
  change X.fermion 0 1 2 3 + (twist X.parity 0 1 2 + twist s x y z) * s z u +
    (twist s x z u * X.majorana 0 1 2 + twist s x y u * X.majorana 1 2 3) = _
  have h1 : X.majorana 0 1 2 = Φ.majorana 0 x y z :=
    (Family.majorana_eq _ _ _).trans (h.majorana_eq _ _ _ _)
  have h2 : X.majorana 1 2 3 = Φ.majorana 0 y z u :=
    (Family.majorana_eq _ _ _).trans (h.majorana_eq _ _ _ _)
  have h3 : twist X.parity 0 1 2 = a := by
    rw [Φ.parity_eq, (Pairing.twist_tetrahedron a b c).1]
  rw [h.twist_slantOne, h.twist_slantOne, h.twist_slantOne, h1, h2, h3]
  rfl

theorem IsNormal.killMajorana (h : Φ.IsNormal) : Φ.killMajorana.IsNormal where
  isNormalised γ v := (h.isNormalised γ v).stack (.boundary (h.isNormalised γ v).parity fun a =>
    h.slantOne_self 1 (v a)) rfl
  val_const γ x := by
    change stack (Φ.val γ fun _ => x) (boundary (Φ.val γ fun _ => x).parity fun _ _ =>
      Φ.slantOne 1 x x) rfl = _
    rw [h.slantOne_self]
    exact (stack_boundary_zero _).trans (h.val_const γ x)

/-- The slant product of the new fermion layer vanishes. -/
theorem IsNormal.slantOne_killMajorana (h : Φ.IsNormal) (a : ZMod 2) (x y : V) :
    Φ.killMajorana.slantOne a x y = 0 := by
  have h0 (Ψ : Family V) : Ψ.slantOne 1 x y = Ψ.fermion 1 1 0 x x x y - Ψ.fermion 0 1 1 x x y y +
      Ψ.fermion 0 0 1 x y y y := by
    simp only [slantOne, shuffleTwoOne, fermion_over, Pairing.twist_self, Pairing.twist_triangle]
  have h1 : Φ.killMajorana.slantOne 1 x y = Φ.slantOne 1 x y + Φ.slantOne 1 x y := by
    simp only [h0 Φ.killMajorana, h.fermion_killMajorana, h.majorana_self, h.slantOne_self]
    linear_combination -h0 Φ
  have h5 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases h5 a with rfl | rfl
  exacts [h.killMajorana.slantOne_zero x y, h1.trans (CharTwo.add_self_eq_zero _)]

end FurtherProofs.EmergentFermions.Family
