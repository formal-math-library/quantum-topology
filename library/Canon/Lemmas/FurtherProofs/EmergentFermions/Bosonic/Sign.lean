import Canon.Lemmas.FurtherProofs.EmergentFermions.Bosonic.Fermion
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The slant products of the phases of a family

If the Majorana layer of a normalised family is trivial and its fermion layer does not depend on the
twist, the fermion layer is the coboundary of an invariant cochain.
-/

open StatementNotions Supercocycle Supersimplex

namespace FurtherProofs.EmergentFermions

/-- The sign of an element of `ℤ/2`. -/
noncomputable def signHom : ZMod 2 →+ Additive ℂˣ :=
  AddMonoidHom.mk' (fun z => .ofMul ((-1) ^ z.val)) fun a b => by
    rw [← ofMul_mul, ← pow_add, ZMod.val_add, ← pow_eq_pow_mod _ (neg_one_sq (R := ℂˣ))]

theorem signHom_injective : Function.Injective signHom := by
  refine (injective_iff_map_eq_zero signHom).2 fun a ha => ?_
  have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases h a with rfl | rfl
  · rfl
  · have h1 : (-1 : ℂˣ) = 1 := (pow_one _).symm.trans (congrArg Additive.toMul ha)
    exact absurd (congrArg Units.val h1) (by norm_num)

/-- An element of order two is a sign. -/
theorem exists_signHom_eq {u : Additive ℂˣ} (h : u + u = 0) : ∃ a, signHom a = u := by
  have h1 : (u.toMul : ℂ) * u.toMul = 1 := congrArg Units.val h
  rcases mul_self_eq_one_iff.1 h1 with h2 | h2
  · exact ⟨0, (Units.ext h2.symm : (1 : ℂˣ) = u.toMul)⟩
  · exact ⟨1, (Units.ext ((congrArg Units.val (pow_one (-1 : ℂˣ))).trans h2.symm) :
      ((-1) ^ 1 : ℂˣ) = u.toMul)⟩

/-- There are square roots in the units of the complex numbers, with `1` as that of `1`. -/
theorem exists_half : ∃ r : Additive ℂˣ → Additive ℂˣ, r 0 = 0 ∧ ∀ u, r u + r u = u := by
  classical
  have h (u : Additive ℂˣ) : ∃ v, v + v = u := by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (u.toMul : ℂ) (n := 2) two_pos
    have h0 : z ≠ 0 := fun h0 => u.toMul.ne_zero (by rw [← hz, h0, zero_pow two_ne_zero])
    exact ⟨.ofMul (Units.mk0 z h0), (Units.ext ((sq z).symm.trans hz) :
      Units.mk0 z h0 * Units.mk0 z h0 = u.toMul)⟩
  choose r hr using h
  refine ⟨fun u => if u = 0 then 0 else r u, if_pos rfl, fun u => ?_⟩
  dsimp only
  split_ifs with h
  exacts [by rw [h, add_zero], hr u]

namespace Family

variable {V : Type} (Φ : Family V)

/-- The value of the phases on the product of two triangles, the first with a given twist. -/
def slantTwo (a : ZMod 2) (x y z : V) : Additive ℂˣ :=
  shuffleTwoTwo (Φ.phaseOver (.triangle a)) 0 1 2 x y z

/-- The value of the phases on the product of an edge and a tetrahedron with given twists. -/
def slantThree (a b c : ZMod 2) (x y : V) : Additive ℂˣ :=
  shuffleThreeOne (Φ.phaseOver (.tetrahedron a b c)) 0 1 2 3 x y

/-- The Majorana layer of the family is trivial, and its fermion layer does not depend on the
twist. -/
structure IsStraight : Prop extends IsNormal Φ where
  /-- The Majorana layer is trivial. -/
  majorana_zero (a : ZMod 2) (x y z : V) : Φ.majorana a x y z = 0
  /-- The fermion layer does not depend on the twist. -/
  fermion_zero (a b c : ZMod 2) (x y z u : V) : Φ.fermion a b c x y z u = Φ.fermion 0 0 0 x y z u

variable {Φ}

theorem shuffleTwoTwo_over {ι : Type} (γ : Pairing ι) (i j k : ι) (x y z : V) :
    shuffleTwoTwo (Φ.phaseOver γ) i j k x y z = Φ.slantTwo (twist γ.val i j k) x y z := by
  simp only [slantTwo, shuffleTwoTwo, phaseOver_eq, edges, Pairing.twist_self,
    Pairing.twist_triangle]

theorem shuffleThreeOne_over {ι : Type} (γ : Pairing ι) (i j k l : ι) (x y : V) :
    shuffleThreeOne (Φ.phaseOver γ) i j k l x y =
      Φ.slantThree (twist γ.val i j k) (twist γ.val i j l) (twist γ.val i k l) x y := by
  simp only [slantThree, shuffleThreeOne, phaseOver_eq, edges, Pairing.twist_self,
    Pairing.twist_tetrahedron]

theorem IsNormal.phase_self (h : Φ.IsNormal) (a b c : ZMod 2) (x y z u : V) :
    Φ.phase ![0, 0, 0, a, b, c] x x y z u = 0 ∧ Φ.phase ![0, a, b, a, b, c] x y y z u = 0 ∧
      Φ.phase ![a, a, b, 0, c, c] x y z z u = 0 ∧ Φ.phase ![a, b, b, c, c, 0] x y z u u = 0 := by
  have h1 := (h.isNormalised (.tetrahedron a b c) ![x, y, z, u]).phase 0 1 2 3
  simp only [← ofMul_eq_zero, Family.phase_eq, edges, Pairing.twist_self,
    Pairing.twist_tetrahedron] at h1
  exact h1

theorem IsNormal.shuffleOneThree_over (h : Φ.IsNormal) {ι : Type} (γ : Pairing ι) (i j : ι)
    (x y z u : V) : shuffleOneThree (Φ.phaseOver γ) i j x y z u = 0 := by
  simp only [shuffleOneThree, phaseOver_eq, edges, Pairing.twist_self, h.phase_self, sub_self,
    add_zero]

theorem IsNormal.slantTwo_zero (h : Φ.IsNormal) (x y z : V) : Φ.slantTwo 0 x y z = 0 := by
  simp only [slantTwo, shuffleTwoTwo, phaseOver_eq, edges, Pairing.twist_self,
    Pairing.twist_triangle, h.phase_self, sub_self, add_zero]

/-- The coboundary of the phases. -/
theorem IsStraight.deltaFour_phaseOver (h : Φ.IsStraight) {ι : Type} (γ : Pairing ι)
    (a b c d e g : ι × V) :
    let n := Φ.fermion 0 0 0
    deltaFour (Φ.phaseOver γ) a b c d e g = signHom (twist γ.val a.1 b.1 c.1 * n c.2 d.2 e.2 g.2 +
      (n a.2 d.2 e.2 g.2 * n a.2 b.2 c.2 d.2 + n a.2 b.2 e.2 g.2 * n b.2 c.2 d.2 e.2 +
        n a.2 b.2 c.2 g.2 * n c.2 d.2 e.2 g.2)) := by
  intro n
  have h1 : deltaFour (Φ.phaseOver γ) a b c d e g = .ofMul (phaseCoboundary
      (twist (Φ.over γ).parity) (Φ.over γ).fermion (fermionCoboundary (twist (Φ.over γ).parity)
        (Φ.over γ).majorana) a b c d e g) := by
    rw [← (Φ.over γ).coboundary_phase]
    simp only [deltaFour, phaseOver, ofMul_mul, ofMul_div]
  have h2 : fermionCoboundary (twist (Φ.over γ).parity) (Φ.over γ).majorana = 0 := by
    funext a b c d e
    rw [fermionCoboundary, majorana_over, majorana_over, h.majorana_zero, h.majorana_zero, mul_zero]
    rfl
  have h3 (p q r s : ι × V) : (Φ.over γ).fermion p q r s = n p.2 q.2 r.2 s.2 := by
    rw [fermion_over, h.fermion_zero]
  rw [h1, h2]
  simp only [phaseCoboundary, cupTwo, cupOneSelf, h3, twist_over, Pi.zero_apply, mul_zero, add_zero,
    ZMod.val_zero, pow_zero, mul_one, div_one]
  rfl

/-- The slant product with a triangle bounds the sign of the fermion layer. -/
theorem IsStraight.deltaTwo_slantTwo (h : Φ.IsStraight) (x y z u : V) :
    deltaTwo (Φ.slantTwo 1) x y z u = signHom (Φ.fermion 0 0 0 x y z u) := by
  have h1 := shuffleTwoThree_deltaFour (Φ.phaseOver (.triangle 1)) 0 1 2 x y z u
  simp only [h.deltaFour_phaseOver, Pairing.twist_self, Pairing.twist_triangle, h.fermion_self,
    h.shuffleOneThree_over, shuffleTwoTwo_over, mul_zero, zero_mul, add_zero, one_mul,
    map_zero, sub_zero, zero_add] at h1
  exact h1.symm

/-- The slant product with a tetrahedron bounds twice that with a triangle. -/
theorem IsStraight.add_slantTwo (h : Φ.IsStraight) (x y z : V) :
    Φ.slantTwo 1 x y z + Φ.slantTwo 1 x y z =
      Φ.slantThree 0 1 0 y z - Φ.slantThree 0 1 0 x z + Φ.slantThree 0 1 0 x y := by
  have h1 := shuffleThreeTwo_deltaFour (Φ.phaseOver (.tetrahedron 0 1 0)) 0 1 2 3 x y z
  simp only [h.deltaFour_phaseOver, Pairing.twist_self, Pairing.twist_tetrahedron, h.fermion_self,
    shuffleThreeOne_over, shuffleTwoTwo_over, mul_zero, add_zero, map_zero, sub_zero, zero_add,
    h.slantTwo_zero] at h1
  exact sub_eq_zero.1 h1.symm

end Family

end FurtherProofs.EmergentFermions
