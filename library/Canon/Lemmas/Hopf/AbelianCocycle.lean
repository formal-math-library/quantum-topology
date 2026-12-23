/-
The hexagon equations of a 3-cocycle with a braiding on a commutative monoid: twists and examples.
-/
import Canon.Lemmas.Hopf.FunAlg

/-!
# Hexagon equations on a commutative monoid

Let `M` be a commutative monoid and `U` a commutative group. For a function `ω : M → M → M → U`
(an associator) and a function `r : M → M → U` (a braiding) the two hexagon equations are

* `r(ab, c) = ω(c, a, b) r(a, c) ω(a, c, b)⁻¹ r(b, c) ω(a, b, c)`,
* `r(a, bc) = ω(b, c, a)⁻¹ r(a, c) ω(b, a, c) r(a, b) ω(a, b, c)⁻¹`.

They are the values of the two laws `(Δ ⊗ id)(R) = Φ₃₁₂ R₁₃ Φ₁₃₂⁻¹ R₂₃ Φ` and
`(id ⊗ Δ)(R) = Φ₂₃₁⁻¹ R₁₃ Φ₂₁₃ R₁₂ Φ⁻¹` of a universal R-matrix on the algebra of functions on
`M`. This file shows that they are preserved by a twist with a 2-cochain `j`, which replaces
`ω(a, b, c)` by `j(b, c)⁻¹ j(a, bc)⁻¹ ω(a, b, c) j(ab, c) j(a, b)` and `r(a, b)` by
`j(b, a)⁻¹ r(a, b) j(a, b)` (`Hopf.FunAlg.hexagon_fst_twist`, `Hopf.FunAlg.hexagon_snd_twist`),
and treats two examples: the twist of the trivial pair on the cyclic group of order three by
the cochain `Hopf.FunAlg.cochainThree t`, and the pair on the group of order two with
`ω(-1, -1, -1) = -1` and `r(-1, -1) = i`, where `i² = -1`.
-/

namespace Hopf

namespace FunAlg

universe u v w

section Twist

/-- The identity behind `hexagon_fst_twist`, in an additive commutative group. -/
theorem hexagon_fst_twist_aux {A : Type w} [AddCommGroup A] {M : Type v} [CommMonoid M]
    {ω ω' : M → M → M → A} {r r' j : M → M → A}
    (hω : ∀ a b c, ω' a b c = -j b c + -j a (b * c) + ω a b c + j (a * b) c + j a b)
    (hr : ∀ a b, r' a b = -j b a + r a b + j a b)
    (h : ∀ a b c, r (a * b) c = ω c a b + r a c + -ω a c b + r b c + ω a b c) (a b c : M) :
    r' (a * b) c = ω' c a b + r' a c + -ω' a c b + r' b c + ω' a b c := by
  simp only [hω, hr, h a b c, mul_comm c a, mul_comm c b]
  abel

/-- The identity behind `hexagon_snd_twist`, in an additive commutative group. -/
theorem hexagon_snd_twist_aux {A : Type w} [AddCommGroup A] {M : Type v} [CommMonoid M]
    {ω ω' : M → M → M → A} {r r' j : M → M → A}
    (hω : ∀ a b c, ω' a b c = -j b c + -j a (b * c) + ω a b c + j (a * b) c + j a b)
    (hr : ∀ a b, r' a b = -j b a + r a b + j a b)
    (h : ∀ a b c, r a (b * c) = -ω b c a + r a c + ω b a c + r a b + -ω a b c) (a b c : M) :
    r' a (b * c) = -ω' b c a + r' a c + ω' b a c + r' a b + -ω' a b c := by
  simp only [hω, hr, h a b c, mul_comm c a, mul_comm b a]
  abel

variable {U : Type w} [CommGroup U] {M : Type v} [CommMonoid M]

/-- The first hexagon equation is preserved by a twist: if `r(ab, c) = ω(c, a, b) r(a, c)
ω(a, c, b)⁻¹ r(b, c) ω(a, b, c)`, the same holds for
`ω'(a, b, c) = j(b, c)⁻¹ j(a, bc)⁻¹ ω(a, b, c) j(ab, c) j(a, b)` and
`r'(a, b) = j(b, a)⁻¹ r(a, b) j(a, b)`. -/
theorem hexagon_fst_twist {ω ω' : M → M → M → U} {r r' j : M → M → U}
    (hω : ∀ a b c, ω' a b c = (j b c)⁻¹ * (j a (b * c))⁻¹ * ω a b c * j (a * b) c * j a b)
    (hr : ∀ a b, r' a b = (j b a)⁻¹ * r a b * j a b)
    (h : ∀ a b c, r (a * b) c = ω c a b * r a c * (ω a c b)⁻¹ * r b c * ω a b c) (a b c : M) :
    r' (a * b) c = ω' c a b * r' a c * (ω' a c b)⁻¹ * r' b c * ω' a b c :=
  hexagon_fst_twist_aux (A := Additive U) hω hr h a b c

/-- The second hexagon equation is preserved by a twist: if `r(a, bc) = ω(b, c, a)⁻¹ r(a, c)
ω(b, a, c) r(a, b) ω(a, b, c)⁻¹`, the same holds for
`ω'(a, b, c) = j(b, c)⁻¹ j(a, bc)⁻¹ ω(a, b, c) j(ab, c) j(a, b)` and
`r'(a, b) = j(b, a)⁻¹ r(a, b) j(a, b)`. -/
theorem hexagon_snd_twist {ω ω' : M → M → M → U} {r r' j : M → M → U}
    (hω : ∀ a b c, ω' a b c = (j b c)⁻¹ * (j a (b * c))⁻¹ * ω a b c * j (a * b) c * j a b)
    (hr : ∀ a b, r' a b = (j b a)⁻¹ * r a b * j a b)
    (h : ∀ a b c, r a (b * c) = (ω b c a)⁻¹ * r a c * ω b a c * r a b * (ω a b c)⁻¹) (a b c : M) :
    r' a (b * c) = (ω' b c a)⁻¹ * r' a c * ω' b a c * r' a b * (ω' a b c)⁻¹ :=
  hexagon_snd_twist_aux (A := Additive U) hω hr h a b c

end Twist

section Three

variable {k : Type u} [CommRing k]

/-- The 3-cocycle on the cyclic group of order three obtained from the trivial one by the
twist with `cochainThree t`: `ω(a, b, c) = j(b, c)⁻¹ j(a, bc)⁻¹ j(ab, c) j(a, b)` for
`j = cochainThree t`. -/
def cocycleThree (t : kˣ) (a b c : Multiplicative (ZMod 3)) : kˣ :=
  (cochainThree t b c)⁻¹ * (cochainThree t a (b * c))⁻¹ * 1 * cochainThree t (a * b) c *
    cochainThree t a b

/-- The braiding on the cyclic group of order three obtained from the trivial one by the twist
with `cochainThree t`: `r(a, b) = j(b, a)⁻¹ j(a, b)` for `j = cochainThree t`. -/
def braidThree (t : kˣ) (a b : Multiplicative (ZMod 3)) : kˣ :=
  (cochainThree t b a)⁻¹ * 1 * cochainThree t a b

/-- `cocycleThree t` is a 3-cocycle. -/
theorem cocycleThree_cocycle (t : kˣ) (a b c d : Multiplicative (ZMod 3)) :
    cocycleThree t a b (c * d) * cocycleThree t (a * b) c d =
      cocycleThree t b c d * cocycleThree t a (b * c) d * cocycleThree t a b c :=
  cocycle_twist (ω := fun _ _ _ => 1) (j := cochainThree t) (fun _ _ _ _ => by simp)
    (fun _ _ _ => rfl) a b c d

/-- `cocycleThree t` is normalised. -/
theorem cocycleThree_normalised (t : kˣ) (a c : Multiplicative (ZMod 3)) :
    cocycleThree t a 1 c = 1 :=
  normalised_twist (ω := fun _ _ _ => 1) (j := cochainThree t) (fun _ _ => rfl)
    (cochainThree_one_left t) (cochainThree_one_right t) (fun _ _ _ => rfl) a c

/-- The first hexagon equation for `cocycleThree t` and `braidThree t`. -/
theorem braidThree_hexagon_fst (t : kˣ) (a b c : Multiplicative (ZMod 3)) :
    braidThree t (a * b) c = cocycleThree t c a b * braidThree t a c *
      (cocycleThree t a c b)⁻¹ * braidThree t b c * cocycleThree t a b c :=
  hexagon_fst_twist (ω := fun _ _ _ => 1) (r := fun _ _ => 1) (j := cochainThree t)
    (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => by simp) a b c

/-- The second hexagon equation for `cocycleThree t` and `braidThree t`. -/
theorem braidThree_hexagon_snd (t : kˣ) (a b c : Multiplicative (ZMod 3)) :
    braidThree t a (b * c) = (cocycleThree t b c a)⁻¹ * braidThree t a c *
      cocycleThree t b a c * braidThree t a b * (cocycleThree t a b c)⁻¹ :=
  hexagon_snd_twist (ω := fun _ _ _ => 1) (r := fun _ _ => 1) (j := cochainThree t)
    (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => by simp) a b c

/-- The value of `cocycleThree t` at the generator taken three times is `t⁻¹`: the cocycle is
not trivial unless `t = 1`. -/
theorem cocycleThree_ofAdd_one (t : kˣ) :
    cocycleThree t (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) =
      t⁻¹ := by
  have h1 : (Multiplicative.ofAdd 1 : Multiplicative (ZMod 3)) ≠ Multiplicative.ofAdd 2 := by
    decide
  have h2 : (Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1 : Multiplicative (ZMod 3)) =
      Multiplicative.ofAdd 2 := by decide
  simp [cocycleThree, cochainThree, h1, h2]

/-- The value of `braidThree t` at the generator and its square is `t`. -/
theorem braidThree_ofAdd_one_two (t : kˣ) :
    braidThree t (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 2) = t := by
  have h1 : (Multiplicative.ofAdd 2 : Multiplicative (ZMod 3)) ≠ Multiplicative.ofAdd 1 := by
    decide
  simp [braidThree, cochainThree, h1]

end Three

section Sign

variable {k : Type u} [CommRing k]

/-- The function on pairs of elements of the group `ℤˣ` of order two with value `i` at
`(-1, -1)` and `1` elsewhere. -/
def signBraid (i : kˣ) (a b : ℤˣ) : kˣ :=
  if a = -1 ∧ b = -1 then i else 1

/-- The first hexagon equation for `signCocycle` and `signBraid i`, where `i² = -1`. -/
theorem signBraid_hexagon_fst {i : kˣ} (hi : i * i = -1) (a b c : ℤˣ) :
    signBraid i (a * b) c = signCocycle k c a b * signBraid i a c *
      (signCocycle k a c b)⁻¹ * signBraid i b c * signCocycle k a b c := by
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    rcases Int.units_eq_one_or c with rfl | rfl <;> simp [signBraid, signCocycle, hi]

/-- The second hexagon equation for `signCocycle` and `signBraid i`, where `i² = -1`. -/
theorem signBraid_hexagon_snd {i : kˣ} (hi : i * i = -1) (a b c : ℤˣ) :
    signBraid i a (b * c) = (signCocycle k b c a)⁻¹ * signBraid i a c *
      signCocycle k b a c * signBraid i a b * (signCocycle k a b c)⁻¹ := by
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    rcases Int.units_eq_one_or c with rfl | rfl <;> simp [signBraid, signCocycle, hi]

/-- Conversely, if `signCocycle` and a function `r` satisfy the first hexagon equation, then
`r(-1, -1)² = -1`: over a ring without a square root of `-1` there is no such `r`. -/
theorem sq_eq_neg_one_of_hexagon_fst {r : ℤˣ → ℤˣ → kˣ}
    (h : ∀ a b c, r (a * b) c = signCocycle k c a b * r a c * (signCocycle k a c b)⁻¹ * r b c *
      signCocycle k a b c) : r (-1) (-1) * r (-1) (-1) = -1 := by
  have h1 := h 1 1 (-1)
  have h2 := h (-1) (-1) (-1)
  simp [signCocycle] at h1 h2
  rw [h1] at h2
  have h3 := congrArg Neg.neg h2
  rw [neg_neg] at h3
  exact h3.symm

end Sign

end FunAlg

end Hopf
