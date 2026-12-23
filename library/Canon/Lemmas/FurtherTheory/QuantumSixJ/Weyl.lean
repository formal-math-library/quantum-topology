/-
The pairing and the 6j-symbol of vectors with legs of modules `V_n`.
-/
import Canon.Lemmas.FurtherTheory.QuantumSixJ.Legs

/-!
# The pairing and the 6j-symbol for modules `V_n`

Both are products of an explicit factor and one entry of each vector.

## Main definitions

* `FurtherTheory.QuantumSixJ.corner`: the entry of a vector.

## Main results

* `FurtherTheory.QuantumSixJ.multiplicityPairing_weyl`
* `FurtherTheory.QuantumSixJ.normalisedSixJ_weyl`
-/

open CategoryTheory MonoidalCategory QuantumGroup QuantumSl2 QuantumSl2.WeightModuleB TensorCat

noncomputable section

universe u

namespace FurtherTheory.QuantumSixJ

variable {k : Type u} [Field k] {s : kˣ} (hq : ∀ n : ℕ, n ≠ 0 → QuantumGroup.qInt (s ^ 2) n ≠ 0)
  (h : ∀ n, IsFundamentalSummand (s ^ 2) (vermaQuotient (s ^ 2) n))

/-- The sign of a leg: `-1` for a forward leg of odd colour. -/
def legSign (x : ℕ × Bool) : k := if x.2 then (-1) ^ x.1 else 1

/-- The extreme entry of the cap of a leg is its sign. -/
theorem capTab_legCap (x : ℕ × Bool) :
    capTab (q := s ^ 2) (n := x.1) (legCap h x).hom 0 x.1 = legSign x := by
  obtain ⟨n, _ | _⟩ := x
  · exact capTab_legCap_false h n
  · exact capTab_legCap_true h n

/-- The extreme entry of a vector. -/
def corner {x y z : ℕ × Bool} (f : multiplicitySpace (colour h) x y z) (i : ℕ) : k :=
  slice (q := s ^ 2) (a := x.1) (b := y.1) (m := z.1) (hat h f).hom i z.1

include hq

/-- **The theta graph.** -/
theorem multiplicityPairing_weyl {x y z : ℕ × Bool} (f : multiplicitySpace (colour h) x y z)
    (g : multiplicitySpace (colour h) (negLeg z) (negLeg y) (negLeg x)) {xy yz xz : ℕ}
    (hx : xy + xz = x.1) (hy : xy + yz = y.1) (hz : yz + xz = z.1) :
    multiplicityPairing k (FundamentalCat.twist s) (colour h) f g =
      (-1) ^ (xy + z.1) * (((s ^ 2) ^ (-(x.1 : ℤ) - y.1 - z.1 - 2 * (xy * yz)) : kˣ) : k) *
        (fac (s ^ 2) xz * fac (s ^ 2) (xy + yz + xz + 1) * (ifac (s ^ 2) z.1 * ifac (s ^ 2) x.1)) *
          (legSign x * legSign y * legSign z * corner h f xy *
            corner h (x := negLeg z) (y := negLeg y) (z := negLeg x) g yz) := by
  rw [multiplicityPairing_eq, ← capTab_legCap h x, ← capTab_legCap h y, ← capTab_legCap h z]
  exact theta_eq hq (legCap h x).hom (legCap h y).hom (legCap h z).hom (hat h f).hom
    (hat h (x := negLeg z) (y := negLeg y) (z := negLeg x) g).hom hx hy hz

/-- **The tetrahedral graph.** -/
theorem normalisedSixJ_weyl {a b c d e f : ℕ × Bool}
    (f₀ : multiplicitySpace (colour h) a b c) (f₁ : multiplicitySpace (colour h) (negLeg c) d e)
    (f₂ : multiplicitySpace (colour h) (negLeg e) f (negLeg a))
    (f₃ : multiplicitySpace (colour h) (negLeg f) (negLeg d) (negLeg b))
    {ab ac bc cd ce de ea ef fa bd bf df : ℕ} (ha : ab + ac = a.1) (hb : ab + bc = b.1)
    (hc : bc + ac = c.1) (hc' : cd + ce = c.1) (hd : cd + de = d.1) (he : de + ce = e.1)
    (he' : ef + ea = e.1) (hf : ef + fa = f.1) (ha' : fa + ea = a.1) (hf' : df + bf = f.1)
    (hd' : df + bd = d.1) (hb' : bd + bf = b.1) :
    normalisedSixJ k (FundamentalCat.twist s) (colour h) f₀ f₁ f₂ f₃ =
      (-1) ^ (ab + cd + c.1 + e.1 + f.1) * (((s ^ 2) ^ (-(a.1 : ℤ) - b.1 - c.1 - d.1 - e.1 - f.1 -
        2 * (ab * bc) - cd * ef - de * fa + bd * (bf - df)) : kˣ) : k) *
        (fac (s ^ 2) ac * fac (s ^ 2) ef * fac (s ^ 2) ea * fac (s ^ 2) ab * fac (s ^ 2) ce *
          fac (s ^ 2) bf * fac (s ^ 2) cd * fac (s ^ 2) df * (ifac (s ^ 2) c.1 * ifac (s ^ 2) a.1 *
            ifac (s ^ 2) e.1 * ifac (s ^ 2) f.1)) * strandSum (s ^ 2) ab ce de ea ef fa bd *
        (legSign a * legSign b * legSign c * legSign d * legSign e * legSign f *
          (corner h f₀ ab * corner h (x := negLeg c) f₁ cd *
            corner h (x := negLeg e) (z := negLeg a) f₂ ef *
              corner h (x := negLeg f) (y := negLeg d) (z := negLeg b) f₃ df)) := by
  rw [normalisedSixJ_eq, ← capTab_legCap h a, ← capTab_legCap h b, ← capTab_legCap h c,
    ← capTab_legCap h d, ← capTab_legCap h e, ← capTab_legCap h f]
  exact tetra_eq hq (legCap h a).hom (legCap h b).hom (legCap h c).hom (legCap h d).hom
    (legCap h e).hom (legCap h f).hom (hat h f₀).hom (hat h (x := negLeg c) f₁).hom
    (hat h (x := negLeg e) (z := negLeg a) f₂).hom
    (hat h (x := negLeg f) (y := negLeg d) (z := negLeg b) f₃).hom ha hb hc hc' hd he he' hf ha'
    hf' hd' hb'

end FurtherTheory.QuantumSixJ
