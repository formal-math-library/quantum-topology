/-
The theta graph and the tetrahedral graph of modules `V_n` of quantum `sl₂`.
-/
import Canon.Lemmas.FurtherTheory.QuantumSixJ.Corner

/-!
# The theta graph and the tetrahedral graph of modules `V_n`

For any caps and any vectors the values of the two graphs are explicit: signs, a power of `q`,
quantum factorials, the extreme entries of caps and vectors and, for the tetrahedron, Racah's sum.

## Main definitions

* `FurtherTheory.QuantumSixJ.strandSum`: Racah's sum over a field.

## Main results

* `FurtherTheory.QuantumSixJ.theta_eq`
* `FurtherTheory.QuantumSixJ.tetra_eq`
-/

open CategoryTheory MonoidalCategory QuantumGroup QuantumSl2 QuantumSl2.WeightModuleB Finset

universe u

namespace FurtherTheory.QuantumSixJ

variable {k : Type u} [Field k] {q : kˣ} {a b m d e n : ℕ}

/-- The sum of Racah over a field, in the numbers of strands at the nodes of a tetrahedron. -/
def strandSum (q : kˣ) (ab ce de ea ef fa bd : ℕ) : k :=
  ∑ i ∈ range (ea + 1), (-1) ^ i * (fac q (ce + fa + 1 + bd + de - i) *
    (ifac q i * ifac q (ef - de + i) * ifac q (ea - i) * ifac q (ab - i) *
      ifac q (bd - i) * ifac q (de - i) * ifac q (fa - ab + i)))

/-- **The theta graph of modules `V_n`.** -/
theorem theta_eq (hq : ∀ n : ℕ, n ≠ 0 → qInt q n ≠ 0) {x y z : ℕ}
    (cX : vermaQuotient q x ⊗ vermaQuotient q x ⟶ 𝟙_ (WeightModuleB q))
    (cY : vermaQuotient q y ⊗ vermaQuotient q y ⟶ 𝟙_ (WeightModuleB q))
    (cZ : vermaQuotient q z ⊗ vermaQuotient q z ⟶ 𝟙_ (WeightModuleB q))
    (f : 𝟙_ (WeightModuleB q) ⟶ vermaQuotient q x ⊗ (vermaQuotient q y ⊗ vermaQuotient q z))
    (g : 𝟙_ (WeightModuleB q) ⟶ vermaQuotient q z ⊗ (vermaQuotient q y ⊗ vermaQuotient q x))
    {xy yz xz : ℕ} (hx : xy + xz = x) (hy : xy + yz = y) (hz : yz + xz = z) :
    (closeUp cX cY f (bend cZ g)).1 () () =
      (-1) ^ (xy + z) * ((q ^ (-(x : ℤ) - y - z - 2 * (xy * yz)) : kˣ) : k) *
        (fac q xz * fac q (xy + yz + xz + 1) * (ifac q z * ifac q x)) *
          (capTab cX 0 x * capTab cY 0 y * capTab cZ 0 z * slice f xy z * slice g yz x) := by
  rw [closeUp_eq hq cX cY f _ hx hy hz, tab_bend cZ g (by omega) le_rfl, pow_add,
    show -(x : ℤ) - y - z - 2 * (xy * yz) = (-x - y - 2 * (xy * yz)) + -z by ring, val_zpow_add]
  ring

/-- **The tetrahedral graph of modules `V_n`.** -/
theorem tetra_eq (hq : ∀ n : ℕ, n ≠ 0 → qInt q n ≠ 0)
    (cA : vermaQuotient q a ⊗ vermaQuotient q a ⟶ 𝟙_ (WeightModuleB q))
    (cB : vermaQuotient q b ⊗ vermaQuotient q b ⟶ 𝟙_ (WeightModuleB q))
    (cM : vermaQuotient q m ⊗ vermaQuotient q m ⟶ 𝟙_ (WeightModuleB q))
    (cD : vermaQuotient q d ⊗ vermaQuotient q d ⟶ 𝟙_ (WeightModuleB q))
    (cE : vermaQuotient q e ⊗ vermaQuotient q e ⟶ 𝟙_ (WeightModuleB q))
    (cN : vermaQuotient q n ⊗ vermaQuotient q n ⟶ 𝟙_ (WeightModuleB q))
    (f₀ : 𝟙_ (WeightModuleB q) ⟶ vermaQuotient q a ⊗ (vermaQuotient q b ⊗ vermaQuotient q m))
    (f₁ : 𝟙_ (WeightModuleB q) ⟶ vermaQuotient q m ⊗ (vermaQuotient q d ⊗ vermaQuotient q e))
    (f₂ : 𝟙_ (WeightModuleB q) ⟶ vermaQuotient q e ⊗ (vermaQuotient q n ⊗ vermaQuotient q a))
    (f₃ : 𝟙_ (WeightModuleB q) ⟶ vermaQuotient q n ⊗ (vermaQuotient q d ⊗ vermaQuotient q b))
    {ab ac bc cd ce de ea ef fa bd bf df : ℕ} (ha : ab + ac = a) (hb : ab + bc = b)
    (hm : bc + ac = m) (hm' : cd + ce = m) (hd : cd + de = d) (he : de + ce = e) (he' : ef + ea = e)
    (hn : ef + fa = n) (ha' : fa + ea = a) (hn' : df + bf = n) (hd' : df + bd = d)
    (hb' : bd + bf = b) :
    (closeUp cA cB f₀ (triangle cD (bend cM f₁) (bend cE f₂) (bend cN f₃))).1 () () =
      (-1) ^ (ab + cd + m + e + n) * ((q ^ (-(a : ℤ) - b - m - d - e - n - 2 * (ab * bc) - cd * ef -
        de * fa + bd * (bf - df)) : kˣ) : k) *
        (fac q ac * fac q ef * fac q ea * fac q ab * fac q ce * fac q bf * fac q cd * fac q df *
          (ifac q m * ifac q a * ifac q e * ifac q n)) * strandSum q ab ce de ea ef fa bd *
        (capTab cA 0 a * capTab cB 0 b * capTab cM 0 m * capTab cD 0 d * capTab cE 0 e *
          capTab cN 0 n * (slice f₀ ab m * slice f₁ cd e * slice f₂ ef a * slice f₃ df b)) := by
  rw [closeUp_eq hq cA cB f₀ _ ha hb hm, triangle_eq hq cD _ _ _ hm' hd he he' hn ha' hn' hd' hb'
    (by omega : ef + ab = bf + de) (by omega), sum_eq_racah hq (by omega : ef + ea = ce + de)
    (by omega : ef + ab = bf + de) (by omega : fa + bd = ab + cd) (by omega : fa + de = ab + df),
    ← strandSum, tab_bend cM f₁ (by omega) le_rfl,
    tab_bend cE f₂ (by omega) le_rfl, tab_bend cN f₃ (by omega) le_rfl]
  have e1 := fac_mul_ifac hq (show (0 : ℤ) ≤ ab + bc + ac + 1 by omega)
  have e2 := fac_mul_ifac hq (show (0 : ℤ) ≤ e + fa + 1 by omega)
  have e3 : ((q ^ (-(a : ℤ) - b - m - d - e - n - 2 * (ab * bc) - cd * ef - de * fa +
      bd * (bf - df)) : kˣ) : k) = ((q ^ (-(a : ℤ) - b - 2 * (ab * bc)) : kˣ) : k) *
      ((q ^ (-(d : ℤ) - cd * ef - de * fa + bd * (bf - df)) : kˣ) : k) *
      ((q ^ (-(m : ℤ)) : kˣ) : k) * ((q ^ (-(e : ℤ)) : kˣ) : k) * ((q ^ (-(n : ℤ)) : kˣ) : k) := by
    simp only [← val_zpow_add]
    congr 2
    ring
  rw [show (ce : ℤ) + fa + 1 + bd = ab + bc + ac + 1 by omega,
    show (ce : ℤ) + fa + 1 + de = e + fa + 1 by omega, e3]
  calc
    _ = (fac q (ab + bc + ac + 1) * ifac q (ab + bc + ac + 1)) *
        (fac q (e + fa + 1) * ifac q (e + fa + 1)) * ((-1) ^ (ab + cd + m + e + n) *
        (((q ^ (-(a : ℤ) - b - 2 * (ab * bc)) : kˣ) : k) *
      ((q ^ (-(d : ℤ) - cd * ef - de * fa + bd * (bf - df)) : kˣ) : k) *
      ((q ^ (-(m : ℤ)) : kˣ) : k) * ((q ^ (-(e : ℤ)) : kˣ) : k) * ((q ^ (-(n : ℤ)) : kˣ) : k)) *
        (fac q ac * fac q ef * fac q ea * fac q ab * fac q ce * fac q bf * fac q cd * fac q df *
          (ifac q m * ifac q a * ifac q e * ifac q n)) * strandSum q ab ce de ea ef fa bd *
        (capTab cA 0 a * capTab cB 0 b * capTab cM 0 m * capTab cD 0 d * capTab cE 0 e *
          capTab cN 0 n * (slice f₀ ab m * slice f₁ cd e * slice f₂ ef a * slice f₃ df b))) := by
      ring
    _ = _ := by rw [e1, e2]; ring

end FurtherTheory.QuantumSixJ
