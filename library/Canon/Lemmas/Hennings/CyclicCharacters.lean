/-
The characters of the group of order three in its ribbon category.
-/
import Canon.Lemmas.Hennings.Examples
import Canon.Lemmas.Hopf.CharRep
import Canon.Lemmas.Hopf.CyclicCharacterPairing
import Canon.Lemmas.Hopf.FDRepDrinfeld
import Canon.Hopf.FDRep.RibbonTwist

/-!
# The characters of the group of order three in its ribbon category

Let `ζ` be a root of `X² + X + 1` in a field `K` in which `3` is invertible.  The group algebra
of `ℤ/3`, with generator `g`, the R-matrix `⅓ ∑ ζ^(-a b) g^a ⊗ g^b` and its Drinfeld element
`v = ⅓ ((1 + 2 ζ²) + (2 + ζ) (g + g²))` for ribbon element, is a ribbon Hopf algebra
(`Hennings.isRibbonElement_cyclic`) whose balancing element is `1`.

* `Hopf.FDRep.trace_ofChar`: in the one-dimensional representation of a character `χ`, the
  trace of the action of `a` is `χ a`.
* `Hennings.ribbonTrace_cyclic`: the trace of the ribbon category of the finite-dimensional
  representations is the trace of linear maps.
* `Hennings.powerCharacter_cyclicRibbon`, `Hennings.powerCharacter_inverse_cyclicRibbon`: the
  values of the character `g ↦ ζ^j` on `v` and on `v⁻¹`.
* `Hennings.injective_ofChar_powerCharacter`: the representations of the three characters
  `g ↦ ζ^j`, `j = 0, 1, 2`, are different.
-/

open CategoryTheory MonoidalCategory TensorProduct

universe u v

namespace Hopf.FDRep

variable {k : Type u} {A : Type v} [Field k] [Ring A] [Algebra k A]

/-- In the one-dimensional representation of a character `χ`, the trace of the action of `a`
is `χ a`. -/
theorem trace_ofChar (χ : A →ₐ[k] k) (a : A) : LinearMap.trace k k ((ofChar χ).ρ a) = χ a :=
  (Algebra.trace_apply k (χ a)).symm.trans (Algebra.trace_self_apply (χ a))

end Hopf.FDRep

namespace Hennings

variable {K : Type u} [Field K] [Invertible (3 : K)] {ζ : K}

/-- In the ribbon category of the finite-dimensional representations of the group algebra of
`ℤ/3`, with the braiding of the R-matrix `⅓ ∑ ζ^(-a b) g^a ⊗ g^b` and the twist of its Drinfeld
element, the trace of an endomorphism is its trace as a linear map: the balancing element
is `1`. -/
theorem ribbonTrace_cyclic (hζ : ζ ^ 2 + ζ + 1 = 0)
    (M : Hopf.FDRep K (MonoidAlgebra K (Multiplicative (ZMod 3)))) (f : M ⟶ M) :
    letI := Hopf.FDRep.ribbonBraiding (isRibbonElement_cyclic hζ)
    TensorCat.ribbonTrace (Hopf.FDRep.ribbonTwist (isRibbonElement_cyclic hζ)).1 f =
      LinearMap.trace K M.V f.1 •
        𝟙 (𝟙_ (Hopf.FDRep K (MonoidAlgebra K (Multiplicative (ZMod 3))))) := by
  let := Hopf.FDRep.ribbonBraiding (isRibbonElement_cyclic hζ)
  have h := Hopf.FDRep.ribbonTrace_eq_quantumTrace_of_braiding
    (∑ j, cyclicLeft K ζ j ⊗ₜ[K] cyclicRight K j) M rfl
    (Hopf.FDRep.ribbonTwist (isRibbonElement_cyclic hζ)).1 (Ring.inverse (cyclicRibbon K ζ))
    rfl f
  have hb := balancingElement_cyclic hζ
  rw [Hopf.balancingElement] at hb
  rw [h, hb, Hopf.quantumTraceB, map_one]
  rfl

/-- The character `g ↦ ζ^j` takes the value `⅓ ((1 + 2 ζ) + (2 + ζ²) (ζ^j + ζ^(2 j)))` on the
inverse of the ribbon element. -/
theorem powerCharacter_inverse_cyclicRibbon (hζ : ζ ^ 2 + ζ + 1 = 0) (hζ3 : ζ ^ 3 = 1) (j : ℕ) :
    Hopf.CyclicThree.powerCharacter K hζ3 j (Ring.inverse (cyclicRibbon K ζ)) =
      ⅟3 * ((1 + 2 * ζ) + (2 + ζ ^ 2) * (ζ ^ j + (ζ ^ j) ^ 2)) := by
  rw [inverse_cyclicRibbon hζ]
  simp only [map_smul, map_add, map_pow, map_one, Hopf.CyclicThree.powerCharacter_gen,
    smul_eq_mul, mul_one]

/-- The character `g ↦ ζ^j` takes the value `⅓ ((1 + 2 ζ²) + (2 + ζ) (ζ^j + ζ^(2 j)))` on the
ribbon element. -/
theorem powerCharacter_cyclicRibbon (hζ3 : ζ ^ 3 = 1) (j : ℕ) :
    Hopf.CyclicThree.powerCharacter K hζ3 j (cyclicRibbon K ζ) =
      ⅟3 * ((1 + 2 * ζ ^ 2) + (2 + ζ) * (ζ ^ j + (ζ ^ j) ^ 2)) := by
  rw [cyclicRibbon]
  simp only [map_smul, map_add, map_pow, map_one, Hopf.CyclicThree.powerCharacter_gen,
    smul_eq_mul, mul_one]

/-- The one-dimensional representations of the three characters `g ↦ ζ^j`, `j = 0, 1, 2`, of
the group algebra of `ℤ/3` are different. -/
theorem injective_ofChar_powerCharacter (hζ : ζ ^ 2 + ζ + 1 = 0) (hζ3 : ζ ^ 3 = 1) :
    Function.Injective fun j : Fin 3 =>
      Hopf.FDRep.ofChar (Hopf.CyclicThree.powerCharacter K hζ3 j) := by
  have h3 : (3 : K) ≠ 0 := Invertible.ne_zero 3
  have key : ∀ a b : ℕ, a < 3 → b < 3 → ζ ^ a = ζ ^ b → a = b := by
    intro a b ha hb h
    interval_cases a <;> interval_cases b <;>
      first
      | rfl
      | exact absurd (by linear_combination hζ + (ζ + 2) * h) h3
      | exact absurd (by linear_combination hζ - (ζ + 2) * h) h3
      | exact absurd (by linear_combination (ζ ^ 2 - ζ + 1) * hζ + (ζ ^ 2 + 2) * h) h3
      | exact absurd (by linear_combination (ζ ^ 2 - ζ + 1) * hζ - (ζ ^ 2 + 2) * h) h3
      | exact absurd (by linear_combination (3 - 2 * ζ) * hζ - (2 * ζ + 1) * h) h3
      | exact absurd (by linear_combination (3 - 2 * ζ) * hζ + (2 * ζ + 1) * h) h3
  intro i j h
  have h' := Hopf.FDRep.nonempty_iso_ofChar_iff.1 ⟨eqToIso h⟩
  have h'' := congrArg (fun χ : MonoidAlgebra K (Multiplicative (ZMod 3)) →ₐ[K] K =>
    χ (Hopf.CyclicThree.gen K)) h'
  simp only [Hopf.CyclicThree.powerCharacter_gen] at h''
  exact Fin.ext (key i j i.2 j.2 h'')

end Hennings
