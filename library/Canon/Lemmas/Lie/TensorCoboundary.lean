import Canon.Lemmas.Lie.TensorCabling
import Canon.Lemmas.LinearAlgebra.DyadicDecomposition

/-!
# Cocycles in the third tensor power of the universal enveloping algebra are coboundaries

Let `g` be a Lie algebra over a commutative `ℚ`-algebra `k`.  An element `ψ` of `U(g)^{⊗ 3}` that
satisfies the linearised pentagon and hexagon relations and vanishes when the counit is applied
in a factor is the coboundary `1 ⊗ f - (Δ ⊗ id) f + (id ⊗ Δ) f - f ⊗ 1` of a symmetric element
`f` of `U(g)^{⊗ 2}`.  This file constructs such an `f` as a function `symPrimitive k g ψ` of `ψ`
that is defined for all `ψ`, commutes with the maps induced by homomorphisms of Lie algebras and
preserves invariants.

The doubling operation `adams k g` (the coproduct in every factor followed by the
multiplication of the two copies) commutes with all cabling maps.  Every element of a tensor
power of `U(g)` is a sum of eigenvectors of the doubling operation for the eigenvalues `2 ^ j`,
because `adams k g x - 2 ^ r • x` needs fewer layers than `x` when `x` needs at most `r`; for a
cocycle `ψ` the component with `j = 1` vanishes, and `adams k g ψ - 2 • ψ` is the coboundary of
an explicit combination of cablings of `ψ`.  Dividing the component for `2 ^ j` by `2 ^ j - 2`
gives the primitive.

## Main definitions and results

* `UniversalEnvelopingAlgebra.symPrimitive`: the primitive of an element of `U(g)^{⊗ 3}`.
* `UniversalEnvelopingAlgebra.isPrimitiveOperator_symPrimitive`: it solves the coboundary
  equation for cocycles, with symmetric values on which the counit vanishes, and preserves
  invariants.
* `UniversalEnvelopingAlgebra.mapTensorPower_symPrimitive`: it commutes with the maps induced by
  homomorphisms of Lie algebras.
-/

open scoped TensorProduct

namespace UniversalEnvelopingAlgebra

universe u v

variable (k : Type u) [CommRing k] (g : Type v) [LieRing g] [LieAlgebra k g]

attribute [local instance] LieRing.ofAssociativeRing

open StrandChord.Diagram (pairMap)

open StrandChord.ChordAlgebra (layerMap copyMap sixMap fourMap)

open StrandChord (altSum sum_neg_one_pow_smul_product_eq altSum_image_univ)

section Layers

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [DecidableEq K] [Fintype K]

/-- The part in which every layer is used commutes with multiplication by scalars. -/
theorem fullPart_smul (c : k) (x : ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) :
    fullPart k g K (c • x) = c • fullPart k g K x := by
  unfold fullPart
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun W _ => by rw [map_smul, smul_comm]

/-- The part in which every layer is used of a difference. -/
theorem fullPart_sub (x y : ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) :
    fullPart k g K (x - y) = fullPart k g K x - fullPart k g K y := by
  unfold fullPart
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun W _ => by rw [map_sub, zsmul_sub]

/-- The part in which every layer is used commutes with the doubling operation. -/
theorem fullPart_adams (x : ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) :
    fullPart k g K (adams k g x) = adams k g (fullPart k g K x) := by
  unfold fullPart
  rw [map_sum]
  exact Finset.sum_congr rfl fun W _ => by rw [pull_adams, map_zsmul]

variable {k g}

/-- Needing at most `r` layers is inherited by larger bounds. -/
theorem WeightLE.mono {x : ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g} {r s : ℕ}
    (hx : WeightLE k g x r) (hrs : r ≤ s) : WeightLE k g x s :=
  fun m hm => hx m (lt_of_le_of_lt hrs hm)

variable (k g)

/-- An element that vanishes when the counit is applied in any one factor and whose cabling
along as many layers as there are factors has no part in which every layer is used is zero. -/
theorem eq_zero_of_fullPart_eq_zero (x : ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g)
    (hx : ∀ i : ι, pull k g (fun a : ι => if a = i then none else some a) x = 0)
    (h : fullPart k g ι x = 0) : x = 0 := by
  have key : pull k g (fun i : ι => some (i, i)) (fullPart k g ι x) = x := by
    unfold fullPart
    rw [map_sum, Finset.sum_eq_single Finset.univ]
    · rw [map_zsmul, pull_pull, Finset.card_univ, ← two_mul, pow_mul, neg_one_sq, one_pow,
        one_smul]
      have hf : (fun c : ι => (some (c, c)).bind (copyMap (Finset.univ : Finset ι))) = some := by
        funext c
        simp only [Option.bind_some, copyMap, Finset.mem_univ, if_true]
      rw [hf, pull_some]
    · intro W _ hW
      obtain ⟨i, hi⟩ : ∃ i, i ∉ W := by
        by_contra h
        exact hW
          (Finset.eq_univ_iff_forall.mpr fun c => Classical.byContradiction fun hc => h ⟨c, hc⟩)
      rw [map_zsmul, pull_pull]
      have hf : (fun c : ι => (some (c, c)).bind (copyMap W)) =
          fun c : ι => ((fun c : ι => (some (c, c)).bind (copyMap W)) c).bind
            (fun a : ι => if a = i then none else some a) := by
        funext c
        simp only [Option.bind_some, copyMap]
        by_cases hc : c ∈ W
        · have hci : c ≠ i := fun hci => hi (hci ▸ hc)
          simp only [hc, if_true, Option.bind_some, hci, if_false]
        · simp only [hc, if_false, Option.bind_none]
      rw [hf, ← pull_pull, hx i, map_zero, zsmul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [← key, h, map_zero]

end Layers

/-!
## Doubling a cocycle

The identity on the six factors `Fin 3 × Fin 2` below is a combination of twenty instances of
the linearised pentagon, skew symmetry and hexagon relations; the factors are named
`x₁, y₁, x₂, y₂, x₃, y₃` in the order `(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1)`.
-/

section Instances

variable {κ : Type*} [DecidableEq κ] [Fintype κ]
  {ψ : ⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g}

/-- The linearised pentagon relation cabled along a map of the factors `G`. -/
theorem pentagon_instance
    (hc : pull k g (![none, some 0, some 1, some 2] : Fin 4 → Option (Fin 3)) ψ
      - pull k g (![some 0, some 0, some 1, some 2] : Fin 4 → Option (Fin 3)) ψ
      + pull k g (![some 0, some 1, some 1, some 2] : Fin 4 → Option (Fin 3)) ψ
      - pull k g (![some 0, some 1, some 2, some 2] : Fin 4 → Option (Fin 3)) ψ
      + pull k g (![some 0, some 1, some 2, none] : Fin 4 → Option (Fin 3)) ψ = 0)
    (G : κ → Option (Fin 4)) {m₁ m₂ m₃ m₄ m₅ : κ → Option (Fin 3)}
    (h₁ : ∀ z, (G z).bind ![none, some 0, some 1, some 2] = m₁ z)
    (h₂ : ∀ z, (G z).bind ![some 0, some 0, some 1, some 2] = m₂ z)
    (h₃ : ∀ z, (G z).bind ![some 0, some 1, some 1, some 2] = m₃ z)
    (h₄ : ∀ z, (G z).bind ![some 0, some 1, some 2, some 2] = m₄ z)
    (h₅ : ∀ z, (G z).bind ![some 0, some 1, some 2, none] = m₅ z) :
    pull k g m₁ ψ - pull k g m₂ ψ + pull k g m₃ ψ - pull k g m₄ ψ + pull k g m₅ ψ = 0 := by
  have h := congrArg (pull k g G) hc
  rw [map_add, map_sub, map_add, map_sub, pull_pull, pull_pull, pull_pull, pull_pull, pull_pull,
    map_zero, funext h₁, funext h₂, funext h₃, funext h₄, funext h₅] at h
  exact h

/-- The linearised skew symmetry relation cabled along a map of the factors `G`. -/
theorem skew_instance
    (hs : ψ + pull k g (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3)) ψ = 0)
    (G : κ → Option (Fin 3)) {m : κ → Option (Fin 3)}
    (h : ∀ z, (G z).bind ![some 2, some 1, some 0] = m z) :
    pull k g G ψ + pull k g m ψ = 0 := by
  have h' := congrArg (pull k g G) hs
  rw [map_add, pull_pull, map_zero, funext h] at h'
  exact h'

/-- The linearised hexagon relation cabled along a map of the factors `G`. -/
theorem hexagon_instance
    (hh : pull k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3)) ψ + ψ =
      pull k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3)) ψ)
    (G : κ → Option (Fin 3)) {m₁ m₂ : κ → Option (Fin 3)}
    (h₁ : ∀ z, (G z).bind ![some 2, some 0, some 1] = m₁ z)
    (h₂ : ∀ z, (G z).bind ![some 1, some 0, some 2] = m₂ z) :
    pull k g m₁ ψ + pull k g G ψ = pull k g m₂ ψ := by
  have h := congrArg (pull k g G) hh
  rw [map_add, pull_pull, pull_pull, funext h₁, funext h₂] at h
  exact h

end Instances

/-- The combination of cablings of `ψ` on the four factors `x₁, y₁, x₂, y₂` whose coboundary
compares the doubled `ψ` with its two copies: `-ψ(x₁, y₁, x₂ + y₂) + ψ(y₁, x₂, y₂)`
`+ ψ(x₁, y₁ + x₂, y₂) - ψ(x₁ + x₂, y₁, y₂) + ψ(x₁, x₂, y₁)`. -/
noncomputable def pairHomotopy (ψ : ⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) :
    ⨂[k] (_ : Fin 2 × Fin 2), UniversalEnvelopingAlgebra k g :=
  -pull k g (fourMap (some 0) (some 1) (some 2) (some 2)) ψ
    + pull k g (fourMap none (some 0) (some 1) (some 2)) ψ
    + pull k g (fourMap (some 0) (some 1) (some 1) (some 2)) ψ
    - pull k g (fourMap (some 0) (some 1) (some 0) (some 2)) ψ
    + pull k g (fourMap (some 0) (some 2) (some 1) none) ψ

/-- Cabling a cabling of `ψ` on two doubled factors along a map of the three doubled factors. -/
theorem pull_pairMap_pull (ψ : ⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)
    (f : Fin 3 → Option (Fin 2))
    (e : Fin 2 × Fin 2 → Option (Fin 3)) (m : Fin 3 × Fin 2 → Option (Fin 3))
    (h : ∀ z, (pairMap f z).bind e = m z) :
    pull k g (pairMap f) (pull k g e ψ) = pull k g m ψ := by
  rw [pull_pull, funext h]

/-- For `ψ` satisfying the linearised pentagon, skew symmetry and hexagon relations, the doubled
`ψ` minus its copies on the first and on the second copies of the factors is the coboundary of
`pairHomotopy k g ψ`, on doubled factors. -/
theorem pull_fst_sub_pull_layerMap (ψ : ⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)
    (hc : pull k g (![none, some 0, some 1, some 2] : Fin 4 → Option (Fin 3)) ψ
      - pull k g (![some 0, some 0, some 1, some 2] : Fin 4 → Option (Fin 3)) ψ
      + pull k g (![some 0, some 1, some 1, some 2] : Fin 4 → Option (Fin 3)) ψ
      - pull k g (![some 0, some 1, some 2, some 2] : Fin 4 → Option (Fin 3)) ψ
      + pull k g (![some 0, some 1, some 2, none] : Fin 4 → Option (Fin 3)) ψ = 0)
    (hs : ψ + pull k g (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3)) ψ = 0)
    (hh : pull k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3)) ψ + ψ =
      pull k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3)) ψ) :
    pull k g (fun z : Fin 3 × Fin 2 => some z.1) ψ - pull k g (layerMap fun _ : Fin 3 => 0) ψ
        - pull k g (layerMap fun _ : Fin 3 => 1) ψ =
      pull k g (pairMap (![none, some 0, some 1] : Fin 3 → Option (Fin 2))) (pairHomotopy k g ψ)
        - pull k g (pairMap (![some 0, some 0, some 1] : Fin 3 → Option (Fin 2)))
          (pairHomotopy k g ψ)
        + pull k g (pairMap (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2)))
          (pairHomotopy k g ψ)
        - pull k g (pairMap (![some 0, some 1, none] : Fin 3 → Option (Fin 2)))
          (pairHomotopy k g ψ) := by
  have t₁ : (fun z : Fin 3 × Fin 2 => some z.1) =
      sixMap (some 0) (some 0) (some 1) (some 1) (some 2) (some 2) := funext (by decide)
  have t₂ : layerMap (fun _ : Fin 3 => (0 : Fin 2)) =
      sixMap (some 0) none (some 1) none (some 2) none := funext (by decide)
  have t₃ : layerMap (fun _ : Fin 3 => (1 : Fin 2)) =
      sixMap none (some 0) none (some 1) none (some 2) := funext (by decide)
  have e1 :
      pull k g (sixMap none none none (some 0) (some 1) (some 2)) ψ
        - pull k g (sixMap none none (some 0) (some 0) (some 1) (some 2)) ψ
        + pull k g (sixMap none none (some 0) (some 1) (some 1) (some 2)) ψ
        - pull k g (sixMap none none (some 0) (some 1) (some 2) (some 2)) ψ
        + pull k g (sixMap none none (some 0) (some 1) (some 2) none) ψ = 0 :=
    pentagon_instance k g hc (sixMap none none (some 0) (some 1) (some 2) (some 3))
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have e2 :
      pull k g (sixMap none (some 0) (some 1) (some 1) (some 2) none) ψ
        - pull k g (sixMap (some 0) (some 0) (some 1) (some 1) (some 2) none) ψ
        + pull k g (sixMap (some 0) (some 1) (some 1) (some 1) (some 2) none) ψ
        - pull k g (sixMap (some 0) (some 1) (some 2) (some 2) (some 2) none) ψ
        + pull k g (sixMap (some 0) (some 1) (some 2) (some 2) none none) ψ = 0 :=
    pentagon_instance k g hc (sixMap (some 0) (some 1) (some 2) (some 2) (some 3) none)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have e3 :
      pull k g (sixMap none none (some 0) (some 1) (some 0) (some 2)) ψ
        - pull k g (sixMap none (some 0) (some 0) (some 1) (some 0) (some 2)) ψ
        + pull k g (sixMap none (some 0) (some 1) (some 1) (some 1) (some 2)) ψ
        - pull k g (sixMap none (some 0) (some 1) (some 2) (some 1) (some 2)) ψ
        + pull k g (sixMap none (some 0) (some 1) (some 2) (some 1) none) ψ = 0 :=
    pentagon_instance k g hc (sixMap none (some 0) (some 1) (some 2) (some 1) (some 3))
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have e4 :
      pull k g (sixMap none none (some 0) (some 1) (some 2) none) ψ
        - pull k g (sixMap none (some 0) (some 0) (some 1) (some 2) none) ψ
        + pull k g (sixMap none (some 0) (some 1) (some 1) (some 2) none) ψ
        - pull k g (sixMap none (some 0) (some 1) (some 2) (some 2) none) ψ
        + pull k g (sixMap none (some 0) (some 1) (some 2) none none) ψ = 0 :=
    pentagon_instance k g hc (sixMap none (some 0) (some 1) (some 2) (some 3) none)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have e5 :
      pull k g (sixMap none none (some 0) (some 2) (some 1) none) ψ
        - pull k g (sixMap none (some 0) (some 0) (some 2) (some 1) none) ψ
        + pull k g (sixMap none (some 0) (some 1) (some 2) (some 1) none) ψ
        - pull k g (sixMap none (some 0) (some 1) (some 2) (some 2) none) ψ
        + pull k g (sixMap none (some 0) (some 1) none (some 2) none) ψ = 0 :=
    pentagon_instance k g hc (sixMap none (some 0) (some 1) (some 3) (some 2) none)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have e6 :
      pull k g (sixMap none (some 0) (some 1) (some 1) (some 1) (some 2)) ψ
        - pull k g (sixMap (some 0) (some 0) (some 1) (some 1) (some 1) (some 2)) ψ
        + pull k g (sixMap (some 0) (some 1) (some 1) (some 1) (some 1) (some 2)) ψ
        - pull k g (sixMap (some 0) (some 1) (some 2) (some 2) (some 2) (some 2)) ψ
        + pull k g (sixMap (some 0) (some 1) (some 2) (some 2) (some 2) none) ψ = 0 :=
    pentagon_instance k g hc (sixMap (some 0) (some 1) (some 2) (some 2) (some 2) (some 3))
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have e7 :
      pull k g (sixMap none (some 0) (some 0) (some 1) (some 0) (some 2)) ψ
        - pull k g (sixMap (some 0) (some 0) (some 0) (some 1) (some 0) (some 2)) ψ
        + pull k g (sixMap (some 0) (some 1) (some 1) (some 1) (some 1) (some 2)) ψ
        - pull k g (sixMap (some 0) (some 1) (some 1) (some 2) (some 1) (some 2)) ψ
        + pull k g (sixMap (some 0) (some 1) (some 1) (some 2) (some 1) none) ψ = 0 :=
    pentagon_instance k g hc (sixMap (some 0) (some 1) (some 1) (some 2) (some 1) (some 3))
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have e8 :
      pull k g (sixMap none none (some 0) (some 0) (some 1) (some 2)) ψ
        - pull k g (sixMap (some 0) (some 0) (some 0) (some 0) (some 1) (some 2)) ψ
        + pull k g (sixMap (some 0) (some 0) (some 1) (some 1) (some 1) (some 2)) ψ
        - pull k g (sixMap (some 0) (some 0) (some 1) (some 1) (some 2) (some 2)) ψ
        + pull k g (sixMap (some 0) (some 0) (some 1) (some 1) (some 2) none) ψ = 0 :=
    pentagon_instance k g hc (sixMap (some 0) (some 0) (some 1) (some 1) (some 2) (some 3))
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have e9 :
      pull k g (sixMap none (some 0) none (some 0) (some 1) (some 2)) ψ
        - pull k g (sixMap (some 0) (some 0) (some 0) (some 0) (some 1) (some 2)) ψ
        + pull k g (sixMap (some 0) (some 1) (some 0) (some 1) (some 1) (some 2)) ψ
        - pull k g (sixMap (some 0) (some 1) (some 0) (some 1) (some 2) (some 2)) ψ
        + pull k g (sixMap (some 0) (some 1) (some 0) (some 1) (some 2) none) ψ = 0 :=
    pentagon_instance k g hc (sixMap (some 0) (some 1) (some 0) (some 1) (some 2) (some 3))
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have e10 :
      pull k g (sixMap none (some 0) none (some 1) none (some 2)) ψ
        - pull k g (sixMap (some 0) (some 0) (some 0) (some 1) (some 0) (some 2)) ψ
        + pull k g (sixMap (some 0) (some 1) (some 0) (some 1) (some 0) (some 2)) ψ
        - pull k g (sixMap (some 0) (some 1) (some 0) (some 2) (some 0) (some 2)) ψ
        + pull k g (sixMap (some 0) (some 1) (some 0) (some 2) (some 0) none) ψ = 0 :=
    pentagon_instance k g hc (sixMap (some 0) (some 1) (some 0) (some 2) (some 0) (some 3))
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have e11 :
      pull k g (sixMap none (some 1) none (some 2) (some 0) none) ψ
        - pull k g (sixMap (some 0) (some 1) (some 0) (some 2) (some 0) none) ψ
        + pull k g (sixMap (some 0) (some 1) (some 0) (some 2) (some 1) none) ψ
        - pull k g (sixMap (some 0) (some 2) (some 0) (some 2) (some 1) none) ψ
        + pull k g (sixMap (some 0) (some 2) (some 0) none (some 1) none) ψ = 0 :=
    pentagon_instance k g hc (sixMap (some 0) (some 2) (some 0) (some 3) (some 1) none)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have e12 :
      pull k g (sixMap none (some 0) none (some 1) (some 2) none) ψ
        - pull k g (sixMap (some 0) (some 0) (some 0) (some 1) (some 2) none) ψ
        + pull k g (sixMap (some 0) (some 1) (some 0) (some 1) (some 2) none) ψ
        - pull k g (sixMap (some 0) (some 1) (some 0) (some 2) (some 2) none) ψ
        + pull k g (sixMap (some 0) (some 1) (some 0) (some 2) none none) ψ = 0 :=
    pentagon_instance k g hc (sixMap (some 0) (some 1) (some 0) (some 2) (some 3) none)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have e13 :
      pull k g (sixMap none (some 0) none (some 2) (some 1) none) ψ
        - pull k g (sixMap (some 0) (some 0) (some 0) (some 2) (some 1) none) ψ
        + pull k g (sixMap (some 0) (some 1) (some 0) (some 2) (some 1) none) ψ
        - pull k g (sixMap (some 0) (some 1) (some 0) (some 2) (some 2) none) ψ
        + pull k g (sixMap (some 0) (some 1) (some 0) none (some 2) none) ψ = 0 :=
    pentagon_instance k g hc (sixMap (some 0) (some 1) (some 0) (some 3) (some 2) none)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have e14 :
      pull k g (sixMap none (some 0) (some 0) (some 2) (some 1) none) ψ
        - pull k g (sixMap (some 0) (some 0) (some 0) (some 2) (some 1) none) ψ
        + pull k g (sixMap (some 0) (some 1) (some 1) (some 2) (some 1) none) ψ
        - pull k g (sixMap (some 0) (some 1) (some 1) (some 2) (some 2) none) ψ
        + pull k g (sixMap (some 0) (some 1) (some 1) none (some 2) none) ψ = 0 :=
    pentagon_instance k g hc (sixMap (some 0) (some 1) (some 1) (some 3) (some 2) none)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have e15 :
      pull k g (sixMap none (some 0) (some 0) (some 1) (some 2) none) ψ
        - pull k g (sixMap (some 0) (some 0) (some 0) (some 1) (some 2) none) ψ
        + pull k g (sixMap (some 0) (some 1) (some 1) (some 1) (some 2) none) ψ
        - pull k g (sixMap (some 0) (some 1) (some 1) (some 2) (some 2) none) ψ
        + pull k g (sixMap (some 0) (some 1) (some 1) (some 2) none none) ψ = 0 :=
    pentagon_instance k g hc (sixMap (some 0) (some 1) (some 1) (some 2) (some 3) none)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have e16 :
      pull k g (sixMap none (some 0) none (some 1) (some 2) none) ψ
        + pull k g (sixMap none (some 2) none (some 1) (some 0) none) ψ = 0 :=
    skew_instance k g hs (sixMap none (some 0) none (some 1) (some 2) none) (by decide)
  have e17 :
      pull k g (sixMap none (some 2) (some 0) none (some 1) none) ψ
        + pull k g (sixMap none (some 0) (some 1) none (some 2) none) ψ =
      pull k g (sixMap none (some 1) (some 0) none (some 2) none) ψ :=
    hexagon_instance k g hh (sixMap none (some 0) (some 1) none (some 2) none) (by decide)
      (by decide)
  have e18 :
      pull k g (sixMap none (some 2) (some 0) none (some 1) none) ψ
        - pull k g (sixMap (some 0) (some 2) (some 0) none (some 1) none) ψ
        + pull k g (sixMap (some 0) (some 2) (some 1) none (some 1) none) ψ
        - pull k g (sixMap (some 0) (some 2) (some 1) none (some 2) none) ψ
        + pull k g (sixMap (some 0) none (some 1) none (some 2) none) ψ = 0 :=
    pentagon_instance k g hc (sixMap (some 0) (some 3) (some 1) none (some 2) none)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have e19 :
      pull k g (sixMap none (some 1) (some 0) none (some 2) none) ψ
        - pull k g (sixMap (some 0) (some 1) (some 0) none (some 2) none) ψ
        + pull k g (sixMap (some 0) (some 1) (some 1) none (some 2) none) ψ
        - pull k g (sixMap (some 0) (some 2) (some 1) none (some 2) none) ψ
        + pull k g (sixMap (some 0) (some 2) (some 1) none none none) ψ = 0 :=
    pentagon_instance k g hc (sixMap (some 0) (some 2) (some 1) none (some 3) none)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have e20 :
      pull k g (sixMap none (some 2) none (some 1) (some 0) none) ψ
        + pull k g (sixMap none (some 0) none (some 2) (some 1) none) ψ =
      pull k g (sixMap none (some 1) none (some 2) (some 0) none) ψ :=
    hexagon_instance k g hh (sixMap none (some 0) none (some 2) (some 1) none) (by decide)
      (by decide)
  have p1 :
      pull k g (pairMap ![none, some 0, some 1])
          (pull k g (fourMap (some 0) (some 1) (some 2) (some 2)) ψ) =
        pull k g (sixMap none none (some 0) (some 1) (some 2) (some 2)) ψ :=
    pull_pairMap_pull k g ψ _ _ _ (by decide)
  have p2 :
      pull k g (pairMap ![none, some 0, some 1])
          (pull k g (fourMap none (some 0) (some 1) (some 2)) ψ) =
        pull k g (sixMap none none none (some 0) (some 1) (some 2)) ψ :=
    pull_pairMap_pull k g ψ _ _ _ (by decide)
  have p3 :
      pull k g (pairMap ![none, some 0, some 1])
          (pull k g (fourMap (some 0) (some 1) (some 1) (some 2)) ψ) =
        pull k g (sixMap none none (some 0) (some 1) (some 1) (some 2)) ψ :=
    pull_pairMap_pull k g ψ _ _ _ (by decide)
  have p4 :
      pull k g (pairMap ![none, some 0, some 1])
          (pull k g (fourMap (some 0) (some 1) (some 0) (some 2)) ψ) =
        pull k g (sixMap none none (some 0) (some 1) (some 0) (some 2)) ψ :=
    pull_pairMap_pull k g ψ _ _ _ (by decide)
  have p5 :
      pull k g (pairMap ![none, some 0, some 1])
          (pull k g (fourMap (some 0) (some 2) (some 1) none) ψ) =
        pull k g (sixMap none none (some 0) (some 2) (some 1) none) ψ :=
    pull_pairMap_pull k g ψ _ _ _ (by decide)
  have p6 :
      pull k g (pairMap ![some 0, some 0, some 1])
          (pull k g (fourMap (some 0) (some 1) (some 2) (some 2)) ψ) =
        pull k g (sixMap (some 0) (some 1) (some 0) (some 1) (some 2) (some 2)) ψ :=
    pull_pairMap_pull k g ψ _ _ _ (by decide)
  have p7 :
      pull k g (pairMap ![some 0, some 0, some 1])
          (pull k g (fourMap none (some 0) (some 1) (some 2)) ψ) =
        pull k g (sixMap none (some 0) none (some 0) (some 1) (some 2)) ψ :=
    pull_pairMap_pull k g ψ _ _ _ (by decide)
  have p8 :
      pull k g (pairMap ![some 0, some 0, some 1])
          (pull k g (fourMap (some 0) (some 1) (some 1) (some 2)) ψ) =
        pull k g (sixMap (some 0) (some 1) (some 0) (some 1) (some 1) (some 2)) ψ :=
    pull_pairMap_pull k g ψ _ _ _ (by decide)
  have p9 :
      pull k g (pairMap ![some 0, some 0, some 1])
          (pull k g (fourMap (some 0) (some 1) (some 0) (some 2)) ψ) =
        pull k g (sixMap (some 0) (some 1) (some 0) (some 1) (some 0) (some 2)) ψ :=
    pull_pairMap_pull k g ψ _ _ _ (by decide)
  have p10 :
      pull k g (pairMap ![some 0, some 0, some 1])
          (pull k g (fourMap (some 0) (some 2) (some 1) none) ψ) =
        pull k g (sixMap (some 0) (some 2) (some 0) (some 2) (some 1) none) ψ :=
    pull_pairMap_pull k g ψ _ _ _ (by decide)
  have p11 :
      pull k g (pairMap ![some 0, some 1, some 1])
          (pull k g (fourMap (some 0) (some 1) (some 2) (some 2)) ψ) =
        pull k g (sixMap (some 0) (some 1) (some 2) (some 2) (some 2) (some 2)) ψ :=
    pull_pairMap_pull k g ψ _ _ _ (by decide)
  have p12 :
      pull k g (pairMap ![some 0, some 1, some 1])
          (pull k g (fourMap none (some 0) (some 1) (some 2)) ψ) =
        pull k g (sixMap none (some 0) (some 1) (some 2) (some 1) (some 2)) ψ :=
    pull_pairMap_pull k g ψ _ _ _ (by decide)
  have p13 :
      pull k g (pairMap ![some 0, some 1, some 1])
          (pull k g (fourMap (some 0) (some 1) (some 1) (some 2)) ψ) =
        pull k g (sixMap (some 0) (some 1) (some 1) (some 2) (some 1) (some 2)) ψ :=
    pull_pairMap_pull k g ψ _ _ _ (by decide)
  have p14 :
      pull k g (pairMap ![some 0, some 1, some 1])
          (pull k g (fourMap (some 0) (some 1) (some 0) (some 2)) ψ) =
        pull k g (sixMap (some 0) (some 1) (some 0) (some 2) (some 0) (some 2)) ψ :=
    pull_pairMap_pull k g ψ _ _ _ (by decide)
  have p15 :
      pull k g (pairMap ![some 0, some 1, some 1])
          (pull k g (fourMap (some 0) (some 2) (some 1) none) ψ) =
        pull k g (sixMap (some 0) (some 2) (some 1) none (some 1) none) ψ :=
    pull_pairMap_pull k g ψ _ _ _ (by decide)
  have p16 :
      pull k g (pairMap ![some 0, some 1, none])
          (pull k g (fourMap (some 0) (some 1) (some 2) (some 2)) ψ) =
        pull k g (sixMap (some 0) (some 1) (some 2) (some 2) none none) ψ :=
    pull_pairMap_pull k g ψ _ _ _ (by decide)
  have p17 :
      pull k g (pairMap ![some 0, some 1, none])
          (pull k g (fourMap none (some 0) (some 1) (some 2)) ψ) =
        pull k g (sixMap none (some 0) (some 1) (some 2) none none) ψ :=
    pull_pairMap_pull k g ψ _ _ _ (by decide)
  have p18 :
      pull k g (pairMap ![some 0, some 1, none])
          (pull k g (fourMap (some 0) (some 1) (some 1) (some 2)) ψ) =
        pull k g (sixMap (some 0) (some 1) (some 1) (some 2) none none) ψ :=
    pull_pairMap_pull k g ψ _ _ _ (by decide)
  have p19 :
      pull k g (pairMap ![some 0, some 1, none])
          (pull k g (fourMap (some 0) (some 1) (some 0) (some 2)) ψ) =
        pull k g (sixMap (some 0) (some 1) (some 0) (some 2) none none) ψ :=
    pull_pairMap_pull k g ψ _ _ _ (by decide)
  have p20 :
      pull k g (pairMap ![some 0, some 1, none])
          (pull k g (fourMap (some 0) (some 2) (some 1) none) ψ) =
        pull k g (sixMap (some 0) (some 2) (some 1) none none none) ψ :=
    pull_pairMap_pull k g ψ _ _ _ (by decide)
  unfold pairHomotopy
  simp only [map_add, map_sub, map_neg]
  rw [t₁, t₂, t₃, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17,
    p18, p19, p20]
  linear_combination (norm := abel) - e1 - e2 + e3 + e4 - e5 - e6 + e7 - e8 + e9 - e10 - e11
    - e12 + e13 - e14 + e15 + e16 + e17 - e18 + e19 - e20

/-!
## The doubling operation lowers the number of layers an element needs
-/

section Sublayers

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- The cabling of `x` along a set `U` of pairs of a layer and one of two sublayers: the factor
`((i, j), e)` is a copy of `i` when `(j, e)` lies in `U`, and receives nothing otherwise. -/
noncomputable def sublayerPull (J : Type*) [DecidableEq J] [Fintype J]
    (x : ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g)
    (U : Finset (J × Fin 2)) : ⨂[k] (_ : (ι × J) × Fin 2), UniversalEnvelopingAlgebra k g :=
  pull k g (fun z : (ι × J) × Fin 2 => if (z.1.2, z.2) ∈ U then some z.1.1 else none) x

variable {J : Type*} [DecidableEq J] [Fintype J]

/-- Doubling every factor of a cabling along the layers `W` is cabling along both sublayers of
the layers in `W`. -/
theorem pull_fst_pull_copyMap (W : Finset J) (x : ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) :
    pull k g (fun z : (ι × J) × Fin 2 => some z.1) (pull k g (copyMap W) x) =
      sublayerPull k g J x (W ×ˢ Finset.univ) := by
  have hf : (fun z : (ι × J) × Fin 2 => (some z.1).bind (copyMap W)) =
      fun z : (ι × J) × Fin 2 =>
        if (z.1.2, z.2) ∈ W ×ˢ (Finset.univ : Finset (Fin 2)) then some z.1.1 else none := by
    funext z
    by_cases h : z.1.2 ∈ W
    · have hmem : (z.1.2, z.2) ∈ W ×ˢ (Finset.univ : Finset (Fin 2)) :=
        Finset.mem_product.mpr ⟨h, Finset.mem_univ _⟩
      rw [if_pos hmem, Option.bind_some, copyMap, if_pos h]
    · have hmem : (z.1.2, z.2) ∉ W ×ˢ (Finset.univ : Finset (Fin 2)) :=
        fun h' => h (Finset.mem_product.mp h').1
      rw [if_neg hmem, Option.bind_some, copyMap, if_neg h]
  rw [pull_pull, hf]
  rfl

/-- Putting each factor of a cabling along the layers `W` on the sublayer `c j` of its layer
`j` is cabling along the part of the graph of `c` over `W`. -/
theorem pull_layerMap_pull_copyMap (c : J → Fin 2) (W : Finset J)
    (x : ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) :
    pull k g (layerMap (c ∘ Prod.snd)) (pull k g (copyMap W) x) =
      sublayerPull k g J x (W.image fun j => (j, c j)) := by
  have hf : (fun z : (ι × J) × Fin 2 => (layerMap (c ∘ Prod.snd) z).bind (copyMap W)) =
      fun z : (ι × J) × Fin 2 =>
        if (z.1.2, z.2) ∈ W.image (fun j => (j, c j)) then some z.1.1 else none := by
    funext z
    by_cases h1 : z.2 = c z.1.2
    · have hl : layerMap (c ∘ Prod.snd) z = some z.1 := if_pos h1
      rw [hl, Option.bind_some]
      by_cases h2 : z.1.2 ∈ W
      · have hmem : (z.1.2, z.2) ∈ W.image fun j => (j, c j) :=
          Finset.mem_image.mpr ⟨z.1.2, h2, by rw [h1]⟩
        rw [if_pos hmem, copyMap, if_pos h2]
      · have hmem : (z.1.2, z.2) ∉ W.image fun j => (j, c j) := by
          intro h
          obtain ⟨j, hj, hjz⟩ := Finset.mem_image.mp h
          rw [(Prod.mk.inj hjz).1] at hj
          exact h2 hj
        rw [if_neg hmem, copyMap, if_neg h2]
    · have hl : layerMap (c ∘ Prod.snd) z = none := if_neg h1
      have hmem : (z.1.2, z.2) ∉ W.image fun j => (j, c j) := by
        intro h
        obtain ⟨j, hj, hjz⟩ := Finset.mem_image.mp h
        apply h1
        rw [← (Prod.mk.inj hjz).2, (Prod.mk.inj hjz).1]
      rw [hl, if_neg hmem]
      rfl
  rw [pull_pull, hf]
  rfl

/-- The alternating sum of the cablings of `x` along the subsets of a set `T` of sublayers is a
cabling of the part of the cabling of `x` along as many layers as `T` has elements, in which
every layer is used. -/
theorem altSum_sublayerPull (x : ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g)
    (T : Finset (J × Fin 2)) :
    ∃ ρ : (ι × J) × Fin 2 → Option (ι × Fin T.card),
      altSum (sublayerPull k g J x) T = pull k g ρ (fullPart k g (Fin T.card) x) := by
  classical
  set g : Fin T.card → J × Fin 2 := fun k => (T.equivFin.symm k : J × Fin 2) with hg
  have hginj : Function.Injective g := fun k k' h =>
    T.equivFin.symm.injective (Subtype.ext h)
  have himage : Finset.univ.image g = T := by
    ext t
    rw [Finset.mem_image]
    constructor
    · rintro ⟨k, _, rfl⟩
      exact (T.equivFin.symm k).2
    · intro ht
      exact ⟨T.equivFin ⟨t, ht⟩, Finset.mem_univ _, by rw [hg]; simp⟩
  have hpi := Function.Injective.isPartialInv hginj
  set ρ : (ι × J) × Fin 2 → Option (ι × Fin T.card) :=
    fun z => (Function.partialInv g (z.1.2, z.2)).map fun k => (z.1.1, k) with hρ
  refine ⟨ρ, ?_⟩
  have hf : ∀ W : Finset (Fin T.card),
      (fun z : (ι × J) × Fin 2 => (ρ z).bind (copyMap W)) =
        fun z : (ι × J) × Fin 2 => if (z.1.2, z.2) ∈ W.image g then some z.1.1 else none := by
    intro W
    funext z
    rcases hk : Function.partialInv g (z.1.2, z.2) with _ | k
    · have hmem : (z.1.2, z.2) ∉ W.image g := by
        intro h
        obtain ⟨k, _, hkz⟩ := Finset.mem_image.mp h
        have := (hpi k (z.1.2, z.2)).mpr hkz
        rw [hk] at this
        exact Option.some_ne_none k this.symm
      rw [if_neg hmem, hρ]
      simp only [hk, Option.map_none, Option.bind_none]
    · have hgk : g k = (z.1.2, z.2) := (hpi k _).mp hk
      have hρz : ρ z = some (z.1.1, k) := by
        rw [hρ]
        simp only [hk, Option.map_some]
      rw [hρz, Option.bind_some]
      by_cases hkW : k ∈ W
      · have hmem : (z.1.2, z.2) ∈ W.image g := Finset.mem_image.mpr ⟨k, hkW, hgk⟩
        rw [if_pos hmem, copyMap, if_pos hkW]
      · have hmem : (z.1.2, z.2) ∉ W.image g := by
          intro h
          obtain ⟨k', hk', hkz⟩ := Finset.mem_image.mp h
          have : k' = k := hginj (hkz.trans hgk.symm)
          rw [this] at hk'
          exact hkW hk'
        rw [if_neg hmem, copyMap, if_neg hkW]
  conv_lhs => rw [← himage]
  rw [altSum_image_univ _ hginj]
  unfold fullPart
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro W _
  rw [map_zsmul, pull_pull, hf W]
  rfl

/-- If the parts of the cablings of `x` along more layers than `J` has, in which every layer
is used, vanish, then the doubling operation multiplies the part of the cabling of
`x` along the layers `J`, in which every layer is used, by `2 ^ card J`. -/
theorem adams_fullPart_of_weightLE {x : ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g}
    (hx : WeightLE k g x (Fintype.card J)) :
    adams k g (fullPart k g J x) = (2 : k) ^ Fintype.card J • fullPart k g J x := by
  have hQ : ∀ T : Finset (J × Fin 2), Fintype.card J < T.card →
      altSum (sublayerPull k g J x) T = 0 := by
    intro T hT
    obtain ⟨ρ, hρ⟩ := altSum_sublayerPull k g x T
    rw [hρ, hx T.card hT, map_zero]
  have hcomb := sum_neg_one_pow_smul_product_eq (sublayerPull k g J x) hQ
  have hleft : (pull k g (fun z : (ι × J) × Fin 2 => some z.1)) (fullPart k g J x) =
      ∑ W : Finset J, ((-1 : ℤ) ^ (Fintype.card J + W.card)) •
        sublayerPull k g J x (W ×ˢ Finset.univ) := by
    unfold fullPart
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro W _
    rw [map_zsmul, pull_fst_pull_copyMap]
  have hright : ∀ c : J → Fin 2, pull k g (layerMap (c ∘ Prod.snd)) (fullPart k g J x) =
      ∑ W : Finset J, ((-1 : ℤ) ^ (Fintype.card J + W.card)) •
        sublayerPull k g J x (W.image fun j => (j, c j)) := by
    intro c
    unfold fullPart
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro W _
    rw [map_zsmul, pull_layerMap_pull_copyMap]
  rw [adams_apply, hleft, hcomb, ← Finset.sum_congr rfl fun c _ => hright c, map_sum,
    Finset.sum_congr rfl fun c _ => merge_pull_layerMap k g (c ∘ Prod.snd) (fullPart k g J x),
    Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul k, Nat.cast_pow, Nat.cast_ofNat]

/-- If `x` needs at most `r + 1` layers then `adams k g x - 2 ^ (r + 1) • x` needs at most `r`. -/
theorem WeightLE.adams_sub {x : ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g} {r : ℕ}
    (hx : WeightLE k g x (r + 1)) :
    WeightLE k g (adams k g x - (2 : k) ^ (r + 1) • x) r := by
  intro m hm
  rw [fullPart_sub, fullPart_smul, fullPart_adams]
  rcases Nat.lt_or_ge (r + 1) m with h | h
  · rw [hx m h, map_zero, smul_zero, sub_zero]
  · have hmr : m = r + 1 := le_antisymm h hm
    subst hmr
    have hx' : WeightLE k g x (Fintype.card (Fin (r + 1))) := by
      rw [Fintype.card_fin]
      exact hx
    have key := adams_fullPart_of_weightLE k g (J := Fin (r + 1)) hx'
    rw [Fintype.card_fin] at key
    rw [key, sub_self]

end Sublayers

section Decomposition

variable [Algebra ℚ k] {ι : Type*} [DecidableEq ι] [Fintype ι]

omit [Algebra ℚ k] in
/-- An element that needs no layer is fixed by the doubling operation. -/
theorem adams_eq_self_of_weightLE_zero {x : ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g}
    (hx : WeightLE k g x 0) : adams k g x = x := by
  have h1 := hx 1 Nat.zero_lt_one
  have e0 : (fun c : ι => (some (c, (0 : Fin 1))).bind (copyMap (∅ : Finset (Fin 1)))) =
      fun _ => none := by
    funext c
    simp [copyMap]
  have e1 : (fun c : ι => (some (c, (0 : Fin 1))).bind
      (copyMap (insert 0 ∅ : Finset (Fin 1)))) = some := by
    funext c
    simp [copyMap]
  have h2 : pull k g (fun i : ι => some (i, (0 : Fin 1))) (fullPart k g (Fin 1) x) =
      x - pull k g (fun _ : ι => (none : Option ι)) x := by
    unfold fullPart
    rw [← Finset.powerset_univ, show (Finset.univ : Finset (Fin 1)) = insert 0 ∅ from rfl,
      Finset.sum_powerset_insert (Finset.notMem_empty 0), Finset.powerset_empty,
      Finset.sum_singleton, Finset.sum_singleton, map_add, map_zsmul, map_zsmul, pull_pull,
      pull_pull, e0, e1, pull_some]
    simp
    abel
  rw [h1, map_zero] at h2
  have h3 : x = pull k g (fun _ : ι => (none : Option ι)) x := sub_eq_zero.mp h2.symm
  have h4 : adams k g (pull k g (fun _ : ι => (none : Option ι)) x) =
      pull k g (fun _ : ι => (none : Option ι)) x := by
    have e : (fun c : ι × Fin 2 => (some c.1).bind (fun _ : ι => (none : Option ι))) =
        fun c => (layerMap (fun _ : ι => (0 : Fin 2)) c).bind
          (fun _ : ι => (none : Option ι)) := by
      funext c
      unfold layerMap
      split_ifs <;> rfl
    rw [adams_apply, pull_pull, e, ← pull_pull, merge_pull_layerMap]
  rw [h3]
  exact h4

/-- Every element of a tensor power of `U(g)` is a sum of eigenvectors of the doubling operation
for powers of two. -/
theorem exists_isDyadicDecomp (x : ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) :
    ∃ c, LinearMap.IsDyadicDecomp (adams k g) x c := by
  obtain ⟨r, hr⟩ := exists_weightLE k g x
  obtain ⟨c, hc, -⟩ := LinearMap.exists_isDyadicDecomp_of_descent
    (P := fun (x : ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) r => WeightLE k g x r)
    (adams k g) (fun x hx => adams_eq_self_of_weightLE_zero k g hx)
    (fun x r hx => WeightLE.adams_sub k g hx) r x hr
  exact ⟨c, hc⟩

/-- An eigenvector of the doubling operation for the eigenvalue `2 ^ j` needs at most `j`
layers. -/
theorem weightLE_of_adams_eq {x : ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g} {j : ℕ}
    (h : adams k g x = (2 : k) ^ j • x) : WeightLE k g x j := by
  obtain ⟨r, hr⟩ := exists_weightLE k g x
  induction r with
  | zero => exact hr.mono (Nat.zero_le j)
  | succ r ih =>
    by_cases hjr : j ≤ r
    · refine ih ?_
      have h1 := WeightLE.adams_sub k g hr
      rw [h, ← sub_smul, LinearMap.two_pow_sub_two_pow_eq_algebraMap] at h1
      intro m hm
      have h2 := h1 m hm
      rw [fullPart_smul] at h2
      exact LinearMap.eq_zero_of_algebraMap_smul_eq_zero
        (LinearMap.two_pow_sub_two_pow_ne_zero (by omega)) h2
    · exact hr.mono (by omega)

variable {κ : Type*} [DecidableEq κ] [Fintype κ]

/-- A linear map that commutes with the doubling operations commutes with the division of the
components by `2 ^ j - 2`. -/
theorem apply_dyadicInverse_adams
    (Λ : (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) →ₗ[k]
      ⨂[k] (_ : κ), UniversalEnvelopingAlgebra k g)
    (hΛ : ∀ v, Λ (adams k g v) = adams k g (Λ v))
    (x : ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) :
    Λ (LinearMap.dyadicInverse (adams k g) x) = LinearMap.dyadicInverse (adams k g) (Λ x) :=
  (LinearMap.dyadicInverse_map Λ hΛ (exists_isDyadicDecomp k g x)).symm

/-- A linear map that commutes with the doubling operations commutes with taking the
components for the eigenvalues `2 ^ j`. -/
theorem apply_dyadicDecomp_adams
    (Λ : (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) →ₗ[k]
      ⨂[k] (_ : κ), UniversalEnvelopingAlgebra k g)
    (hΛ : ∀ v, Λ (adams k g v) = adams k g (Λ v))
    (x : ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) (j : ℕ) :
    Λ (LinearMap.dyadicDecomp (adams k g) x j) = LinearMap.dyadicDecomp (adams k g) (Λ x) j := by
  rw [LinearMap.dyadicDecomp_map Λ hΛ (exists_isDyadicDecomp k g x), Finsupp.mapRange_apply]

/-- A linear map that commutes with the doubling operations and kills `x` kills the element
obtained from `x` by dividing its components by `2 ^ j - 2`. -/
theorem apply_dyadicInverse_adams_eq_zero
    (Λ : (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g) →ₗ[k]
      ⨂[k] (_ : κ), UniversalEnvelopingAlgebra k g)
    (hΛ : ∀ v, Λ (adams k g v) = adams k g (Λ v))
    {x : ⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g} (hx : Λ x = 0) :
    Λ (LinearMap.dyadicInverse (adams k g) x) = 0 := by
  rw [apply_dyadicInverse_adams k g Λ hΛ, hx, LinearMap.dyadicInverse_zero]

end Decomposition

section Coboundary

/-- The coboundary of an element of the tensor square. -/
theorem coboundary_apply (f : ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) :
    coboundary k g f = pull k g (![none, some 0, some 1] : Fin 3 → Option (Fin 2)) f
      - pull k g (![some 0, some 0, some 1] : Fin 3 → Option (Fin 2)) f
      + pull k g (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2)) f
      - pull k g (![some 0, some 1, none] : Fin 3 → Option (Fin 2)) f :=
  rfl

variable {k g}

/-- The linearised hexagon relation implies the linearised skew symmetry. -/
theorem IsCocycle.skew {ψ : ⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g}
    (h : IsCocycle k g ψ) :
    ψ + pull k g (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3)) ψ = 0 := by
  have h1 := congrArg (pull k g (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3))) h.hexagon
  have e1 : (fun c : Fin 3 => ((![some 2, some 1, some 0] : Fin 3 → Option (Fin 3)) c).bind
      (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))) = ![some 1, some 0, some 2] :=
    funext (by decide)
  have e2 : (fun c : Fin 3 => ((![some 2, some 1, some 0] : Fin 3 → Option (Fin 3)) c).bind
      (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))) = ![some 2, some 0, some 1] :=
    funext (by decide)
  rw [map_add, pull_pull, pull_pull, e1, e2] at h1
  have h2 := h.hexagon
  linear_combination (norm := abel) h1 + h2

/-- For an element `ψ` satisfying the linearised axioms, `adams k g ψ - 2 • ψ` is the coboundary
of the merged homotopy. -/
theorem IsCocycle.adams_sub_two_smul {ψ : ⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g}
    (h : IsCocycle k g ψ) :
    adams k g ψ - (2 : k) • ψ = coboundary k g (merge k g (Fin 2) (pairHomotopy k g ψ)) := by
  have key := congrArg (merge k g (Fin 3))
    (pull_fst_sub_pull_layerMap k g ψ h.pentagon h.skew h.hexagon)
  rw [map_sub, map_sub, merge_pull_layerMap, merge_pull_layerMap, ← adams_apply, map_sub,
    map_add, map_sub, ← pull_merge, ← pull_merge, ← pull_merge, ← pull_merge,
    ← coboundary_apply] at key
  rw [← key, two_smul]
  abel

variable (k g)

/-- The coboundary of the flip of `f` is minus the image of the coboundary of `f` under the
exchange of the first and the third factor. -/
theorem coboundary_pull_swap (f : ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) :
    coboundary k g (pull k g (![some 1, some 0] : Fin 2 → Option (Fin 2)) f) +
      pull k g (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3)) (coboundary k g f) = 0 := by
  have h₁ : (fun c : Fin 3 => ((![none, some 0, some 1] : Fin 3 → Option (Fin 2)) c).bind
      (![some 1, some 0] : Fin 2 → Option (Fin 2))) = ![none, some 1, some 0] :=
    funext (by decide)
  have h₂ : (fun c : Fin 3 => ((![some 0, some 0, some 1] : Fin 3 → Option (Fin 2)) c).bind
      (![some 1, some 0] : Fin 2 → Option (Fin 2))) = ![some 1, some 1, some 0] :=
    funext (by decide)
  have h₃ : (fun c : Fin 3 => ((![some 0, some 1, some 1] : Fin 3 → Option (Fin 2)) c).bind
      (![some 1, some 0] : Fin 2 → Option (Fin 2))) = ![some 1, some 0, some 0] :=
    funext (by decide)
  have h₄ : (fun c : Fin 3 => ((![some 0, some 1, none] : Fin 3 → Option (Fin 2)) c).bind
      (![some 1, some 0] : Fin 2 → Option (Fin 2))) = ![some 1, some 0, none] :=
    funext (by decide)
  have h₅ : (fun c : Fin 3 => ((![some 2, some 1, some 0] : Fin 3 → Option (Fin 3)) c).bind
      (![none, some 0, some 1] : Fin 3 → Option (Fin 2))) = ![some 1, some 0, none] :=
    funext (by decide)
  have h₆ : (fun c : Fin 3 => ((![some 2, some 1, some 0] : Fin 3 → Option (Fin 3)) c).bind
      (![some 0, some 0, some 1] : Fin 3 → Option (Fin 2))) = ![some 1, some 0, some 0] :=
    funext (by decide)
  have h₇ : (fun c : Fin 3 => ((![some 2, some 1, some 0] : Fin 3 → Option (Fin 3)) c).bind
      (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2))) = ![some 1, some 1, some 0] :=
    funext (by decide)
  have h₈ : (fun c : Fin 3 => ((![some 2, some 1, some 0] : Fin 3 → Option (Fin 3)) c).bind
      (![some 0, some 1, none] : Fin 3 → Option (Fin 2))) = ![none, some 1, some 0] :=
    funext (by decide)
  rw [coboundary_apply, coboundary_apply, map_sub, map_add, map_sub, pull_pull, pull_pull,
    pull_pull, pull_pull, pull_pull, pull_pull, pull_pull, pull_pull, h₁, h₂, h₃, h₄, h₅, h₆, h₇,
    h₈]
  abel

/-- The coboundary of a multiple of the unit vanishes. -/
theorem coboundary_pull_none (f : ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) :
    coboundary k g (pull k g (fun _ : Fin 2 => (none : Option (Fin 2))) f) = 0 := by
  have h : ∀ m : Fin 3 → Option (Fin 2),
      (fun c : Fin 3 => (m c).bind (fun _ : Fin 2 => (none : Option (Fin 2)))) =
        fun _ => none := by
    intro m
    funext c
    cases m c <;> rfl
  rw [coboundary_apply, pull_pull, pull_pull, pull_pull, pull_pull, h, h, h, h]
  abel

/-- If the coboundary of `f` vanishes when the counit is applied in the first factor, then the
counit applied in the first factor of `f` gives a multiple of the unit. -/
theorem counitAt_zero_eq_of_coboundary {f : ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g}
    {ψ : ⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g} (hf : coboundary k g f = ψ)
    (hψ : pull k g (fun a : Fin 3 => if a = 0 then none else some a) ψ = 0) :
    counitAt k g (0 : Fin 2) f = pull k g (fun _ : Fin 1 => (none : Option (Fin 2))) f := by
  have e := congrArg (pull k g (fun a : Fin 2 => some ((0 : Fin 3).succAbove a))) hf
  have hdel : pull k g (fun a : Fin 2 => some ((0 : Fin 3).succAbove a)) ψ = 0 := by
    have k₀ : (fun a : Fin 2 => some ((0 : Fin 3).succAbove a)) =
        fun a : Fin 2 => (some ((0 : Fin 3).succAbove a)).bind
          (fun a : Fin 3 => if a = 0 then none else some a) := funext (by decide)
    rw [k₀, ← pull_pull, hψ, map_zero]
  have k₁ : (fun c : Fin 2 => (some ((0 : Fin 3).succAbove c)).bind
      (![none, some 0, some 1] : Fin 3 → Option (Fin 2))) = some := funext (by decide)
  have k₂ : (fun c : Fin 2 => (some ((0 : Fin 3).succAbove c)).bind
      (![some 0, some 0, some 1] : Fin 3 → Option (Fin 2))) = some := funext (by decide)
  have k₃ : (fun c : Fin 2 => (some ((0 : Fin 3).succAbove c)).bind
      (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2))) = ![some 1, some 1] :=
    funext (by decide)
  have k₄ : (fun c : Fin 2 => (some ((0 : Fin 3).succAbove c)).bind
      (![some 0, some 1, none] : Fin 3 → Option (Fin 2))) = ![some 1, none] :=
    funext (by decide)
  rw [coboundary_apply, map_sub, map_add, map_sub, pull_pull, pull_pull, pull_pull, pull_pull,
    k₁, k₂, k₃, k₄, hdel, sub_self, zero_add, sub_eq_zero] at e
  have e' := congrArg (pull k g (fun a : Fin 1 => some ((0 : Fin 2).succAbove a))) e
  have k₅ : (fun c : Fin 1 => (some ((0 : Fin 2).succAbove c)).bind
      (![some 1, some 1] : Fin 2 → Option (Fin 2))) =
      fun a : Fin 1 => some ((0 : Fin 2).succAbove a) := funext (by decide)
  have k₆ : (fun c : Fin 1 => (some ((0 : Fin 2).succAbove c)).bind
      (![some 1, none] : Fin 2 → Option (Fin 2))) = fun _ : Fin 1 => none :=
    funext (by decide)
  rw [pull_pull, pull_pull, k₅, k₆] at e'
  exact e'

end Coboundary

/-!
## The primitive
-/

section Primitive

variable [Algebra ℚ k]

/-- The mean of an element of the tensor square and its flip, minus the multiple of the unit
obtained by applying the counit in both factors. -/
noncomputable def symmNormalise (f : ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) :
    ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g :=
  algebraMap ℚ k 2⁻¹ • (f + pull k g (![some 1, some 0] : Fin 2 → Option (Fin 2)) f) -
    pull k g (fun _ : Fin 2 => (none : Option (Fin 2))) f

/-- The primitive of an element `ψ` of the third tensor power of `U(g)`: the components of `ψ`
for the eigenvalues `2 ^ j` of the doubling operation are divided by `2 ^ j - 2` (the component
with `j = 1` is left out), the explicit homotopy is applied and merged, and the result is made
symmetric and normalised.  For a cocycle `ψ` its coboundary is `ψ`. -/
noncomputable def symPrimitive (ψ : ⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) :
    ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g :=
  symmNormalise k g
    (merge k g (Fin 2) (pairHomotopy k g (LinearMap.dyadicInverse (adams k g) ψ)))

/-- The image of `1 / 2` in `k` times `2` is `1`. -/
theorem algebraMap_two_inv_mul_two : algebraMap ℚ k 2⁻¹ * 2 = 1 := by
  rw [← map_ofNat (algebraMap ℚ k) 2, ← map_mul, inv_mul_cancel₀ (by norm_num), map_one]

omit [Algebra ℚ k] in
/-- The flip of the two factors is an involution. -/
theorem pull_swap_pull_swap (f : ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) :
    pull k g (![some 1, some 0] : Fin 2 → Option (Fin 2))
      (pull k g (![some 1, some 0] : Fin 2 → Option (Fin 2)) f) = f := by
  have h : (fun c : Fin 2 => ((![some 1, some 0] : Fin 2 → Option (Fin 2)) c).bind
      (![some 1, some 0] : Fin 2 → Option (Fin 2))) = some := funext (by decide)
  rw [pull_pull, h, pull_some]

/-- `symmNormalise k g f` is symmetric. -/
theorem pull_swap_symmNormalise (f : ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) :
    pull k g (![some 1, some 0] : Fin 2 → Option (Fin 2)) (symmNormalise k g f) =
      symmNormalise k g f := by
  have h : (fun c : Fin 2 => ((![some 1, some 0] : Fin 2 → Option (Fin 2)) c).bind
      (fun _ : Fin 2 => (none : Option (Fin 2)))) = fun _ => none := funext (by decide)
  unfold symmNormalise
  rw [map_sub, map_smul, map_add, pull_swap_pull_swap, pull_pull, h, add_comm]

/-- The coboundary of `symmNormalise k g f`. -/
theorem coboundary_symmNormalise (f : ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) :
    coboundary k g (symmNormalise k g f) = algebraMap ℚ k 2⁻¹ • (coboundary k g f -
      pull k g (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3)) (coboundary k g f)) := by
  unfold symmNormalise
  rw [map_sub, map_smul, map_add, coboundary_pull_none, sub_zero,
    eq_neg_of_add_eq_zero_left (coboundary_pull_swap k g f), sub_eq_add_neg]

/-- Applying the counit in both factors of `symmNormalise k g f` gives zero. -/
theorem pull_none_symmNormalise (f : ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) :
    pull k g (fun _ : Fin 1 => (none : Option (Fin 2))) (symmNormalise k g f) = 0 := by
  have h : ∀ m : Fin 2 → Option (Fin 2),
      (fun c : Fin 1 => ((fun _ : Fin 1 => (none : Option (Fin 2))) c).bind m) =
        fun _ => none := fun m => rfl
  unfold symmNormalise
  rw [map_sub, map_smul, map_add, pull_pull, pull_pull, h, h, ← two_smul k, smul_smul,
    algebraMap_two_inv_mul_two, one_smul, sub_self]

omit [Algebra ℚ k] in
/-- The homotopy applied to zero. -/
theorem pairHomotopy_zero :
    pairHomotopy k g (0 : ⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) = 0 := by
  unfold pairHomotopy
  simp only [map_zero]
  abel

/-- The primitive of zero is zero. -/
theorem symPrimitive_zero :
    symPrimitive k g (0 : ⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) = 0 := by
  unfold symPrimitive symmNormalise
  rw [LinearMap.dyadicInverse_zero, pairHomotopy_zero, map_zero, map_zero, map_zero, add_zero,
    smul_zero, sub_zero]

variable {k g}

/-- Dividing the components of a cocycle by `2 ^ j - 2` gives a cocycle. -/
theorem IsCocycle.dyadicInverse {ψ : ⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g}
    (h : IsCocycle k g ψ) : IsCocycle k g (LinearMap.dyadicInverse (adams k g) ψ) := by
  refine ⟨?_, ?_, fun i => ?_⟩
  · exact apply_dyadicInverse_adams_eq_zero k g
      ((pull k g (![none, some 0, some 1, some 2] : Fin 4 → Option (Fin 3))).toLinearMap
        - (pull k g (![some 0, some 0, some 1, some 2] : Fin 4 → Option (Fin 3))).toLinearMap
        + (pull k g (![some 0, some 1, some 1, some 2] : Fin 4 → Option (Fin 3))).toLinearMap
        - (pull k g (![some 0, some 1, some 2, some 2] : Fin 4 → Option (Fin 3))).toLinearMap
        + (pull k g (![some 0, some 1, some 2, none] : Fin 4 → Option (Fin 3))).toLinearMap)
      (fun v => by
        simp only [LinearMap.add_apply, LinearMap.sub_apply, AlgHom.toLinearMap_apply,
          pull_adams, map_add, map_sub]) h.pentagon
  · exact sub_eq_zero.mp (apply_dyadicInverse_adams_eq_zero k g
      ((pull k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))).toLinearMap
        + LinearMap.id
        - (pull k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))).toLinearMap :
        (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) →ₗ[k]
          ⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)
      (fun v => by
        simp only [LinearMap.add_apply, LinearMap.sub_apply, AlgHom.toLinearMap_apply,
          LinearMap.id_apply, pull_adams, map_add, map_sub]) (sub_eq_zero.mpr h.hexagon))
  · exact apply_dyadicInverse_adams_eq_zero k g
      (pull k g (fun a : Fin 3 => if a = i then none else some a)).toLinearMap
      (fun v => pull_adams k g _ v) (h.empty i)

/-- The component of a cocycle for the eigenvalue `2` of the doubling operation vanishes. -/
theorem IsCocycle.dyadicDecomp_one {ψ : ⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g}
    (h : IsCocycle k g ψ) : LinearMap.dyadicDecomp (adams k g) ψ 1 = 0 := by
  refine eq_zero_of_fullPart_eq_zero k g _ (fun i => ?_)
    (weightLE_of_adams_eq k g (LinearMap.apply_dyadicDecomp (adams k g) ψ 1) 3 (by norm_num))
  have h1 := apply_dyadicDecomp_adams k g
    (pull k g (fun a : Fin 3 => if a = i then none else some a)).toLinearMap
    (fun v => pull_adams k g _ v) ψ 1
  refine h1.trans ?_
  have h2 : (pull k g (fun a : Fin 3 => if a = i then none else some a)).toLinearMap ψ = 0 :=
    h.empty i
  rw [h2, LinearMap.dyadicDecomp_zero, Finsupp.zero_apply]

/-- The coboundary of the primitive of a cocycle `ψ` is `ψ`. -/
theorem IsCocycle.coboundary_symPrimitive
    {ψ : ⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g} (h : IsCocycle k g ψ) :
    coboundary k g (symPrimitive k g ψ) = ψ := by
  have h1 : coboundary k g (merge k g (Fin 2)
      (pairHomotopy k g (LinearMap.dyadicInverse (adams k g) ψ))) = ψ := by
    rw [← h.dyadicInverse.adams_sub_two_smul,
      LinearMap.apply_dyadicInverse_sub (exists_isDyadicDecomp k g ψ), h.dyadicDecomp_one,
      sub_zero]
  unfold symPrimitive
  rw [coboundary_symmNormalise, h1, eq_neg_of_add_eq_zero_right h.skew, sub_neg_eq_add,
    ← two_smul k, smul_smul, algebraMap_two_inv_mul_two, one_smul]

variable (k g)

/-- The primitive commutes with the commutators with the diagonal elements. -/
theorem adDiag_symPrimitive (x : g) (ψ : ⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) :
    adDiag k g x (symPrimitive k g ψ) = symPrimitive k g (adDiag k g x ψ) := by
  unfold symPrimitive symmNormalise
  rw [← apply_dyadicInverse_adams k g (adDiag k g x)
    (fun v => (adams_adDiag k g x v).symm) ψ]
  unfold pairHomotopy
  simp only [map_add, map_sub, map_neg, map_smul, pull_adDiag, merge_adDiag]

/-- The operator `symPrimitive k g` solves the coboundary equation for cocycles, with symmetric
values on which the counit vanishes, and preserves invariants. -/
theorem isPrimitiveOperator_symPrimitive : IsPrimitiveOperator k g (symPrimitive k g) := by
  refine ⟨fun ψ h => h.coboundary_symPrimitive, fun ψ _ => pull_swap_symmNormalise k g _,
    fun ψ h => ?_, fun ψ hψ => ?_, symPrimitive_zero k g⟩
  · have h0 : counitAt k g (0 : Fin 2) (symPrimitive k g ψ) = 0 :=
      (counitAt_zero_eq_of_coboundary k g h.coboundary_symPrimitive (h.empty 0)).trans
        (pull_none_symmNormalise k g _)
    have h1 : counitAt k g (1 : Fin 2) (symPrimitive k g ψ) = 0 := by
      have e : (fun c : Fin 1 => (some ((1 : Fin 2).succAbove c)).bind
          (![some 1, some 0] : Fin 2 → Option (Fin 2))) =
          fun a : Fin 1 => some ((0 : Fin 2).succAbove a) := funext (by decide)
      have hs : pull k g (![some 1, some 0] : Fin 2 → Option (Fin 2)) (symPrimitive k g ψ) =
          symPrimitive k g ψ := pull_swap_symmNormalise k g _
      have h2 : counitAt k g (1 : Fin 2) (pull k g (![some 1, some 0] : Fin 2 → Option (Fin 2))
          (symPrimitive k g ψ)) = counitAt k g (0 : Fin 2) (symPrimitive k g ψ) := by
        change pull k g (fun a : Fin 1 => some ((1 : Fin 2).succAbove a))
          (pull k g (![some 1, some 0] : Fin 2 → Option (Fin 2)) (symPrimitive k g ψ)) =
            pull k g (fun a : Fin 1 => some ((0 : Fin 2).succAbove a)) (symPrimitive k g ψ)
        rw [pull_pull, e]
      rw [hs] at h2
      rw [h2, h0]
    intro i
    revert i
    rw [Fin.forall_fin_two]
    exact ⟨h0, h1⟩
  · change symPrimitive k g ψ ∈ invariantsOn k g (Fin 2)
    rw [mem_invariantsOn_iff]
    intro x
    have hx : adDiag k g x ψ = 0 := (mem_invariantsOn_iff k g ψ).mp hψ x
    rw [adDiag_symPrimitive, hx, symPrimitive_zero]

end Primitive

section Natural

variable [Algebra ℚ k] {g} {g' : Type v} [LieRing g'] [LieAlgebra k g']

/-- The primitive commutes with the maps induced by homomorphisms of Lie algebras. -/
theorem mapOn_symPrimitive (f : g →ₗ⁅k⁆ g')
    (ψ : ⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) :
    mapOn k (Fin 2) f (symPrimitive k g ψ) = symPrimitive k g' (mapOn k (Fin 3) f ψ) := by
  have h1 : LinearMap.dyadicInverse (adams k g') (mapOn k (Fin 3) f ψ) =
      mapOn k (Fin 3) f (LinearMap.dyadicInverse (adams k g) ψ) :=
    LinearMap.dyadicInverse_map (mapOn k (Fin 3) f).toLinearMap (fun v => mapOn_adams k f v)
      (exists_isDyadicDecomp k g ψ)
  unfold symPrimitive symmNormalise
  rw [h1]
  unfold pairHomotopy
  simp only [map_add, map_sub, map_neg, map_smul, mapOn_pull, mapOn_merge]

end Natural

/-- The primitive commutes with the maps of the tensor powers induced by homomorphisms of Lie
algebras. -/
theorem mapTensorPower_symPrimitive {k : Type u} [CommRing k] [Algebra ℚ k] {g g' : Type u}
    [LieRing g] [LieAlgebra k g] [LieRing g'] [LieAlgebra k g'] (f : g →ₗ⁅k⁆ g')
    (ψ : ⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) :
    mapTensorPower k f 2 (symPrimitive k g ψ) = symPrimitive k g' (mapTensorPower k f 3 ψ) :=
  mapOn_symPrimitive k f ψ

end UniversalEnvelopingAlgebra
