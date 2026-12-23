import Canon.MatrixFactorization.Equivariant.Pullback

/-!
# The zeros of one equation

A space is the zero locus of one function on a larger space if the functions that vanish on it are
the multiples of that function.  Here the group multiplies the function by a character, and the
functions on the zeros extend to the larger space in a way that commutes with `G × T^ℓ × T_sc`.
This is so if the larger space retracts to the zeros by a map that commutes with this group.

## Main definitions

* `FurtherTheory.Equation Z S`: the space `Z` is the zero locus of one function on `S`.
* `FurtherTheory.Equation.incl`: the inclusion.
* `FurtherTheory.SplitEquation Z S`: in addition `S` retracts to `Z`.
-/

noncomputable section

open MatrixFactorization

namespace FurtherTheory

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

/-- The space `Z` is the zero locus of one function on `S`, which the group multiplies by a
character.  The functions that vanish on `Z` are the multiples of that function, it is no zero
divisor, and the functions on `Z` extend to `S` by a linear map that commutes with
`G × T^ℓ × T_sc`. -/
structure Equation (Z S : BorelSpace G R₀ n ℓ) where
  /-- The inclusion of the zeros. -/
  toFun : Z.Point → S.Point
  regular : ∀ a ∈ S.ring, (fun z => a (toFun z)) ∈ Z.ring
  map_smul : ∀ (h : EquivGroup G n ℓ) (z : Z.Point), toFun (h • z) = h • toFun z
  /-- The function. -/
  eqn : S.Point → ℂ
  eqn_mem : eqn ∈ S.ring
  /-- The character by which the group multiplies the function. -/
  character : EquivGroup G n ℓ →* ℂˣ
  character_mem : (fun h => (character h : ℂ)) ∈ equivGroupRing R₀ n ℓ
  eqn_smul : ∀ (h : EquivGroup G n ℓ) (z : S.Point), eqn (h • z) = character h * eqn z
  eqn_toFun : ∀ z, eqn (toFun z) = 0
  /-- The extension of functions from the zeros. -/
  lift : Z.ring →ₗ[ℂ] S.ring
  lift_smul : ∀ (s : StrongGroup G n ℓ) (a b : Z.ring),
    (∀ z, b.1 z = a.1 (strongIncl G n ℓ s • z)) →
      ∀ z, (lift b).1 z = (lift a).1 (strongIncl G n ℓ s • z)
  lift_toFun : ∀ a z, (lift a).1 (toFun z) = a.1 z
  exists_eq_mul : ∀ a ∈ S.ring, (∀ z, a (toFun z) = 0) → ∃ b ∈ S.ring, ∀ z, a z = eqn z * b z
  eq_zero : ∀ b ∈ S.ring, (∀ z, eqn z * b z = 0) → b = 0

/-- The inclusion of the zeros, as a map of spaces. -/
abbrev Equation.incl {Z S : BorelSpace G R₀ n ℓ} (E : Equation Z S) : BorelSpace.Morphism Z S where
  toFun := E.toFun
  copies := RelEmbedding.refl _
  regular := E.regular
  map_smul := E.map_smul

/-- The space `Z` is the zero locus of one function on `S`, to which `S` retracts by a map that
commutes with `G × T^ℓ × T_sc`. -/
structure SplitEquation (Z S : BorelSpace G R₀ n ℓ) extends Equation Z S where
  /-- The retraction to the zeros. -/
  retract : S.Point → Z.Point
  lift_eq : ∀ a z, (lift a).1 z = a.1 (retract z)

/-- The functions on `Z`, composed with a map to `Z`. -/
def liftAlong {Z S : BorelSpace G R₀ n ℓ} (r : S.Point → Z.Point)
    (hr : ∀ a ∈ Z.ring, (fun z => a (r z)) ∈ S.ring) : Z.ring →ₗ[ℂ] S.ring where
  toFun a := ⟨_, hr a.1 a.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem SplitEquation.retract_mem {Z S : BorelSpace G R₀ n ℓ} (E : SplitEquation Z S)
    {a : Z.Point → ℂ} (ha : a ∈ Z.ring) : (fun z => a (E.retract z)) ∈ S.ring := by
  convert (E.lift ⟨a, ha⟩).2 using 1
  exact funext fun z => (E.lift_eq ⟨a, ha⟩ z).symm

end FurtherTheory
