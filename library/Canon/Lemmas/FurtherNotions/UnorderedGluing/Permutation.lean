/-
Permutations of the vertices of decorated tetrahedra.
-/
import Canon.Lemmas.ExtendedBloch.Decorated.Values
import Canon.RingTheory.KTheory.FlattenedBloch

/-!
# Decorated tetrahedra with permuted vertices

The shape of a tetrahedron becomes `1 - z` when the vertices `1` and `3` are exchanged and
`1 - 1 / (1 - z)` when `1` and `2` are.  A function of decorated tetrahedra that changes its sign in
both cases, and is kept by the exchange of two pairs of vertices, is alternating.

## Main definitions and results

* `FurtherNotions.UnorderedGluing.flattening`: the flattened shape of a decorated tetrahedron.
* `FurtherNotions.UnorderedGluing.permute`: the tetrahedron with its vertices permuted.
* `FurtherNotions.UnorderedGluing.apply_permute`: the criterion.
* `FurtherNotions.UnorderedGluing.IsAlternatingCocycle`: alternating functions of flattened shapes with
  the lifted five-term relation.
-/

noncomputable section

open DecoratedSimplex FlattenedBloch
open scoped Real

namespace FurtherNotions.UnorderedGluing

/-- The flattening of a decorated tetrahedron. -/
def flattening (σ : Simplex 4) : Flattening :=
  ⟨⟨σ.shape, σ.shape_ne_zero, σ.shape_ne_one⟩, σ.flatP, σ.flatQ⟩

/-- The log parameters of the flattening. -/
theorem logParam_flattening (σ : Simplex 4) :
    (flattening σ).logParam 0 = σ.w0 ∧ (flattening σ).logParam 1 = σ.w1 :=
  ⟨σ.flatFst_flatP, σ.flatSnd_flatQ⟩

/-- The tetrahedron with its vertices permuted. -/
def permute (f : Equiv.Perm (Fin 4)) (σ : Simplex 4) : Simplex 4 :=
  σ.comap f.toEmbedding

/-- Permutations compose. -/
theorem permute_permute (f g : Equiv.Perm (Fin 4)) (σ : Simplex 4) :
    permute g (permute f σ) = permute (f * g) σ :=
  rfl

/-- The shape after exchanging the vertices `1` and `3`. -/
theorem shape_swap_one_three (σ : Simplex 4) :
    (permute (Equiv.swap 1 3) σ).shape = 1 - σ.shape := by
  rw [Simplex.shape, Simplex.shape, CrossRatioCocycle.one_sub_ratio σ.distinct_rep]
  show CrossRatioCocycle.ratio (σ.vertex 0).rep (σ.vertex 3).rep (σ.vertex 2).rep
    (σ.vertex 1).rep = _
  rw [CrossRatioCocycle.ratio, CrossRatioCocycle.area_swap (σ.vertex 3).rep,
    CrossRatioCocycle.area_swap (σ.vertex 3).rep (σ.vertex 1).rep]
  ring

/-- The shape after exchanging the vertices `1` and `2`. -/
theorem shape_swap_one_two (σ : Simplex 4) :
    (permute (Equiv.swap 1 2) σ).shape = 1 - (1 - σ.shape)⁻¹ := by
  have hz1 : 1 - σ.shape ≠ 0 := sub_ne_zero.2 σ.shape_ne_one.symm
  have hz1' : σ.shape - 1 ≠ 0 := sub_ne_zero.2 σ.shape_ne_one
  refine Eq.trans (b := σ.shape / (σ.shape - 1))
    (CrossRatioCocycle.ratio_swap12 σ.distinct_rep) ?_
  field_simp
  ring

/-- Exchanging two pairs of vertices keeps the flattened shape. -/
theorem flattening_swap_mul_swap (σ : Simplex 4) :
    flattening (permute (Equiv.swap 0 1 * Equiv.swap 2 3) σ) = flattening σ := by
  set τ := permute (Equiv.swap 0 1 * Equiv.swap 2 3) σ
  have hz : τ.shape = σ.shape := by
    show CrossRatioCocycle.ratio (σ.vertex 1).rep (σ.vertex 0).rep (σ.vertex 3).rep
      (σ.vertex 2).rep = _
    rw [CrossRatioCocycle.ratio_swap01, CrossRatioCocycle.ratio_swap23, inv_inv]
    rfl
  have hp : τ.flatP = σ.flatP := Simplex.flatFst_injective σ.shape <| by
    rw [σ.flatFst_flatP]
    conv_lhs => rw [← hz, τ.flatFst_flatP]
    show σ.len 1 2 + σ.len 0 3 - σ.len 1 3 - σ.len 0 2 = _
    rw [Simplex.w0]
    ring
  have hq : τ.flatQ = σ.flatQ := Simplex.flatSnd_injective σ.shape <| by
    rw [σ.flatSnd_flatQ]
    conv_lhs => rw [← hz, τ.flatSnd_flatQ]
    show σ.len 1 3 + σ.len 0 2 - σ.len 1 0 - σ.len 3 2 = _
    rw [Simplex.w1, σ.len_comm 1 0, σ.len_comm 3 2]
    ring
  simp only [flattening, hz, hp, hq]

variable {A : Type*} [AddCommGroup A]

/-- **A function of decorated tetrahedra is alternating** if it changes its sign when the vertices
`1` and `3`, or `1` and `2`, are exchanged, and not when two pairs are. -/
theorem apply_permute (v : Simplex 4 → A)
    (h13 : ∀ σ, v (permute (Equiv.swap 1 3) σ) = -v σ)
    (h12 : ∀ σ, v (permute (Equiv.swap 1 2) σ) = -v σ)
    (h : ∀ σ, v (permute (Equiv.swap 0 1 * Equiv.swap 2 3) σ) = v σ) (f : Equiv.Perm (Fin 4))
    (σ : Simplex 4) : v (permute f σ) = (Equiv.Perm.sign f : ℤ) • v σ := by
  have h23 : ∀ σ, v (permute (Equiv.swap 2 3) σ) = -v σ := fun σ => by
    rw [show Equiv.swap (2 : Fin 4) 3 = Equiv.swap 1 2 * Equiv.swap 1 3 * Equiv.swap 1 2 by decide,
      ← permute_permute, ← permute_permute, h12, h13, h12, neg_neg]
  have h01 : ∀ σ, v (permute (Equiv.swap 0 1) σ) = -v σ := fun σ => by
    rw [show Equiv.swap (0 : Fin 4) 1 = Equiv.swap 0 1 * Equiv.swap 2 3 * Equiv.swap 2 3 by decide,
      ← permute_permute, h23, h]
  have h02 : ∀ σ, v (permute (Equiv.swap 0 2) σ) = -v σ := fun σ => by
    rw [show Equiv.swap (0 : Fin 4) 2 = Equiv.swap 1 2 * Equiv.swap 0 1 * Equiv.swap 1 2 by decide,
      ← permute_permute, ← permute_permute, h12, h01, h12, neg_neg]
  have h03 : ∀ σ, v (permute (Equiv.swap 0 3) σ) = -v σ := fun σ => by
    rw [show Equiv.swap (0 : Fin 4) 3 = Equiv.swap 1 3 * Equiv.swap 0 1 * Equiv.swap 1 3 by decide,
      ← permute_permute, ← permute_permute, h13, h01, h13, neg_neg]
  have hs : ∀ a b : Fin 4, a < b → ∀ σ, v (permute (Equiv.swap a b) σ) = -v σ := by
    intro a b hab σ
    fin_cases a <;> fin_cases b <;> first
      | exact absurd hab (by decide)
      | exact h01 σ
      | exact h02 σ
      | exact h03 σ
      | exact h12 σ
      | exact h13 σ
      | exact h23 σ
  induction f using Equiv.Perm.swap_induction_on generalizing σ with
  | one => simp; rfl
  | swap_mul f a b hab ih =>
    have h' : v (permute (Equiv.swap a b) σ) = -v σ := by
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · exact hs a b hlt σ
      · rw [Equiv.swap_comm]
        exact hs b a hlt σ
    rw [← permute_permute, ih, h', Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hab]
    simp

/-- The value of a function of flattened shapes at a decorated tetrahedron. -/
def tetValue (Φ : ℂ → ℤ → ℤ → A) (σ : Simplex 4) : A :=
  Φ σ.shape σ.flatP σ.flatQ

/-- Functions of flattened shapes that satisfy the lifted five-term relation and are alternating on
decorated tetrahedra. -/
structure IsAlternatingCocycle (Φ : ℂ → ℤ → ℤ → A) : Prop where
  /-- The five-term relation. -/
  fiveTerm : ∀ x p q, IsFiveTerm x p q →
    ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • Φ (x i) (p i) (q i) = 0
  /-- The sign of a permutation. -/
  permute : ∀ (f : Equiv.Perm (Fin 4)) (σ : Simplex 4),
    tetValue Φ (permute f σ) = (Equiv.Perm.sign f : ℤ) • tetValue Φ σ

end FurtherNotions.UnorderedGluing

end
