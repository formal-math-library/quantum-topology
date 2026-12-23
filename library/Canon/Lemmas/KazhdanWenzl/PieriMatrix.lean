import Canon.Lemmas.KazhdanWenzl.PieriPath
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Bases and central idempotents of the tensor powers of a Pieri system

Let `P` be a Pieri system for an object `X`. The inclusions and projections along the paths
(`Canon/Lemmas/KazhdanWenzl/PieriPath.lean`) give:

* `P.inclBasis m i`: the inclusions along the paths to a label `i` of level `m` are a basis of
  the space of morphisms `P.T m i ⟶ lpow X m`;
* `P.isotypic m i`: the idempotent of the `m`-th tensor power that cuts out the copies of the
  object of the label `i`; it fixes the morphisms from the object of `i` (`P.comp_isotypic`)
  and kills those from the objects of the other labels (`P.comp_isotypic_of_ne`).
-/

namespace KazhdanWenzl

open CategoryTheory MonoidalCategory

universe v u

namespace PieriSystem

variable {I : ℕ → Type} [∀ m, Fintype (I m)] {edge : ∀ m, I m → I (m + 1) → Prop}
  {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] {X : C} (P : PieriSystem k X I edge)

section Basis

variable (m : ℕ) (i : I m)

/-- The coordinates of a morphism from the object of a label to the tensor power: its
composites with the projections along the paths. -/
noncomputable def inclEquivFun : (P.T m i ⟶ lpow X m) ≃ₗ[k] (P.Path m i → k) where
  toFun f p := P.coeff (f ≫ P.proj m i p)
  map_add' f g := funext fun p => by
    rw [Pi.add_apply, Preadditive.add_comp, coeff_add]
  map_smul' c f := funext fun p => by
    rw [Pi.smul_apply, Linear.smul_comp, coeff_smul_hom, RingHom.id_apply, smul_eq_mul]
  invFun c := ∑ p, c p • P.incl m i p
  left_inv f := (P.eq_sum_smul_incl f).symm
  right_inv c := funext fun q => by
    show P.coeff ((∑ p, c p • P.incl m i p) ≫ P.proj m i q) = c q
    rw [Preadditive.sum_comp, Finset.sum_eq_single q]
    · rw [Linear.smul_comp, incl_proj_self, coeff_smul]
    · intro p _ hp
      rw [Linear.smul_comp, P.incl_proj_of_ne hp, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ q) h

/-- The inclusions along the paths to a label are a basis of the morphisms from its object to
the tensor power. -/
noncomputable def inclBasis : Module.Basis (P.Path m i) k (P.T m i ⟶ lpow X m) :=
  Module.Basis.ofEquivFun (P.inclEquivFun m i)

/-- The members of `inclBasis` are the inclusions. -/
@[simp]
theorem inclBasis_apply (p : P.Path m i) : P.inclBasis m i p = P.incl m i p := by
  rw [inclBasis, Module.Basis.coe_ofEquivFun]
  show ∑ q, (Pi.single p (1 : k) : P.Path m i → k) q • P.incl m i q = _
  rw [Finset.sum_eq_single p]
  · rw [Pi.single_eq_same, one_smul]
  · intro q _ hq
    rw [Pi.single_eq_of_ne hq, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ p) h

end Basis

section Isotypic

variable {m : ℕ}

/-- The idempotent of the tensor power that cuts out the copies of the object of a label. -/
noncomputable def isotypic (m : ℕ) (i : I m) : lpow X m ⟶ lpow X m :=
  ∑ p : P.Path m i, P.proj m i p ≫ P.incl m i p

/-- The idempotent of a label fixes the morphisms from its object. -/
theorem comp_isotypic {i : I m} (f : P.T m i ⟶ lpow X m) : f ≫ P.isotypic m i = f := by
  conv_rhs => rw [P.eq_sum_smul_incl f]
  rw [isotypic, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Category.assoc, ← P.coeff_smul_id (f ≫ P.proj m i p), Linear.smul_comp,
    Category.id_comp, coeff_smul]

omit [MonoidalPreadditive C] in
/-- The idempotent of a label kills the morphisms from the object of another label. -/
theorem comp_isotypic_of_ne {i i' : I m} (h : i ≠ i') (f : P.T m i ⟶ lpow X m) :
    f ≫ P.isotypic m i' = 0 := by
  rw [isotypic, Preadditive.comp_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [← Category.assoc, P.hom_eq_zero h (f ≫ P.proj m i' p), Limits.zero_comp]

end Isotypic

end PieriSystem

end KazhdanWenzl
