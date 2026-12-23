/-
The matrices of the formal combinations of decorated cobordisms over the field with two elements.
-/
import Canon.Khovanov.Mutation
import Canon.Lemmas.Links3.Khovanov.DottedEntry

/-!
# The matrices of the formal combinations of decorated cobordisms

Let `R` be a commutative algebra over the field with two elements and `t` an element of `R`.  The
matrices of `Published3.dottedEntry` for the algebra `R[X]/(X² - t)` extend to the `𝔽₂`-linear
combinations of dotted cobordisms between collections of circles, and they respect the three local
relations of Wehrli's category `KhovanovB.Wehrli.CobEll 0`.

## Main definitions and results

* `Published3.decoratedMatrix`: the matrix of a formal combination of dotted cobordisms.
* `Published3.decoratedMatrix_eq_of_localRel`: combinations related by the local relations have the
  same matrix.
-/

open CategoryTheory BarNatan KhovanovB

namespace Published3

universe u

variable {R : Type u} [CommRing R] [Algebra (ZMod 2) R] (t : R)

/-- The matrix of an `𝔽₂`-linear combination of dotted cobordisms, for `R[X]/(X² - t)`. -/
noncomputable def decoratedMatrix (O O' : Smoothing 0) :
    (Cob3Dot.freeOf (ZMod 2) O ⟶ Cob3Dot.freeOf (ZMod 2) O') →ₗ[ZMod 2]
      Matrix (Finset O.Loop) (Finset O'.Loop) R :=
  Finsupp.linearCombination (ZMod 2) fun C : DottedCobordism O O' =>
    Matrix.of (dottedEntry 0 t C)

/-- The matrix of a dotted cobordism. -/
theorem decoratedMatrix_freeMk {O O' : Smoothing 0} (C : DottedCobordism O O') :
    decoratedMatrix t O O' (Cob3Dot.freeMk (ZMod 2) C) = Matrix.of (dottedEntry 0 t C) :=
  (Finsupp.linearCombination_single (ZMod 2) 1 C).trans (one_smul _ _)

/-- The matrix of a composite is the product of the matrices. -/
theorem decoratedMatrix_comp {O O' O'' : Smoothing 0}
    (f : Cob3Dot.freeOf (ZMod 2) O ⟶ Cob3Dot.freeOf (ZMod 2) O')
    (g : Cob3Dot.freeOf (ZMod 2) O' ⟶ Cob3Dot.freeOf (ZMod 2) O'') :
    decoratedMatrix t O O'' (f ≫ g) = decoratedMatrix t O O' f * decoratedMatrix t O' O'' g := by
  refine Cob3Dot.hom_induction (ZMod 2) (P := fun f => decoratedMatrix t O O'' (f ≫ g) =
    decoratedMatrix t O O' f * decoratedMatrix t O' O'' g) ?_ (fun C => ?_) (fun f₁ f₂ h₁ h₂ => ?_)
    (fun r f h => ?_) f
  · rw [Limits.zero_comp, map_zero, map_zero, Matrix.zero_mul]
  · refine Cob3Dot.hom_induction (ZMod 2) (P := fun g =>
      decoratedMatrix t O O'' (Cob3Dot.freeMk (ZMod 2) C ≫ g) =
        decoratedMatrix t O O' (Cob3Dot.freeMk (ZMod 2) C) * decoratedMatrix t O' O'' g)
      ?_ (fun C' => ?_) (fun g₁ g₂ h₁ h₂ => ?_) (fun r g h => ?_) g
    · rw [Limits.comp_zero, map_zero, map_zero, Matrix.mul_zero]
    · rw [Cob3Dot.freeMk_comp, decoratedMatrix_freeMk, decoratedMatrix_freeMk,
        decoratedMatrix_freeMk]
      ext S S''
      exact dottedEntry_comp 0 t C C' S S''
    · rw [Preadditive.comp_add, map_add, map_add, Matrix.mul_add, h₁, h₂]
    · rw [Linear.comp_smul, map_smul, map_smul, Matrix.mul_smul, h]
  · rw [Preadditive.add_comp, map_add, map_add, Matrix.add_mul, h₁, h₂]
  · rw [Linear.smul_comp, map_smul, map_smul, Matrix.smul_mul, h]

/-- The matrix of an identity is the identity matrix. -/
theorem decoratedMatrix_id (O : Smoothing 0) :
    decoratedMatrix t O O (𝟙 (Cob3Dot.freeOf (ZMod 2) O)) = 1 := by
  refine (decoratedMatrix_freeMk t (DottedCobordism.id O)).trans ?_
  ext S S'
  exact (dottedEntry_id 0 t O S S').trans (Matrix.one_apply).symm

/-- The matrices vanish on the combinations that the local relations set to zero. -/
theorem decoratedMatrix_eq_zero_of_mem_localGen {O O' : Smoothing 0}
    {x : Cob3Dot.freeOf (ZMod 2) O ⟶ Cob3Dot.freeOf (ZMod 2) O'} (hx : x ∈ Wehrli.localGen O O') :
    decoratedMatrix t O O' x = 0 := by
  rcases hx with ⟨C, hC, rfl⟩ | ⟨C, rfl⟩ | ⟨D, rfl⟩
  · rw [decoratedMatrix_freeMk]
    ext S S'
    exact dottedEntry_eq_zero_of_mem_closed 0 t C hC S S'
  · rw [map_sub, decoratedMatrix_freeMk, decoratedMatrix_freeMk, sub_eq_zero]
    ext S S'
    refine (dottedEntry_addClosed 0 t C 0 1 S S').trans ?_
    rw [componentValue_zero_one_zero, one_mul]
    rfl
  · rw [map_sub, map_add, decoratedMatrix_freeMk, decoratedMatrix_freeMk, decoratedMatrix_freeMk,
      sub_eq_zero]
    ext S S'
    refine (dottedEntry_neck_comp 0 t D S S').trans ?_
    rw [zero_mul, sub_zero]
    rfl

/-- Formal combinations of dotted cobordisms that are related by the local relations have the same
matrix. -/
theorem decoratedMatrix_eq_of_localRel {O O' : Smoothing 0}
    (f g : Cob3Dot.freeOf (ZMod 2) O ⟶ Cob3Dot.freeOf (ZMod 2) O') (h : Wehrli.localRel 0 f g) :
    decoratedMatrix t O O' f = decoratedMatrix t O O' g := by
  rw [← sub_eq_zero, ← map_sub]
  refine AddSubgroup.closure_induction
    (p := fun y _ => decoratedMatrix t O O' y = 0) ?_ ?_ ?_ ?_ h
  · rintro y ⟨P, P', a, x, b, hx, rfl⟩
    have h1 : decoratedMatrix t O O' (a ≫ x ≫ b) =
        decoratedMatrix t O P a * (decoratedMatrix t P P' x * decoratedMatrix t P' O' b) := by
      rw [decoratedMatrix_comp, decoratedMatrix_comp]
    rw [h1, decoratedMatrix_eq_zero_of_mem_localGen t hx, Matrix.zero_mul, Matrix.mul_zero]
  · exact map_zero _
  · intro y z _ _ hy hz
    rw [map_add, hy, hz, add_zero]
  · intro y _ hy
    rw [map_neg, hy, neg_zero]

end Published3
