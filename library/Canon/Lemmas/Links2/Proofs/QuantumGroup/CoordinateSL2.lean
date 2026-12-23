/-
The quantum coordinate algebra of SL(2) in the proofs and in the official definitions.
-/
import Canon.Lemmas.QuantumGroup.OqSL2.Coalgebra
import Canon.Other.Proofs.QuantumGroup.CoordinateSL2
import Canon.RingTheory.HopfAlgebra.QuantumSLTwo

/-!
# The quantum coordinate algebra of SL(2)

`Canon.CoordinateSL2 q` is isomorphic to the official `QuantumGroup.OqSL2 R q` and to the official
`QuantumSLTwo R q`, for every commutative ring `R` and every unit `q`.  Both isomorphisms fix the
four matrix entries and respect the comultiplications and the counits, and the first one carries
the canonical basis of the proofs onto the official one.

## Main definitions

* `Published2.Links.CoordinateSL2.equivOqSL2`: the isomorphism with `QuantumGroup.OqSL2 R q`.
* `Published2.Links.CoordinateSL2.equivQuantumSLTwo`: the isomorphism with `QuantumSLTwo R q`.

## Main results

* `Published2.Links.CoordinateSL2.comul_equivQuantumSLTwo`,
  `Published2.Links.CoordinateSL2.comul_equivOqSL2`: the comultiplications agree.
* `Published2.Links.CoordinateSL2.image_canonicalBasis`: the canonical bases agree.
-/

open TensorProduct

universe u

noncomputable section

namespace Published2.Links.CoordinateSL2

open Canon.CoordinateSL2 (gen Rel values)

section OqSL2

variable {R : Type*} [CommRing R] (q : Rˣ)

/-- The entries of the official quantum matrix satisfy the relations of the proofs. -/
theorem eq_of_rel_OqSL2 ⦃x y : QuantumGroup.OqSL2 R q⦄
    (h : Rel q (.a : QuantumGroup.OqSL2 R q) .b .c .d x y) : x = y := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩
  · exact QuantumGroup.OqSL2.c_mul_a
  · exact QuantumGroup.OqSL2.d_mul_b
  · exact QuantumGroup.OqSL2.b_mul_a
  · exact QuantumGroup.OqSL2.d_mul_c
  · exact QuantumGroup.OqSL2.b_mul_c.symm
  · rw [QuantumGroup.OqSL2.a_mul_d, QuantumGroup.OqSL2.b_mul_c]; rfl
  · rw [QuantumGroup.OqSL2.d_mul_a, QuantumGroup.OqSL2.b_mul_c]; rfl

/-- The quantum coordinate algebra of SL(2) of the proofs is isomorphic to the official one, by an
isomorphism that fixes the four entries of the quantum matrix. -/
def equivOqSL2 : Canon.CoordinateSL2 q ≃ₐ[R] QuantumGroup.OqSL2 R q :=
  AlgEquiv.ofAlgHom (Canon.CoordinateSL2.lift .a .b .c .d (eq_of_rel_OqSL2 q))
    (QuantumGroup.OqSL2.lift q (gen .a) (gen .b) (gen .c) (gen .d)
      (Canon.CoordinateSL2.eq_of_rel .c_a) (Canon.CoordinateSL2.eq_of_rel .d_b)
      (Canon.CoordinateSL2.eq_of_rel .b_a) (Canon.CoordinateSL2.eq_of_rel .d_c)
      (Canon.CoordinateSL2.eq_of_rel .c_b).symm
      (by rw [Canon.CoordinateSL2.eq_of_rel .a_d, Units.smul_def, add_sub_cancel_right])
      (by rw [Canon.CoordinateSL2.eq_of_rel .d_a, Canon.CoordinateSL2.eq_of_rel .c_b,
        Units.smul_def, add_sub_cancel_right]))
    (QuantumGroup.OqSL2.algHom_ext (by simp [values]) (by simp [values]) (by simp [values])
      (by simp [values]))
    (Canon.CoordinateSL2.algHom_ext fun x => by
      rcases x.eq_or with rfl | rfl | rfl | rfl <;> simp [values])

@[simp]
theorem equivOqSL2_a : equivOqSL2 q (gen .a) = .a := Canon.CoordinateSL2.lift_gen ..

@[simp]
theorem equivOqSL2_b : equivOqSL2 q (gen .b) = .b := Canon.CoordinateSL2.lift_gen ..

@[simp]
theorem equivOqSL2_c : equivOqSL2 q (gen .c) = .c := Canon.CoordinateSL2.lift_gen ..

@[simp]
theorem equivOqSL2_d : equivOqSL2 q (gen .d) = .d := Canon.CoordinateSL2.lift_gen ..

/-- The comultiplication of the proofs is that of the official Hopf algebra. -/
theorem comul_equivOqSL2 (x : Canon.CoordinateSL2 q) :
    Coalgebra.comul (R := R) (equivOqSL2 q x) =
      Algebra.TensorProduct.map (equivOqSL2 q).toAlgHom (equivOqSL2 q).toAlgHom
        (Canon.CoordinateSL2.comul x) := by
  suffices h : QuantumGroup.OqSL2.comul.comp (equivOqSL2 q).toAlgHom =
      (Algebra.TensorProduct.map (equivOqSL2 q).toAlgHom (equivOqSL2 q).toAlgHom).comp
        Canon.CoordinateSL2.comul from DFunLike.congr_fun h x
  refine Canon.CoordinateSL2.algHom_ext fun x => ?_
  rcases x.eq_or with rfl | rfl | rfl | rfl <;> simp [Canon.CoordinateSL2.comul, values]

/-- The counit of the proofs is that of the official Hopf algebra. -/
theorem counit_equivOqSL2 (x : Canon.CoordinateSL2 q) :
    Coalgebra.counit (R := R) (equivOqSL2 q x) = Canon.CoordinateSL2.counit x := by
  suffices h : QuantumGroup.OqSL2.counit.comp (equivOqSL2 q).toAlgHom =
      Canon.CoordinateSL2.counit from DFunLike.congr_fun h x
  refine Canon.CoordinateSL2.algHom_ext fun x => ?_
  rcases x.eq_or with rfl | rfl | rfl | rfl <;> simp [Canon.CoordinateSL2.counit, values]

/-- The isomorphism carries the canonical basis of the proofs onto the official one. -/
theorem image_canonicalBasis :
    equivOqSL2 q '' Canon.CoordinateSL2.canonicalBasis q =
      QuantumGroup.OqSL2.kashiwaraBasis R q := by
  ext y
  constructor
  · rintro ⟨_, ⟨l, m, n, rfl⟩ | ⟨l, m, n, hm, rfl⟩, rfl⟩
    · exact .inl ⟨l, m, n, by simp⟩
    · exact .inr ⟨l, m, n, hm, by simp⟩
  · rintro (⟨l, m, n, rfl⟩ | ⟨l, m, n, hm, rfl⟩)
    · exact ⟨_, .inl ⟨l, m, n, rfl⟩, by simp⟩
    · exact ⟨_, .inr ⟨l, m, n, hm, rfl⟩, by simp⟩

end OqSL2

section QuantumSLTwo

variable {R : Type u} [CommRing R] (q : Rˣ)

/-- The entries of the other official quantum matrix satisfy the relations of the proofs. -/
theorem eq_of_rel_quantumSLTwo ⦃x y : QuantumSLTwo R q⦄
    (h : Rel q (QuantumSLTwo.gen 0 0 : QuantumSLTwo R q) (QuantumSLTwo.gen 0 1)
      (QuantumSLTwo.gen 1 0) (QuantumSLTwo.gen 1 1) x y) : x = y := by
  have key := fun {x y} (h : QuantumSLTwo.Rel R q x y) => RingQuot.mkAlgHom_rel R h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩
  · simpa using key .ca
  · simpa using key .db
  · simpa using key .ba
  · simpa using key .dc
  · simpa using key .cb
  · simpa using key .ad
  · simpa using key .da

/-- The quantum coordinate algebra of SL(2) of the proofs is isomorphic to the official
`QuantumSLTwo`, by an isomorphism that fixes the four entries of the quantum matrix. -/
def equivQuantumSLTwo : Canon.CoordinateSL2 q ≃ₐ[R] QuantumSLTwo R q :=
  AlgEquiv.ofAlgHom (Canon.CoordinateSL2.lift _ _ _ _ (eq_of_rel_quantumSLTwo q))
    (RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R gen, by
      rintro _ _ ⟨⟩ <;> simp only [map_mul, map_smul, map_add, map_one, FreeAlgebra.lift_ι_apply]
      · exact Canon.CoordinateSL2.eq_of_rel .b_a
      · exact Canon.CoordinateSL2.eq_of_rel .c_a
      · exact Canon.CoordinateSL2.eq_of_rel .d_b
      · exact Canon.CoordinateSL2.eq_of_rel .d_c
      · exact Canon.CoordinateSL2.eq_of_rel .c_b
      · exact Canon.CoordinateSL2.eq_of_rel .a_d
      · exact Canon.CoordinateSL2.eq_of_rel .d_a⟩)
    (RingQuot.ringQuot_ext' R _ _ (FreeAlgebra.hom_ext (funext fun ⟨i, j⟩ => by
      fin_cases i <;> fin_cases j <;> simp [values])))
    (Canon.CoordinateSL2.algHom_ext fun x => by
      rcases x.eq_or with rfl | rfl | rfl | rfl <;> simp [values])

/-- The isomorphism fixes the entries of the quantum matrix. -/
@[simp]
theorem equivQuantumSLTwo_gen (x : Fin 2 × Fin 2) :
    equivQuantumSLTwo q (gen x) = QuantumSLTwo.gen x.1 x.2 := by
  refine (Canon.CoordinateSL2.lift_gen ..).trans ?_
  rcases Canon.CoordinateSL2.Entry.eq_or x with rfl | rfl | rfl | rfl <;> rfl

/-- The comultiplication of the proofs is the official `QuantumSLTwo.comulAlgHom`. -/
theorem comul_equivQuantumSLTwo (x : Canon.CoordinateSL2 q) :
    QuantumSLTwo.comulAlgHom (equivQuantumSLTwo q x) =
      Algebra.TensorProduct.map (equivQuantumSLTwo q).toAlgHom (equivQuantumSLTwo q).toAlgHom
        (Canon.CoordinateSL2.comul x) := by
  suffices h : QuantumSLTwo.comulAlgHom.comp (equivQuantumSLTwo q).toAlgHom =
      (Algebra.TensorProduct.map (equivQuantumSLTwo q).toAlgHom
        (equivQuantumSLTwo q).toAlgHom).comp Canon.CoordinateSL2.comul from DFunLike.congr_fun h x
  refine Canon.CoordinateSL2.algHom_ext fun x => ?_
  rcases x.eq_or with rfl | rfl | rfl | rfl <;>
    simp [Canon.CoordinateSL2.comul, QuantumSLTwo.comulAlgHom, values]

/-- The counit of the proofs is the official `QuantumSLTwo.counitAlgHom`. -/
theorem counit_equivQuantumSLTwo (x : Canon.CoordinateSL2 q) :
    QuantumSLTwo.counitAlgHom (equivQuantumSLTwo q x) = Canon.CoordinateSL2.counit x := by
  suffices h : QuantumSLTwo.counitAlgHom.comp (equivQuantumSLTwo q).toAlgHom =
      Canon.CoordinateSL2.counit from DFunLike.congr_fun h x
  refine Canon.CoordinateSL2.algHom_ext fun x => ?_
  rcases x.eq_or with rfl | rfl | rfl | rfl <;>
    simp [Canon.CoordinateSL2.counit, QuantumSLTwo.counitAlgHom, values]

end QuantumSLTwo

end Published2.Links.CoordinateSL2
