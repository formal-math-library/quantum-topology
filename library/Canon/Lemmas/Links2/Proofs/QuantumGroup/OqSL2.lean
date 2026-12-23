import Canon.Lemmas.QuantumGroup.OqSL2.Coalgebra
import Canon.RingTheory.HopfAlgebra.QuantumSLTwo

/-!
# The two presentations of `O_q(SL(2))`

The algebras `QuantumSLTwo R q` and `QuantumGroup.OqSL2 R q` have the same generators and the same
relations.  The isomorphism that takes each entry of the quantum matrix to the same entry carries
the official comultiplication `QuantumSLTwo.comulAlgHom` to `QuantumGroup.OqSL2.comul`, and the
counits and antipodes correspond as well.

## Main results

* `Published2.Links.OqSL2.equiv`: the isomorphism of algebras.
* `Published2.Links.OqSL2.comul_equiv`: it carries one comultiplication to the other.
* `Published2.Links.OqSL2.counit_equiv`, `Published2.Links.OqSL2.antipode_equiv`: the same for the
  counits and the antipodes.
-/

open QuantumGroup TensorProduct

noncomputable section

namespace Published2.Links.OqSL2

variable {R : Type*} [CommRing R] {q : Rˣ}

/-- A relation of the official quantum group holds between the classes of its two sides. -/
private theorem rel {x y : FreeAlgebra R (Fin 2 × Fin 2)} (h : QuantumSLTwo.Rel R q x y) :
    RingQuot.mkAlgHom R (QuantumSLTwo.Rel R q) x = RingQuot.mkAlgHom R (QuantumSLTwo.Rel R q) y :=
  RingQuot.mkAlgHom_rel R h

variable (R q) in
/-- The two presentations of `O_q(SL(2))` give the same algebra, generator by generator. -/
def equiv : QuantumSLTwo R q ≃ₐ[R] QuantumGroup.OqSL2 R q :=
  AlgEquiv.ofAlgHom
    (RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R fun ij => QuantumGroup.OqSL2.gen ij.1 ij.2, by
      rintro _ _ ⟨⟩ <;> simp only [map_mul, map_smul, map_add, map_one, FreeAlgebra.lift_ι_apply]
      exacts [QuantumGroup.OqSL2.b_mul_a, QuantumGroup.OqSL2.c_mul_a, QuantumGroup.OqSL2.d_mul_b,
        QuantumGroup.OqSL2.d_mul_c, QuantumGroup.OqSL2.b_mul_c.symm,
        QuantumGroup.OqSL2.a_mul_d.trans (by rw [← QuantumGroup.OqSL2.b_mul_c]; rfl),
        QuantumGroup.OqSL2.d_mul_a.trans (by rw [← QuantumGroup.OqSL2.b_mul_c]; rfl)]⟩)
    (QuantumGroup.OqSL2.lift q (QuantumSLTwo.gen 0 0) (QuantumSLTwo.gen 0 1)
      (QuantumSLTwo.gen 1 0) (QuantumSLTwo.gen 1 1)
      (by simpa only [map_mul, map_smul] using! rel (q := q) .ca)
      (by simpa only [map_mul, map_smul] using! rel (q := q) .db)
      (by simpa only [map_mul, map_smul] using! rel (q := q) .ba)
      (by simpa only [map_mul, map_smul] using! rel (q := q) .dc)
      (by simpa only [map_mul] using! (rel (q := q) .cb).symm)
      (sub_eq_iff_eq_add.2 <| by
        simpa only [map_mul, map_smul, map_add, map_one] using! rel (q := q) .ad)
      (sub_eq_iff_eq_add.2 <| by
        have h := rel (q := q) .da
        have h' := rel (q := q) .cb
        simp only [map_mul, map_smul, map_add, map_one] at h h'
        rw [h, h']
        rfl))
    (QuantumGroup.OqSL2.algHom_ext (by simp; rfl) (by simp; rfl) (by simp; rfl) (by simp; rfl))
    (by
      apply RingQuot.ringQuot_ext'
      apply FreeAlgebra.hom_ext
      funext ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp
      exacts [QuantumGroup.OqSL2.lift_a .., QuantumGroup.OqSL2.lift_b ..,
        QuantumGroup.OqSL2.lift_c .., QuantumGroup.OqSL2.lift_d ..])

/-- The isomorphism takes each entry of the quantum matrix to the same entry. -/
@[simp] theorem equiv_gen (i j : Fin 2) :
    equiv R q (QuantumSLTwo.gen i j) = QuantumGroup.OqSL2.gen i j := by
  simp [equiv]

/-- **The two comultiplications of `O_q(SL(2))` agree**: the isomorphism of the two presentations
carries the official comultiplication to the one of `QuantumGroup.OqSL2 R q`. -/
theorem comul_equiv (x : QuantumSLTwo R q) :
    QuantumGroup.OqSL2.comul (equiv R q x) =
      Algebra.TensorProduct.map (equiv R q).toAlgHom (equiv R q).toAlgHom
        (QuantumSLTwo.comulAlgHom x) := by
  have h : QuantumGroup.OqSL2.comul.comp (equiv R q).toAlgHom =
      (Algebra.TensorProduct.map (equiv R q).toAlgHom (equiv R q).toAlgHom).comp
        QuantumSLTwo.comulAlgHom := by
    apply RingQuot.ringQuot_ext'
    apply FreeAlgebra.hom_ext
    funext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [QuantumSLTwo.comulAlgHom]
    exacts [QuantumGroup.OqSL2.comul_a, QuantumGroup.OqSL2.comul_b, QuantumGroup.OqSL2.comul_c,
      QuantumGroup.OqSL2.comul_d]
  exact DFunLike.congr_fun h x

/-- The two counits of `O_q(SL(2))` agree. -/
theorem counit_equiv (x : QuantumSLTwo R q) :
    QuantumGroup.OqSL2.counit (equiv R q x) = QuantumSLTwo.counitAlgHom x := by
  have h : QuantumGroup.OqSL2.counit.comp (equiv R q).toAlgHom = QuantumSLTwo.counitAlgHom := by
    apply RingQuot.ringQuot_ext'
    apply FreeAlgebra.hom_ext
    funext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [QuantumSLTwo.counitAlgHom]
    exacts [QuantumGroup.OqSL2.counit_a, QuantumGroup.OqSL2.counit_b, QuantumGroup.OqSL2.counit_c,
      QuantumGroup.OqSL2.counit_d]
  exact DFunLike.congr_fun h x

/-- The two antipodes of `O_q(SL(2))` agree. -/
theorem antipode_equiv (x : QuantumSLTwo R q) :
    QuantumGroup.OqSL2.antipode (equiv R q x) = (equiv R q).op (QuantumSLTwo.antipodeAlgHom x) := by
  have h : QuantumGroup.OqSL2.antipode.comp (equiv R q).toAlgHom =
      (AlgEquiv.op (equiv R q)).toAlgHom.comp QuantumSLTwo.antipodeAlgHom := by
    apply RingQuot.ringQuot_ext'
    apply FreeAlgebra.hom_ext
    funext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [QuantumSLTwo.antipodeAlgHom]
    exacts [QuantumGroup.OqSL2.antipode_a, QuantumGroup.OqSL2.antipode_b,
      QuantumGroup.OqSL2.antipode_c, QuantumGroup.OqSL2.antipode_d]
  exact DFunLike.congr_fun h x

end Published2.Links.OqSL2

end
