import Canon.Lemmas.QuantumMatrix.OqSLQuotient
import Canon.RingTheory.HopfAlgebra.QuantumSLTwo

/-!
# The comultiplications of `O_q(M_2)` and `O_q(SL_2)`

The official quantum group `QuantumSLTwo k q` is the quotient of the quantum matrix algebra
`QuantumGroup.OqM k q 2` by the relation `det_q = 1`, generator by generator.  The comultiplication
`QuantumGroup.OqM.comul` descends to this quotient, where it is `QuantumSLTwo.comulAlgHom`.

## Main results

* `toQuantumSLTwo`, `toQuantumSLTwo_surjective`, `toQuantumSLTwo_eq_zero_iff`: the quotient map and
  its kernel, the multiples of `det_q - 1`.
* `comulAlgHom_toQuantumSLTwo`: the quotient map carries one comultiplication to the other.
* `eq_comulAlgHom`: this property determines `QuantumSLTwo.comulAlgHom`.
-/

open QuantumGroup TensorProduct

namespace Published2.Links.MatrixComultiplication

variable {k : Type*} [CommRing k] {q : kˣ}

section Matrix

variable {B : Type*} [Ring B] [Algebra k B] {X : Fin 2 → Fin 2 → B}

/-- The quantum determinant of a matrix of size two. -/
theorem qdet_two (X : Fin 2 → Fin 2 → B) :
    qdet q X = X 0 0 * X 1 1 - ((q⁻¹ : kˣ) : k) • (X 1 0 * X 0 1) := by
  have h : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have h1 : inversions ((1 : Equiv.Perm (Fin 2)) : Fin 2 → Fin 2) = 0 := by decide
  have h2 : inversions (Equiv.swap (0 : Fin 2) 1 : Fin 2 → Fin 2) = 1 := by decide
  rw [qdet, h, Finset.sum_insert (by decide), Finset.sum_singleton, h1, h2]
  simp [sub_eq_add_neg]

/-- The relations of `O_q(SL_2)` in the entries of a matrix: it is a quantum matrix of quantum
determinant `1` exactly when the seven relations of `QuantumSLTwo` hold. -/
theorem isQMatrix_and_qdet_iff : IsQMatrix q X ∧ qdet q X = 1 ↔
    (X 0 1 * X 0 0 = (q : k) • (X 0 0 * X 0 1) ∧ X 1 0 * X 0 0 = (q : k) • (X 0 0 * X 1 0)) ∧
    (X 1 1 * X 0 1 = (q : k) • (X 0 1 * X 1 1) ∧ X 1 1 * X 1 0 = (q : k) • (X 1 0 * X 1 1)) ∧
    X 1 0 * X 0 1 = X 0 1 * X 1 0 ∧ X 0 0 * X 1 1 = 1 + ((q⁻¹ : kˣ) : k) • (X 0 1 * X 1 0) ∧
    X 1 1 * X 0 0 = 1 + (q : k) • (X 0 1 * X 1 0) := by
  have h01 : (0 : Fin 2) < 1 := by decide
  rw [qdet_two, sub_eq_iff_eq_add]
  constructor
  · rintro ⟨h, hd⟩
    have hcb : X 1 0 * X 0 1 = X 0 1 * X 1 0 := (h.anti h01 h01).symm
    rw [hcb] at hd
    refine ⟨⟨h.row 0 h01, h.col h01 0⟩, ⟨h.col h01 1, h.row 1 h01⟩, hcb, hd, ?_⟩
    have h1 := h.diag h01 h01
    rw [hd, sub_smul] at h1
    rw [← sub_eq_iff_eq_add, eq_comm, ← add_right_cancel_iff, h1]
    abel
  · rintro ⟨⟨ba, ca⟩, ⟨db, dc⟩, cb, ad, da⟩
    have hlt : ∀ {i j : Fin 2}, i < j → i = 0 ∧ j = 1 := by decide
    refine ⟨⟨fun i k l hkl => ?_, fun i j k hij => ?_, fun i j k l hij hkl => ?_,
      fun i j k l hij hkl => ?_⟩, by rw [ad, cb]⟩
    · obtain ⟨rfl, rfl⟩ := hlt hkl
      fin_cases i
      exacts [ba, dc]
    · obtain ⟨rfl, rfl⟩ := hlt hij
      fin_cases k
      exacts [ca, db]
    · obtain ⟨rfl, rfl⟩ := hlt hij
      obtain ⟨rfl, rfl⟩ := hlt hkl
      exact cb.symm
    · obtain ⟨rfl, rfl⟩ := hlt hij
      obtain ⟨rfl, rfl⟩ := hlt hkl
      rw [ad, da, sub_smul]
      abel

end Matrix

/-- The generators of the official quantum group form a quantum matrix of quantum determinant
`1`. -/
theorem isQMatrix_gen_and_qdet :
    IsQMatrix q (QuantumSLTwo.gen : Fin 2 → Fin 2 → QuantumSLTwo k q) ∧
      qdet q (QuantumSLTwo.gen : Fin 2 → Fin 2 → QuantumSLTwo k q) = 1 := by
  have h {a b : FreeAlgebra k (Fin 2 × Fin 2)} (h : QuantumSLTwo.Rel k q a b) :=
    RingQuot.mkAlgHom_rel k h
  refine isQMatrix_and_qdet_iff.2 ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · simpa only [map_mul, map_smul] using h .ba
  · simpa only [map_mul, map_smul] using h .ca
  · simpa only [map_mul, map_smul] using h .db
  · simpa only [map_mul, map_smul] using h .dc
  · simpa only [map_mul] using h .cb
  · simpa only [map_mul, map_smul, map_add, map_one] using h .ad
  · simpa only [map_mul, map_smul, map_add, map_one] using h .da

variable (k q) in
/-- The official quantum group is the quantum group `O_q(SL_n)` for `n = 2`, generator by
generator. -/
def oqSLEquiv : (OqSL k q 2).1 ≃ₐ[k] QuantumSLTwo k q :=
  AlgEquiv.ofAlgHom (OqSL.lift QuantumSLTwo.gen (rel_iff.2 isQMatrix_gen_and_qdet))
    (RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k fun ij => OqSL.x ij.1 ij.2, by
      obtain ⟨⟨ba, ca⟩, ⟨db, dc⟩, cb, ad, da⟩ := isQMatrix_and_qdet_iff.1
        ⟨OqSL.isQMatrix_x (R := k) (q := q) (n := 2), OqSL.qdet_x⟩
      rintro _ _ ⟨⟩ <;> simp only [map_mul, map_smul, map_add, map_one, FreeAlgebra.lift_ι_apply]
      exacts [ba, ca, db, dc, cb, ad, da]⟩)
    (by
      apply RingQuot.ringQuot_ext'
      apply FreeAlgebra.hom_ext
      funext ij
      simp [OqSL.lift_x])
    (OqSL.hom_ext fun i j => by simp [OqSL.lift_x])

/-- The quotient map from the quantum matrix algebra `O_q(M_2)` to the official quantum group. -/
def toQuantumSLTwo : OqM k q 2 →ₐ[k] QuantumSLTwo k q :=
  (oqSLEquiv k q).toAlgHom.comp OqM.toOqSL

/-- The quotient map sends the matrix of generators to the matrix of generators. -/
@[simp] theorem toQuantumSLTwo_x (i j : Fin 2) :
    toQuantumSLTwo (OqM.x i j : OqM k q 2) = QuantumSLTwo.gen i j :=
  (congrArg (oqSLEquiv k q) (OqM.toOqSL_x i j)).trans (OqSL.lift_x _ _ i j)

/-- The quotient map is surjective. -/
theorem toQuantumSLTwo_surjective :
    Function.Surjective (toQuantumSLTwo : OqM k q 2 → QuantumSLTwo k q) :=
  (oqSLEquiv k q).surjective.comp OqM.toOqSL_surjective

/-- The kernel of the quotient map consists of the multiples of `det_q - 1`. -/
theorem toQuantumSLTwo_eq_zero_iff {a : OqM k q 2} :
    toQuantumSLTwo a = 0 ↔ ∃ b, a = (OqM.det k q 2 - 1) * b :=
  (map_eq_zero_iff _ (oqSLEquiv k q).injective).trans OqM.toOqSL_eq_zero_iff

/-- **The comultiplication of `O_q(M_2)` induces that of the official quantum group** on the
quotient by `det_q = 1`. -/
theorem comulAlgHom_toQuantumSLTwo (a : OqM k q 2) :
    QuantumSLTwo.comulAlgHom (toQuantumSLTwo a) =
      Algebra.TensorProduct.map toQuantumSLTwo toQuantumSLTwo (OqM.comul a) := by
  have h : QuantumSLTwo.comulAlgHom.comp (toQuantumSLTwo (k := k) (q := q)) =
      (Algebra.TensorProduct.map toQuantumSLTwo toQuantumSLTwo).comp OqM.comul :=
    OqM.hom_ext (B := QuantumSLTwo k q ⊗[k] QuantumSLTwo k q) fun i j => by
      simp [OqM.comul_x, QuantumSLTwo.comulAlgHom]
  exact DFunLike.congr_fun h a

/-- The comultiplication of `O_q(M_2)` determines that of the official quantum group. -/
theorem eq_comulAlgHom {f : QuantumSLTwo k q → QuantumSLTwo k q ⊗[k] QuantumSLTwo k q}
    (hf : ∀ a : OqM k q 2, f (toQuantumSLTwo a) =
      Algebra.TensorProduct.map toQuantumSLTwo toQuantumSLTwo (OqM.comul a)) :
    f = QuantumSLTwo.comulAlgHom :=
  funext fun b => by
    obtain ⟨a, rfl⟩ := toQuantumSLTwo_surjective b
    rw [hf, comulAlgHom_toQuantumSLTwo]

end Published2.Links.MatrixComultiplication
