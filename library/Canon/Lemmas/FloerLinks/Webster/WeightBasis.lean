/-
A weight basis of Lusztig's integral form through the highest and the lowest weight vector.
-/
import Canon.Lemmas.Crystal.ExtremalGlobal
import Canon.Lemmas.Crystal.ExtremalWord
import Canon.Lemmas.Crystal.Global.IntegralFormFree
import Canon.Lemmas.Crystal.GlobalBasis

/-!
# A weight basis of the integral form of `V(λ)`

For a Cartan datum of finite type the nonzero vectors `b • v_λ` of the canonical basis are a
basis of `V(λ)` over `ℚ(q)` that spans Lusztig's form over `ℤ[q, q⁻¹]`.  They are weight
vectors, `v_λ` is one of them, and so is the extremal vector of the lowest weight.

## Main result

* `FloerLinks.Webster.exists_weightBasis`.
-/

open QuantumGroup

namespace FloerLinks.Webster

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) (n : I → ℕ)

/-- For a reduced word `w` of the longest element, `V(λ)` has a basis of weight vectors spanning
the integral form over `ℤ[q, q⁻¹]`, containing the highest weight vector and the extremal vector
of `w` read backwards. -/
theorem exists_weightBasis (hC : C.IsFiniteType) {w : List I} (hw : C.IsLongestWord w) :
    ∃ (N : ℕ) (e : Module.Basis (Fin N) (RatFunc ℚ) (IntegrableModule.RootForm C n))
      (deg : Fin N → I →₀ ℕ) (top low : Fin N),
      (∀ s, e s ∈ IntegrableModule.RootForm.weightSpace C n (deg s)) ∧
      Submodule.span (laurentSubalgebra ℤ ℚ) (Set.range e) =
        IntegrableModule.RootForm.integralForm C n ∧
      e top = IntegrableModule.RootForm.vector C n ∧
      e low = IntegrableModule.RootForm.extremalVector C n w.reverse := by
  classical
  let S := {b : LusztigAlgebraB C //
    b ∈ LusztigAlgebraB.canonicalBasis C ∧ b • IntegrableModule.RootForm.vector C n ≠ 0}
  have : Finite S :=
    IntegrableModule.RootForm.finite_canonicalBasis_smul_vector_ne_zero C n hC
  have hR7 := global_basis_existence_of_globalInv
    (IntegrableModule.RootForm.loopOutput C)
    (LusztigAlgebraB.toSubmodule_rationalForm_le_iSup C) (LusztigAlgebraB.globalInv C)
    (IntegrableModule.RootForm.globalInv C)
  have hcan := LusztigAlgebraB.canonicalBasis_eq_globalBasis
    (IntegrableModule.RootForm.loopOutput C) (LusztigAlgebraB.globalInv C)
  have hbasis := IntegrableModule.RootForm.canonical_basis_of C n hR7.2.1 hR7.2.2.2.2.1
    hR7.2.2.2.2.2.1 (hR7.2.2.2.2.2.2 n).1 (hR7.2.2.2.2.2.2 n).2.2.2.2.1
    (hR7.2.2.2.2.2.2 n).2.2.2.2.2 hcan
    (LusztigAlgebraB.span_int_globalBasis (IntegrableModule.RootForm.loopOutput C)
      (LusztigAlgebraB.globalInv C))
  let v : S → IntegrableModule.RootForm C n :=
    fun b => (b : LusztigAlgebraB C) • IntegrableModule.RootForm.vector C n
  have hspan : ⊤ ≤ Submodule.span (RatFunc ℚ) (Set.range v) := by
    rw [← hbasis.2.1]
    exact Submodule.span_mono fun x ⟨b, hb, h0, hx⟩ => ⟨⟨b, hb, h0⟩, hx.symm⟩
  let e₀ := Module.Basis.mk (v := v) hbasis.1 hspan
  let g := Finite.equivFin S
  have hdeg : ∀ b : S, ∃ ν, v b ∈ IntegrableModule.RootForm.weightSpace C n ν := fun b => by
    obtain ⟨ν, hν⟩ := (LusztigAlgebraB.canonicalBasis_subset_signedBasis C b.2.1).1
    exact ⟨ν, IntegrableModule.smul_vector_mem_weightSpace C n hν⟩
  choose ν hν using hdeg
  obtain ⟨G, hG, hGx⟩ := IntegrableModule.RootForm.exists_smul_vector_eq_of_mem_globalBasis C n
    hR7.2.1 (hR7.2.2.2.2.2.2 n).1
    (IntegrableModule.RootForm.prod_map_braidOpInv_vector_mem_globalBasis C n hC
      (CartanDatum.IsLongestWord.reverse C hw).1)
  rw [IntegrableModule.RootForm.prod_braidOpInv_vector C n hC
    (CartanDatum.IsLongestWord.reverse C hw).1] at hGx
  have hne : G • IntegrableModule.RootForm.vector C n ≠ 0 := hGx ▸
    IntegrableModule.RootForm.extremalVector_ne_zero C n hC
      (CartanDatum.IsLongestWord.reverse C hw).1
  have htop : (1 : LusztigAlgebraB C) • IntegrableModule.RootForm.vector C n ≠ 0 := by
    rw [one_smul]
    exact IntegrableModule.vector_ne_zero C n
  have hrange : Set.range (e₀.reindex g) = Set.range v := by
    rw [Module.Basis.range_reindex, Module.Basis.coe_mk]
  refine ⟨_, e₀.reindex g, ν ∘ g.symm,
    g ⟨1, LusztigAlgebraB.one_mem_canonicalBasis C, htop⟩, g ⟨G, hcan ▸ hG, hne⟩,
    fun s => ?_, ?_, ?_, ?_⟩
  · rw [Module.Basis.reindex_apply, Module.Basis.mk_apply]
    exact hν (g.symm s)
  · rw [hrange]
    exact (IntegrableModule.RootForm.linearIndependent_and_span_canonicalBasis_smul_vector C n).2
  · rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.mk_apply]
    exact one_smul _ _
  · rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply, Module.Basis.mk_apply]
    exact hGx

end FloerLinks.Webster
