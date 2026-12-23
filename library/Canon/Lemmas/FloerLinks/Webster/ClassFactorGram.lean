import Canon.Lemmas.Crystal.Global.IntegralFormFree
import Canon.Lemmas.QuantumGroup.ShapovalovIntegral

/-!
# The Gram matrix of a module on the canonical basis

The nonzero vectors `b • v` of the canonical basis of `V(λ)` are fixed by the bar involution, so
the q-Shapovalov form on them is the polarization, and modulo `q` they are the monomials of the
crystal. So their Gram matrix has entries in `ℤ[q, q⁻¹]` that are regular at `q = 0`, and it is
the identity matrix there.

## Main results

* `FloerLinks.Webster.exists_basis_orthonormal_at_zero`: such a basis of Lusztig's form.
-/

open QuantumGroup QuantumGroup.IntegrableModule.RootForm
open QuantumGroup.IntegrableModule (Carrier.shapovalov)

open Crystal (regularAtZero evalZero)

open scoped Pointwise

namespace FloerLinks.Webster

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

/-- Two weight vectors of the crystal lattice whose classes are those of monomials are orthonormal
at `q = 0`: the value there is `1` for equal classes and `0` for different ones. -/
theorem polarization_mem_and_evalZero {ξ : I →₀ ℕ} {x y : IntegrableModule.RootForm C n}
    (hx : x ∈ latticePart C n ξ) (hy : y ∈ latticePart C n ξ)
    (hxB : (Submodule.Quotient.mk x : IntegrableModule.RootForm C n ⧸
      (RatFunc.X : RatFunc ℚ) • crystalLattice C n) ∈ crystalImage C n)
    (hyB : (Submodule.Quotient.mk y : IntegrableModule.RootForm C n ⧸
      (RatFunc.X : RatFunc ℚ) • crystalLattice C n) ∈ crystalImage C n) :
    polarization C n x y ∈ regularAtZero ∧
      ((x - y ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n →
          evalZero (polarization C n x y) = 1) ∧
        (x - y ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n →
          evalZero (polarization C n x y) = 0)) := by
  obtain ⟨hx0, w, hw⟩ := mk_mem_crystalImage_iff.1 hxB
  obtain ⟨hy0, w', hw'⟩ := mk_mem_crystalImage_iff.1 hyB
  have hmono : ∀ {z : IntegrableModule.RootForm C n} {v : List I}, z ∈ latticePart C n ξ →
      z ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n →
      z - mono C n v ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n →
      LusztigFree.weight v = ξ ∧ mono C n v ∈ latticePart C n ξ ∧
        mono C n v ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
    intro z v hz hz0 hzv
    have hv : LusztigFree.weight v = ξ := by
      by_contra hne
      exact hz0 (mem_smul_crystalLattice_of_sub_mem C n (Ne.symm hne) hz.2
        (mono_mem_weightSpace C n v) hzv)
    refine ⟨hv, hv ▸ mono_mem_latticePart C n v, fun hc => hz0 ?_⟩
    simpa using add_mem hzv hc
  obtain ⟨hwξ, hwL, hw0⟩ := hmono hx hx0 hw
  obtain ⟨hwξ', hwL', hw0'⟩ := hmono hy hy0 hw'
  have hO := (loopInv C ξ.degree).formRegular n
  refine ⟨hO ξ le_rfl x hx y hy, ?_⟩
  have hval : evalZero (polarization C n x y) =
      evalZero (polarization C n (mono C n w) (mono C n w')) := by
    rw [hO.evalZero_polarization_congr le_rfl hx hy hwL' hw', polarization_symm C n x,
      hO.evalZero_polarization_congr le_rfl hwL' hx hwL hw, polarization_symm C n (mono C n w')]
  have horth := (loopInv C ξ.degree).formOrthonormal n w w'
    (by rw [length_eq_degree_weight, hwξ]) (hwξ.trans hwξ'.symm) hw0 hw0'
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [hval]
    refine horth.1 ?_
    have := add_mem (sub_mem h hw) hw'
    simpa [sub_sub_sub_cancel_left] using this
  · rw [hval]
    refine horth.2 fun hc => h ?_
    have := sub_mem (add_mem hc hw) hw'
    simpa using this

/-- Lusztig's form of `V(λ)` has a basis of weight vectors on which the q-Shapovalov form takes
values in `ℤ[q, q⁻¹]` that are regular at `q = 0` and there form the identity matrix. -/
theorem exists_basis_orthonormal_at_zero [Fintype I] (hC : C.IsFiniteType) :
    ∃ (N : ℕ) (e : Module.Basis (Fin N) (RatFunc ℚ) (IntegrableModule.RootForm C n))
      (deg : Fin N → I →₀ ℕ),
      Submodule.span (laurentSubalgebra ℤ ℚ) (Set.range e) = integralForm C n ∧
      (∀ s, e s ∈ weightSpace C n (deg s)) ∧
      (∀ s t, Carrier.shapovalov C n (e s) (e t) ∈ laurentSubalgebra ℤ ℚ) ∧
      ∀ s t, Carrier.shapovalov C n (e s) (e t) ∈ regularAtZero ∧
        evalZero (Carrier.shapovalov C n (e s) (e t)) = if s = t then 1 else 0 := by
  classical
  have hR7 := global_basis_existence_of_globalInv (loopOutput C)
    (LusztigAlgebraB.toSubmodule_rationalForm_le_iSup C) (LusztigAlgebraB.globalInv C)
    (globalInv C)
  have hcan := LusztigAlgebraB.canonicalBasis_eq_globalBasis (loopOutput C)
    (LusztigAlgebraB.globalInv C)
  have hall := canonical_basis_of C n hR7.2.1 hR7.2.2.2.2.1 hR7.2.2.2.2.2.1
    (hR7.2.2.2.2.2.2 n).1 (hR7.2.2.2.2.2.2 n).2.2.2.2.1 (hR7.2.2.2.2.2.2 n).2.2.2.2.2
    hcan (LusztigAlgebraB.span_int_globalBasis (loopOutput C) (LusztigAlgebraB.globalInv C))
  let ι := {b : LusztigAlgebraB C //
    b ∈ LusztigAlgebraB.canonicalBasis C ∧ b • vector C n ≠ 0}
  let f : ι → IntegrableModule.RootForm C n := fun b => (b : LusztigAlgebraB C) • vector C n
  have hset : {x | ∃ b ∈ LusztigAlgebraB.canonicalBasis C,
      b • vector C n ≠ 0 ∧ x = b • vector C n} = Set.range f := by
    ext x
    exact ⟨fun ⟨b, hb, h0, hx⟩ => ⟨⟨b, hb, h0⟩, hx.symm⟩,
      fun ⟨b, hx⟩ => ⟨b, b.2.1, b.2.2, hx.symm⟩⟩
  have : Finite ι := finite_canonicalBasis_smul_vector_ne_zero C n hC
  have : Fintype ι := Fintype.ofFinite ι
  let E := (Module.Basis.mk hall.1 (by rw [← hset, hall.2.1])).reindex (Fintype.equivFin ι)
  have hE : ∀ s, E s = f ((Fintype.equivFin ι).symm s) := fun s => by
    simp only [E, Module.Basis.reindex_apply, Module.Basis.mk_apply]
    rfl
  have hrange : Set.range E = Set.range f := by
    rw [← (Fintype.equivFin ι).symm.surjective.range_comp f]
    exact congrArg Set.range (funext hE)
  have hglob : ∀ b : ι, f b ∈ globalBasis C n ∧ ∃ ξ, f b ∈ weightSpace C n ξ := fun b => by
    have hb : (b : LusztigAlgebraB C) ∈ LusztigAlgebraB.globalBasis C := hcan ▸ b.2.1
    refine ⟨(smul_vector_mem_globalBasis_or_eq_zero C n (hR7.2.2.2.2.2.2 n).1 hb).resolve_right
      b.2.2, ?_⟩
    obtain ⟨ξ, hξ⟩ := LusztigAlgebraB.exists_mem_weightSpace_of_mem_globalBasis (loopOutput C)
      (LusztigAlgebraB.globalInv C) hb
    exact ⟨ξ, IntegrableModule.smul_vector_mem_weightSpace C n hξ⟩
  choose hmem deg hdeg using hglob
  have hbar : ∀ b, bar C n (f b) = f b := fun b => ((mem_globalBasis_iff C n).1 (hmem b)).2.2.1
  refine ⟨_, E, fun s => deg ((Fintype.equivFin ι).symm s),
    by rw [hrange, ← hset, hall.2.2.2.1], fun s => by rw [hE]; exact hdeg _, fun s t => ?_,
    fun s t => ?_⟩
  · have hint : ∀ s, E s ∈ integralForm C n := fun s => by
      rw [← hall.2.2.2.1, hset, ← hrange]
      exact Submodule.subset_span ⟨s, rfl⟩
    exact shapovalov_mem_laurentSubalgebra C n (hint s) (hint t)
  set a := (Fintype.equivFin ι).symm s with ha
  set b := (Fintype.equivFin ι).symm t with hb
  rw [hE, hE, ← ha, ← hb, shapovalov_apply, hbar]
  have hst : s = t ↔ a = b := (Fintype.equivFin ι).symm.injective.eq_iff.symm
  by_cases hdd : deg a = deg b
  · obtain ⟨hreg, h1, h0⟩ := polarization_mem_and_evalZero C n (ξ := deg a)
      ⟨((mem_globalBasis_iff C n).1 (hmem a)).2.1, hdeg a⟩
      ⟨((mem_globalBasis_iff C n).1 (hmem b)).2.1, hdd ▸ hdeg b⟩
      (mk_mem_crystalImage_of_mem_globalBasis (hmem a))
      (mk_mem_crystalImage_of_mem_globalBasis (hmem b))
    refine ⟨hreg, ?_⟩
    by_cases hab : a = b
    · rw [if_pos (hst.2 hab), h1 (by rw [hab, sub_self]; exact zero_mem _)]
    · rw [if_neg (mt hst.1 hab), h0 fun hc => hab ?_]
      have heq : f a = f b := ((hR7.2.2.2.2.2.2 n).2.1 _
        (mk_mem_crystalImage_of_mem_globalBasis (hmem a))).unique ⟨hmem a, rfl⟩
          ⟨hmem b, ((Submodule.Quotient.eq _).2 hc).symm⟩
      exact hall.1.injective heq
  · rw [polarization_eq_zero_of_mem_weightSpace C n (hdeg a) (hdeg b) hdd,
      if_neg fun h => hdd (by rw [hst.1 h])]
    exact ⟨zero_mem _, Crystal.evalZero_zero⟩

end FloerLinks.Webster
