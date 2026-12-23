/-
Khovanov modules of the size of the algebra of their marked points.
-/
import Canon.Lemmas.FloerLinks.Detection.Reduction.SquareZero
import Canon.Lemmas.Khovanov.Basepoint.Invariance
import Mathlib.Algebra.MvPolynomial.Rename

/-!
# Khovanov modules of rank one

The Khovanov homology of a diagram with points `p` is said to have rank one when it has the
dimension of the algebra of these points and the product of all of them acts by a map that is not
zero.  This depends only on the module; two of the points then act freely.

## Main results

* `FloerLinks.Detection.Reduction.HasRankOne`: the property.
* `FloerLinks.Detection.Reduction.HasRankOne.of_linearEquiv`: it passes along isomorphisms.
* `FloerLinks.Detection.Reduction.HasRankOne.free_pair`: two of the points act freely.
-/

namespace FloerLinks.Detection.Reduction

open KhovanovB Diagram MvPolynomial

variable {K : Type} [Field K] {D D' : PD} {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The homology has the dimension of the algebra of the points and their product acts by a map
that is not zero. -/
def HasRankOne (K : Type) [Field K] (D : PD) (p : ι → D.Edge) : Prop :=
  Module.finrank K (TotalHomology K D) = 2 ^ Fintype.card ι ∧
    basepointHom K D p (∏ i, X i) ≠ 0

omit [Fintype ι] in
/-- The square of a variable acts by zero. -/
theorem basepointHom_X_mul_self (p : ι → D.Edge) (i : ι) :
    basepointHom K D p (X i * X i) = 0 := by
  rw [map_mul, basepointHom_X, basepointAction_sq]

omit [Fintype ι] in
/-- The scalars act on the module of the points as on homology. -/
theorem isScalarTower_basepointModule (p : ι → D.Edge) :
    letI := basepointModule K D p
    IsScalarTower K (BasepointAlgebra K ι) (TotalHomology K D) := by
  let := basepointModule K D p
  refine IsScalarTower.of_algebraMap_smul (R := K) (A := BasepointAlgebra K ι)
    fun (r : K) (z : TotalHomology K D) => ?_
  show basepointHom K D p (C r) z = r • z
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  rfl

omit [Fintype ι] in
/-- A change of the names of the points renames the variables. -/
theorem basepointHom_comp {ι' : Type*} (p : ι → D.Edge) (π : ι' → ι)
    (f : MvPolynomial ι' K) :
    basepointHom K D (p ∘ π) f = basepointHom K D p (rename π f) := by
  refine AlgHom.congr_fun (φ₁ := basepointHom K D (p ∘ π))
    (φ₂ := (basepointHom K D p).comp (rename π)) (MvPolynomial.algHom_ext fun i => ?_) f
  rw [basepointHom_X, AlgHom.comp_apply, rename_X, basepointHom_X]
  rfl

/-- The property does not depend on the names of the points. -/
theorem HasRankOne.comp_equiv {p : ι → D.Edge} (h : HasRankOne K D p) (π : κ ≃ ι) :
    HasRankOne K D (p ∘ π) := by
  refine ⟨by rw [Fintype.card_congr π]; exact h.1, ?_⟩
  rw [basepointHom_comp, map_prod]
  simp only [rename_X]
  rw [Equiv.prod_comp π fun i => (X i : MvPolynomial ι K)]
  exact h.2

/-- The property passes along isomorphisms of the modules. -/
theorem HasRankOne.of_linearEquiv {p : ι → D.Edge} {p' : ι → D'.Edge} (h : HasRankOne K D p)
    (hΦ : letI := basepointModule K D p; letI := basepointModule K D' p'
      Nonempty (TotalHomology K D ≃ₗ[BasepointAlgebra K ι] TotalHomology K D')) :
    HasRankOne K D' p' := by
  let := basepointModule K D p
  let := basepointModule K D' p'
  have := isScalarTower_basepointModule (K := K) p
  have := isScalarTower_basepointModule (K := K) p'
  obtain ⟨Φ⟩ := hΦ
  refine ⟨(LinearEquiv.finrank_eq (Φ.restrictScalars K)).symm.trans h.1, fun h0 => h.2 ?_⟩
  refine LinearMap.ext fun z => Φ.injective ?_
  rw [LinearMap.zero_apply, map_zero]
  refine (Φ.map_smul (Ideal.Quotient.mk _ (∏ i, X i)) z).trans ?_
  exact LinearMap.congr_fun h0 (Φ z)

/-- **Two points act freely** when the module has rank one. -/
theorem HasRankOne.free_pair {p : ι → D.Edge} (h : HasRankOne K D p) {i j : ι} (hij : i ≠ j) :
    letI := basepointModule K D ![p i, p j]
    Module.Free (BasepointAlgebra K (Fin 2)) (TotalHomology K D) := by
  classical
  let := basepointModule K D ![p i, p j]
  have := isScalarTower_basepointModule (K := K) ![p i, p j]
  have : FiniteDimensional K (TotalHomology K D) :=
    Module.finite_of_finrank_pos (by rw [h.1]; positivity)
  obtain ⟨v, hv⟩ : ∃ v, basepointHom K D p (∏ k, X k) v ≠ 0 := by
    by_contra hn
    push Not at hn
    exact h.2 (LinearMap.ext hn)
  have hli := linearIndependent_monomial_apply (basepointHom K D p)
    (basepointHom_X_mul_self p) (fun _ : Unit => v) (LinearIndependent.of_subsingleton () hv)
  let S := {T : Finset ι // i ∉ T ∧ j ∉ T}
  refine free_of_pair (fun T : S => basepointHom K D p (∏ k ∈ T.1, X k) v) ?_ ?_
  · have hinj : Function.Injective fun T : S => ((insert i (insert j T.1) : Finset ι), ()) := by
      rintro ⟨T, hTi, hTj⟩ ⟨T', hT'i, hT'j⟩ he
      have he := congrArg (fun z : Finset ι × Unit => (z.1.erase i).erase j) he
      exact Subtype.ext (by
        simpa [Finset.erase_insert, hTi, hTj, hT'i, hT'j, hij, hij.symm] using he)
    convert hli.comp _ hinj with T
    show basepointHom K D ![p i, p j] (X 0 * X 1) _ = _
    simp only [Function.comp_apply]
    rw [map_mul, basepointHom_X, basepointHom_X, Finset.prod_insert (by simp [hij, T.2.1]),
      Finset.prod_insert T.2.2, map_mul, map_mul, basepointHom_X, basepointHom_X]
    rfl
  · rw [h.1]
    have hs : Fintype.card S = 2 ^ (Fintype.card ι - 2) := by
      rw [Fintype.card_subtype]
      have : (Finset.univ.filter fun T : Finset ι => i ∉ T ∧ j ∉ T) =
          ({i, j} : Finset ι)ᶜ.powerset := by
        ext T
        simp [Finset.subset_iff]
        grind
      rw [this, Finset.card_powerset, Finset.card_compl, Finset.card_pair hij]
    have h2 : 2 ≤ Fintype.card ι := Fintype.one_lt_card_iff.2 ⟨i, j, hij⟩
    rw [hs, show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_add, Nat.add_sub_cancel' h2]

end FloerLinks.Detection.Reduction
