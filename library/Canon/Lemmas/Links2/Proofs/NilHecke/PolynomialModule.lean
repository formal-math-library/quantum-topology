import Canon.Lemmas.Checks.NilHecke.PolynomialModule
import Canon.Lemmas.NilHecke.SmallPlus.Generators

/-!
# The polynomials over the nilHecke algebra: the proofs' versions and the official ones

The proofs let the nilHecke algebra on `n` strands act on the polynomials in `n` variables by
`NilHecke.strandRepHom`, over a field also by `NilHecke.polyRep`, and make the polynomials a p-DG
module `NilHecke.balancedPoly`.  The official action is `NilHeckeAlgebra.polynomialRep`, for one
strand and more; the official p-DG module `P_n(α)` is described by `NilHecke.IsPolynomialModule`.

## Main results

* `strandRepHom_eq_polynomialRep`, `polyRep_eq_polynomialRep`: the actions agree for every positive
  number of strands.
* `strandRepHom_zero`: without strands the proofs' action is that of the ground ring by scalars.
* `isPolynomialModule_iff`: a p-DG module is `P_n(α)`, with `α i = i + 1 - n`, exactly if it has the
  structure of `NilHecke.balancedPoly`.
* `isPolynomialModule_iff_exists_iso`: over the algebra of the proofs this means that it is
  isomorphic to `NilHecke.balancedPoly`.
* `isPolynomialModule_balancedPoly_iff`: `NilHecke.balancedPoly` is `P_n(α)` for no other `α`.
-/

noncomputable section

open CategoryTheory MvPolynomial NilHecke

namespace Published2.Links.NilHecke

universe u

section Action

variable (k : Type*) [CommRing k] [IsDomain k]

/-- On `m + 1` strands the proofs' action of the nilHecke algebra on polynomials is the official
one, for every `m` and every domain `k`: the isomorphism `strandEquiv` of the two presented algebras
sends dots to the generators `x i` and crossings to the generators `∂ j`, and every element acts on
polynomials as its image does. -/
theorem strandRepHom_eq_polynomialRep (m : ℕ) :
    (∀ i, strandEquiv k m (dot k i) = NilHeckeAlgebra.x k i) ∧
      (∀ j, strandEquiv k m (crossing k j) = NilHeckeAlgebra.u k j) ∧
        ∀ a, strandRepHom k (m + 1) a = NilHeckeAlgebra.polynomialRep k m (strandEquiv k m a) := by
  refine ⟨strandEquiv_dot k m, strandEquiv_crossing k m, fun a => ?_⟩
  rw [← strandRepHom_unique (ρ := (NilHeckeAlgebra.polynomialRep k m).comp
    (strandEquiv k m).toAlgHom) (fun i => ?_) fun j P => ?_]
  · rfl
  · rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, strandEquiv_dot,
      ← NilHeckeAlgebra.polynomialInclusion_X_eq_x,
      NilHeckeAlgebra.polynomialRep_polynomialInclusion]
  · rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, strandEquiv_crossing,
      NilHeckeAlgebra.polynomialRep_u_eq_divDiff]
    exact NilHeckeAlgebra.sub_mul_divDiff k j P

/-- Without strands, a case that the official action leaves out, every element of the algebra is a
scalar and acts as this scalar. -/
theorem strandRepHom_zero (a : StrandAlgebra k 0) :
    ∃! c : k, a = algebraMap k _ c ∧ strandRepHom k 0 a = c • LinearMap.id := by
  obtain ⟨e⟩ := exists_strandEquiv_zero k
  have ha : a = algebraMap k _ (e a) := e.injective (by simp)
  refine ⟨e a, ⟨ha, ?_⟩, fun c hc => ?_⟩
  · conv_lhs => rw [ha, AlgHom.commutes]
    rfl
  · rw [hc.1, AlgEquiv.commutes]
    rfl

end Action

section Iso

variable {k : Type u} [Field k] {p : ℕ} {δ : ℤ} {A : PDG.Alg k p δ}

/-- A bijection between p-DG modules is an isomorphism exactly if it respects the action, the
differentials and the degrees. -/
theorem exists_iso_iff (M N : PDG.Mod A) (e : M.carrier ≃+ N.carrier) :
    (∃ f : M ≅ N, ∀ x, f.hom.toLinearMap x = e x) ↔
      (∀ (a : A.carrier) x, e (a • x) = a • e x) ∧ (∀ x, e (M.d x) = N.d (e x)) ∧
        ∀ i x, x ∈ M.grading i ↔ e x ∈ N.grading i := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨fun a x => ?_, fun x => ?_, fun i x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
    · rw [← hf, ← hf, map_smul]
    · rw [← hf, ← hf, f.hom.map_d]
    · rw [← hf]
      exact f.hom.map_mem i x hx
    · rw [← hf] at hx
      have h : f.inv.toLinearMap (f.hom.toLinearMap x) = x :=
        LinearMap.congr_fun (congrArg PDG.Mod.Hom.toLinearMap f.hom_inv_id) x
      exact h ▸ f.inv.map_mem i _ hx
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨PDG.Mod.isoOfEquiv e h₁ (fun i x => (h₃ i x).symm) h₂, fun x => rfl⟩

end Iso

section Field

variable {k : Type u} [Field k]

variable (k) in
/-- The action by which the proofs make the polynomials in `m + 1` variables a p-DG module is the
official one, for every `m` and every field `k`: the isomorphism `strandEquiv` of the two presented
algebras sends dots to the generators `x i` and crossings to the generators `∂ j`, and every element
acts on polynomials as its image does. -/
theorem polyRep_eq_polynomialRep (m : ℕ) :
    (∀ i, strandEquiv k m (dot k i) = NilHeckeAlgebra.x k i) ∧
      (∀ j, strandEquiv k m (crossing k j) = NilHeckeAlgebra.u k j) ∧
        ∀ a, polyRep a = NilHeckeAlgebra.polynomialRep k m (strandEquiv k m a) :=
  ⟨strandEquiv_dot k m, strandEquiv_crossing k m, fun _ => rfl⟩

variable {p : ℕ} [Fact p.Prime] [CharP k p] {n : ℕ}

/-- A p-DG module `P` over a p-DG algebra `A` that is the nilHecke algebra by way of `φ` is the
official polynomial module with the coefficients `i + 1 - n`, by way of `e`, exactly if `e` carries
its action, its differential and its degrees to those of the proofs' module `balancedPoly`. -/
theorem isPolynomialModule_iff {A : PDG.Alg k p 2} (φ : StrandAlgebra k n ≃ₐ[k] A.carrier)
    (P : PDG.Mod A) (e : P.carrier ≃ₗ[k] MvPolynomial (Fin n) k) :
    IsPolynomialModule φ (fun i : Fin n => ((i : ℕ) : k) + 1 - n) P e ↔
      (∀ x v, e (φ x • v) = (balancedPoly k p n).isModule.smul x (e v)) ∧
        (∀ v, e (P.d v) = (balancedPoly k p n).d (e v)) ∧
          ∀ i v, v ∈ P.grading i ↔ e v ∈ (balancedPoly k p n).grading i := by
  constructor
  · intro h
    exact ⟨Checks.NilHecke.apply_smul h, h.d_eq, fun i v =>
      (h.mem_grading i v).trans (balancedPoly_grading_iff k n i (e v)).symm⟩
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨fun i v => ?_, fun j v => ?_, h₂, fun i v =>
      (h₃ i v).trans (balancedPoly_grading_iff k n i (e v))⟩
    · exact (h₁ _ v).trans (LinearMap.congr_fun (strandRepHom_dot i) (e v))
    · rw [h₁]
      exact strandRepHom_crossing j (e v)

/-- A p-DG module over the nilHecke algebra of the proofs is the official polynomial module with the
coefficients `i + 1 - n`, by way of `e`, exactly if `e` is an isomorphism of p-DG modules from it to
the proofs' module `balancedPoly`. -/
theorem isPolynomialModule_iff_exists_iso (P : PDG.Mod (dotSquareAlg k p n))
    (e : P.carrier ≃ₗ[k] MvPolynomial (Fin n) k) :
    IsPolynomialModule AlgEquiv.refl (fun i : Fin n => ((i : ℕ) : k) + 1 - n) P e ↔
      ∃ f : P ≅ balancedPoly k p n, ∀ v, f.hom.toLinearMap v = e v :=
  (isPolynomialModule_iff AlgEquiv.refl P e).trans
    (exists_iso_iff P (balancedPoly k p n) e.toAddEquiv).symm

/-- The proofs' module `balancedPoly` is the official polynomial module `P_n(α)` exactly for the
coefficients `α i = i + 1 - n`. -/
theorem isPolynomialModule_balancedPoly_iff (α : Fin n → k) :
    IsPolynomialModule (A := dotSquareAlg k p n) AlgEquiv.refl α (balancedPoly k p n)
      (LinearEquiv.refl k _) ↔ α = fun i : Fin n => ((i : ℕ) : k) + 1 - n := by
  have h₀ : IsPolynomialModule (A := dotSquareAlg k p n) AlgEquiv.refl
      (fun i : Fin n => ((i : ℕ) : k) + 1 - n) (balancedPoly k p n) (LinearEquiv.refl k _) :=
    (isPolynomialModule_iff_exists_iso _ _).2 ⟨Iso.refl _, fun _ => rfl⟩
  refine ⟨fun h => ?_, fun h => h ▸ h₀⟩
  generalize (fun i : Fin n => ((i : ℕ) : k) + 1 - n) = β at h₀ ⊢
  have h₁ := (h.d_eq (1 : MvPolynomial (Fin n) k)).symm.trans (h₀.d_eq 1)
  classical
  funext i
  simpa [coeff_sum, coeff_C_mul, coeff_X, Finsupp.single_eq_single_iff] using
    congrArg (coeff (Finsupp.single i 1)) h₁

end Field

end Published2.Links.NilHecke
