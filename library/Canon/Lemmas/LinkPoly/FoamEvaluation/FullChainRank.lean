/-
The graded rank of the chains over all polynomials.
-/
import Canon.Lemmas.Checks.FoamScalars
import Canon.Lemmas.LinkPoly.FoamEvaluation.BoundedComplex
import Canon.Lemmas.LinkPoly.FoamEvaluation.ChainDegrees
import Canon.Lemmas.LinkPoly.FoamEvaluation.GradedDescent
import Canon.LinkPoly.FoamEvaluation.Homology
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# The graded rank of the chains over all polynomials

Robert and Wagner take the state spaces over the ring of all polynomials in the pigments, the
library over the symmetric ones.  The chains of a diagram have the same graded rank.

* `GlFoam.fullPart`: the grading of the state space over all polynomials.
* `GlFoam.DrawnDiagram.hasChainRank_iff_allPolynomials`: the two graded ranks agree.
-/

open scoped TensorProduct
open Checks.FoamScalars (FullStateSpace)

noncomputable section

namespace GlFoam

set_option maxSynthPendingDepth 3

/-- An extension of the scalars of every factor of a product is one of the product. -/
theorem exists_equiv_pi {A B R : Type} [CommRing A] [CommRing B] [Algebra A B] [Fintype R]
    [DecidableEq R] {M F : R → Type} [∀ r, AddCommGroup (M r)] [∀ r, Module A (M r)]
    [∀ r, AddCommGroup (F r)] [∀ r, Module B (F r)] (e : ∀ r, F r ≃ₗ[B] B ⊗[A] M r) :
    ∃ E : (∀ r, F r) ≃ₗ[B] B ⊗[A] (∀ r, M r),
      ∀ q x, E.symm (q ⊗ₜ x) = fun r => (e r).symm (q ⊗ₜ x r) :=
  ⟨(LinearEquiv.piCongrRight e).trans (TensorProduct.piRight A B B M).symm, fun _ _ => rfl⟩

/-- A linear map that takes the generators of submodules of the factors to a submodule takes the
elements of the product with components in these submodules there. -/
theorem map_mem_of_pi {k K R : Type} [CommRing k] [AddCommGroup K] [Module k K] [Fintype R]
    [DecidableEq R] {F : R → Type} [∀ r, AddCommGroup (F r)] [∀ r, Module k (F r)]
    (φ : (∀ r, F r) →ₗ[k] K) {S : ∀ r, Set (F r)} {P : Submodule k K}
    (h : ∀ r, ∀ s ∈ S r, φ (Pi.single r s) ∈ P) {x : ∀ r, F r}
    (hx : ∀ r, x r ∈ Submodule.span k (S r)) : φ x ∈ P := by
  rw [← Finset.univ_sum_single x, map_sum]
  exact sum_mem fun r _ =>
    (Submodule.span_le (p := P.comap (φ ∘ₗ LinearMap.single k F r))).2 (h r) (hx r)

section Tensor

variable {k A B M F : Type} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  [Algebra A B] [IsScalarTower k A B] [AddCommGroup M] [Module A M] [Module k M]
  [IsScalarTower k A M] [AddCommGroup F] [Module B F] [Module k F] [IsScalarTower k B F]
  (e : F ≃ₗ[B] B ⊗[A] M)

/-- The scalars move out of an extension of scalars. -/
theorem symm_one_tmul_smul (p : A) (x : M) :
    e.symm (1 ⊗ₜ (p • x)) = algebraMap A B p • e.symm (1 ⊗ₜ x) := by
  rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one, TensorProduct.tmul_smul,
    TensorProduct.smul_tmul', Algebra.smul_def, mul_one]

/-- The elements of a span stay in a submodule after an extension of scalars. -/
theorem symm_one_tmul_mem {S : Set M} {P : Submodule k F} (h : ∀ x ∈ S, e.symm (1 ⊗ₜ x) ∈ P)
    {x : M} (hx : x ∈ Submodule.span k S) : e.symm (1 ⊗ₜ x) ∈ P := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => simpa [TensorProduct.tmul_add] using Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [← algebraMap_smul A c x, symm_one_tmul_smul, ← IsScalarTower.algebraMap_apply,
      algebraMap_smul]
    exact Submodule.smul_mem _ c hx
  | mem x hx => exact h x hx

end Tensor

variable (N : ℕ) (k : Type) [CommRing k]

/-- The part of degree `j` of the state space over all polynomials: it is spanned by the classes of
the foams with homogeneous decorations times homogeneous polynomials, the degree of such a product
being twice that of the polynomial plus that of the foam. -/
def fullPart (Γ : PlaneWeb) (j : ℤ) : Submodule k (FullStateSpace N k Γ) :=
  Submodule.span k {x | ∃ (p : MvPolynomial (Fin N) k) (d : ℕ) (F : FoamBetween PlaneWeb.empty Γ),
    p.IsHomogeneous d ∧ F.toDecoratedFoam.IsHomogeneous ∧
      2 * (d : ℤ) + F.toDecoratedFoam.degree N = j ∧
        p • (Submodule.Quotient.mk (Finsupp.single F 1) : FullStateSpace N k Γ) = x}

variable {N k} in
/-- The extension of scalars keeps the degrees. -/
theorem mem_fullPart_of_mem_part {Γ : PlaneWeb}
    (e : FullStateSpace N k Γ ≃ₗ[MvPolynomial (Fin N) k]
      MvPolynomial (Fin N) k ⊗[SymPoly N k] StateSpace N k Γ)
    (he : ∀ F : FoamBetween PlaneWeb.empty Γ,
      e (Submodule.Quotient.mk (Finsupp.single F 1)) = 1 ⊗ₜ StateSpace.foamClass N k F) {j : ℤ}
    {x : StateSpace N k Γ} (hx : x ∈ StateSpace.part N k Γ j) :
    e.symm (1 ⊗ₜ x) ∈ fullPart N k Γ j := by
  refine symm_one_tmul_mem e ?_ hx
  rintro _ ⟨p, d, F, hp, hF, hj, rfl⟩
  exact Submodule.subset_span ⟨p, d, F, hp, hF, hj, ((symm_one_tmul_smul e p _).trans
    (congrArg _ ((LinearEquiv.symm_apply_eq e).2 (he F).symm))).symm⟩

/-- The symmetric polynomials that are homogeneous of degree `d`. -/
def symmetricPart (d : ℕ) : Submodule k (SymPoly N k) :=
  (MvPolynomial.homogeneousSubmodule (Fin N) k d).comap
    (MvPolynomial.symmetricSubalgebra (Fin N) k).val.toLinearMap

/-- Every symmetric polynomial is a sum of homogeneous ones. -/
theorem iSup_symmetricPart : ⨆ d, symmetricPart N k d = ⊤ := by
  refine eq_top_iff.2 fun p _ => ?_
  have h : p = ∑ d ∈ Finset.range (p.1.totalDegree + 1), symmetricComponent d p := by
    refine Subtype.ext ?_
    rw [AddSubmonoidClass.coe_finsetSum]
    exact (MvPolynomial.sum_homogeneousComponent _).symm
  rw [h]
  exact sum_mem fun d _ => Submodule.mem_iSup_of_mem d
    (MvPolynomial.homogeneousComponent_isHomogeneous d p.1)

namespace DrawnDiagram

variable (D : DrawnDiagram)

/-- **The graded rank over all polynomials.**  Over an integral domain the chains have the graded
rank `p` exactly when the chains over all polynomials, the scalars of Robert and Wagner, have a
basis of homogeneous elements whose degrees add up to `p`. -/
theorem hasChainRank_iff_allPolynomials [IsDomain k] (i : ℤ) (p : LaurentPolynomial ℤ) :
    D.HasChainRank N k i p ↔ ∃ (n : ℕ) (b : Module.Basis (Fin n) (MvPolynomial (Fin N) k)
        (∀ r : {r : D.State // D.stateDegree r = i}, FullStateSpace N k (D.resolution r.1)))
      (deg : Fin n → ℤ),
        (∀ a r, b a r ∈ fullPart N k (D.resolution r.1) (deg a - D.stateShift N r.1)) ∧
          p = ∑ a, LaurentPolynomial.T (deg a) := by
  classical
  obtain ⟨e, he, -⟩ := Checks.FoamScalars.exists_equiv_tensor N k
  obtain ⟨E, hE⟩ := exists_equiv_pi
    fun r : {r : D.State // D.stateDegree r = i} => e (D.resolution r.1)
  constructor
  · rintro ⟨n, b, deg, hb, hp⟩
    refine ⟨n, (b.baseChange _).map E.symm, deg, fun a r => ?_, hp⟩
    rw [Module.Basis.map_apply, Module.Basis.baseChange_apply, hE]
    exact mem_fullPart_of_mem_part _ (he _) (D.mem_chainPart_of_repr N k b deg hb a r trivial)
  · rintro ⟨n, b', deg, hb', hp⟩
    let _ := (D.isInternal_chainPart N k i).chooseDecomposition
    obtain ⟨ι, ⟨c⟩⟩ := Checks.FoamScalars.exists_basis N k
    have := Module.Free.of_basis c
    have hε {d : ℕ} {q : MvPolynomial (Fin N) k} (hq : q.IsHomogeneous d) (hd : 0 < d) :
        MvPolynomial.aeval (0 : Fin N → k) q = 0 := by
      rw [MvPolynomial.aeval_zero]
      exact hq.coeff_eq_zero (by simpa using hd.ne)
    have hε₀ (f : SymPoly N k) (hf : f ∈ symmetricPart N k 0) :
        algebraMap k (SymPoly N k) (MvPolynomial.aeval (0 : Fin N → k) f.1) = f := by
      refine Subtype.ext ?_
      rw [MvPolynomial.aeval_zero]
      exact (MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hf.totalDegree_le)).symm
    obtain ⟨b, hb⟩ := exists_homogeneousBasis_of_tensor (P := D.chainPart N k i)
      (𝒜 := symmetricPart N k) (fun d f hf j x hx => D.smul_mem_chainPart hf hx)
      (iSup_symmetricPart N k) (MvPolynomial.aeval 0) hε₀
      (fun d hd f hf => hε hf hd) (b'.map E) deg fun a => by
        refine map_mem_of_pi (E.toLinearMap.restrictScalars k) ?_ (hb' a)
        rintro r _ ⟨q, d, F, hq, hF, hj, rfl⟩
        refine Submodule.subset_span ⟨q, F.toDecoratedFoam.degree N + D.stateShift N r.1,
          fun h => ?_, Pi.single r (StateSpace.foamClass N k F), fun r' _ => ?_, ?_⟩
        · rcases Nat.eq_zero_or_pos d with rfl | hd
          · rw [Nat.cast_zero, mul_zero, zero_add] at hj
            rw [hj, sub_add_cancel]
          · exact absurd (hε hq hd) h
        · rcases eq_or_ne r' r with rfl | hr
          · rw [Pi.single_eq_same]
            exact Submodule.subset_span ⟨1, 0, F, MvPolynomial.isHomogeneous_one _ _, hF, by simp,
              one_smul _ _⟩
          · rw [Pi.single_eq_of_ne hr]
            exact Submodule.zero_mem _
        · refine (LinearEquiv.symm_apply_eq E).1 ((hE _ _).trans (funext fun r' => ?_))
          rcases eq_or_ne r' r with rfl | hr
          · rw [Pi.single_eq_same, Pi.single_eq_same, LinearEquiv.symm_apply_eq, map_smul, he,
              TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          · rw [Pi.single_eq_of_ne hr, Pi.single_eq_of_ne hr, TensorProduct.tmul_zero]
            exact LinearEquiv.map_zero _
    exact ⟨n, b, deg, D.mem_chainPart_iff_repr N k b deg hb, hp⟩

end DrawnDiagram

end GlFoam
