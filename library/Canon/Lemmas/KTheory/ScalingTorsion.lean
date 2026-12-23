/-
Classes in `K₁` of isomorphisms of based modules, and based chain complexes with scalings.
-/
import Canon.Algebra.Homology.BasedChainComplex
import Canon.Lemmas.KTheory.WhiteheadLemma
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.StdBasis

/-!
# Classes in `K₁` of isomorphisms of based modules

The class in `K₁` of an isomorphism of based modules (`BasedModule.k1Class`) is multiplicative,
and it is computed for the scalings of the free modules `R^r`.  Two families of based chain
complexes carry these scalings as chain isomorphisms: the graded free module `⊕ₙ R^{k n}` with
zero differentials, and the same graded module with one nonzero differential, from degree `1`
to degree `0`.

## Main definitions and results

* `BasedModule.toMatrix_comp`, `BasedModule.k1Class_refl`, `BasedModule.k1Class_trans`: the
  matrix of a composite is the product of the matrices, and the class in `K₁` is multiplicative.
* `BasedChainComplex.degreeClass f h n`: the class in `K₁` of the degree `n` of a chain
  isomorphism of based complexes.
* `BasedChainComplex.zeroDiff k hk`, `BasedChainComplex.sumDiff k hk`: the based complexes with
  `R^{k n}` in degree `n`, with zero differentials, resp. with the sum of the coordinates as the
  differential from degree `1` to degree `0`.
* `BasedChainComplex.scaleEquiv r u`, `BasedChainComplex.scalarClass r u`: the scaling of `R^r`
  by a unit and the class in `K₁` of its matrix.
* `BasedChainComplex.degreeClass_zeroDiffIso_scale`,
  `BasedChainComplex.degreeClass_sumDiffIso`: the classes of the degrees of the scalings.
-/

universe u v

open CategoryTheory Matrix.StableGeneralLinearGroup

noncomputable section

namespace BasedModule

variable {R : Type u} [Ring R]

/-- The matrix of a composite of linear maps is the product of their matrices. -/
theorem toMatrix_comp {ι κ μ X Y Z : Type*} [Fintype κ] [AddCommGroup X] [Module Rᵐᵒᵖ X]
    [AddCommGroup Y] [Module Rᵐᵒᵖ Y] [AddCommGroup Z] [Module Rᵐᵒᵖ Z]
    (b : Module.Basis ι Rᵐᵒᵖ X) (b' : Module.Basis κ Rᵐᵒᵖ Y)
    (b'' : Module.Basis μ Rᵐᵒᵖ Z) (f : X →ₗ[Rᵐᵒᵖ] Y) (g : Y →ₗ[Rᵐᵒᵖ] Z) :
    toMatrix b b'' (g ∘ₗ f) = toMatrix b' b'' g * toMatrix b b' f := by
  ext i j
  have h := congrArg (fun y => MulOpposite.unop (b''.repr (g y) i)) (b'.sum_repr (f (b j)))
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
    smul_eq_mul, Finset.unop_sum, MulOpposite.unop_mul] at h
  simp only [toMatrix, Matrix.mul_apply, Matrix.of_apply, LinearMap.comp_apply]
  exact h.symm

/-- The matrix of the identity in one basis is the identity matrix. -/
theorem toMatrix_id {ι X : Type*} [DecidableEq ι] [AddCommGroup X] [Module Rᵐᵒᵖ X]
    (b : Module.Basis ι Rᵐᵒᵖ X) :
    toMatrix b b (LinearMap.id : X →ₗ[Rᵐᵒᵖ] X) = 1 := by
  ext i j
  simp only [toMatrix, Matrix.of_apply, LinearMap.id_apply, Module.Basis.repr_self,
    Finsupp.single_apply, Matrix.one_apply]
  by_cases h : j = i
  · subst h; simp
  · simp [h, Ne.symm h]

/-- The class in `K₁` of the identity of a based module is trivial. -/
theorem k1Class_refl (M : BasedModule.{u, v} R) :
    k1Class M M (LinearEquiv.refl Rᵐᵒᵖ M.carrier) rfl = 1 := by
  unfold k1Class
  rw [← QuotientGroup.mk_one, ← map_one (of R M.rank)]
  refine congrArg (fun A => (QuotientGroup.mk (of R M.rank A) : AlgebraicKTheory.K₁ R))
    (Units.ext ?_)
  show toMatrix M.basis (M.basis.reindex (finCongr rfl))
    (LinearEquiv.refl Rᵐᵒᵖ M.carrier).toLinearMap = 1
  have e : M.basis.reindex (finCongr (rfl : M.rank = M.rank)) = M.basis := by
    ext i; simp
  rw [e]
  exact toMatrix_id M.basis

/-- The class in `K₁` of a composite of isomorphisms of based modules is the product of the
classes. -/
theorem k1Class_trans (M M' M'' : BasedModule.{u, v} R)
    (f : M.carrier ≃ₗ[Rᵐᵒᵖ] M'.carrier) (g : M'.carrier ≃ₗ[Rᵐᵒᵖ] M''.carrier)
    (h : M.rank = M'.rank) (h' : M'.rank = M''.rank) :
    k1Class M M'' (f.trans g) (h.trans h') = k1Class M' M'' g h' * k1Class M M' f h := by
  obtain ⟨X, r, b⟩ := M
  obtain ⟨X', r', b'⟩ := M'
  obtain ⟨X'', r'', b''⟩ := M''
  dsimp only at h h' f g
  subst h
  subst h'
  unfold k1Class
  rw [← QuotientGroup.mk_mul, ← map_mul]
  refine congrArg (fun A => (QuotientGroup.mk (of R r A) : AlgebraicKTheory.K₁ R)) (Units.ext ?_)
  have e1 : b'.reindex (finCongr (rfl : r = r)) = b' := by ext i; simp
  have e2 : b''.reindex (finCongr (rfl : r = r)) = b'' := by ext i; simp
  show toMatrix b (b''.reindex (finCongr rfl)) (f.trans g).toLinearMap =
    toMatrix b' (b''.reindex (finCongr rfl)) g.toLinearMap *
      toMatrix b (b'.reindex (finCongr rfl)) f.toLinearMap
  rw [e1, e2]
  exact toMatrix_comp b b' b'' f.toLinearMap g.toLinearMap

end BasedModule

namespace BasedChainComplex

variable {R : Type u} [Ring R]

/-- The class in `K₁` of the degree `n` of a chain isomorphism of based complexes with equal
ranks: the class of its matrix in the two bases. -/
def degreeClass {C' C : BasedChainComplex R} (f : C'.complex ≅ C.complex)
    (h : ∀ n, C'.rank n = C.rank n) (n : ℤ) : AlgebraicKTheory.K₁ R :=
  BasedModule.k1Class ⟨C'.complex.X n, C'.rank n, C'.basis n⟩
    ⟨C.complex.X n, C.rank n, C.basis n⟩ (HomologicalComplex.Hom.isoApp f n).toLinearEquiv (h n)

/-- The classes of the degrees of the identity are trivial. -/
theorem degreeClass_refl (C : BasedChainComplex R) (n : ℤ) :
    degreeClass (Iso.refl C.complex) (fun _ => rfl) n = 1 :=
  BasedModule.k1Class_refl ⟨C.complex.X n, C.rank n, C.basis n⟩

/-- The classes of the degrees of a composite of chain isomorphisms are the products of the
classes. -/
theorem degreeClass_trans {C'' C' C : BasedChainComplex R} (f : C''.complex ≅ C'.complex)
    (g : C'.complex ≅ C.complex) (hf : ∀ n, C''.rank n = C'.rank n)
    (hg : ∀ n, C'.rank n = C.rank n) (n : ℤ) :
    degreeClass (f ≪≫ g) (fun n => (hf n).trans (hg n)) n =
      degreeClass g hg n * degreeClass f hf n :=
  BasedModule.k1Class_trans ⟨C''.complex.X n, C''.rank n, C''.basis n⟩
    ⟨C'.complex.X n, C'.rank n, C'.basis n⟩ ⟨C.complex.X n, C.rank n, C.basis n⟩
    (HomologicalComplex.Hom.isoApp f n).toLinearEquiv
    (HomologicalComplex.Hom.isoApp g n).toLinearEquiv (hf n) (hg n)

/-- The scalar matrix of a unit, as an invertible matrix. -/
def scalarUnit (r : ℕ) (u : Rˣ) : GL (Fin r) R :=
  Units.map (Matrix.scalar (Fin r) : R →+* Matrix (Fin r) (Fin r) R).toMonoidHom u

/-- The class in `K₁` of the scalar matrix of size `r` of a unit. -/
def scalarClass (r : ℕ) (u : Rˣ) : AlgebraicKTheory.K₁ R :=
  QuotientGroup.mk (of R r (scalarUnit r u))

/-- The class of the scalar matrix of size one is the class of the unit. -/
theorem scalarClass_one (u : Rˣ) : scalarClass 1 u = QuotientGroup.mk (ofUnit R u) :=
  rfl

/-- The class of the empty matrix is trivial. -/
theorem scalarClass_zero (u : Rˣ) : scalarClass 0 u = 1 := by
  rw [scalarClass, ← QuotientGroup.mk_one, ← map_one (of R 0)]
  exact congrArg (fun A => (QuotientGroup.mk (of R 0 A) : AlgebraicKTheory.K₁ R))
    (Subsingleton.elim _ _)

/-- The scaling of the free right module `R^r` by a unit `u` of `R`: left multiplication by `u`
on every coordinate. -/
def scaleEquiv (r : ℕ) (u : Rˣ) :
    (Fin r → Rᵐᵒᵖ) ≃ₗ[Rᵐᵒᵖ] (Fin r → Rᵐᵒᵖ) where
  toFun x := fun i => x i * MulOpposite.op (u : R)
  invFun x := fun i => x i * MulOpposite.op ((u⁻¹ : Rˣ) : R)
  map_add' x y := by ext i; simp [add_mul]
  map_smul' c x := by ext i; simp [mul_assoc]
  left_inv x := by ext i; simp [mul_assoc, ← MulOpposite.op_mul]
  right_inv x := by ext i; simp [mul_assoc, ← MulOpposite.op_mul]

/-- The class in `K₁` of the scaling of `R^r` by a unit, in the standard basis, is the class of
the scalar matrix. -/
theorem k1Class_scaleEquiv (r : ℕ) (u : Rˣ) :
    BasedModule.k1Class ⟨Fin r → Rᵐᵒᵖ, r, Pi.basisFun Rᵐᵒᵖ (Fin r)⟩
      ⟨Fin r → Rᵐᵒᵖ, r, Pi.basisFun Rᵐᵒᵖ (Fin r)⟩ (scaleEquiv r u) rfl =
      scalarClass r u := by
  unfold BasedModule.k1Class scalarClass
  refine congrArg (fun A => (QuotientGroup.mk (of R r A) : AlgebraicKTheory.K₁ R)) (Units.ext ?_)
  ext i j
  simp [BasedModule.toMatrix, scalarUnit, scaleEquiv, Matrix.diagonal_apply, Pi.single_apply]
  split_ifs <;> rfl

/-- The based chain complex with the free module `R^{k n}` in degree `n`, zero differentials and
the standard bases. -/
def zeroDiff (k : ℤ → ℕ) (hk : (Function.support k).Finite) : BasedChainComplex R where
  complex :=
    { X := fun n => ModuleCat.of Rᵐᵒᵖ (Fin (k n) → Rᵐᵒᵖ)
      d := fun _ _ => 0
      shape := fun _ _ _ => rfl
      d_comp_d' := fun _ _ _ _ _ => Limits.zero_comp }
  rank := k
  finite_support := hk
  basis n := Pi.basisFun Rᵐᵒᵖ (Fin (k n))

/-- The chain isomorphism of the complex with zero differentials with the components `e n`. -/
def zeroDiffIso (k : ℤ → ℕ) (hk : (Function.support k).Finite)
    (e : ∀ n, (Fin (k n) → Rᵐᵒᵖ) ≃ₗ[Rᵐᵒᵖ] (Fin (k n) → Rᵐᵒᵖ)) :
    (zeroDiff (R := R) k hk).complex ≅ (zeroDiff k hk).complex :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (e n).toModuleIso)
    (fun _ _ _ => by simp [zeroDiff])

/-- The class of the degree `n` of the automorphism of the complex with zero differentials which
scales the degree `m` by the unit `u m` is the class of the scalar matrix of `u n`. -/
theorem degreeClass_zeroDiffIso_scale (k : ℤ → ℕ) (hk : (Function.support k).Finite)
    (u : ℤ → Rˣ) (h : ∀ n, (zeroDiff (R := R) k hk).rank n = (zeroDiff (R := R) k hk).rank n)
    (n : ℤ) :
    degreeClass (zeroDiffIso k hk fun m => scaleEquiv (k m) (u m)) h n = scalarClass (k n) (u n) :=
  k1Class_scaleEquiv (k n) (u n)

/-- The sum of the coordinates, placed in every coordinate. -/
def sumMap (r s : ℕ) : (Fin r → Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] (Fin s → Rᵐᵒᵖ) where
  toFun x := fun _ => ∑ b, x b
  map_add' x y := by ext i; simp [Finset.sum_add_distrib]
  map_smul' c x := by ext i; simp [Finset.mul_sum]

/-- The based chain complex with the free module `R^{k n}` in degree `n`, the standard bases,
and one nonzero differential, from degree `1` to degree `0`: the sum of the coordinates, placed
in every coordinate.  For `k 1 = k 0 = 1` this differential is the identity of `R`. -/
def sumDiff (k : ℤ → ℕ) (hk : (Function.support k).Finite) : BasedChainComplex R where
  complex :=
    { X := fun n => ModuleCat.of Rᵐᵒᵖ (Fin (k n) → Rᵐᵒᵖ)
      d := fun i j => if i = 1 ∧ j = 0 then ModuleCat.ofHom (sumMap (k i) (k j)) else 0
      shape := fun i j hij => if_neg fun h => hij (by
        show j + 1 = i
        omega)
      d_comp_d' := fun i j l _ _ => by
        by_cases h : i = 1 ∧ j = 0
        · rw [if_neg (fun h' : j = 1 ∧ l = 0 => by omega), Limits.comp_zero]
        · rw [if_neg h, Limits.zero_comp] }
  rank := k
  finite_support := hk
  basis n := Pi.basisFun Rᵐᵒᵖ (Fin (k n))

/-- The automorphism of the complex `sumDiff k hk` which scales every degree by the unit `u`. -/
def sumDiffIso (k : ℤ → ℕ) (hk : (Function.support k).Finite) (u : Rˣ) :
    (sumDiff (R := R) k hk).complex ≅ (sumDiff k hk).complex :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (scaleEquiv (k n) u).toModuleIso)
    (fun i j _ => by
      by_cases h : i = 1 ∧ j = 0
      · simp only [sumDiff, if_pos h]
        refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun a => ?_)
        simp [sumMap, scaleEquiv, Finset.sum_mul]
      · simp [sumDiff, if_neg h])

/-- The class of the degree `n` of the scaling of the complex `sumDiff k hk` by a unit is the
class of its scalar matrix. -/
theorem degreeClass_sumDiffIso (k : ℤ → ℕ) (hk : (Function.support k).Finite) (u : Rˣ)
    (h : ∀ n, (sumDiff (R := R) k hk).rank n = (sumDiff (R := R) k hk).rank n) (n : ℤ) :
    degreeClass (sumDiffIso k hk u) h n = scalarClass (k n) u :=
  k1Class_scaleEquiv (k n) u

/-- The ranks of the complex with the module `R` in the degree `d` only. -/
def oneRank (d : ℤ) : ℤ → ℕ := fun n => if n = d then 1 else 0

/-- The ranks of the complex with the module `R` in the degrees `0` and `1` only. -/
def twoRank : ℤ → ℕ := fun n => if n = 0 ∨ n = 1 then 1 else 0

/-- The ranks `oneRank d` have finite support. -/
theorem oneRank_finite (d : ℤ) : (Function.support (oneRank d)).Finite :=
  (Set.finite_singleton d).subset fun n hn => by
    by_contra h
    exact hn (if_neg h)

/-- The ranks `twoRank` have finite support. -/
theorem twoRank_finite : (Function.support twoRank).Finite :=
  ((Set.finite_singleton (0 : ℤ)).insert 1).subset fun n hn => by
    by_contra h
    exact hn (if_neg fun h' => h (by
      rcases h' with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl rfl))

/-- Over a nontrivial ring the complex `sumDiff twoRank`, that is `R → R` in the degrees `1`
and `0`, has a nonzero differential. -/
theorem sumDiff_twoRank_d_ne_zero [Nontrivial R] :
    (sumDiff (R := R) twoRank twoRank_finite).complex.d 1 0 ≠ 0 := by
  intro h
  have h1 : (sumDiff (R := R) twoRank twoRank_finite).complex.d 1 0 =
      ModuleCat.ofHom (sumMap (twoRank 1) (twoRank 0)) :=
    if_pos (t := ModuleCat.ofHom (sumMap (R := R) (twoRank 1) (twoRank 0))) (e := 0)
      (⟨rfl, rfl⟩ : (1 : ℤ) = 1 ∧ (0 : ℤ) = 0)
  rw [h1] at h
  have h2 : sumMap (R := R) (twoRank 1) (twoRank 0) (fun _ => 1) ⟨0, by decide⟩ = 0 :=
    congrArg (fun φ => φ.hom (fun _ => 1) ⟨0, by decide⟩) h
  have h4 : sumMap (R := R) (twoRank 1) (twoRank 0) (fun _ => 1) ⟨0, by decide⟩ = 1 := by
    show ∑ _b : Fin (twoRank 1), (1 : Rᵐᵒᵖ) = 1
    rw [show twoRank 1 = 1 from if_pos (Or.inr rfl), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, one_smul]
  exact one_ne_zero (h4.symm.trans h2)

/-- The degrees of the support of `oneRank d`, in increasing order: the degree `d` only. -/
theorem sort_oneRank (d : ℤ) (hk : (Function.support (oneRank d)).Finite) :
    hk.toFinset.sort (· ≤ ·) = [d] := by
  have h : hk.toFinset = {d} := by
    ext n
    simp only [Set.Finite.mem_toFinset, Function.mem_support, oneRank, Finset.mem_singleton]
    by_cases hn : n = d <;> simp [hn]
  rw [h, Finset.sort_singleton]

/-- The degrees of the support of `twoRank`, in increasing order: `0`, then `1`. -/
theorem sort_twoRank (hk : (Function.support twoRank).Finite) :
    hk.toFinset.sort (· ≤ ·) = [0, 1] := by
  have h : hk.toFinset = {0, 1} := by
    ext n
    simp only [Set.Finite.mem_toFinset, Function.mem_support, twoRank, Finset.mem_insert,
      Finset.mem_singleton]
    by_cases hn : n = 0 ∨ n = 1 <;> simp [hn]
  rw [h, Finset.sort_insert (r := (· ≤ ·)) (by simp) (by simp), Finset.sort_singleton]

end BasedChainComplex

namespace AlgebraicKTheory

variable {R : Type u} [Ring R]

/-- The class of a unit of `R` in the reduced group `K̄₁(R)`. -/
def ReducedK₁.unitClass (u : Rˣ) : ReducedK₁ R :=
  QuotientGroup.mk (QuotientGroup.mk (ofUnit R u))

/-- In `K̄₁(R)` the product of the termwise products of two families over a list is the product
of the two products. -/
theorem ReducedK₁.prod_map_mul {ι : Type*} (l : List ι) (f g : ι → ReducedK₁ R) :
    (l.map fun i => f i * g i).prod = (l.map f).prod * (l.map g).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    rw [mul_assoc, mul_assoc, ← mul_assoc (g a), ReducedK₁.mul_comm (g a), mul_assoc]

end AlgebraicKTheory
