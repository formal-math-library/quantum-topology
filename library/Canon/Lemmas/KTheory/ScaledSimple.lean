/-
The simple complexes with the differential multiplied by a ring element, and their torsion.
-/
import Canon.Lemmas.KTheory.ScalingTorsion
import Canon.Lemmas.KTheory.TorsionTransport
import Canon.Lemmas.KTheory.TorsionAcyclic

/-!
# Simple complexes with a scaled differential

`BasedChainComplex.scaledSimple k hk a` is the based complex with the module
`R^{k n} × R^{k (n + 1)}` in degree `n`, the standard bases and the differential
`(x, y) ↦ (0, a x)`: the sum over `n` of the complexes `R^{k n} → R^{k n}`, `x ↦ a x`, placed
in the degrees `n` and `n - 1`.  For `a = 1` it is the simple complex.

* `BasedChainComplex.scaledSimpleIso`: for a unit `u` the simple complex is isomorphic to the
  complex scaled by `u`, and the torsion of this isomorphism is the alternating product of the
  classes of the scalar matrices `u · 1_{k (n + 1)}`.
* `BasedChainComplex.scaledSimpleStab`: the simple stabilization this gives; for the complex
  `R → R`, `x ↦ u x`, in the degrees `1` and `0` its torsion is the class of `u`.
* `BasedChainComplex.not_nonempty_simpleStabilization_scaledSimple_zero`,
  `BasedChainComplex.not_nonempty_simpleStabilization_zeroDiff`: the complexes `R → R`,
  `x ↦ 0`, and `R` in the degree `0` have no simple stabilization.
-/

universe u

open CategoryTheory AlgebraicKTheory BasedModule

noncomputable section

namespace BasedChainComplex

variable {R : Type u} [Ring R]

/-- Left multiplication by `a` on every coordinate of the free right module `R^r`. -/
def scaleMap (r : ℕ) (a : R) : (Fin r → Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] (Fin r → Rᵐᵒᵖ) where
  toFun x := fun i => x i * MulOpposite.op a
  map_add' x y := by ext i; simp [add_mul]
  map_smul' c x := by ext i; simp [mul_assoc]

/-- The coordinates of the left multiple by `a`. -/
theorem scaleMap_apply (r : ℕ) (a : R) (x : Fin r → Rᵐᵒᵖ) (i : Fin r) :
    scaleMap r a x i = x i * MulOpposite.op a := rfl

/-- The simple complex of the ranks `k` with the differential multiplied by `a`: the module
`R^{k m} × R^{k (m + 1)}` in degree `m`, the differential `(x, y) ↦ (0, a x)` and the standard
bases. -/
def scaledSimple (k : ℤ → ℕ) (hk : (Function.support k).Finite) (a : R) :
    BasedChainComplex R where
  complex := ChainComplex.of
    (fun m => ModuleCat.of Rᵐᵒᵖ ((Fin (k m) → Rᵐᵒᵖ) × (Fin (k (m + 1)) → Rᵐᵒᵖ)))
    (fun m => ModuleCat.ofHom ((LinearMap.inr Rᵐᵒᵖ _ _).comp
      ((scaleMap (k (m + 1)) a).comp (LinearMap.fst Rᵐᵒᵖ _ _))))
    (fun m => ModuleCat.hom_ext (LinearMap.ext fun x => by
      simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
        LinearMap.fst_apply, LinearMap.inr_apply, map_zero, ModuleCat.hom_zero,
        LinearMap.zero_apply]))
  rank m := k m + k (m + 1)
  finite_support := (hk.union (hk.preimage (add_left_injective 1).injOn)).subset fun m hm => by
    simp only [Function.mem_support, ne_eq, Set.mem_union, Set.mem_preimage] at hm ⊢; omega
  basis m := ((Pi.basisFun Rᵐᵒᵖ _).prod (Pi.basisFun Rᵐᵒᵖ _)).reindex finSumFinEquiv

/-- The differential of the scaled simple complex. -/
theorem scaledSimple_d_apply (k : ℤ → ℕ) (hk : (Function.support k).Finite) (a : R) (n : ℤ)
    (x : Fin (k (n + 1)) → Rᵐᵒᵖ) (y : Fin (k (n + 1 + 1)) → Rᵐᵒᵖ) :
    ((scaledSimple k hk a).complex.d (n + 1) n).hom (x, y) = (0, scaleMap (k (n + 1)) a x) := by
  have hd : (scaledSimple k hk a).complex.d (n + 1) n =
      ModuleCat.ofHom ((LinearMap.inr Rᵐᵒᵖ (Fin (k n) → Rᵐᵒᵖ) (Fin (k (n + 1)) → Rᵐᵒᵖ)).comp
        ((scaleMap (k (n + 1)) a).comp
          (LinearMap.fst Rᵐᵒᵖ (Fin (k (n + 1)) → Rᵐᵒᵖ) (Fin (k (n + 1 + 1)) → Rᵐᵒᵖ)))) :=
    ChainComplex.of_d
      (fun m => ModuleCat.of Rᵐᵒᵖ ((Fin (k m) → Rᵐᵒᵖ) × (Fin (k (m + 1)) → Rᵐᵒᵖ)))
      (fun m => ModuleCat.ofHom ((LinearMap.inr Rᵐᵒᵖ _ _).comp
        ((scaleMap (k (m + 1)) a).comp (LinearMap.fst Rᵐᵒᵖ _ _)))) n
  rw [hd]
  rfl

/-- The differential of the simple complex. -/
theorem simple_d_apply (k : ℤ → ℕ) (hk : (Function.support k).Finite) (n : ℤ)
    (x : Fin (k (n + 1)) → Rᵐᵒᵖ) (y : Fin (k (n + 1 + 1)) → Rᵐᵒᵖ) :
    ((simple (R := R) k hk).complex.d (n + 1) n).hom (x, y) = (0, x) := by
  have hd : (simple (R := R) k hk).complex.d (n + 1) n =
      ModuleCat.ofHom ((LinearMap.inr Rᵐᵒᵖ (Fin (k n) → Rᵐᵒᵖ) (Fin (k (n + 1)) → Rᵐᵒᵖ)).comp
        (LinearMap.fst Rᵐᵒᵖ (Fin (k (n + 1)) → Rᵐᵒᵖ) (Fin (k (n + 1 + 1)) → Rᵐᵒᵖ))) :=
    ChainComplex.of_d
      (fun m => ModuleCat.of Rᵐᵒᵖ ((Fin (k m) → Rᵐᵒᵖ) × (Fin (k (m + 1)) → Rᵐᵒᵖ)))
      (fun m => ModuleCat.ofHom ((LinearMap.inr Rᵐᵒᵖ _ _).comp (LinearMap.fst Rᵐᵒᵖ _ _))) n
  rw [hd]
  rfl

/-- For a unit `u`, the chain isomorphism from the simple complex to the simple complex scaled
by `u`: `(x, y) ↦ (x, u y)` in every degree. -/
def scaledSimpleIso (k : ℤ → ℕ) (hk : (Function.support k).Finite) (u : Rˣ) :
    (simple (R := R) k hk).complex ≅ (scaledSimple k hk (u : R)).complex :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (LinearEquiv.prodCongr (LinearEquiv.refl Rᵐᵒᵖ (Fin (k n) → Rᵐᵒᵖ))
      (scaleEquiv (k (n + 1)) u)).toModuleIso)
    (fun i j hij => by
      obtain rfl : i = j + 1 := hij.symm
      refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
      obtain ⟨x, y⟩ := x
      have h1 := scaledSimple_d_apply k hk (u : R) j x (scaleEquiv (k (j + 1 + 1)) u y)
      have h2 := simple_d_apply (R := R) k hk j x y
      exact h1.trans (congrArg (fun z => (LinearEquiv.prodCongr
        (LinearEquiv.refl Rᵐᵒᵖ (Fin (k j) → Rᵐᵒᵖ)) (scaleEquiv (k (j + 1)) u)) z) h2).symm)

/-- The simple complex and the scaled simple complex have the same ranks. -/
theorem scaledSimple_rank_eq (k : ℤ → ℕ) (hk : (Function.support k).Finite) (a : R) (n : ℤ) :
    (simple (R := R) k hk).rank n = (scaledSimple k hk a).rank n := rfl

attribute [local instance] AlgebraicKTheory.ReducedK₁.commGroup in
/-- The torsion of the chain isomorphism from the simple complex to the simple complex scaled
by a unit `u` is the alternating product of the classes of the scalar matrices
`u · 1_{k (n + 1)}`. -/
theorem isoTorsion_scaledSimpleIso (k : ℤ → ℕ) (hk : (Function.support k).Finite) (u : Rˣ) :
    isoTorsion (scaledSimpleIso k hk u) (scaledSimple_rank_eq k hk (u : R)) =
      ∏ᶠ n : ℤ, (QuotientGroup.mk (scalarClass (k (n + 1)) u) : ReducedK₁ R) ^
        ((n.negOnePow : ℤˣ) : ℤ) := by
  rw [isoTorsion_eq_finprod]
  refine finprod_congr fun n => congrArg (· ^ ((n.negOnePow : ℤˣ) : ℤ)) ?_
  have h1 : (simple (R := R) k hk).basis n =
      ((Pi.basisFun Rᵐᵒᵖ (Fin (k n))).prod (Pi.basisFun Rᵐᵒᵖ (Fin (k (n + 1))))).reindex
        finSumFinEquiv := rfl
  have h2 : (scaledSimple k hk (u : R)).basis n =
      ((Pi.basisFun Rᵐᵒᵖ (Fin (k n))).prod (Pi.basisFun Rᵐᵒᵖ (Fin (k (n + 1))))).reindex
        finSumFinEquiv := rfl
  rw [h1, h2]
  refine (reducedClass_reindex _ _ _ _ _ rfl).trans ?_
  refine (reducedClass_prod_lower (Pi.basisFun Rᵐᵒᵖ (Fin (k n)))
    (Pi.basisFun Rᵐᵒᵖ (Fin (k (n + 1)))) (Pi.basisFun Rᵐᵒᵖ (Fin (k n)))
    (Pi.basisFun Rᵐᵒᵖ (Fin (k (n + 1)))) rfl rfl
    (HomologicalComplex.Hom.isoApp (scaledSimpleIso k hk u) n).toLinearEquiv
    (LinearEquiv.refl Rᵐᵒᵖ _) (scaleEquiv (k (n + 1)) u) (fun x y => rfl) (fun y => ?_)).trans ?_
  · exact Prod.ext rfl rfl
  · rw [reducedClass_refl, one_mul, reducedClass_fin _ _ _ rfl, k1Class_scaleEquiv]

/-- For a unit `u`, the simple stabilization of the simple complex scaled by `u` given by the
chain isomorphism from the simple complex. -/
def scaledSimpleStab (k : ℤ → ℕ) (hk : (Function.support k).Finite) (u : Rˣ) :
    (scaledSimple k hk (u : R)).SimpleStabilization :=
  SimpleStabilization.ofIso k hk (scaledSimpleIso k hk u) (scaledSimple_rank_eq k hk (u : R))

attribute [local instance] AlgebraicKTheory.ReducedK₁.commGroup in
/-- The torsion of the simple stabilization of the simple complex scaled by a unit `u`. -/
theorem isoTorsion_scaledSimpleStab (k : ℤ → ℕ) (hk : (Function.support k).Finite) (u : Rˣ) :
    isoTorsion (scaledSimpleStab k hk u).iso (scaledSimpleStab k hk u).rank_eq =
      ∏ᶠ n : ℤ, (QuotientGroup.mk (scalarClass (k (n + 1)) u) : ReducedK₁ R) ^
        ((n.negOnePow : ℤˣ) : ℤ) :=
  (SimpleStabilization.isoTorsion_ofIso k hk _ _).trans (isoTorsion_scaledSimpleIso k hk u)

attribute [local instance] AlgebraicKTheory.ReducedK₁.commGroup in
/-- The complex `R → R`, `x ↦ u x`, in the degrees `1` and `0`, for a unit `u`: the torsion of
its simple stabilization is the class of `u`. -/
theorem isoTorsion_scaledSimpleStab_oneRank (u : Rˣ) :
    isoTorsion (scaledSimpleStab (oneRank 1) (oneRank_finite 1) u).iso
      (scaledSimpleStab (oneRank 1) (oneRank_finite 1) u).rank_eq = ReducedK₁.unitClass u := by
  rw [isoTorsion_scaledSimpleStab, finprod_eq_single _ (0 : ℤ) fun n hn => ?_]
  · rw [show oneRank 1 ((0 : ℤ) + 1) = 1 from if_pos (zero_add 1), scalarClass_one,
      Int.negOnePow_zero, Units.val_one, zpow_one]
    rfl
  · rw [show oneRank 1 (n + 1) = 0 from if_neg fun h => hn (by omega), scalarClass_zero,
      QuotientGroup.mk_one, one_zpow]

/-- Over a nontrivial ring the complex `R → R`, `x ↦ 0`, in the degrees `1` and `0` has no
simple stabilization: it is not acyclic. -/
theorem not_nonempty_simpleStabilization_scaledSimple_zero [Nontrivial R] :
    ¬ Nonempty (scaledSimple (R := R) (oneRank 1) (oneRank_finite 1) 0).SimpleStabilization := by
  rintro ⟨s⟩
  have h1 : oneRank 1 ((0 : ℤ) + 1) = 1 := if_pos (zero_add 1)
  have hx := scaledSimple_d_apply (R := R) (oneRank 1) (oneRank_finite 1) 0 0 (fun _ => 1) 0
  have hx0 : scaleMap (oneRank 1 ((0 : ℤ) + 1)) (0 : R) (fun _ => 1) = 0 := by
    ext i
    rw [scaleMap_apply, MulOpposite.op_zero, mul_zero]
    rfl
  rw [hx0] at hx
  obtain ⟨y, hy⟩ := s.exists_d_eq 0 ((fun _ => 1, 0) :
    (Fin (oneRank 1 ((0 : ℤ) + 1)) → Rᵐᵒᵖ) × (Fin (oneRank 1 ((0 : ℤ) + 1 + 1)) → Rᵐᵒᵖ)) hx
  have hy' := hy.symm.trans
    (scaledSimple_d_apply (R := R) (oneRank 1) (oneRank_finite 1) 0 (0 + 1) y.1 y.2)
  have h2 := congrFun (congrArg Prod.fst hy') ⟨0, by rw [h1]; exact Nat.one_pos⟩
  exact one_ne_zero h2

/-- Over a nontrivial ring the complex with `R` in the degree `0` only has no simple
stabilization: it is not acyclic. -/
theorem not_nonempty_simpleStabilization_zeroDiff [Nontrivial R] :
    ¬ Nonempty (zeroDiff (R := R) (oneRank 0) (oneRank_finite 0)).SimpleStabilization := by
  rintro ⟨s⟩
  have h1 : oneRank 0 (0 : ℤ) = 1 := if_pos rfl
  obtain ⟨y, hy⟩ := s.exists_d_eq' 1 0 (-1) (by norm_num) (by norm_num)
    ((fun _ => 1 : Fin (oneRank 0 (0 : ℤ)) → Rᵐᵒᵖ)) rfl
  have h2 : (0 : Fin (oneRank 0 (0 : ℤ)) → Rᵐᵒᵖ) = fun _ => 1 := hy
  have h3 := congrFun h2 ⟨0, by rw [h1]; exact Nat.one_pos⟩
  exact zero_ne_one h3

end BasedChainComplex
