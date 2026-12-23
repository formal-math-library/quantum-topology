/-
The simple complexes with the identities replaced by automorphisms, and their torsion.
-/
import Canon.Lemmas.KTheory.ScaledSimple

/-!
# Sums of two-term complexes

`BasedChainComplex.twistedSimple k hk g` is the based complex with the module
`R^{k n} × R^{k (n + 1)}` in degree `n`, the standard bases and the differential
`(x, y) ↦ (0, g (n + 1) x)`: the sum over `n` of the two-term complexes `R^{k n} → R^{k n}`,
`x ↦ g n x`, placed in the degrees `n` and `n - 1`.

* `BasedChainComplex.twistedSimpleStab`: for automorphisms `e n` the complex has a simple
  stabilization, and its torsion is the alternating product of the classes of the `e (n + 1)`
  (`BasedChainComplex.isoTorsion_twistedSimpleStab`).
* `BasedChainComplex.isoTorsion_twistedSimpleStab_of_eq_zero`: for one two-term complex
  `R^r → R^r`, `x ↦ e x`, in the degrees `n + 1` and `n` the torsion is `[e]` for even `n` and
  `[e]⁻¹` for odd `n`.
-/

universe u

open CategoryTheory AlgebraicKTheory BasedModule

noncomputable section

namespace BasedChainComplex

variable {R : Type u} [Ring R]

/-- The simple complex of the ranks `k` with the identity of `R^{k m}` replaced by the linear
map `g m`: the module `R^{k m} × R^{k (m + 1)}` in degree `m`, the differential
`(x, y) ↦ (0, g (m + 1) x)` and the standard bases. -/
def twistedSimple (k : ℤ → ℕ) (hk : (Function.support k).Finite)
    (g : ∀ m, (Fin (k m) → Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] (Fin (k m) → Rᵐᵒᵖ)) : BasedChainComplex R where
  complex := ChainComplex.of
    (fun m => ModuleCat.of Rᵐᵒᵖ ((Fin (k m) → Rᵐᵒᵖ) × (Fin (k (m + 1)) → Rᵐᵒᵖ)))
    (fun m => ModuleCat.ofHom ((LinearMap.inr Rᵐᵒᵖ _ _).comp
      ((g (m + 1)).comp (LinearMap.fst Rᵐᵒᵖ _ _))))
    (fun m => ModuleCat.hom_ext (LinearMap.ext fun x => by
      simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
        LinearMap.fst_apply, LinearMap.inr_apply, map_zero, ModuleCat.hom_zero,
        LinearMap.zero_apply]))
  rank m := k m + k (m + 1)
  finite_support := (hk.union (hk.preimage (add_left_injective 1).injOn)).subset fun m hm => by
    simp only [Function.mem_support, ne_eq, Set.mem_union, Set.mem_preimage] at hm ⊢; omega
  basis m := ((Pi.basisFun Rᵐᵒᵖ _).prod (Pi.basisFun Rᵐᵒᵖ _)).reindex finSumFinEquiv

/-- The differential of the twisted simple complex. -/
theorem twistedSimple_d_apply (k : ℤ → ℕ) (hk : (Function.support k).Finite)
    (g : ∀ m, (Fin (k m) → Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] (Fin (k m) → Rᵐᵒᵖ)) (n : ℤ)
    (x : Fin (k (n + 1)) → Rᵐᵒᵖ) (y : Fin (k (n + 1 + 1)) → Rᵐᵒᵖ) :
    ((twistedSimple k hk g).complex.d (n + 1) n).hom (x, y) = (0, g (n + 1) x) := by
  have hd : (twistedSimple k hk g).complex.d (n + 1) n =
      ModuleCat.ofHom ((LinearMap.inr Rᵐᵒᵖ (Fin (k n) → Rᵐᵒᵖ) (Fin (k (n + 1)) → Rᵐᵒᵖ)).comp
        ((g (n + 1)).comp
          (LinearMap.fst Rᵐᵒᵖ (Fin (k (n + 1)) → Rᵐᵒᵖ) (Fin (k (n + 1 + 1)) → Rᵐᵒᵖ)))) :=
    ChainComplex.of_d
      (fun m => ModuleCat.of Rᵐᵒᵖ ((Fin (k m) → Rᵐᵒᵖ) × (Fin (k (m + 1)) → Rᵐᵒᵖ)))
      (fun m => ModuleCat.ofHom ((LinearMap.inr Rᵐᵒᵖ _ _).comp
        ((g (m + 1)).comp (LinearMap.fst Rᵐᵒᵖ _ _)))) n
  rw [hd]
  rfl

/-- For automorphisms `e m` of the modules `R^{k m}`, the chain isomorphism from the simple
complex to the twisted simple complex: `(x, y) ↦ (x, e (n + 1) y)` in degree `n`. -/
def twistedSimpleIso (k : ℤ → ℕ) (hk : (Function.support k).Finite)
    (e : ∀ m, (Fin (k m) → Rᵐᵒᵖ) ≃ₗ[Rᵐᵒᵖ] (Fin (k m) → Rᵐᵒᵖ)) :
    (simple (R := R) k hk).complex ≅
      (twistedSimple k hk fun m => (e m).toLinearMap).complex :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (LinearEquiv.prodCongr (LinearEquiv.refl Rᵐᵒᵖ (Fin (k n) → Rᵐᵒᵖ))
      (e (n + 1))).toModuleIso)
    (fun i j hij => by
      obtain rfl : i = j + 1 := hij.symm
      refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
      obtain ⟨x, y⟩ := x
      have h1 := twistedSimple_d_apply k hk (fun m => (e m).toLinearMap) j x
        (e (j + 1 + 1) y)
      have h2 := simple_d_apply (R := R) k hk j x y
      exact h1.trans (congrArg (fun z => (LinearEquiv.prodCongr
        (LinearEquiv.refl Rᵐᵒᵖ (Fin (k j) → Rᵐᵒᵖ)) (e (j + 1))) z) h2).symm)

/-- The simple complex and the twisted simple complex have the same ranks. -/
theorem twistedSimple_rank_eq (k : ℤ → ℕ) (hk : (Function.support k).Finite)
    (g : ∀ m, (Fin (k m) → Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] (Fin (k m) → Rᵐᵒᵖ)) (n : ℤ) :
    (simple (R := R) k hk).rank n = (twistedSimple k hk g).rank n := rfl

attribute [local instance] AlgebraicKTheory.ReducedK₁.commGroup in
/-- The torsion of the chain isomorphism from the simple complex to the twisted simple complex
is the alternating product of the classes of the automorphisms `e (n + 1)`. -/
theorem isoTorsion_twistedSimpleIso (k : ℤ → ℕ) (hk : (Function.support k).Finite)
    (e : ∀ m, (Fin (k m) → Rᵐᵒᵖ) ≃ₗ[Rᵐᵒᵖ] (Fin (k m) → Rᵐᵒᵖ)) :
    isoTorsion (twistedSimpleIso k hk e) (twistedSimple_rank_eq k hk _) =
      ∏ᶠ n : ℤ, (QuotientGroup.mk (k1Class
        ⟨Fin (k (n + 1)) → Rᵐᵒᵖ, k (n + 1), Pi.basisFun Rᵐᵒᵖ (Fin (k (n + 1)))⟩
        ⟨Fin (k (n + 1)) → Rᵐᵒᵖ, k (n + 1), Pi.basisFun Rᵐᵒᵖ (Fin (k (n + 1)))⟩
        (e (n + 1)) rfl) : ReducedK₁ R) ^ ((n.negOnePow : ℤˣ) : ℤ) := by
  rw [isoTorsion_eq_finprod]
  refine finprod_congr fun n => congrArg (· ^ ((n.negOnePow : ℤˣ) : ℤ)) ?_
  have h1 : (simple (R := R) k hk).basis n =
      ((Pi.basisFun Rᵐᵒᵖ (Fin (k n))).prod (Pi.basisFun Rᵐᵒᵖ (Fin (k (n + 1))))).reindex
        finSumFinEquiv := rfl
  have h2 : (twistedSimple k hk fun m => (e m).toLinearMap).basis n =
      ((Pi.basisFun Rᵐᵒᵖ (Fin (k n))).prod (Pi.basisFun Rᵐᵒᵖ (Fin (k (n + 1))))).reindex
        finSumFinEquiv := rfl
  rw [h1, h2]
  refine (reducedClass_reindex _ _ _ _ _ rfl).trans ?_
  refine (reducedClass_prod_lower (Pi.basisFun Rᵐᵒᵖ (Fin (k n)))
    (Pi.basisFun Rᵐᵒᵖ (Fin (k (n + 1)))) (Pi.basisFun Rᵐᵒᵖ (Fin (k n)))
    (Pi.basisFun Rᵐᵒᵖ (Fin (k (n + 1)))) rfl rfl
    (HomologicalComplex.Hom.isoApp (twistedSimpleIso k hk e) n).toLinearEquiv
    (LinearEquiv.refl Rᵐᵒᵖ _) (e (n + 1)) (fun x y => rfl) (fun y => ?_)).trans ?_
  · exact Prod.ext rfl rfl
  · rw [reducedClass_refl, one_mul, reducedClass_fin _ _ _ rfl]

/-- For automorphisms `e m`, the simple stabilization of the twisted simple complex given by
the chain isomorphism from the simple complex. -/
def twistedSimpleStab (k : ℤ → ℕ) (hk : (Function.support k).Finite)
    (e : ∀ m, (Fin (k m) → Rᵐᵒᵖ) ≃ₗ[Rᵐᵒᵖ] (Fin (k m) → Rᵐᵒᵖ)) :
    (twistedSimple k hk fun m => (e m).toLinearMap).SimpleStabilization :=
  SimpleStabilization.ofIso k hk (twistedSimpleIso k hk e) (twistedSimple_rank_eq k hk _)

attribute [local instance] AlgebraicKTheory.ReducedK₁.commGroup in
/-- The torsion of the simple stabilization of the twisted simple complex: the alternating
product of the classes of the automorphisms `e (n + 1)`. -/
theorem isoTorsion_twistedSimpleStab (k : ℤ → ℕ) (hk : (Function.support k).Finite)
    (e : ∀ m, (Fin (k m) → Rᵐᵒᵖ) ≃ₗ[Rᵐᵒᵖ] (Fin (k m) → Rᵐᵒᵖ)) :
    isoTorsion (twistedSimpleStab k hk e).iso (twistedSimpleStab k hk e).rank_eq =
      ∏ᶠ n : ℤ, (QuotientGroup.mk (k1Class
        ⟨Fin (k (n + 1)) → Rᵐᵒᵖ, k (n + 1), Pi.basisFun Rᵐᵒᵖ (Fin (k (n + 1)))⟩
        ⟨Fin (k (n + 1)) → Rᵐᵒᵖ, k (n + 1), Pi.basisFun Rᵐᵒᵖ (Fin (k (n + 1)))⟩
        (e (n + 1)) rfl) : ReducedK₁ R) ^ ((n.negOnePow : ℤˣ) : ℤ) :=
  (SimpleStabilization.isoTorsion_ofIso k hk _ _).trans (isoTorsion_twistedSimpleIso k hk e)

attribute [local instance] AlgebraicKTheory.ReducedK₁.commGroup in
/-- One two-term complex: if the ranks `k` vanish outside the degree `n + 1`, the twisted simple
complex is `R^r → R^r`, `x ↦ e x`, in the degrees `n + 1` and `n`, and the torsion of its simple
stabilization is the class of `e` for even `n` and its inverse for odd `n`. -/
theorem isoTorsion_twistedSimpleStab_of_eq_zero (k : ℤ → ℕ) (hk : (Function.support k).Finite)
    (e : ∀ m, (Fin (k m) → Rᵐᵒᵖ) ≃ₗ[Rᵐᵒᵖ] (Fin (k m) → Rᵐᵒᵖ)) (n : ℤ)
    (h0 : ∀ m, m ≠ n + 1 → k m = 0) :
    isoTorsion (twistedSimpleStab k hk e).iso (twistedSimpleStab k hk e).rank_eq =
      (QuotientGroup.mk (k1Class
        ⟨Fin (k (n + 1)) → Rᵐᵒᵖ, k (n + 1), Pi.basisFun Rᵐᵒᵖ (Fin (k (n + 1)))⟩
        ⟨Fin (k (n + 1)) → Rᵐᵒᵖ, k (n + 1), Pi.basisFun Rᵐᵒᵖ (Fin (k (n + 1)))⟩
        (e (n + 1)) rfl) : ReducedK₁ R) ^ ((n.negOnePow : ℤˣ) : ℤ) := by
  rw [isoTorsion_twistedSimpleStab, finprod_eq_single _ n fun m hm => ?_]
  have : IsEmpty (Fin (k (m + 1))) := by
    rw [h0 (m + 1) fun h => hm (by omega)]
    infer_instance
  rw [← reducedClass_fin _ _ _ rfl, reducedClass_of_isEmpty, one_zpow]

end BasedChainComplex
