/-
The bases and the matrix of the differential of a twisted simple complex.
-/
import Canon.Lemmas.KTheory.TwistedSimple

/-!
# The matrix of the differential of a twisted simple complex

For the complex `BasedChainComplex.twistedSimple k hk g`, with the module
`R^{k m} × R^{k (m + 1)}` in degree `m` and the differential `(x, y) ↦ (0, g (m + 1) x)`:

* `BasedChainComplex.twistedSimple_basis_castAdd`, `BasedChainComplex.twistedSimple_repr_natAdd`:
  the first basis vectors and the last coordinates in each degree;
* `BasedChainComplex.twistedSimple_repr_d_basis`: if the ranks `k` vanish in the degrees `n` and
  `n + 2`, the matrix of the differential from the degree `n + 1` to the degree `n`, in the
  bases of the complex, is the matrix of `g (n + 1)` in the standard basis.
-/

universe u

noncomputable section

namespace BasedChainComplex

/-- If the second summand is empty, every index of a sum is an index of the first summand. -/
theorem exists_castAdd_of_eq_zero {p q : ℕ} (hq : q = 0) (i : Fin (p + q)) :
    ∃ i' : Fin p, i = Fin.castAdd q i' := by
  subst hq
  exact ⟨i, rfl⟩

/-- If the first summand is empty, every index of a sum is an index of the second summand. -/
theorem exists_natAdd_of_eq_zero {p q : ℕ} (hp : p = 0) (i : Fin (p + q)) :
    ∃ i' : Fin q, i = Fin.natAdd p i' := by
  subst hp
  exact ⟨Fin.cast (zero_add q) i, Fin.ext (by simp)⟩

variable {R : Type u} [Ring R]

/-- The first basis vectors of the twisted simple complex in the degree `m`. -/
theorem twistedSimple_basis_castAdd (k : ℤ → ℕ) (hk : (Function.support k).Finite)
    (g : ∀ m, (Fin (k m) → Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] (Fin (k m) → Rᵐᵒᵖ)) (m : ℤ) (i : Fin (k m)) :
    (twistedSimple k hk g).basis m (Fin.castAdd (k (m + 1)) i) =
      ((Pi.single i 1 : Fin (k m) → Rᵐᵒᵖ), (0 : Fin (k (m + 1)) → Rᵐᵒᵖ)) := by
  show (((Pi.basisFun Rᵐᵒᵖ (Fin (k m))).prod (Pi.basisFun Rᵐᵒᵖ (Fin (k (m + 1))))).reindex
    finSumFinEquiv) (Fin.castAdd (k (m + 1)) i) = _
  rw [Module.Basis.reindex_apply, finSumFinEquiv_symm_apply_castAdd, Module.Basis.prod_apply,
    Sum.elim_inl, Function.comp_apply, Pi.basisFun_apply]
  rfl

/-- The last coordinates, in the basis of the twisted simple complex in the degree `m`. -/
theorem twistedSimple_repr_natAdd (k : ℤ → ℕ) (hk : (Function.support k).Finite)
    (g : ∀ m, (Fin (k m) → Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] (Fin (k m) → Rᵐᵒᵖ)) (m : ℤ)
    (x : (Fin (k m) → Rᵐᵒᵖ) × (Fin (k (m + 1)) → Rᵐᵒᵖ)) (j : Fin (k (m + 1))) :
    ((twistedSimple k hk g).basis m).repr x (Fin.natAdd (k m) j) = x.2 j := by
  show (((Pi.basisFun Rᵐᵒᵖ (Fin (k m))).prod (Pi.basisFun Rᵐᵒᵖ (Fin (k (m + 1))))).reindex
    finSumFinEquiv).repr x (Fin.natAdd (k m) j) = _
  rw [Module.Basis.repr_reindex_apply, finSumFinEquiv_symm_apply_natAdd,
    Module.Basis.prod_repr_inr, Pi.basisFun_repr]

/-- The matrix of the differential of a twisted simple complex with two terms, in its bases: the
coordinates of the images of the standard basis vectors under the twisting map. -/
theorem twistedSimple_repr_d_basis (k : ℤ → ℕ) (hk : (Function.support k).Finite)
    (g : ∀ m, (Fin (k m) → Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] (Fin (k m) → Rᵐᵒᵖ)) (n : ℤ)
    (h2 : k (n + 1 + 1) = 0) (h0 : k n = 0)
    (hr : (twistedSimple k hk g).rank (n + 1) = (twistedSimple k hk g).rank n)
    (i j : Fin ((twistedSimple k hk g).rank (n + 1))) :
    ((twistedSimple k hk g).basis n).repr
        (((twistedSimple k hk g).complex.d (n + 1) n).hom ((twistedSimple k hk g).basis (n + 1) j))
        (finCongr hr i) =
      g (n + 1)
        (Pi.single (Fin.cast
          (show k (n + 1) + k (n + 1 + 1) = k (n + 1) by rw [h2, add_zero]) j) 1)
        (Fin.cast (show k (n + 1) + k (n + 1 + 1) = k (n + 1) by rw [h2, add_zero]) i) := by
  have hc : k (n + 1) + k (n + 1 + 1) = k (n + 1) := by rw [h2, add_zero]
  obtain ⟨j', rfl⟩ := exists_castAdd_of_eq_zero h2 j
  obtain ⟨i', hi'⟩ := exists_natAdd_of_eq_zero h0 (finCongr hr i)
  rw [hi', twistedSimple_basis_castAdd]
  refine (congrArg (fun x => ((twistedSimple k hk g).basis n).repr x (Fin.natAdd (k n) i'))
    (twistedSimple_d_apply k hk g n _ _)).trans ?_
  refine (twistedSimple_repr_natAdd k hk g n _ i').trans ?_
  have h1 : Fin.cast hc (Fin.castAdd (k (n + 1 + 1)) j') = j' := Fin.ext rfl
  have h3 : Fin.cast hc i = i' := by
    have h4 : (i : ℕ) = k n + (i' : ℕ) := congrArg Fin.val hi'
    exact Fin.ext (show (i : ℕ) = (i' : ℕ) by omega)
  rw [h1, h3]

end BasedChainComplex
