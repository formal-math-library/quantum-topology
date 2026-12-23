/-
The torsion of a sequence of matrices is the official torsion of an acyclic complex.
-/
import Canon.Lemmas.Links2.Proofs.Torsion.BasedComplex
import Canon.Lemmas.SpineCalculus.Torsion.MatTorsion

/-!
# The torsion of a sequence of matrices

`SpineCalculus.Torsion.matTorsion M` is the torsion of a sequence of matrices whose rows and
columns are indexed by finite types.  If the differentials of a chain complex of vector spaces
have these matrices in some bases, it is the official torsion `Torsion.acyclicTorsion` of the
complex in these bases, listed in a fixed order.

## Main results

* `matTorsion_eq_acyclicTorsion`: the torsions agree, for every complex of finite length.
* `exists_acyclicTorsion_eq_mul_matTorsion`: in another order of the bases they agree up to a
  sign that depends only on the order.
-/

open CategoryTheory Module Canon SpineCalculus.Torsion

noncomputable section

namespace Published2.Links.Torsion

universe u v w

section Congr

variable {F : Type u} [Field F] {C : ChainComplex (ModuleCat.{v} F) ℕ}
  {C' : ChainComplex (ModuleCat.{w} F) ℕ} {n : ℕ → ℕ}
  {c : ∀ i, Module.Basis (Fin (n i)) F (C.X i)} {c' : ∀ i, Module.Basis (Fin (n i)) F (C'.X i)}

/-- Two complexes of finite length with the same matrices have the same torsion. -/
theorem acyclicTorsion_congr {m : ℕ} (hm : ∀ i, m < i → n i = 0)
    (h : ∀ i j, (C'.d (i + 1) i).hom (c' (i + 1) j) =
      ∑ k, _root_.Torsion.basisMatrix C c i k j • c' i k) :
    _root_.Torsion.acyclicTorsion C c = _root_.Torsion.acyclicTorsion C' c' := by
  by_cases hB : (ofComplex C c m hm).IsAcyclic
  · rw [← acyclicTorsion_eq C c m hm hB]
    exact (BasedChainComplex.Coordinates.acyclicTorsion_eq (B := ofComplex C c m hm) h hB).symm
  · rw [_root_.Torsion.acyclicTorsion_of_not_acyclic _
        fun hC => hB ((isAcyclic_ofComplex_iff C c m hm).2 hC),
      _root_.Torsion.acyclicTorsion_of_not_acyclic _
        fun hC => hB ((BasedChainComplex.Coordinates.acyclic_iff
          (B := ofComplex C c m hm) h).1 hC)]

end Congr

variable {F : Type} [Field F] {ι : ℕ → Type} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
  {C : ChainComplex (ModuleCat.{v} F) ℕ} {c : ∀ i, Module.Basis (ι i) F (C.X i)}
  {M : ∀ n, Matrix (ι n) (ι (n + 1)) F}

/-- The matrices of the differentials of a complex form a complex. -/
theorem mul_eq_zero_of_d_eq_sum
    (hM : ∀ i j, (C.d (i + 1) i).hom (c (i + 1) j) = ∑ k, M i k j • c i k) (i : ℕ) :
    M i * M (i + 1) = 0 := by
  have hM' : ∀ i, LinearMap.toMatrix (c (i + 1)) (c i) (C.d (i + 1) i).hom = M i := by
    intro i
    ext k j
    rw [LinearMap.toMatrix_apply, hM, map_sum, Finsupp.finsetSum_apply]
    simp [Finsupp.single_apply]
  rw [← hM' i, ← hM' (i + 1), ← LinearMap.toMatrix_comp (c (i + 1 + 1)) (c (i + 1)) (c i)]
  have h : (C.d (i + 1) i).hom ∘ₗ (C.d (i + 1 + 1) (i + 1)).hom = 0 := by
    rw [← ModuleCat.hom_comp, C.d_comp_d]
    rfl
  rw [h, map_zero]

/-- The matrices of a complex of coordinate spaces in the standard bases, listed in the order given
by `e`. -/
theorem basisMatrix_matrixComplex (h : ∀ n, M n * M (n + 1) = 0) {N : ℕ → ℕ}
    (e : ∀ n, ι n ≃ Fin (N n)) (i : ℕ) (k : Fin (N i)) (j : Fin (N (i + 1))) :
    _root_.Torsion.basisMatrix (_root_.Torsion.matrixComplex M h)
      (_root_.Torsion.matrixBasis M h e) i k j = M i ((e i).symm k) ((e (i + 1)).symm j) := by
  refine (LinearMap.toMatrix_apply _ _ _ k j).trans ?_
  refine (_root_.Torsion.matrixBasis_repr _ _ _ i _ k).trans ?_
  rw [_root_.Torsion.matrixBasis_apply]
  refine (congrFun (_root_.Torsion.matrixComplex_d_apply M h i _) _).trans ?_
  rw [Matrix.mulVec_single_one]
  rfl

/-- **The torsion of a sequence of matrices is the official one.**  If the differentials of a chain
complex `C` of finite length have the matrices `M` in the bases `c`, then `matTorsion M` is the
torsion `Torsion.acyclicTorsion` of `C` in these bases, listed in the fixed order. -/
theorem matTorsion_eq_acyclicTorsion {m : ℕ} (hm : ∀ i, m < i → IsEmpty (ι i))
    (hM : ∀ i j, (C.d (i + 1) i).hom (c (i + 1) j) = ∑ k, M i k j • c i k) :
    matTorsion M =
      _root_.Torsion.acyclicTorsion C fun i => (c i).reindex (Fintype.equivFin (ι i)) := by
  have hm' : ∀ i, m < i → Fintype.card (ι i) = 0 := card_eq_zero_of_isEmpty hm
  rw [matTorsion_eq (mul_eq_zero_of_d_eq_sum hM)]
  refine acyclicTorsion_congr hm' fun i j => ?_
  rw [Basis.reindex_apply, hM]
  refine ((Fintype.equivFin (ι i)).symm.sum_comp _).symm.trans (Finset.sum_congr rfl fun k _ => ?_)
  rw [basisMatrix_matrixComplex, Basis.reindex_apply]

/-- **Another order of the bases.**  For every order `e` of the bases there is a sign, the same for
all complexes, that turns `matTorsion M` into the official torsion of `C` in the bases `c` listed
in the order `e`. -/
theorem exists_acyclicTorsion_eq_mul_matTorsion {N : ℕ → ℕ} (e : ∀ n, ι n ≃ Fin (N n)) {m : ℕ}
    (hm : ∀ i, m < i → IsEmpty (ι i)) :
    ∃ s : ℤˣ, ∀ (C : ChainComplex (ModuleCat.{v} F) ℕ) (c : ∀ i, Module.Basis (ι i) F (C.X i))
      (M : ∀ n, Matrix (ι n) (ι (n + 1)) F),
      (∀ i j, (C.d (i + 1) i).hom (c (i + 1) j) = ∑ k, M i k j • c i k) →
        _root_.Torsion.acyclicTorsion C (fun i => (c i).reindex (e i)) =
          ((s : ℤ) : F) * matTorsion M := by
  obtain ⟨s, hs⟩ := SpineCalculus.Torsion.exists_acyclicTorsion_eq_mul_matTorsion (F := F) e hm
  refine ⟨s, fun C c M hM => ?_⟩
  rw [← hs M (mul_eq_zero_of_d_eq_sum hM)]
  have hN : ∀ i, m < i → N i = 0 := fun i hi => by
    have := hm i hi
    rw [← Fintype.card_fin (N i), ← Fintype.card_congr (e i), Fintype.card_eq_zero]
  refine (acyclicTorsion_congr hN fun i j => ?_).symm
  rw [Basis.reindex_apply, hM]
  refine ((e i).symm.sum_comp _).symm.trans (Finset.sum_congr rfl fun k _ => ?_)
  rw [basisMatrix_matrixComplex, Basis.reindex_apply]

end Published2.Links.Torsion

end
