/-
Products of chain maps that anticommute and have square zero up to homotopy.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneHandles.Extension
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

/-!
# Products of anticommuting chain maps

Elements of an algebra that anticommute and have square zero are the values of a homomorphism of an
exterior algebra.  So the products of as many linear combinations are multiples of one product, by
the determinant.  Equivariant chain maps up to homotopy form such an algebra.

## Main definitions

* `FurtherProofs.FloerNaturality.homotopyCon`: homotopy, as a congruence on the chain maps.

## Main results

* `FurtherProofs.FloerNaturality.prod_ofFn_sum_smul`: products in an algebra.
* `FurtherProofs.FloerNaturality.areEquivariantlyHomotopic_prod`: products of chain maps.
-/

open Set FloerAnalysis

namespace FurtherProofs.FloerNaturality

variable {R : Type*} [CommRing R] {n : ℕ}

/-- **Products of linear combinations of anticommuting elements** of square zero are multiples of
the product of the elements by the determinant. -/
theorem prod_ofFn_sum_smul {A : Type*} [Ring A] [Algebra R A] {x : Fin n → A}
    (h₀ : ∀ i, x i * x i = 0) (hx : ∀ i j, x i * x j + x j * x i = 0)
    (c : Matrix (Fin n) (Fin n) R) :
    (List.ofFn fun j => ∑ i, c j i • x i).prod = c.det • (List.ofFn x).prod := by
  have hsq : ∀ v, Fintype.linearCombination R x v * Fintype.linearCombination R x v = 0 :=
    fun v => by
      rw [Fintype.linearCombination_apply, Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_involution (fun p _ => p.swap) (fun p _ => ?_) (fun p _ hp e => hp ?_)
        (fun _ _ => Finset.mem_univ _) fun p _ => p.swap_swap
      · simp only [Prod.fst_swap, Prod.snd_swap, smul_mul_smul_comm, mul_comm (v p.2), ← smul_add,
          hx, smul_zero]
      · have e' : p.2 = p.1 := congrArg Prod.fst e
        rw [e', smul_mul_smul_comm, h₀, smul_zero]
  let L : ExteriorAlgebra R (Fin n → R) →ₐ[R] A := ExteriorAlgebra.lift R ⟨_, hsq⟩
  let g := L.toLinearMap.compAlternatingMap (ExteriorAlgebra.ιMulti R n)
  have hg : ∀ v : Fin n → Fin n → R, g v = (List.ofFn fun j => ∑ i, v j i • x i).prod :=
    fun v => by
      change L (ExteriorAlgebra.ιMulti R n v) = _
      rw [ExteriorAlgebra.ιMulti_apply, map_list_prod, List.map_ofFn]
      exact congrArg (fun l => (List.ofFn l).prod) (funext fun j =>
        (ExteriorAlgebra.lift_ι_apply R _ hsq (v j)).trans (Fintype.linearCombination_apply ..))
  have he : g (Pi.basisFun R (Fin n)) = (List.ofFn x).prod := by
    simp [hg, Pi.single_apply]
  have key : g = (LinearMap.toSpanSingleton R A (List.ofFn x).prod).compAlternatingMap
      (Pi.basisFun R (Fin n)).det := (Pi.basisFun R (Fin n)).ext_alternating fun v hv => by
    let σ := Equiv.ofBijective v (Finite.injective_iff_bijective.1 hv)
    refine (AlternatingMap.map_perm g (Pi.basisFun R (Fin n)) σ).trans (Eq.trans ?_
      (AlternatingMap.map_perm _ (Pi.basisFun R (Fin n)) σ).symm)
    rw [he, LinearMap.compAlternatingMap_apply, Module.Basis.det_self,
      LinearMap.toSpanSingleton_apply_one]
  refine (hg c).symm.trans ?_
  rw [key, Pi.basisFun_det]
  rfl

variable {M : Type*} [AddCommGroup M] [Module R M] {U δ : Module.End R M}

/-- The equivariant chain maps are the maps that commute with the variable and the differential. -/
theorem isEquivariantChainMap_iff_mem_centralizer {φ : Module.End R M} :
    IsEquivariantChainMap U δ U δ φ ↔
      φ ∈ Subalgebra.centralizer R ({U, δ} : Set (Module.End R M)) := by
  simp only [Subalgebra.mem_centralizer_iff, mem_insert_iff, mem_singleton_iff, forall_eq_or_imp,
    forall_eq]
  exact and_congr eq_comm eq_comm

variable (U δ) in
/-- Homotopy is a congruence on the algebra of equivariant chain maps. -/
def homotopyCon : RingCon (Subalgebra.centralizer R ({U, δ} : Set (Module.End R M))) where
  r φ ψ := AreEquivariantlyHomotopic U δ U δ (φ : Module.End R M) ψ
  iseqv := ⟨fun φ => (isEquivariantChainMap_iff_mem_centralizer.2 φ.2).homotopic, .symm, .trans⟩
  add' := .add
  mul' := .comp

/-- **Products of linear combinations of anticommuting chain maps** with square zero are multiples
of one product by the determinant, everything up to homotopy. -/
theorem areEquivariantlyHomotopic_prod {x y : Fin n → Module.End R M}
    (hx : ∀ i, IsEquivariantChainMap U δ U δ (x i))
    (h₀ : ∀ i, AreEquivariantlyHomotopic U δ U δ (x i ∘ₗ x i) 0)
    (hc : ∀ i j, AreEquivariantlyHomotopic U δ U δ (x i ∘ₗ x j + x j ∘ₗ x i) 0)
    {c : Matrix (Fin n) (Fin n) R}
    (hy : ∀ j, AreEquivariantlyHomotopic U δ U δ (y j) (∑ i, c j i • x i)) :
    AreEquivariantlyHomotopic U δ U δ (List.ofFn y).prod (c.det • (List.ofFn x).prod) := by
  let X : Fin n → Subalgebra.centralizer R ({U, δ} : Set (Module.End R M)) := fun i =>
    ⟨x i, isEquivariantChainMap_iff_mem_centralizer.1 (hx i)⟩
  let Y : Fin n → Subalgebra.centralizer R ({U, δ} : Set (Module.End R M)) := fun j =>
    ⟨y j, isEquivariantChainMap_iff_mem_centralizer.1 (hy j).1⟩
  let π := (homotopyCon U δ).mkₐ (α := R)
  have hπ : ∀ {a b}, π a = π b ↔ AreEquivariantlyHomotopic U δ U δ (a : Module.End R M) b :=
    fun {a b} => (homotopyCon U δ).eq
  have key := prod_ofFn_sum_smul (x := fun i => π (X i))
    (fun i => (map_mul π _ _).symm.trans ((hπ.2 (h₀ i)).trans (map_zero π)))
    (fun i j => ((map_add π _ _).trans (congrArg₂ _ (map_mul π _ _) (map_mul π _ _))).symm.trans
      ((hπ.2 (hc i j)).trans (map_zero π))) c
  have hY : (fun j => ∑ i, c j i • π (X i)) = fun j => π (Y j) := funext fun j => by
    simp only [← map_smul, ← map_sum]
    refine (hπ.2 ?_).symm
    simpa [X, Y] using hy j
  rw [hY] at key
  have e : π (List.ofFn Y).prod = π (c.det • (List.ofFn X).prod) := by
    rw [map_list_prod, List.map_ofFn, map_smul, map_list_prod, List.map_ofFn]
    exact key
  have hl : ∀ Z : Fin n → Subalgebra.centralizer R ({U, δ} : Set (Module.End R M)),
      ((List.ofFn Z).prod : Module.End R M) = (List.ofFn fun i => (Z i : Module.End R M)).prod :=
    fun Z => (map_list_prod (Subalgebra.val _) _).trans (congrArg List.prod List.map_ofFn)
  have := hπ.1 e
  rwa [hl, Subalgebra.coe_smul, hl] at this

end FurtherProofs.FloerNaturality
