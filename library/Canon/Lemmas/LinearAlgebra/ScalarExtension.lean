import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Forms of a module over a subfield

Let `k` be a commutative algebra over a field `F`, `V` a `k`-module and `V₀` an `F`-subspace of
`V`.  We say nothing about `V₀` spanning `V`; the two lemmas concern the injectivity of the
natural map `k ⊗[F] V₀ → V`, in elementary terms.
-/

namespace Submodule

variable {F : Type*} [Field F] {k : Type*} [CommRing k] [Algebra F k]
  {V : Type*} [AddCommGroup V] [Module k V] [Module F V] [IsScalarTower F k V]

/-- If no relation `∑ l, a l • x l = 0` holds between non-zero elements `x l` of `V₀` with
coefficients `a l` in `k` that are linearly independent over `F`, then every family of elements
of `V₀` that is linearly independent over `F` is linearly independent over `k`. -/
theorem linearIndependent_of_forall_sum_smul_eq_zero (V₀ : Submodule F V)
    (h : ∀ (m : ℕ) (a : Fin m → k), LinearIndependent F a → ∀ x : Fin m → V,
      (∀ l, x l ∈ V₀) → ∑ l, a l • x l = 0 → ∀ l, x l = 0)
    {ι : Type*} (v : ι → V) (hv : ∀ i, v i ∈ V₀) (hli : LinearIndependent F v) :
    LinearIndependent k v := by
  classical
  rw [linearIndependent_iff']
  intro s c hc i hi
  -- a basis over `F` of the span of the coefficients
  set W : Submodule F k := span F (c '' (s : Set ι)) with hW
  have : FiniteDimensional F W := FiniteDimensional.span_of_finite F (s.finite_toSet.image c)
  set bW := Module.finBasis F W with hbW
  have ha : LinearIndependent F fun l => (bW l : k) :=
    bW.linearIndependent.map' W.subtype W.ker_subtype
  have hcW : ∀ j ∈ s, c j ∈ W := fun j hj => subset_span (Set.mem_image_of_mem c hj)
  -- the coordinates of the coefficients
  set q : ι → Fin (Module.finrank F W) → F := fun j l =>
    if hj : j ∈ s then bW.repr ⟨c j, hcW j hj⟩ l else 0 with hq
  have hcq : ∀ j ∈ s, c j = ∑ l, q j l • (bW l : k) := by
    intro j hj
    have h1 := bW.sum_repr ⟨c j, hcW j hj⟩
    have h2 := congrArg (W.subtype) h1
    rw [map_sum] at h2
    rw [← show W.subtype ⟨c j, hcW j hj⟩ = c j from rfl, ← h2]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hq]
    simp only [dif_pos hj, map_smul, subtype_apply]
  -- the relation, sorted by the basis
  have hswap : ∑ l, (bW l : k) • ∑ j ∈ s, q j l • v j = 0 := by
    rw [← hc]
    simp only [Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hcq j hj, Finset.sum_smul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_assoc, smul_comm]
  have hx := h _ (fun l => (bW l : k)) ha (fun l => ∑ j ∈ s, q j l • v j)
    (fun l => sum_mem fun j _ => V₀.smul_mem _ (hv j)) hswap
  rw [hcq i hi]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [linearIndependent_iff'.1 hli s (fun j => q j l) (hx l) i hi, zero_smul]

omit [Algebra F k] [IsScalarTower F k V] in
/-- If `V` is finitely generated over `k` and every finite family of elements of `V₀` that is
linearly independent over `F` is linearly independent over `k`, then `V₀` is
finite-dimensional over `F`. -/
theorem finite_of_forall_linearIndependent [Nontrivial k] [Module.Finite k V]
    (V₀ : Submodule F V)
    (h : ∀ (n : ℕ) (v : Fin n → V), (∀ i, v i ∈ V₀) → LinearIndependent F v →
      LinearIndependent k v) :
    Module.Finite F V₀ := by
  classical
  rw [← Module.rank_lt_aleph0_iff]
  refine lt_of_le_of_lt (_root_.rank_le (n := Module.finrank k V) fun s hs => ?_)
    Cardinal.natCast_lt_aleph0
  -- an independent finite subset of `V₀`, numbered, is independent over `k`
  have h1 : LinearIndependent F fun j : Fin s.card => ((s.equivFin.symm j : V₀) : V) :=
    (hs.map' V₀.subtype V₀.ker_subtype).comp s.equivFin.symm s.equivFin.symm.injective
  have h2 := (h s.card _ (fun j => (s.equivFin.symm j : V₀).2) h1).fintype_card_le_finrank
  rwa [Fintype.card_fin] at h2

end Submodule
