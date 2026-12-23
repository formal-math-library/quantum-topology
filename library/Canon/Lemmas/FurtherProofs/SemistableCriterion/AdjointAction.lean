/-
The action of the adjoint bundle on the rows in an irreducible block.
-/
import Canon.Lemmas.FurtherProofs.SemistableCriterion.AdjointLattice
import Canon.Lemmas.FurtherProofs.SemistableCriterion.ExtendedBlocks
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# The action of the adjoint bundle on irreducible blocks

The rows in an irreducible block of an associated bundle have no invariant subspace under the action
of the adjoint bundle.

## Main result

* `ClassicalLanglands.BunG.TwoChartTorsor.eq_bot_or_forall_mem`.
-/

noncomputable section

open AlgebraicSet CurveField HopfAlgebra Module TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

/-- **Subspaces and extensions of the field**: if a linear map identifies a space after an extension
of the field, its subspaces are determined by the spans of their images. -/
theorem Submodule.mem_of_apply_mem_span {F Ω V W : Type*} [Field F] [Field Ω] [Algebra F Ω]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] [AddCommGroup W] [Module F W] [Module Ω W]
    [IsScalarTower F Ω W] {f : V →ₗ[F] W} (hf : span Ω (Set.range f) = ⊤)
    (hfin : finrank F V = finrank Ω W) {U : Submodule F V} {v : V}
    (hv : f v ∈ span Ω (f '' U)) : v ∈ U := by
  by_contra h
  obtain ⟨φ, hφ, hU⟩ := U.exists_le_ker_of_notMem h
  let b := Module.finBasis F V
  have hspan : ⊤ ≤ span Ω (Set.range (f ∘ b)) := by
    rw [← hf, span_le]
    rintro _ ⟨v, rfl⟩
    rw [← b.sum_repr v, map_sum]
    exact sum_mem fun i _ ↦ by
      rw [map_smul]
      exact smul_of_tower_mem _ _ (subset_span ⟨i, rfl⟩)
  let b' : Basis (Fin (finrank F V)) Ω W :=
    basisOfTopLeSpanOfCardEqFinrank (f ∘ b) hspan (by rw [Fintype.card_fin, hfin])
  let φ' : W →ₗ[Ω] Ω := b'.constr Ω fun i ↦ algebraMap F Ω (φ (b i))
  have hφ' : φ'.restrictScalars F ∘ₗ f = Algebra.linearMap F Ω ∘ₗ φ := b.ext fun i ↦ by
    have hi : f (b i) = b' i := by simp [b']
    simp [hi, φ']
  have h0 : span Ω (f '' U) ≤ LinearMap.ker φ' := span_le.2 (by
    rintro _ ⟨u, hu, rfl⟩
    exact (LinearMap.congr_fun hφ' u).trans
      ((congrArg (algebraMap F Ω) (hU hu)).trans (map_zero _)))
  exact hφ ((algebraMap F Ω).injective ((LinearMap.congr_fun hφ' v).symm.trans
    ((h0 hv).trans (map_zero _).symm)))

namespace HopfAlgebra.AffineTorsor

variable {k H F : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Field F] [Algebra k F] {d : ℕ}
  (e : Basis (Fin d) k (adjointComodule k H))

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- A torsor over a field has a point over an extension. -/
theorem exists_point (Q : AffineTorsor k H F) : ∃ (Ω : Type u) (_ : Field Ω) (_ : Algebra k Ω)
    (_ : Algebra F Ω) (p : Q →ₐ[F] Ω), ∀ (r : k) q, p (r • q) = algebraMap k Ω r * p q := by
  have := Q.isTorsor.faithfullyFlat
  have : Nontrivial Q := (FaithfulSMul.algebraMap_injective F Q).nontrivial
  obtain ⟨m, hm⟩ := Ideal.exists_maximal Q
  exact ⟨Q ⧸ m, Ideal.Quotient.field m, inferInstance, inferInstance, Ideal.Quotient.mkₐ F m,
    fun r q ↦ (congrArg _ (Algebra.smul_def r q)).trans (map_mul (Ideal.Quotient.mk m) _ _)⟩

/-- **The rows in an irreducible block have no invariant subspace** under the adjoint bundle. -/
theorem eq_bot_or_forall_mem (Q : AffineTorsor k H F)
    {V : BundleQuotient.BlockRepresentation k H} (hV : V.IsIrreducible) (b : ℕ)
    (U : Submodule F (Q.rows V.c)) (hU : ∀ u ∈ U, ∀ i, V.block i ≠ b → (u : Fin V.n → Q) i = 0)
    (h : ∀ a, ∀ u ∈ U, Q.adjointAction e V.isComatrix a u ∈ U) : U = ⊥ ∨
      ∀ u : Q.rows V.c, (∀ i, V.block i ≠ b → (u : Fin V.n → Q) i = 0) → u ∈ U := by
  have hc : FDComod.IsComatrix (k := k) (adjointCoeff e) :=
    (FDComod.isComatrix_coeff (adjointComodule k H) e).transpose_antipode
  obtain ⟨Ω, _, _, _, p, hp⟩ := Q.exists_point
  let f : Q.rows V.c →ₗ[F] Fin V.n → Ω :=
    p.toLinearMap.compLeft (Fin V.n) ∘ₗ (Q.rows V.c).subtype
  have : FiniteDimensional F (Q.rows V.c) := Q.isTorsor.finite_equivariantRows V.isComatrix
  have hf : Submodule.span Ω (Set.range f) = ⊤ := Q.span_range_comp V.isComatrix p.toRingHom
  have hfin : finrank F (Q.rows V.c) = finrank Ω (Fin V.n → Ω) := by
    rw [Q.finrank_rows V.isComatrix, finrank_fin_fun]
  have hmem {U' : Submodule F (Q.rows V.c)} {u} (hu : f u ∈ Submodule.span Ω (f '' U')) :
      u ∈ U' := Submodule.mem_of_apply_mem_span hf hfin hu
  refine (hV.eq_bot_or_forall_mem_extension b (Submodule.span Ω (f '' U)) (fun u hu i hi ↦ ?_)
    fun ξ u hu ↦ ?_).imp (fun h0 ↦ ?_) fun h1 u hu ↦ hmem (h1 _ fun i hi ↦ ?_)
  · induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨u, hu, rfl⟩ := hu
      exact (congrArg p (hU u hu i hi)).trans (map_zero p)
    | zero => rfl
    | add u v _ _ hu hv => rw [Pi.add_apply, hu, hv, add_zero]
    | smul r u _ hu => rw [Pi.smul_apply, hu, smul_zero]
  · let Λ : (Fin d → Ω) →ₗ[Ω] (Fin V.n → Ω) →ₗ[Ω] Fin V.n → Ω :=
      LinearMap.mk₂ Ω (fun t u j ↦ ∑ i, ∑ l,
        algebraMap k Ω (PointDerivation.toForm k H (e l) (V.c i j)) * (t l * u i))
        (fun t t' u ↦ funext fun j ↦ by simp [add_mul, mul_add, Finset.sum_add_distrib])
        (fun r t u ↦ funext fun j ↦ by simp [Finset.mul_sum, mul_assoc, mul_left_comm r])
        (fun t u u' ↦ funext fun j ↦ by simp [mul_add, Finset.sum_add_distrib])
        fun r t u ↦ funext fun j ↦ by simp [Finset.mul_sum, mul_left_comm r]
    have hΛ' (t u) (j : Fin V.n) : Λ t u j = ∑ i, ∑ l,
        algebraMap k Ω (PointDerivation.toForm k H (e l) (V.c i j)) * (t l * u i) := rfl
    have hΛ (a : Q.rows (adjointCoeff e)) (v : Q.rows V.c) :
        Λ (p.toRingHom ∘ (a : Fin d → Q)) (f v) = f (Q.adjointAction e V.isComatrix a v) := by
      funext j
      have h : f (Q.adjointAction e V.isComatrix a v) j =
          p (∑ i, ∑ l, PointDerivation.toForm k H (e l) (V.c i j) •
            ((a : Fin d → Q) l * (v : Fin V.n → Q) i)) := rfl
      rw [h, hΛ']
      simp only [map_sum, hp, map_mul]
      rfl
    have h1 := Submodule.apply_mem_map₂ Λ
      (Q.span_range_comp hc p.toRingHom ▸ Submodule.mem_top (x := fun l ↦
        algebraMap k Ω (e.repr ξ l))) hu
    rw [Submodule.map₂_span_span] at h1
    refine Submodule.span_mono ?_ (cast (congrArg (· ∈ _) (funext fun j ↦ ?_)) h1)
    · rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨_, h a v hv, (hΛ a v).symm⟩
    · rw [hΛ']
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      let e' : Basis (Fin d) k (PointDerivation k H) := e
      have hξ : PointDerivation.toForm k H ξ (V.c i j) =
          ∑ l, PointDerivation.toForm k H (e' l) (V.c i j) * e'.repr ξ l := by
        conv_lhs => rw [← e'.sum_repr ξ]
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
          mul_comm]
      rw [hξ, map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ (congrArg (_ * ·) (mul_comm _ _)).trans
        ((mul_left_comm _ _ _).trans (congrArg (_ * ·) (map_mul _ _ _).symm))
  · refine (Submodule.eq_bot_iff _).2 fun u hu ↦ (Submodule.mem_bot F).1 (hmem ?_)
    have hu0 : f u = 0 := (Submodule.eq_bot_iff _).1 h0 _ (Submodule.subset_span ⟨u, hu, rfl⟩)
    exact hu0 ▸ zero_mem _
  · exact (congrArg p (hu i hi)).trans (map_zero p)

end HopfAlgebra.AffineTorsor

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H K F : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {C : TwoChartCurve k} [Field K] [Algebra k K] [Field F] [Algebra K F] [Algebra k F]
  [IsScalarTower k K F] {d : ℕ} (e : Basis (Fin d) k (adjointComodule k H))
  (T : TwoChartTorsor H C K) (ψ : K ⊗[k] C.A →ₐ[K] F)

/-- **The rows in an irreducible block have no invariant subspace.** -/
theorem eq_bot_or_forall_mem [IsAlgClosed k] {V : BundleQuotient.BlockRepresentation k H}
    (hV : V.IsIrreducible) (b : ℕ) (U : Submodule F (T.Fibre ψ V.c))
    (hU : ∀ u ∈ U, ∀ i, V.block i ≠ b → u.1 i = 0)
    (h : ∀ a, ∀ u ∈ U, adjointAction e T ψ V.isComatrix a u ∈ U) :
    U = ⊥ ∨ ∀ u : T.Fibre ψ V.c, (∀ i, V.block i ≠ b → u.1 i = 0) → u ∈ U :=
  (T.generic ψ).eq_bot_or_forall_mem e hV b U hU h

end ClassicalLanglands.BunG.TwoChartTorsor
