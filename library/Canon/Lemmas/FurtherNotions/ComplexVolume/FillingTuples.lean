/-
Fillings of the bar resolution as fillings of tuples relative to cosets.
-/
import Canon.Lemmas.FurtherNotions.ComplexVolume.BarFillings
import Canon.Lemmas.FurtherNotions.ComplexVolume.VertexTuples
import Canon.Lemmas.Ptolemy.CosetChainMap

/-!
# Bar fillings and tuples

A filling of the bar resolution of `SL(n, ℂ)` by smooth chains gives equivariant fillings of the
tuples of elements of `SL(n, ℂ)` by chains relative to the left cosets of `N`. The value of the
filling of a tuple is the integral of the invariant three-form up to a function of its faces.

## Main results

* `Gauge.IsBarFilling.exists_isTupleMap`: the fillings of tuples and their values.
-/

open Finsupp SingularSubdivision Matrix
open scoped Manifold ContDiff Matrix.Norms.L2Operator Real

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

open Ptolemy Ptolemy.CosetChains EquivariantChain

variable {n : ℕ} {S : ∀ k, (Fin k → SpecialLinearGroup (Fin n) ℂ) → MatrixChain n k}

/-- The simplices of the filling of a tuple lie in the coset of its first vertex, if the tuple lies
in one coset. -/
theorem IsBarFilling.exists_eq_mul (hS : IsBarFilling S) {k : ℕ}
    {x : Fin (k + 1) → SpecialLinearGroup (Fin n) ℂ}
    {σ : Manifold.SmoothSimplex 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (Matrix (Fin n) (Fin n) ℂ) k}
    (hσ : σ ∈ (tupleChain S k x).support) (t : Splx k) :
    ∃ u : SpecialLinearGroup (Fin n) ℂ, σ.1 t = (x 0 * u : SpecialLinearGroup (Fin n) ℂ) ∧
      ((∀ i, (x i : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) = x 0) →
        u ∈ unipotentSubgroup n) := by
  classical
  obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hσ)
  obtain ⟨u, hu, hu'⟩ := hS.2.2 _ _ τ hτ t
  exact ⟨u, congrArg ((x 0 : Matrix (Fin n) (Fin n) ℂ) * ·) hu, fun hx => hu' fun i =>
    QuotientGroup.eq.1 ((hx i.castSucc).trans (hx i.succ).symm)⟩

/-- The chain of `SL(n, ℂ)` given by a translated smooth chain. -/
theorem push_matrixOf_translateChain {k : ℕ} {d : MatrixChain n k}
    {z : SChain (SpecialLinearGroup (Fin n) ℂ) k}
    (h : push (matrixOf n) k z = Manifold.toSChain k d) (g : SpecialLinearGroup (Fin n) ℂ) :
    push (matrixOf n) k (translateChain n g k z) =
      Manifold.toSChain k (MatrixChain.mulLeft g k d) := by
  rw [MatrixChain.mulLeft, Manifold.toSChain_pushChain, ← h, push_push, translateChain, push_push]
  rfl

/-- The map to relative chains is equivariant on all chains. -/
theorem ofChain_translateChain (k : ℕ) (g : SpecialLinearGroup (Fin n) ℂ)
    (z : SChain (SpecialLinearGroup (Fin n) ℂ) k) :
    ofChain n k (translateChain n g k z) = g • ofChain n k z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb, smul_add]
  | single σ m =>
    rw [← smul_single_one, map_smul, map_zsmul, map_zsmul, translateChain_single, ofChain_smul,
      smul_comm]

/-- **The fillings of tuples.** -/
theorem IsBarFilling.exists_isTupleMap (hS : IsBarFilling S) :
    ∃ Φ : ∀ k, (Fin (k + 1) → SpecialLinearGroup (Fin n) ℂ) → CosetChains n k, IsTupleMap Φ ∧
      ∃ E : (Fin 2 → SpecialLinearGroup (Fin n) ℂ) →
          ℂ ⧸ AddSubgroup.zmultiples (4 * π ^ 2 : ℂ),
        (∀ g, (∀ i, g i ∈ unipotentSubgroup n) → E g = 0) ∧
        ∀ g : Fin 3 → SpecialLinearGroup (Fin n) ℂ, value n (Φ 3 (Fin.partialProd g)) =
          ((S 3 g).integral : ℂ ⧸ AddSubgroup.zmultiples (4 * π ^ 2 : ℂ)) + (E (Fin.tail g) +
            ∑ j : Fin 3, (-1 : ℤ) ^ ((j : ℕ) + 1) • E (Fin.contractNth j (· * ·) g)) := by
  choose Z hZ using fun k (x : Fin (k + 1) → SpecialLinearGroup (Fin n) ℂ) =>
    MatrixChain.exists_push_eq (d := tupleChain S k x) fun σ hσ t => by
      obtain ⟨u, hu, -⟩ := hS.exists_eq_mul hσ t
      rw [hu]
      exact (x 0 * u).2
  have hZg : ∀ k (g : SpecialLinearGroup (Fin n) ℂ) x, Z k (g • x) = translateChain n g k (Z k x) :=
    fun k g x => push_matrixOf_injective <| by
      rw [hZ, tupleChain_smul, push_matrixOf_translateChain (hZ k x)]
  have hZb : ∀ k < 3, ∀ x, sbdry _ k (Z (k + 1) x) =
      ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • Z k (x ∘ i.succAbove) :=
    fun k hk x => push_matrixOf_injective <| by
      rw [push_sbdry, hZ, Manifold.sbdry_toSChain, chainBoundary_tupleChain (hS.2.1 k hk), map_sum,
        map_sum]
      simp only [map_smul, hZ]
  have hZ0 : ∀ x, ofChain n 0 (Z 0 x) = point n (x 0) := fun x => by
    obtain ⟨σ, hσ, hσ'⟩ := hS.1
    rw [show Z 0 x = Finsupp.single (⟨fun _ => x 0, continuous_const⟩ :
      C(Splx 0, SpecialLinearGroup (Fin n) ℂ)) 1 from push_matrixOf_injective ?_]
    · exact ofChain_zero_single n _
    rw [hZ, tupleChain, Subsingleton.elim (fun i : Fin 0 => (x i.castSucc)⁻¹ * x i.succ) ![], hσ,
      MatrixChain.mulLeft, Manifold.pushChain_single, push_single]
    refine mapDomain_single.trans (congrArg (single · 1) (ContinuousMap.ext fun t => ?_))
    exact (congrArg ((x 0 : Matrix (Fin n) (Fin n) ℂ) * ·) (hσ' t)).trans (mul_one _)
  have hZc : ∀ k x, (∀ i, (x i : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) = x 0) →
      Z k x ∈ cosetSimplices n k := fun k x hx τ hτ => by
    obtain ⟨σ, hσ, e⟩ := MatrixChain.exists_mem_support (hZ k x) hτ
    refine isInCoset_of_forall_eq fun s t => ?_
    have key : ∀ t, (τ t : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) = x 0 := fun t => by
      obtain ⟨u, hu, hu'⟩ := hS.exists_eq_mul hσ t
      rw [show τ t = x 0 * u from Subtype.ext ((e t).symm.trans hu)]
      exact (QuotientGroup.eq.2 (by simpa using hu' hx)).symm
    rw [key, key]
  have hlin : ∀ k (z : TupleComplex.Chain (SpecialLinearGroup (Fin n) ℂ) (k + 2)),
      linearCombination ℤ (fun x => TupleComplex.bdry _ (k + 1) (single x 1)) z =
        TupleComplex.bdry _ (k + 1) z := fun k z => by
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | single x m => rw [linearCombination_single, ← map_smul, smul_single_one]
  have hsum : ∀ k (f : (Fin (k + 1) → SpecialLinearGroup (Fin n) ℂ) → CosetChains n k) x,
      linearCombination ℤ f (TupleComplex.bdry _ (k + 1) (single x 1)) =
        ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • f (x ∘ i.succAbove) := fun k f x => by
    simp only [TupleComplex.bdry_single, map_sum, map_smul, linearCombination_single, one_smul]
  obtain ⟨Φ, hΦ, hΦf⟩ := exists_chainMap_extending (G := SpecialLinearGroup (Fin n) ℂ)
    (S := fun k => Fin (k + 1) → SpecialLinearGroup (Fin n) ℂ)
    (d := fun k x => TupleComplex.bdry _ (k + 1) (single x 1)) (δ := boundary n)
    (fun k g x => by
      simp only [TupleComplex.bdry_single, mapDomain_finsetSum, mapDomain_smul, mapDomain_single]
      rfl)
    (fun k x => by rw [hlin, TupleComplex.bdry_bdry])
    (fun k g x hx => mul_eq_right.1 (congrFun hx 0))
    (boundary_smul n) (exists_boundary_eq n) (fun k x => ofChain n k (Z k x)) 2
    (fun k _ g x => by rw [hZg, ofChain_translateChain])
    (fun k hk x => by
      rw [boundary_ofChain_apply, hZb k (by omega), hsum, map_sum]
      simp only [map_zsmul])
  have hb : ∀ k x, boundary n k (Φ (k + 1) x) =
      ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • Φ k (x ∘ i.succAbove) := fun k x =>
    (hΦ.comm k x).trans (hsum k _ x)
  have hc : ∀ k x, (∀ i, (x i : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) = x 0) →
      Φ (k + 1) x = 0
    | 0, x, hx => (congrFun (hΦf 1 (by omega)) x).trans (relativeClass_eq_zero n (hZc _ x hx))
    | 1, x, hx => (congrFun (hΦf 2 (by omega)) x).trans (relativeClass_eq_zero n (hZc _ x hx))
    | 2, x, hx => (congrFun (hΦf 3 (by omega)) x).trans (relativeClass_eq_zero n (hZc _ x hx))
    | 3, x, hx => Subtype.ext <| (hb 3 x).trans <| Finset.sum_eq_zero fun i _ => by
        rw [congrFun (hΦf 3 (by omega)) _]
        refine smul_eq_zero_of_right _ (relativeClass_eq_zero n (hZc _ _ fun j => ?_))
        rw [Function.comp_apply, Function.comp_apply, hx, hx (i.succAbove 0)]
    | k + 4, x, _ => Subtype.ext (Φ (k + 5) x).2
  obtain ⟨D, hDg, hD0, hD⟩ := exists_chainCocycle_eq_integral n
  have hDc : ∀ z ∈ cosetSimplices n 2, D z = 0 := fun z hz =>
    (Submodule.mem_bot ℤ).1 <| map_mem_of_mem_cosetSimplices (f := D.toIntLinearMap) (P := ⊥)
      (fun σ hσ => (Submodule.mem_bot ℤ).2 <| hD0 σ (σ (vertices 2 0)) fun t =>
        QuotientGroup.eq.1 (hσ t).symm) hz
  refine ⟨Φ, ⟨fun k g x => hΦ.equivariant k g x, hb,
    fun x => (congrFun (hΦf 0 (by omega)) x).trans (hZ0 x), hc⟩,
    fun g => D (Z 2 (Fin.partialProd g)), fun g hg => hDc _ (hZc _ _ fun i => ?_), fun g => ?_⟩
  · induction i using Fin.induction with
    | zero => rfl
    | succ j hj => rw [Fin.partialProd_succ, QuotientGroup.mk_mul_of_mem _ (hg j), hj]
  · rw [congrFun (hΦf 3 (by omega)) _, value_ofChain, hD _ _ (hZ 3 _), tupleChain_partialProd,
      hZb 2 (by omega), map_sum, Fin.sum_univ_succ]
    congr 2
    · rw [show Fin.partialProd g ∘ (0 : Fin 4).succAbove = g 0 • Fin.partialProd (Fin.tail g) from
          funext fun i => Fin.partialProd_succ' g i, hZg, Fin.val_zero, pow_zero, one_smul]
      exact hDg _ _
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Fin.partialProd_contractNth, map_zsmul, Fin.val_succ]

end Gauge

end
