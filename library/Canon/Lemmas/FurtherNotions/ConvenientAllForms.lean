/-
Every real vector space is convenient with all its linear forms.
-/
import Canon.FieldTheory.ConvenientSpace
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# All linear forms

The sets that are bounded under all linear forms of a real vector space are the bounded subsets of
its subspaces of finite dimension.  With these forms every vector space is convenient, and every
bilinear map is bounded.

* `FurtherNotions.ConvenientAllForms.finiteDimensional_span`: bounded sets have finite dimension.
* `FurtherNotions.ConvenientAllForms.isConvenientOn_univ`: the vector space is convenient.
* `FurtherNotions.ConvenientAllForms.isScalarlyBounded_image2`: bilinear maps are bounded.
-/

open Filter Topology

namespace FurtherNotions.ConvenientAllForms

variable {V W Z : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  [AddCommGroup Z] [Module ℝ Z]

/-- A linearly independent sequence is not bounded under all linear forms. -/
theorem not_isScalarlyBounded_range {b : ℕ → V} (hb : LinearIndependent ℝ b) :
    ¬IsScalarlyBounded (fun (f : V →ₗ[ℝ] ℝ) v => f v) (Set.range b) := by
  intro h
  obtain ⟨f, hf⟩ := LinearMap.exists_extend
    ((Finsupp.linearCombination ℝ fun i : ℕ => (i : ℝ)).comp hb.repr)
  obtain ⟨C, hC⟩ := h f
  obtain ⟨m, hm⟩ := exists_nat_gt C
  have h1 := LinearMap.congr_fun hf ⟨b m, Submodule.subset_span ⟨m, rfl⟩⟩
  have h2 := hC _ ⟨m, rfl⟩
  simp [hb.repr_eq_single m ⟨b m, Submodule.subset_span ⟨m, rfl⟩⟩ rfl] at h1
  simp only at h2
  rw [h1, Nat.abs_cast] at h2
  linarith

/-- A set that is bounded under all linear forms spans a space of finite dimension. -/
theorem finiteDimensional_span {B : Set V}
    (hB : IsScalarlyBounded (fun (f : V →ₗ[ℝ] ℝ) v => f v) B) :
    FiniteDimensional ℝ (Submodule.span ℝ B) := by
  by_contra hW
  obtain ⟨b, hbB, hsp, hli⟩ := exists_linearIndependent ℝ B
  have hinf : b.Infinite := fun hfin => hW <| by
    have := FiniteDimensional.span_of_finite ℝ hfin
    rwa [hsp] at this
  let ι := hinf.natEmbedding
  exact not_isScalarlyBounded_range (b := fun i => (ι i).1) (hli.comp ι ι.injective) fun f =>
    (hB f).imp fun C hC => by rintro _ ⟨i, rfl⟩; exact hC _ (hbB (ι i).2)

/-- A bounded set lies in the space of finitely many vectors, with bounded coordinates. -/
theorem exists_coordinates {B : Set V}
    (hB : IsScalarlyBounded (fun (f : V →ₗ[ℝ] ℝ) v => f v) B) :
    ∃ (n : ℕ) (e : Fin n → V) (c : Fin n → V →ₗ[ℝ] ℝ),
      ∀ v ∈ Submodule.span ℝ B, v = ∑ i, c i v • e i := by
  have := finiteDimensional_span hB
  obtain ⟨W', hW'⟩ := (Submodule.span ℝ B).exists_isCompl
  let bas := Module.finBasis ℝ (Submodule.span ℝ B)
  refine ⟨_, fun i => bas i, fun i =>
    (bas.coord i).comp (Submodule.projectionOnto _ W' hW'), fun v hv => ?_⟩
  have e := congrArg (fun w : Submodule.span ℝ B => (w : V)) (bas.sum_repr ⟨v, hv⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul] at e
  refine e.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
  congr 1
  exact congrArg (fun w => bas.repr w i) (Submodule.projectionOnto_apply_left hW' ⟨v, hv⟩).symm

/-- **Every real vector space is convenient with all its linear forms.** -/
theorem isConvenientOn_univ :
    IsConvenientOn (fun (f : V →ₗ[ℝ] ℝ) v => f v) (Set.univ : Set V) := by
  refine ⟨trivial, fun _ _ _ _ => trivial, fun _ _ _ => trivial, fun f x _ y _ => map_add f x y,
    fun f c x _ => by simp, fun x _ h => (Module.forall_dual_apply_eq_zero_iff ℝ x).1 h,
    fun x t B _ _ hB ht hx => ?_⟩
  obtain ⟨n, e, c, hc⟩ := exists_coordinates hB
  have hw : ∀ j, x j - x 0 ∈ Submodule.span ℝ B := fun j => by
    obtain ⟨b, hb, e⟩ := hx j 0
    exact e ▸ Submodule.smul_mem _ _ (Submodule.subset_span hb)
  have hlim : ∀ f : V →ₗ[ℝ] ℝ, CauchySeq fun j => f (x j) := fun f => by
    obtain ⟨C, hC⟩ := hB f
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 ht (ε / (|C| + 1)) (by positivity)
    refine ⟨max N.1 N.2, fun j hj k hk => ?_⟩
    obtain ⟨b, hb, e⟩ := hx j k
    have htjk : |t j k| < ε / (|C| + 1) := by
      simpa [Real.dist_eq] using
        hN (j, k) ⟨(le_max_left _ _).trans hj, (le_max_right _ _).trans hk⟩
    rw [Real.dist_eq, ← map_sub, e, map_smul, smul_eq_mul, abs_mul]
    calc |t j k| * |f b| ≤ |t j k| * (|C| + 1) :=
          mul_le_mul_of_nonneg_left ((hC b hb).trans (by linarith [le_abs_self C]))
            (abs_nonneg _)
      _ < ε / (|C| + 1) * (|C| + 1) := mul_lt_mul_of_pos_right htjk (by positivity)
      _ = ε := div_mul_cancel₀ _ (by positivity)
  choose a ha using fun i => cauchySeq_tendsto_of_complete (hlim (c i))
  refine ⟨x 0 + ∑ i, (a i - c i (x 0)) • e i, trivial, fun f => ?_⟩
  have hexp : ∀ j, f (x j) = f (x 0) + ∑ i, (c i (x j) - c i (x 0)) * f (e i) := fun j => by
    rw [← sub_eq_iff_eq_add', ← map_sub, hc _ (hw j)]
    simp
  refine Tendsto.congr (fun j => (hexp j).symm) ?_
  rw [map_add, map_sum]
  simp only [map_smul, smul_eq_mul]
  exact tendsto_const_nhds.add (tendsto_finsetSum _ fun i _ => ((ha i).sub_const _).mul_const _)

/-- **Every bilinear map is bounded** for all linear forms. -/
theorem isScalarlyBounded_image2 (m : V →ₗ[ℝ] W →ₗ[ℝ] Z) {A : Set V} {B : Set W}
    (hA : IsScalarlyBounded (fun (f : V →ₗ[ℝ] ℝ) v => f v) A)
    (hB : IsScalarlyBounded (fun (f : W →ₗ[ℝ] ℝ) v => f v) B) :
    IsScalarlyBounded (fun (f : Z →ₗ[ℝ] ℝ) v => f v) (Set.image2 (fun a b => m a b) A B) := by
  intro f
  obtain ⟨n, e, c, hc⟩ := exists_coordinates hA
  choose C hC using fun i => hA (c i)
  choose D hD using fun i => hB (f.comp (m (e i)))
  refine ⟨∑ i, |C i| * |D i|, ?_⟩
  rintro _ ⟨a, ha, b, hb, rfl⟩
  have h : f (m a b) = ∑ i, c i a * f (m (e i) b) := by
    conv_lhs => rw [hc a (Submodule.subset_span ha)]
    simp
  simp only
  rw [h]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul ((hC i a ha).trans (le_abs_self _)) ((hD i b hb).trans (le_abs_self _))
    (abs_nonneg _) (abs_nonneg _)

end FurtherNotions.ConvenientAllForms
