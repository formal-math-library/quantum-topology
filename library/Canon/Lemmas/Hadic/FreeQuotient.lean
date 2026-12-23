/-
Topologically free modules and free modules over truncated power series.
-/
import Canon.Hadic.Basic
import Canon.Lemmas.Hadic.Basic
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.TensorProduct.Free

/-!
# Topologically free modules and truncated power series

* `Hadic.IsTopologicallyFree.free_quotient`: the quotient of a topologically free module by `hⁿ` is
  a free module over the truncated power series.
* `Hadic.eq_zero_of_free_quotient`: a separated module whose quotients by the powers of `h` are free
  has no torsion.
-/

open PowerSeries Finset

namespace Hadic

variable {k : Type*} [CommRing k] {V : Type*} [AddCommGroup V] [Module k⟦X⟧ V]

/-- A finite linear combination of a topological basis is a multiple of `hⁿ` only if its
coefficients are. -/
theorem IsTopologicalBasis.exists_eq_smul_of_linearCombination {ι : Type*} {e : ι → V}
    (he : IsTopologicalBasis k e) {c : ι →₀ k⟦X⟧} {n : ℕ} {y : V}
    (h : Finsupp.linearCombination k⟦X⟧ e c = (X ^ n : k⟦X⟧) • y) :
    ∃ d : ι →₀ k⟦X⟧, c = (X ^ n : k⟦X⟧) • d := by
  obtain ⟨a, ⟨ha, hay⟩, -⟩ := he.existsUnique_coord y
  have h1 : IsZeroConvergent k (⇑c) ∧ HasSum k (fun i => c i • e i) ((X ^ n : k⟦X⟧) • y) := by
    refine ⟨fun m => c.support.finite_toSet.subset fun i hi => ?_, fun m => ⟨c.support, fun G hG =>
      ⟨0, ?_⟩⟩⟩
    · refine Finsupp.mem_support_iff.2 fun h0 => hi ⟨0, by rw [h0, smul_zero]⟩
    · rw [smul_zero, sub_eq_zero, ← h, Finsupp.linearCombination_apply, Finsupp.sum]
      exact sum_subset hG fun i _ hi => by rw [Finsupp.notMem_support_iff.1 hi, zero_smul]
  have h2 : IsZeroConvergent k (fun i => X ^ n * a i) ∧
      HasSum k (fun i => (X ^ n * a i) • e i) ((X ^ n : k⟦X⟧) • y) := by
    refine ⟨fun m => (ha m).subset fun i hi ⟨b, hb⟩ => hi ⟨X ^ n * b, ?_⟩, fun m => ?_⟩
    · change X ^ n * a i = _
      rw [hb, smul_eq_mul, smul_eq_mul, mul_left_comm]
    · obtain ⟨F, hF⟩ := hay m
      refine ⟨F, fun G hG => ?_⟩
      obtain ⟨z, hz⟩ := hF G hG
      refine ⟨(X ^ n : k⟦X⟧) • z, ?_⟩
      simp only [mul_smul]
      rw [← smul_sum, ← smul_sub, hz, smul_comm]
  have h3 := (he.existsUnique_coord _).unique h1 h2
  classical
  refine ⟨Finsupp.onFinset c.support (fun i => if c i = 0 then 0 else a i) fun i hi => ?_,
    Finsupp.ext fun i => ?_⟩
  · exact Finsupp.mem_support_iff.2 fun h0 => hi (if_pos h0)
  · rw [Finsupp.smul_apply, Finsupp.onFinset_apply, smul_eq_mul]
    split_ifs with h0
    · rw [h0, mul_zero]
    · exact congrFun h3 i

/-- The quotient of a topologically free module by `hⁿ` is a free module over the power series
modulo `hⁿ`. -/
theorem IsTopologicallyFree.free_quotient (h : IsTopologicallyFree k V) (n : ℕ) :
    Module.Free (k⟦X⟧ ⧸ Ideal.span {(X : k⟦X⟧)} ^ n)
      (V ⧸ (Ideal.span {(X : k⟦X⟧)} ^ n • ⊤ : Submodule k⟦X⟧ V)) := by
  obtain ⟨s, hs⟩ := h
  let φ : (s →₀ k⟦X⟧) →ₗ[k⟦X⟧] V := Finsupp.linearCombination k⟦X⟧ Subtype.val
  have hφ : (Ideal.span {(X : k⟦X⟧)} ^ n • ⊤ : Submodule k⟦X⟧ (s →₀ k⟦X⟧)) ≤
      (Ideal.span {(X : k⟦X⟧)} ^ n • ⊤ : Submodule k⟦X⟧ V).comap φ := by
    intro c hc
    obtain ⟨d, rfl⟩ := (mem_span_pow_smul_top (X : k⟦X⟧)).1 hc
    exact (mem_span_pow_smul_top (X : k⟦X⟧)).2 ⟨φ d, map_smul φ _ d⟩
  let ψ := (Submodule.mapQ _ _ φ hφ).extendScalarsOfSurjective
    (S := k⟦X⟧ ⧸ Ideal.span {(X : k⟦X⟧)} ^ n) Ideal.Quotient.mk_surjective
  have hψ : Function.Bijective ψ := by
    constructor
    · refine (injective_iff_map_eq_zero ψ).2 fun c hc => ?_
      obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      obtain ⟨y, hy⟩ := (mem_span_pow_smul_top (X : k⟦X⟧)).1
        ((Submodule.Quotient.mk_eq_zero _).1 hc)
      exact (Submodule.Quotient.mk_eq_zero _).2 ((mem_span_pow_smul_top (X : k⟦X⟧)).2
        (hs.exists_eq_smul_of_linearCombination hy))
    · intro x
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨a, ⟨-, ha⟩, -⟩ := hs.existsUnique_coord x
      obtain ⟨F, hF⟩ := ha n
      refine ⟨Submodule.Quotient.mk (∑ i ∈ F, Finsupp.single i (a i)), Eq.symm ?_⟩
      refine (Submodule.Quotient.eq _).2 ((mem_span_pow_smul_top (X : k⟦X⟧)).2 ?_)
      simpa [φ] using hF F subset_rfl
  have : Module.Free (k⟦X⟧ ⧸ Ideal.span {(X : k⟦X⟧)} ^ n)
      ((s →₀ k⟦X⟧) ⧸ (Ideal.span {(X : k⟦X⟧)} ^ n • ⊤ : Submodule k⟦X⟧ (s →₀ k⟦X⟧))) :=
    Module.Free.of_equiv ((TensorProduct.quotTensorEquivQuotSMul _ _).extendScalarsOfSurjective
      Ideal.Quotient.mk_surjective)
  exact Module.Free.of_equiv (LinearEquiv.ofBijective ψ hψ)

/-- A separated module whose quotients by the powers of `h` are free over the truncated power series
has no torsion. -/
theorem eq_zero_of_free_quotient [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) V]
    (h : ∀ n, 1 ≤ n → Module.Free (k⟦X⟧ ⧸ Ideal.span {(X : k⟦X⟧)} ^ n)
      (V ⧸ (Ideal.span {(X : k⟦X⟧)} ^ n • ⊤ : Submodule k⟦X⟧ V))) {x : V}
    (hx : (X : k⟦X⟧) • x = 0) : x = 0 := by
  refine (isHausdorff_span_iff (X : k⟦X⟧)).1 inferInstance x fun n => ?_
  have := h (n + 1) n.succ_pos
  let b := Module.Free.chooseBasis (k⟦X⟧ ⧸ Ideal.span {(X : k⟦X⟧)} ^ (n + 1))
    (V ⧸ (Ideal.span {(X : k⟦X⟧)} ^ (n + 1) • ⊤ : Submodule k⟦X⟧ V))
  have h1 (i) : (X : k⟦X⟧) • b.repr (Submodule.Quotient.mk x) i = 0 := by
    have h2 : (X : k⟦X⟧) • (Submodule.Quotient.mk x :
        V ⧸ (Ideal.span {(X : k⟦X⟧)} ^ (n + 1) • ⊤ : Submodule k⟦X⟧ V)) = 0 := by
      rw [← Submodule.Quotient.mk_smul, hx, Submodule.Quotient.mk_zero]
    have h3 := b.repr.toLinearMap.map_smul_of_tower (X : k⟦X⟧) (Submodule.Quotient.mk x)
    rw [h2, map_zero] at h3
    exact (DFunLike.congr_fun h3 i).symm
  have h3 (i) : ∃ d, b.repr (Submodule.Quotient.mk x) i = (X ^ n : k⟦X⟧) • d := by
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (b.repr (Submodule.Quotient.mk x) i)
    have h4 := h1 i
    rw [← hf] at h4 ⊢
    have h5 : X * f ∈ Ideal.span {(X : k⟦X⟧)} ^ (n + 1) := Ideal.Quotient.eq_zero_iff_mem.1 h4
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, pow_succ'] at h5
    obtain ⟨g, hg⟩ := h5
    exact ⟨Ideal.Quotient.mk _ g, by
      rw [X_mul_cancel (hg.trans (mul_assoc _ _ _))]; rfl⟩
  choose d hd using h3
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _
    (∑ i ∈ (b.repr (Submodule.Quotient.mk x)).support, d i • b i)
  have h6 : (Submodule.Quotient.mk x :
      V ⧸ (Ideal.span {(X : k⟦X⟧)} ^ (n + 1) • ⊤ : Submodule k⟦X⟧ V)) =
      Submodule.Quotient.mk ((X ^ n : k⟦X⟧) • y) := by
    rw [Submodule.Quotient.mk_smul, hy, smul_sum]
    refine (b.linearCombination_repr _).symm.trans (sum_congr rfl fun i _ => ?_)
    rw [hd]
    exact smul_assoc (X ^ n : k⟦X⟧) (d i) (b i)
  obtain ⟨z, hz⟩ := (mem_span_pow_smul_top (X : k⟦X⟧)).1 ((Submodule.Quotient.eq _).1 h6)
  exact ⟨y + (X : k⟦X⟧) • z, by rw [smul_add, smul_smul, ← pow_succ, ← hz, add_sub_cancel]⟩

end Hadic
