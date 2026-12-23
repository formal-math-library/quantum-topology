/-
Orthonormal bases of the kernels of a continuous family of operators.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Orthonormal bases of the kernels of a family of operators

Near a surjective operator whose kernel has finite dimension the kernels of a continuous family of
operators have bases that depend continuously on the parameter.  The process of Gram and Schmidt
makes them orthonormal for a continuous family of forms that are positive on the kernels.

## Main results

* `FurtherProofs.InstantonKnot.exists_continuousOn_orthonormal_ker`: the orthonormal bases.
-/

open Set Topology Module

namespace FurtherProofs.InstantonKnot

variable {Z X F : Type*} [TopologicalSpace Z] [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The process of Gram and Schmidt for a continuous family of forms. -/
private theorem exists_continuousOn_orthonormal {N : Set Z} {g : Z → X →L[ℝ] X →L[ℝ] ℝ}
    (hg : ContinuousOn g N) (hsymm : ∀ z v w, g z v w = g z w v) {k : ℕ} {b : Z → Fin k → X}
    (hb : ContinuousOn b N) (hli : ∀ z ∈ N, LinearIndependent ℝ (b z))
    (hpos : ∀ z ∈ N, ∀ v ∈ Submodule.span ℝ (range (b z)), v ≠ 0 → 0 < g z v v) :
    ∃ e : Z → Fin k → X, ContinuousOn e N ∧ ∀ z ∈ N,
      (∀ i, e z i ∈ Submodule.span ℝ (range (b z))) ∧
        ∀ i j, g z (e z i) (e z j) = if i = j then 1 else 0 := by
  induction k with
  | zero => exact ⟨b, hb, fun z _ => ⟨fun i => i.elim0, fun i => i.elim0⟩⟩
  | succ k ih =>
    have hle (z) : Submodule.span ℝ (range (Fin.tail (b z))) ≤ Submodule.span ℝ (range (b z)) :=
      Submodule.span_mono (range_comp_subset_range Fin.succ (b z))
    obtain ⟨e, he, h⟩ := ih (b := fun z => Fin.tail (b z))
      (continuousOn_pi.2 fun i => continuousOn_pi.1 hb i.succ)
      (fun z hz => (linearIndependent_finSucc.1 (hli z hz)).1)
      fun z hz v hv => hpos z hz v (hle z hv)
    let u (z : Z) : X := b z 0 - ∑ i, g z (b z 0) (e z i) • e z i
    have hsum (z) (hz : z ∈ N) :
        ∑ i, g z (b z 0) (e z i) • e z i ∈ Submodule.span ℝ (range (Fin.tail (b z))) :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ((h z hz).1 i)
    have hmem (z) (hz : z ∈ N) : u z ∈ Submodule.span ℝ (range (b z)) :=
      Submodule.sub_mem _ (Submodule.subset_span (mem_range_self 0)) (hle z (hsum z hz))
    have hu (z) (hz : z ∈ N) : 0 < g z (u z) (u z) :=
      hpos z hz _ (hmem z hz) fun h0 => (linearIndependent_finSucc.1 (hli z hz)).2 (by
        rw [sub_eq_zero.1 h0]
        exact hsum z hz)
    have horth (z) (hz : z ∈ N) (j) : g z (u z) (e z j) = 0 := by
      simp [u, (h z hz).2]
    have hcont : ContinuousOn u N := (continuousOn_pi.1 hb 0).sub (continuousOn_finsetSum _
      fun i _ => ((hg.clm_apply (continuousOn_pi.1 hb 0)).clm_apply (continuousOn_pi.1 he i)).smul
        (continuousOn_pi.1 he i))
    refine ⟨fun z => Fin.cons ((√(g z (u z) (u z)))⁻¹ • u z) (e z),
      continuousOn_pi.2 (Fin.cases ?_ fun i => continuousOn_pi.1 he i), fun z hz =>
        ⟨Fin.cases (Submodule.smul_mem _ _ (hmem z hz)) fun i => hle z ((h z hz).1 i),
          Fin.cases (Fin.cases ?_ fun j => ?_) fun i => Fin.cases ?_ fun j => ?_⟩⟩
    · exact (((hg.clm_apply hcont).clm_apply hcont).sqrt.inv₀ fun z hz =>
        (Real.sqrt_pos.2 (hu z hz)).ne').smul hcont
    · have h1 := Real.sqrt_pos.2 (hu z hz)
      have h2 := Real.sq_sqrt (hu z hz).le
      simp
      field_simp
      exact h2.symm
    · simp [horth z hz, (Fin.succ_ne_zero j).symm]
    · simp [hsymm z _ (u z), horth z hz]
    · simp [(h z hz).2]

variable [CompleteSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Orthonormal bases of the kernels** of a continuous family of operators. -/
theorem exists_continuousOn_orthonormal_ker {z₀ : Z} {L : Z → X →L[ℝ] F}
    {g : Z → X →L[ℝ] X →L[ℝ] ℝ} {k : ℕ} (hL : Continuous L) (hg : Continuous g)
    (hsymm : ∀ z v w, g z v w = g z w v) (hpos : ∀ z v, L z v = 0 → v ≠ 0 → 0 < g z v v)
    (honto : Function.Surjective (L z₀)) (hker : finrank ℝ (L z₀).ker = k)
    [FiniteDimensional ℝ (L z₀).ker] :
    ∃ N ∈ 𝓝 z₀, ∃ e : Z → Fin k → X, ContinuousOn e N ∧ ∀ z ∈ N,
      Submodule.span ℝ (range (e z)) = (L z).ker ∧
        ∀ i j, g z (e z i) (e z j) = if i = j then 1 else 0 := by
  obtain ⟨P, hP⟩ := Submodule.ClosedComplemented.of_finiteDimensional (L z₀).ker
  let T (z : Z) : X →L[ℝ] F × (L z₀).ker := (L z).prod P
  have hT : Continuous T :=
    (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp (hL.prodMk continuous_const)
  let N : Set Z := {z | T z ∈ range ((↑) : (X ≃L[ℝ] F × (L z₀).ker) → X →L[ℝ] F × (L z₀).ker)}
  have h₀ : z₀ ∈ N := by
    refine ⟨.ofBijective (T z₀) (LinearMap.ker_eq_bot'.2 fun v hv => ?_)
      (LinearMap.range_eq_top.2 fun y => ?_), rfl⟩
    · obtain ⟨h1, h2⟩ := Prod.mk.inj hv
      simpa using congrArg Subtype.val ((hP ⟨v, h1⟩).symm.trans h2)
    · obtain ⟨v, hv⟩ := honto y.1
      refine ⟨v + (y.2 - P v : (L z₀).ker), Prod.ext ?_ ?_⟩
      · have h1 : L z₀ (y.2 - P v : (L z₀).ker) = 0 := (y.2 - P v).2
        exact (map_add (L z₀) _ _).trans (by rw [hv, h1, add_zero])
      · exact (map_add P _ _).trans (by rw [hP, add_sub_cancel])
  let b := finBasisOfFinrankEq ℝ (L z₀).ker hker
  have hb (z) (hz : z ∈ N) : LinearIndependent ℝ (fun i => (T z).inverse (0, b i)) ∧
      Submodule.span ℝ (range fun i => (T z).inverse (0, b i)) = (L z).ker := by
    obtain ⟨A, hA⟩ := hz
    rw [← hA, ContinuousLinearMap.inverse_equiv]
    let f : (L z₀).ker →ₗ[ℝ] X := A.symm.toLinearMap ∘ₗ LinearMap.inr ℝ F (L z₀).ker
    have hf : LinearMap.ker f = ⊥ :=
      LinearMap.ker_eq_bot.2 (A.symm.injective.comp (Prod.mk_right_injective 0))
    refine ⟨b.linearIndependent.map' f hf, ?_⟩
    have h1 : Submodule.span ℝ (range (f ∘ b)) = LinearMap.range f := by
      rw [range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top]
    refine h1.trans (Submodule.ext fun v => ⟨?_, fun hv => ⟨P v, A.symm_apply_eq.2 ?_⟩⟩)
    · rintro ⟨κ, rfl⟩
      exact congrArg Prod.fst ((DFunLike.congr_fun hA _).symm.trans (A.apply_symm_apply _))
    · exact (Prod.ext hv rfl : T z v = (0, P v)).symm.trans (DFunLike.congr_fun hA v).symm
  have hcont : ContinuousOn (fun z i => (T z).inverse (0, b i)) N := by
    refine continuousOn_pi.2 fun i z ⟨A, hA⟩ => ContinuousAt.continuousWithinAt ?_
    have h1 : ContinuousAt ContinuousLinearMap.inverse (T z) :=
      hA ▸ (contDiffAt_map_inverse (n := 0) A).continuousAt
    exact (h1.comp hT.continuousAt).clm_apply continuousAt_const
  obtain ⟨e, he, h⟩ := exists_continuousOn_orthonormal hg.continuousOn hsymm hcont
    (fun z hz => (hb z hz).1) fun z hz v hv => hpos z v (by rwa [(hb z hz).2] at hv)
  refine ⟨N, (ContinuousLinearEquiv.isOpen.preimage hT).mem_nhds h₀, e, he,
    fun z hz => ⟨?_, (h z hz).2⟩⟩
  have := FiniteDimensional.span_of_finite ℝ (finite_range fun i => (T z).inverse (0, b i))
  rw [← (hb z hz).2]
  refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 (range_subset_iff.2 (h z hz).1)) ?_
  rw [finrank_span_eq_card (hb z hz).1, finrank_span_eq_card]
  refine Fintype.linearIndependent_iff.2 fun c hc i => ?_
  simpa [(h z hz).2] using congrArg (g z (e z i)) hc

end FurtherProofs.InstantonKnot
