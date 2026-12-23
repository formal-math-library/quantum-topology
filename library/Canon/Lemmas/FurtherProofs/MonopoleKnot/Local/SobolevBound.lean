/-
Sharp sup bounds for functions on framed manifolds by their derivatives in square mean.
-/
import Canon.Lemmas.Analysis.SobolevSup
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.SupBound

/-!
# Sup bounds by half of the derivatives

On a framed manifold of dimension less than `2 k` a smooth function is bounded on a compact set by
its Sobolev norm of order `k` over a neighbourhood.

## Main results

* `FurtherProofs.MonopoleKnot.exists_enorm_le_eLpNorm_mixedDeriv`: functions on a vector space.
* `FurtherProofs.MonopoleKnot.exists_enorm_le_sobolevSize_of_lt`: functions on a framed manifold.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold MeasureTheory Module Filter Function

noncomputable section

namespace FurtherProofs.MonopoleKnot

section Space

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {κ : Type*} {b : κ → E}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {w : E → V}

/-- The iterated derivative along one vector. -/
theorem mixedDeriv_replicate (hw : ContDiff ℝ ∞ w) (i : κ) (k : ℕ) (y : E) :
    mixedDeriv b (List.replicate k i) w y = iteratedFDeriv ℝ k w y fun _ => b i := by
  induction k generalizing y with
  | zero => simp [mixedDeriv]
  | succ k ih =>
    have h : mixedDeriv b (List.replicate k i) w = fun y => iteratedFDeriv ℝ k w y fun _ => b i :=
      funext ih
    show fderiv ℝ (mixedDeriv b (List.replicate k i) w) y (b i) = _
    rw [h, iteratedFDeriv_succ_apply_left, fderiv_continuousMultilinear_apply_const_apply]
    · rfl
    · exact (hw.differentiable_iteratedFDeriv
        (by exact_mod_cast ENat.natCast_lt_top k)).differentiableAt

/-- **The inequality of Sobolev** for functions of compact support on a vector space. -/
theorem exists_enorm_le_eLpNorm_mixedDeriv [Fintype κ] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (b : Basis κ ℝ E) (μ : Measure E) [μ.IsAddHaarMeasure] {k : ℕ}
    (hk : finrank ℝ E < 2 * k) :
    ∃ C : ℝ≥0, ∀ w : E → V, ContDiff ℝ ∞ w → HasCompactSupport w → ∀ x, ‖w x‖ₑ ≤
      C * (eLpNorm w 2 μ + ∑ i, eLpNorm (mixedDeriv b (List.replicate k i) w) 2 μ) := by
  obtain ⟨C, hC⟩ := SobolevSup.exists_enorm_sq_le_lintegral_iteratedFDeriv (V := V) b μ hk
  have h2 (f : E → V) : ∫⁻ y, ‖f y‖ₑ ^ 2 ∂μ = eLpNorm f 2 μ ^ 2 := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    simp
  refine ⟨NNReal.sqrt C, fun w hw hs x => ?_⟩
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, mul_pow, ← ENNReal.coe_pow, NNReal.sq_sqrt]
  refine (hC w hw hs x).trans (mul_le_mul' le_rfl ?_)
  simp only [← mixedDeriv_replicate hw, h2]
  rw [add_sq]
  refine add_le_add le_self_add (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => zero_le)

end Space

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [T2Space M] [MeasurableSpace M] [BorelSpace M] {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V] {S : Set M} {x₀ : M} {ι : Type*} [Fintype ι]
  {e : ι → (x : M) → TangentSpace I x}

open SobolevEmbedding

/-- The mixed derivatives in a chart of a function which is cut off there are bounded in square mean
by the norms of the function along the frame. -/
theorem exists_eLpNorm_mixedDeriv_le (he : IsLocalFrameOn I E ∞ e univ) (hS : IsCompact S)
    (hs : S ⊆ (chartAt H x₀).source) {κ : Type*} (b : κ → E) (l : List κ) {χ : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (hχS : tsupport χ ⊆ S) :
    ∃ C : ℝ≥0, ∀ f : M → V, ContMDiff I 𝓘(ℝ, V) ∞ f →
      eLpNorm (mixedDeriv b l (chartExtend I x₀ fun x ↦ χ x • f x)) 2 (finBasis ℝ E).addHaar ≤
        C * sobolevSize e S l.length f := by
  have h0 {a : M → ℝ} (ha : tsupport a ⊆ S) (f : M → V) (x : M) (hx : x ∉ S) : a x • f x = 0 := by
    rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (ha h), zero_smul]
  induction l using List.reverseRecOn generalizing χ with
  | nil =>
    obtain ⟨C, hC⟩ := exists_eLpNorm_chartExtend (V := V) he x₀ hS hs (p := 2) ENNReal.ofNat_ne_top
    obtain ⟨R, hR⟩ := hS.exists_bound_of_continuousOn hχ.continuous.continuousOn
    refine ⟨C * R.toNNReal, fun f hf ↦ ?_⟩
    have hm : AEStronglyMeasurable (fun x ↦ χ x • f x) (frameVolume e) :=
      (hχ.continuous.smul hf.continuous).aestronglyMeasurable
    refine (hC _ hm (h0 hχS f)).2.1.trans ?_
    rw [← eLpNorm_restrict_eq_of_support_subset (s := S) fun x hx ↦ by_contra fun hx' ↦
      hx (h0 hχS f x hx'), ENNReal.coe_mul, mul_assoc]
    exact mul_le_mul' le_rfl (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
      ((ae_restrict_iff' hS.measurableSet).2 (ae_of_all _ fun x hx ↦ by
        rw [nnnorm_smul]
        exact mul_le_mul_left (NNReal.le_toNNReal_of_coe_le (hR x hx)) _)) 2)
  | append_singleton l i ih =>
    obtain ⟨a, a', ha, ha', haS', h⟩ := exists_fderiv_chartExtend (V := V) he hS hs hχ hχS (b i)
    choose C hC using fun j ↦ ih (ha j).1 (ha j).2
    obtain ⟨C', hC'⟩ := ih ha' haS'
    refine ⟨C' + ∑ j, C j, fun f hf ↦ ?_⟩
    set u : Option ι → E → V := fun o ↦ o.elim (chartExtend I x₀ fun x ↦ a' x • f x)
      fun j ↦ chartExtend I x₀ fun x ↦ a j x • frameDeriv e j f x
    have hf' (j : ι) : ContMDiff I 𝓘(ℝ, V) ∞ (frameDeriv e j f) :=
      contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he j) hf
    have hu (o : Option ι) : ContDiff ℝ ∞ (u o) := match o with
      | none => contDiff_chartExtend hS hs (h0 haS' f) (ha'.smul hf)
      | some j => contDiff_chartExtend hS hs (h0 (ha j).2 _) ((ha j).1.smul (hf' j))
    have h1 : mixedDeriv b (l ++ [i]) (chartExtend I x₀ fun x ↦ χ x • f x) =
        ∑ o, mixedDeriv b l (u o) := by
      refine Eq.trans ?_ ((mixedDeriv_sum l Finset.univ hu).trans
        (funext fun y ↦ (Finset.sum_apply y _ _).symm))
      rw [mixedDeriv, List.foldr_append]
      refine congrArg (mixedDeriv b l) (funext fun y ↦ (h f hf y).trans ?_)
      rw [Fintype.sum_option, add_comm]
      rfl
    rw [h1]
    refine (eLpNorm_sum_le (fun o _ ↦
      (contDiff_mixedDeriv l (hu o)).continuous.aestronglyMeasurable) one_le_two).trans ?_
    rw [Fintype.sum_option, List.length_append, List.length_singleton, ENNReal.coe_add, add_mul,
      ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
    exact add_le_add ((hC' f hf).trans (mul_le_mul' le_rfl sobolevSize_le_succ))
      (Finset.sum_le_sum fun j _ ↦ (hC j _ (hf' j)).trans
        (mul_le_mul' le_rfl (sobolevSize_frameDeriv_le j)))

/-- **Sup bounds by half of the derivatives.**  On a compact set in the interior of `L` a smooth
function is bounded by its norm over `L` of an order greater than half of the dimension. -/
theorem exists_enorm_le_sobolevSize_of_lt (he : IsLocalFrameOn I E ∞ e univ) {K L : Set M}
    (hK : IsCompact K) (h : K ⊆ interior L) {k : ℕ} (hk : finrank ℝ E < 2 * k) :
    ∃ C : ℝ≥0, ∀ f : M → V, ContMDiff I 𝓘(ℝ, V) ∞ f → ∀ x ∈ K,
      ‖f x‖ₑ ≤ C * sobolevSize e L k f := by
  refine hK.induction_on (p := fun S ↦ ∃ C : ℝ≥0, ∀ f : M → V, ContMDiff I 𝓘(ℝ, V) ∞ f →
    ∀ x ∈ S, ‖f x‖ₑ ≤ C * sobolevSize e L k f) ⟨0, by simp⟩
    (fun S T hST ⟨C, hC⟩ ↦ ⟨C, fun f hf x hx ↦ hC f hf x (hST hx)⟩)
    (fun S T ⟨C, hC⟩ ⟨D, hD⟩ ↦ ⟨C + D, fun f hf x hx ↦ ?_⟩) fun x₀ hx₀ ↦ ?_
  · rw [ENNReal.coe_add, add_mul]
    exact hx.elim (fun hx ↦ (hC f hf x hx).trans le_self_add)
      fun hx ↦ (hD f hf x hx).trans le_add_self
  · obtain ⟨χ, -, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x₀).mem_iff.1
      (isOpen_interior.mem_nhds (h hx₀))
    have hs := χ.tsupport_subset_chartAt_source
    have hc := χ.hasCompactSupport.isCompact
    obtain ⟨B, hB⟩ := exists_enorm_le_eLpNorm_mixedDeriv (V := V) (finBasis ℝ E)
      (finBasis ℝ E).addHaar hk
    choose C hC using fun l : List (Fin (finrank ℝ E)) ↦
      exists_eLpNorm_mixedDeriv_le (V := V) he hc hs (finBasis ℝ E) l χ.contMDiff subset_rfl
    refine ⟨{x | χ x = 1 ∧ x ∈ (chartAt H x₀).source}, mem_nhdsWithin_of_mem_nhds ?_,
      B * (C [] + ∑ i, C (List.replicate k i)), fun f hf x hx ↦ ?_⟩
    · filter_upwards [χ.eventuallyEq_one, chart_source_mem_nhds H x₀] with x h1 h2 using ⟨h1, h2⟩
    · have h0 (z : M) (hz : z ∉ tsupport χ) : χ z • f z = 0 := by
        rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]
      have hx' : x ∈ (extChartAt I x₀).source := by rw [extChartAt_source]; exact hx.2
      have hfx : f x = chartExtend I x₀ (fun z ↦ χ z • f z) (extChartAt I x₀ x) := by
        rw [chartExtend_apply x₀ _ ((extChartAt I x₀).map_source hx'),
          (extChartAt I x₀).left_inv hx', hx.1, one_smul]
      have h1 (l : List (Fin (finrank ℝ E))) (hl : l.length ≤ k) :
          eLpNorm (mixedDeriv (finBasis ℝ E) l (chartExtend I x₀ fun x ↦ χ x • f x)) 2
            (finBasis ℝ E).addHaar ≤ C l * sobolevSize e L k f := by
        refine (hC l f hf).trans (mul_le_mul' le_rfl
          ((sobolevSize_mono (hχ.trans interior_subset)).trans ?_))
        exact monotone_nat_of_le_succ (f := fun n ↦ sobolevSize e L n f)
          (fun _ ↦ sobolevSize_le_succ) hl
      rw [hfx]
      refine (hB _ (contDiff_chartExtend hc hs h0 (χ.contMDiff.smul hf))
        (hasCompactSupport_chartExtend hc hs h0) _).trans ?_
      rw [ENNReal.coe_mul, mul_assoc, ENNReal.coe_add, add_mul, ENNReal.ofNNReal_finsetSum,
        Finset.sum_mul]
      exact mul_le_mul' le_rfl (add_le_add (h1 [] (Nat.zero_le k))
        (Finset.sum_le_sum fun i _ ↦ h1 _ (by simp)))

end Chart

end FurtherProofs.MonopoleKnot
