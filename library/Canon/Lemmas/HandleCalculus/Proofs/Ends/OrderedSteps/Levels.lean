/-
Ordered tame functions read by the index of the Hessian in the preferred chart.
-/
import Canon.Lemmas.Export.Manifold.DiagonalQuadratic
import Canon.Lemmas.HandleCalculus.Proofs.Ends.OrderedSteps.Defs
import Canon.Lemmas.Manifold.MorseInvariance
import Canon.Lemmas.Manifold.MorsePostcomp

/-!
# Critical values separated by the class of the index

On a manifold of dimension four, with or without boundary, a function has its critical values
levelled by `lo` and `hi` if those of index at most one lie below `lo`, those of index two between
and the others above `hi`.  For tame Morse functions this is `Ends.IsOrdered`, whose indices are
those of adapted charts.

## Main definitions

* `Manifold.IsLevelled I f lo hi`.

## Main results

* `HandleCalculus.IsAdaptedChart.morseIndexB_eq`: the two indices agree;
* `HandleCalculus.Ends.isOrdered_iff`: ordered is tame Morse and levelled by `0` and `1`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {f : M → ℝ} {g : ℝ → ℝ} {x : M}

variable (I) in
/-- The critical values of index at most one are below `lo`, those of index two between `lo` and
`hi`, the others above `hi`. -/
def IsLevelled (f : M → ℝ) (lo hi : ℝ) : Prop :=
  ∀ x, IsCriticalPoint I f x →
    (morseIndexB I f x ≤ 1 → f x < lo) ∧
    (morseIndexB I f x = 2 → lo < f x ∧ f x < hi) ∧
    (3 ≤ morseIndexB I f x → hi < f x)

/-- An increasing change of the value carries the levels along. -/
theorem IsLevelled.postcomp {lo hi : ℝ} {S : Set ℝ} (h : IsLevelled I f lo hi)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hS : ∀ x, f x ∈ S) (hlo : lo ∈ S) (hhi : hi ∈ S)
    (hg : ∀ x, ContDiffAt ℝ 2 g (f x)) (hd : ∀ x, 0 < deriv g (f x)) (hm : StrictMonoOn g S) :
    IsLevelled I (g ∘ f) (g lo) (g hi) := by
  intro x hx
  have h2 : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f x := (hf x).of_le (WithTop.coe_le_coe.2 le_top)
  have hx' : IsCriticalPoint I f x := (isCriticalPoint_postcomp_iff
    (h2.mdifferentiableAt (by norm_num)) ((hg x).differentiableAt (by norm_num)) (hd x).ne').1 hx
  obtain ⟨hl, hmid, hh⟩ := h x hx'
  rw [morseIndexB_postcomp h2 (hg x) (hd x) hx']
  exact ⟨fun e => hm (hS x) hlo (hl e),
    fun e => ⟨hm hlo (hS x) (hmid e).1, hm (hS x) hhi (hmid e).2⟩, fun e => hm hhi (hS x) (hh e)⟩

/-- The condition of the levels at one point only depends on the germ there. -/
theorem IsLevelled.congr_at {f' : M → ℝ} {lo hi : ℝ} (h : IsLevelled I f lo hi)
    (hx : IsCriticalPoint I f' x) (hex : f' =ᶠ[𝓝 x] f) :
    (morseIndexB I f' x ≤ 1 → f' x < lo) ∧
    (morseIndexB I f' x = 2 → lo < f' x ∧ f' x < hi) ∧
    (3 ≤ morseIndexB I f' x → hi < f' x) := by
  have hx' : IsCriticalPoint I f x :=
    ⟨hx.1.congr_of_eventuallyEq hex.symm, hex.symm.mfderiv_eq.trans hx.2⟩
  have h1 : Tendsto (extChartAt I x).symm (𝓝[range I] (extChartAt I x x)) (𝓝 x) :=
    (map_extChartAt_symm_nhdsWithin_range (I := I) x).le
  have h2 : f' ∘ (extChartAt I x).symm =ᶠ[𝓝[range I] (extChartAt I x x)]
      f ∘ (extChartAt I x).symm := h1.eventually hex
  have hi' : morseIndexB I f' x = morseIndexB I f x := by
    simp only [morseIndexB, chartHessianB,
      h2.fderivWithin.fderivWithin_eq_of_mem (mem_range_self _)]
  rw [hi', hex.eq_of_nhds]
  exact h x hx'

/-- The levels only depend on the germs at the critical points. -/
theorem IsLevelled.congr {f' : M → ℝ} {lo hi : ℝ} (h : IsLevelled I f lo hi)
    (he : ∀ x, IsCriticalPoint I f' x → f' =ᶠ[𝓝 x] f) : IsLevelled I f' lo hi :=
  fun x hx => h.congr_at hx (he x hx)

end Manifold

namespace HandleCalculus

open Canon

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {f : M → ℝ} {p : M}

omit [IsManifold (𝓡 n) ∞ M] in
/-- Without boundary the two second derivatives agree. -/
theorem chartHessianB_eq (f : M → ℝ) (x : M) :
    Manifold.chartHessianB (𝓡 n) f x = Canon.chartHessian (𝓡 n) f x := by
  simp only [Manifold.chartHessianB, Canon.chartHessian, ModelWithCorners.range_eq_univ,
    fderivWithin_univ]

/-- A Morse function is a smooth function with non-degenerate critical points. -/
theorem isMorseFunction_iff_nondegenerate :
    IsMorseFunction (𝓡 n) f ↔ ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f ∧
      ∀ x, Manifold.IsCriticalPoint (𝓡 n) f x →
        Manifold.IsNondegenerateCriticalPointB (𝓡 n) f x := by
  refine and_congr_right fun hf => forall_congr' fun x => imp_congr_right fun hx => ?_
  refine ⟨fun h => ⟨h.1, hx, fun u hu => ?_⟩,
    fun h => ⟨h.1, (hf x).of_le (WithTop.coe_le_coe.2 le_top), hx, fun u hu => ?_⟩⟩
  · by_contra! hv
    exact hu (h.2.2.2 u fun v => chartHessianB_eq (n := n) f x ▸ hv v)
  · by_contra hne
    obtain ⟨v, hv⟩ := h.2.2 u hne
    exact hv (chartHessianB_eq (n := n) f x ▸ hu v)

/-- The centre of an adapted chart is critical. -/
theorem IsAdaptedChart.isCriticalPoint {i : ℕ} {e : OpenPartialHomeomorph M (Coords n)}
    (h : IsAdaptedChart f p i e)
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) : Canon.IsCriticalPoint (𝓡 n) f p := by
  rw [fderiv_comp_symm_eq_zero_iff h.mem_atlas hf h.mem_source, h.map_center]
  have h0 : (0 : Coords n) ∈ e.target := h.map_center ▸ e.map_source h.mem_source
  set L := fderiv ℝ (f ∘ e.symm) 0 with hL
  have hc : ContinuousAt (fderiv ℝ (f ∘ e.symm)) 0 :=
    ((contDiffAt_comp_symm hf h.mem_atlas h0).fderiv_right (m := 1) le_rfl).continuousAt
  have key : ∀ u, 0 ≤ L (linField i u) := fun u => by
    rcases eq_or_ne u 0 with rfl | hu
    · rw [show linField i (0 : Coords n) = linFieldCLM i 0 from rfl, map_zero, map_zero]
    have hts : Tendsto (fun t : ℝ => t • u) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun t : ℝ => t • u) (𝓝 0) (𝓝 0) := by
        have hcu : Continuous fun t : ℝ => t • u := by fun_prop
        simpa using hcu.tendsto 0
      exact this.mono_left nhdsWithin_le_nhds
    have ht : Tendsto (fun t : ℝ => fderiv ℝ (f ∘ e.symm) (t • u) (linField i u)) (𝓝[>] 0)
        (𝓝 (L (linField i u))) :=
      ((hc.clm_apply (continuousAt_const (y := linField i u))).tendsto).comp hts
    refine ge_of_tendsto ht ?_
    filter_upwards [hts.eventually (e.open_target.mem_nhds h0), self_mem_nhdsWithin]
      with t hte (ht0 : 0 < t)
    have hne : e.symm (t • u) ≠ p := fun heq => smul_ne_zero ht0.ne' hu (by
      rw [← e.right_inv hte, heq, h.map_center])
    have := h.fderiv_pos _ (e.map_target hte) hne
    rw [e.right_inv hte, ← linFieldCLM_apply, map_smul, linFieldCLM_apply, map_smul,
      smul_eq_mul] at this
    exact (pos_of_mul_pos_right this ht0.le).le
  refine ContinuousLinearMap.ext fun v => ?_
  have hv : linFieldCLM i (linFieldCLM i v) = v := PiLp.ext fun l => by
    rcases morseSign_eq_or i l with h' | h' <;> simp [linFieldCLM_apply, linField_apply, h']
  have h1 := key (linFieldCLM i v)
  have h2 := key (linFieldCLM i (-v))
  rw [← linFieldCLM_apply, hv] at h1
  rw [← linFieldCLM_apply, map_neg, map_neg, hv, map_neg] at h2
  change L v = 0
  exact le_antisymm (by linarith) h1

/-- The index of an adapted chart is the number of negative squares of the Hessian. -/
theorem IsAdaptedChart.morseIndexB_eq {i : ℕ} {e : OpenPartialHomeomorph M (Coords n)}
    (h : IsAdaptedChart f p i e) (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) :
    Manifold.morseIndexB (𝓡 n) f p = i := by
  have h0 : (0 : Coords n) ∈ e.target := h.map_center ▸ e.map_source h.mem_source
  have hd : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ e p :=
    ⟨{ toPartialEquiv := e.toPartialEquiv
       open_source := e.open_source
       open_target := e.open_target
       contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas h.mem_atlas
       contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas h.mem_atlas },
      h.mem_source, fun _ _ => rfl⟩
  have hc : fderiv ℝ (f ∘ e.symm) 0 = 0 := by
    have := (fderiv_comp_symm_eq_zero_iff h.mem_atlas hf h.mem_source).1 (h.isCriticalPoint hf)
    rwa [h.map_center] at this
  rw [Manifold.morseIndex_of_eventuallyEq_comp (g := f ∘ e.symm) (ι := e)
    BoundarylessManifold.isInteriorPoint (hd.contMDiffAt.of_le (by norm_cast))
    (hd.mfderivToContinuousLinearEquiv (by simp)).bijective
    (h.map_center.symm ▸ contDiffAt_comp_symm hf h.mem_atlas h0) (by rw [h.map_center, hc])
    (eventually_of_mem (e.open_source.mem_nhds h.mem_source) fun x hx => by simp [hx]),
    h.map_center]
  have hQ : QuadraticMap.Equivalent
      (LinearMap.BilinMap.toQuadraticMap (fderiv ℝ (fderiv ℝ (f ∘ e.symm)) 0).toLinearMap₁₂)
      (QuadraticMap.weightedSumSquares ℝ fun l : Fin n => 2 * (morseSign i l : ℝ)) := by
    refine ⟨⟨WithLp.linearEquiv 2 ℝ (Fin n → ℝ), fun v => ?_⟩⟩
    rw [LinearMap.BilinMap.toQuadraticMap_apply]
    change _ = fderiv ℝ (fderiv ℝ (f ∘ e.symm)) 0 v v
    rw [h.hessian, QuadraticMap.weightedSumSquares_apply, morseForm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by simp [sq, mul_assoc]
  rw [QuadraticForm.sigNeg_of_equiv_weightedSumSquares hQ]
  have : {l : Fin n | 2 * (morseSign i l : ℝ) < 0} = range (Fin.castLE h.le) := by
    rw [Fin.range_castLE]
    ext l
    by_cases hl : (l : ℕ) < i <;> simp [morseSign, hl]
  rw [this, ← image_univ, ncard_image_of_injective _ (Fin.castLE_injective h.le), ncard_univ,
    Nat.card_fin]

namespace Ends

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) N]
  [IsManifold (𝓡 4) ∞ N] {E : Ends 4 N}

/-- A function is ordered exactly when it is tame Morse with its critical values levelled by `0`
and `1`. -/
theorem isOrdered_iff {f : N → ℝ} :
    E.IsOrdered f ↔ E.IsMorse f ∧ Manifold.IsLevelled (𝓡 4) f 0 1 := by
  refine ⟨fun h => ⟨h.isMorse, fun x hx => ?_⟩, fun ⟨hm, hl⟩ => ⟨hm, ?_, ?_, ?_⟩⟩
  · obtain ⟨i, e, he⟩ := exists_isAdaptedChart h.isMorse.isMorse hx
    rw [he.morseIndexB_eq h.isMorse.isMorse.1]
    exact ⟨fun e' => h.low x i e he e', fun e' => h.middle x e (e' ▸ he),
      fun e' => h.high x i e he e'⟩
  all_goals intro p
  · exact fun i e he hi => (hl p (he.isCriticalPoint hm.isMorse.1)).1
      (by rw [he.morseIndexB_eq hm.isMorse.1]; exact hi)
  · exact fun e he => (hl p (he.isCriticalPoint hm.isMorse.1)).2.1 (he.morseIndexB_eq hm.isMorse.1)
  · exact fun i e he hi => (hl p (he.isCriticalPoint hm.isMorse.1)).2.2
      (by rw [he.morseIndexB_eq hm.isMorse.1]; exact hi)

end Ends

end HandleCalculus

end
