/-
Stokes' theorem on a compact surface with two families of curves, and its consequences for the sign
of the boundary terms.
-/
import Canon.Lemmas.FloerAnalysis.EN.DiscCount
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Edges
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Total

/-!
# The boundary terms of a function of one sign

Let `f` be a function on a compact Riemann surface that is locally constant off two crossing
families of curves, and `η` a smooth one-form.  The boundary terms of `f` are the integral of
`f dη`, so they are nonnegative when `f dη` is, and vanish only when `f dη` does.

## Main results

* `FurtherProofs.TautFoliation.sum_edgeIntegral_nonneg`
* `FurtherProofs.TautFoliation.mul_extDeriv_eq_zero`
-/

open MeasureTheory Set Filter Topology Manifold FloerAnalysis HeegaardFloer
  HeegaardFloer.CurveFamily
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.TautFoliation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {d : ℕ} {a b : Fin d → Circle → S} (ha : IsCurveFamily a) (hb : IsCurveFamily b)
  (hab : Crosses a b) (hna : ∀ k, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a k))
  (hnb : ∀ k, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b k)) {f : S → ℤ}
  (hf : ∀ z ∉ (⋃ k, range (a k)) ∪ ⋃ k, range (b k), ∀ᶠ w in 𝓝 z, f w = f z)
  {η : (x : S) → TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℝ} (hη : IsSmoothForm 𝓘(ℝ, ℂ) η)

include ha hb hab hna hnb hf in
omit [CompactSpace S] in
/-- Stokes' theorem holds near every point. -/
theorem isStokesAt (p : S) : IsStokesAt a b f p := by
  have hna' : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ) :=
    fun k => (hna k).comp contMDiff_circleExp
  have hnb' : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b k (Circle.exp θ) :=
    fun k => (hnb k).comp contMDiff_circleExp
  by_cases h1 : p ∈ ⋃ k, range (a k)
  · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 h1
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
    by_cases h2 : a i (Circle.exp θ) ∈ ⋃ k, range (b k)
    · obtain ⟨j, t, ht⟩ := mem_iUnion.1 h2
      obtain ⟨φ, rfl⟩ := Circle.exp_surjective t
      exact isStokesAt_crossing ha hb hab hna' hnb' hf ht.symm
    · exact isStokesAt_arc ha hb hna' hf h2
  · by_cases h2 : p ∈ ⋃ k, range (b k)
    · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 h2
      obtain ⟨φ, rfl⟩ := Circle.exp_surjective t
      exact (isStokesAt_arc hb ha hnb' (fun z hz => hf z (by rwa [union_comm])) h1).swap
    · exact isStokesAt_of_notMem ha hb hf fun h => h.elim h1 h2

include hna hnb in
omit [CompactSpace S] in
/-- The curves are null. -/
theorem isChartNull_curves : IsChartNull ((⋃ k, range (a k)) ∪ ⋃ k, range (b k)) := by
  have h : ∀ {c : Fin d → Circle → S}, (∀ k, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c k)) →
      IsChartNull (⋃ k, range (c k)) := fun hc p => by
    rw [iUnion_inter, image_iUnion]
    exact measure_iUnion_null fun k => isChartNull_range (hc k) p
  exact (h hna).union (h hnb)

include ha hb hab hna hnb hf hη in
/-- **Stokes' theorem on a compact surface**: for a partition of unity subordinate to charts the
integrals of `f dη` add up to the boundary terms. -/
theorem exists_sum_chartArea_eq : ∃ (P : Finset S) (ρ : P → S → ℝ),
    (∀ i, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (ρ i)) ∧ (∀ i x, 0 ≤ ρ i x) ∧ (∀ x, ∑ i, ρ i x = 1) ∧
    (∀ i : P, tsupport (ρ i) ⊆ (chartAt ℂ (i : S)).source) ∧
    (∃ C : ℝ, ∀ x ∉ (⋃ k, range (a k)) ∪ ⋃ k, range (b k), |(f x : ℝ)| ≤ C) ∧
    ∑ i : P, chartArea (i : S) (fun x => ρ i x * f x) (extDeriv 𝓘(ℝ, ℂ) η) =
      ∑ k, edgeIntegral f (a k) η + ∑ k, edgeIntegral f (b k) η := by
  choose U hUo hpU hUs hUC hU using isStokesAt ha hb hab hna hnb hf
  choose C hC using hUC
  obtain ⟨P, hP⟩ := isCompact_univ.elim_nhds_subcover U fun p _ => (hUo p).mem_nhds (hpU p)
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℂ) isClosed_univ
    (fun i : P => U i) (fun i => hUo i) (hP.2.trans (iUnion₂_subset fun i hi =>
      subset_iUnion (fun i : P => U i) ⟨i, hi⟩))
  have hsum : ∀ x, ∑ i, ρ i x = 1 := fun x => by
    rw [← finsum_eq_sum_of_fintype]
    exact ρ.sum_eq_one (mem_univ x)
  have hsub : ∀ i : P, tsupport (ρ i) ⊆ (chartAt ℂ (i : S)).source := fun i =>
    (hρ i).trans (hUs i)
  have hbd : ∀ x ∉ (⋃ k, range (a k)) ∪ ⋃ k, range (b k), |(f x : ℝ)| ≤ ∑ i : P, |C i| := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hP.2 (mem_univ x))
    exact (hC i x hxi hx).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i : P => |C i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ ⟨i, hi⟩)))
  refine ⟨P, fun i => ρ i, fun i => (ρ i).contMDiff, fun i x => ρ.nonneg i x, hsum, hsub,
    ⟨_, hbd⟩, ?_⟩
  have hN : IsClosed ((⋃ k, range (a k)) ∪ ⋃ k, range (b k)) :=
    (isClosed_iUnion_of_finite fun k => ha.isClosed_range k).union
      (isClosed_iUnion_of_finite fun k => hb.isClosed_range k)
  rw [← sum_chartArea_extDeriv hN (isChartNull_curves hna hnb) hf hbd
    (fun i => (ρ i).contMDiff) hsum hsub hη]
  have hpiece : ∀ i : P, chartArea (i : S) (fun x => f x)
      (extDeriv 𝓘(ℝ, ℂ) fun x => ρ i x • η x) = ∑ k, edgeIntegral f (a k) (fun x => ρ i x • η x) +
        ∑ k, edgeIntegral f (b k) (fun x => ρ i x • η x) := fun i =>
    hU i _ (hη.fun_smul (ρ i).contMDiff) _ (hρ i) (isClosed_tsupport _).isCompact fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
  have harr := isArrangement_sum_elim ha hb hab
  have hun : (⋃ i, range (Sum.elim a b i)) = (⋃ k, range (a k)) ∪ ⋃ k, range (b k) :=
    iUnion_sum
  have hint := intervalIntegrable_arcJump harr (f := f) (fun p hp => hf p (hun ▸ hp))
    (fun p hp => hbd p (hun ▸ hp))
  simp only [hpiece, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => sum_edgeIntegral_smul (ha.contMDiff k)
      (hint (Sum.inl k) 0 (2 * π)) (fun i => (ρ i).contMDiff.continuous) hsum hη
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => sum_edgeIntegral_smul (hb.contMDiff k)
      (hint (Sum.inr k) 0 (2 * π)) (fun i => (ρ i).contMDiff.continuous) hsum hη

omit [CompactSpace S] in
/-- The weighted two-form in a chart has the sign of the weighted two-form. -/
theorem integrand_nonneg {κ : (x : S) → TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 2]→L[ℝ] ℝ} {N : Set S}
    (hpos : ∀ x ∉ N, 0 ≤ f x * κ x ![(1 : ℂ), Complex.I]) {r : S → ℝ} (hr : ∀ x, 0 ≤ r x) {c : S}
    {z : ℂ} (hz : z ∈ (chartAt ℂ c).target) (hzN : (chartAt ℂ c).symm z ∉ N) :
    0 ≤ r ((chartAt ℂ c).symm z) * f ((chartAt ℂ c).symm z) *
      formInChartB 𝓘(ℝ, ℂ) c κ z ![1, Complex.I] := by
  have h1 := formInChartB_apply_pair (κ := κ) c ((chartAt ℂ c).map_target hz)
  rw [(chartAt ℂ c).right_inv hz] at h1
  rw [h1, mul_mul_mul_comm]
  exact mul_nonneg (mul_nonneg (hr _) (det_tangentCoordChange_pos
    ((chartAt ℂ c).map_target hz)).le) (hpos _ hzN)

omit [RiemannSurface S] [CompactSpace S] in
/-- Almost every point of the image of a chart lies off a null set. -/
theorem ae_symm_notMem {N : Set S} (hN : IsChartNull N) (c : S) :
    ∀ᵐ z ∂volume.restrict (chartAt ℂ c).target, (chartAt ℂ c).symm z ∉ N := by
  rw [ae_restrict_iff' (chartAt ℂ c).open_target.measurableSet]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hN c)] with z hz hzt h
  exact hz ⟨_, ⟨h, (chartAt ℂ c).map_target hzt⟩, (chartAt ℂ c).right_inv hzt⟩

variable (hpos : ∀ x ∉ (⋃ k, range (a k)) ∪ ⋃ k, range (b k),
  0 ≤ f x * extDeriv 𝓘(ℝ, ℂ) η x ![(1 : ℂ), Complex.I])

include ha hb hab hna hnb hf hη hpos

/-- The boundary terms are nonnegative when `f dη` is. -/
theorem sum_edgeIntegral_nonneg :
    0 ≤ ∑ k, edgeIntegral f (a k) η + ∑ k, edgeIntegral f (b k) η := by
  obtain ⟨P, ρ, -, hρ0, -, -, -, h⟩ := exists_sum_chartArea_eq ha hb hab hna hnb hf hη
  rw [← h]
  refine Finset.sum_nonneg fun i _ => integral_nonneg_of_ae ?_
  filter_upwards [ae_symm_notMem (isChartNull_curves hna hnb) i,
    ae_restrict_mem (chartAt ℂ (i : S)).open_target.measurableSet] with z hz hzt
  exact integrand_nonneg hpos (hρ0 i) hzt hz

/-- If `f dη` is nonnegative and the boundary terms are not positive, then `f dη` vanishes. -/
theorem mul_extDeriv_eq_zero
    (h0 : ∑ k, edgeIntegral f (a k) η + ∑ k, edgeIntegral f (b k) η ≤ 0) {x : S}
    (hx : x ∉ (⋃ k, range (a k)) ∪ ⋃ k, range (b k)) :
    f x * extDeriv 𝓘(ℝ, ℂ) η x ![(1 : ℂ), Complex.I] = 0 := by
  obtain ⟨P, ρ, hρ, hρ0, hsum, hsub, ⟨C, hC⟩, h⟩ := exists_sum_chartArea_eq ha hb hab hna hnb hf hη
  set N := (⋃ k, range (a k)) ∪ ⋃ k, range (b k) with hNdef
  have hN : IsClosed N := (isClosed_iUnion_of_finite fun k => ha.isClosed_range k).union
    (isClosed_iUnion_of_finite fun k => hb.isClosed_range k)
  have hnull : IsChartNull N := isChartNull_curves hna hnb
  have hnn : ∀ i : P, 0 ≤ᵐ[volume.restrict (chartAt ℂ (i : S)).target] fun z =>
      ρ i ((chartAt ℂ (i : S)).symm z) * f ((chartAt ℂ (i : S)).symm z) *
        formInChartB 𝓘(ℝ, ℂ) (i : S) (extDeriv 𝓘(ℝ, ℂ) η) z ![1, Complex.I] := fun i => by
    filter_upwards [ae_symm_notMem hnull i,
      ae_restrict_mem (chartAt ℂ (i : S)).open_target.measurableSet] with z hz hzt
    exact integrand_nonneg hpos (hρ0 i) hzt hz
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum x ▸ one_ne_zero)
  have hxs : x ∈ (chartAt ℂ (i : S)).source := hsub i (subset_tsupport _ hi)
  have h1 : chartArea (i : S) (fun x => ρ i x * f x) (extDeriv 𝓘(ℝ, ℂ) η) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => integral_nonneg_of_ae (hnn j)).1
      (le_antisymm (h.trans_le h0) (Finset.sum_nonneg fun j _ => integral_nonneg_of_ae (hnn j)))
      i (Finset.mem_univ i)
  have h2 := (setIntegral_eq_zero_iff_of_nonneg_ae (hnn i) (integrableOn_chart hN hnull hf hC
    (hρ i).continuous hη.extDeriv (isClosed_tsupport (ρ i)).isCompact (hsub i) fun x hx =>
      Or.inl (image_eq_zero_of_notMem_tsupport hx))).1 h1
  set φ := chartAt ℂ (i : S) with hφ
  have hV : IsOpen (φ.target ∩ φ.symm ⁻¹' Nᶜ) := φ.isOpen_inter_preimage_symm hN.isOpen_compl
  have hcont : ContinuousOn (fun z => ρ i (φ.symm z) * f (φ.symm z) *
      formInChartB 𝓘(ℝ, ℂ) (i : S) (extDeriv 𝓘(ℝ, ℂ) η) z ![1, Complex.I])
      (φ.target ∩ φ.symm ⁻¹' Nᶜ) := by
    refine ((((hρ i).continuous.comp_continuousOn φ.continuousOn_symm).mono inter_subset_left).mul
      fun z hz => ?_).mul ?_
    · exact (continuousAt_const.congr (f := fun _ => (f (φ.symm z) : ℝ))
        (((φ.continuousAt_symm hz.1).eventually (hf _ hz.2)).mono fun w hw => by
          rw [hw])).continuousWithinAt
    · have h := (hη.extDeriv (i : S)).continuousOn
      simp only [mfld_simps] at h
      exact ((ContinuousAlternatingMap.apply ℝ ℂ ℝ ![1, Complex.I]).continuous.comp_continuousOn
        h).mono inter_subset_left
  have h3 := Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset inter_subset_left h2)
    hV hcont continuousOn_const ⟨φ.map_source hxs, show φ.symm (φ x) ∉ N by rwa [φ.left_inv hxs]⟩
  simp only [hφ, formInChartB_apply_pair (i : S) hxs, Pi.zero_apply] at h3
  rw [mul_mul_mul_comm, (chartAt ℂ (i : S)).left_inv hxs] at h3
  exact (mul_eq_zero.1 h3).resolve_left (mul_ne_zero hi (det_tangentCoordChange_pos hxs).ne')

end FurtherProofs.TautFoliation
