/-
Densities for differentiable parametrisations of a space.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.Density
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Densities exist

A space has countably many parametrisations by open sets of a vector space, and where two of them
meet, one is the other after a map with an invertible derivative.  It is not asked that these
derivatives are continuous.  Then there are a measure on the space and densities of the
parametrisations: the measure is that of the first parametrisation which covers a point.

## Main result

* `FurtherProofs.InstantonKnot.exists_isDensityChart`: the measure and the densities.
-/

open MeasureTheory Set Filter Topology

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {S ι : Type*} [TopologicalSpace S] {V : ι → Set E}
  {φ : ι → E → S}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A change of parameters is determined near each point. -/
private theorem eventuallyEq_of_change (hV : ∀ i, IsOpen (V i))
    (hφ : ∀ i, IsOpenEmbedding ((V i).domRestrict (φ i))) {i j : ι} {s : E} {θ η : E → E}
    (hθs : θ s ∈ V j) (hθ : ContinuousAt θ s) (h : ∀ᶠ u in 𝓝 s, φ j (θ u) = φ i u)
    (hη : ∀ᶠ u in 𝓝 s, η u ∈ V j ∧ φ j (η u) = φ i u) : η =ᶠ[𝓝 s] θ := by
  filter_upwards [hθ.eventually_mem ((hV j).mem_nhds hθs), h, hη] with u h1 h2 h3
  exact injOn_iff_injective.2 (hφ j).injective h3.1 h1 (h3.2.trans h2.symm)

/-- **Differentiable parametrisations have densities** for some measure. -/
theorem exists_isDensityChart [MeasurableSpace S] [BorelSpace S] [Countable ι]
    (ν : Measure E) [ν.IsAddHaarMeasure] (hV : ∀ i, IsOpen (V i))
    (hφ : ∀ i, IsOpenEmbedding ((V i).domRestrict (φ i)))
    (change : ∀ i j s t, s ∈ V i → t ∈ V j → φ i s = φ j t → ∃ (θ : E → E) (θ' : E →L[ℝ] E),
      θ s = t ∧ HasFDerivAt θ θ' s ∧ (∀ᶠ u in 𝓝 s, φ j (θ u) = φ i u) ∧ θ'.det ≠ 0) :
    ∃ (μ : Measure S) (g : ι → E → ℝ), (∀ i, IsDensityChart μ ν (V i) (φ i) (g i)) ∧
      (∀ i, ∀ s ∈ V i, 0 < g i s) ∧ ∀ i j s (θ : E → E) (θ' : E →L[ℝ] E), s ∈ V i → θ s ∈ V j →
        HasFDerivAt θ θ' s → (∀ᶠ u in 𝓝 s, φ j (θ u) = φ i u) →
          g i s = |θ'.det| * g j (θ s) := by
  classical
  obtain hι | hι := isEmpty_or_nonempty ι
  · exact ⟨0, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩
  obtain ⟨c, hc⟩ := exists_surjective_nat ι
  have hinj (i : ι) : InjOn (φ i) (V i) := injOn_iff_injective.2 (hφ i).injective
  have hcont (i : ι) {s : E} (hs : s ∈ V i) : ContinuousAt (φ i) s :=
    (continuousOn_iff_continuous_domRestrict.2 (hφ i).continuous).continuousAt ((hV i).mem_nhds hs)
  have himg (i : ι) : IsOpen (φ i '' V i) := by
    have h := (hφ i).isOpen_range
    rwa [range_domRestrict] at h
  -- the changes to the parametrisation with the number `n`
  let O (i : ι) (n : ℕ) : Set E := V i ∩ φ i ⁻¹' (φ (c n) '' V (c n))
  have hO (i : ι) (n : ℕ) : IsOpen (O i n) := isOpen_iff_mem_nhds.2 fun s hs =>
    inter_mem ((hV i).mem_nhds hs.1) ((hcont i hs.1).preimage_mem_nhds ((himg _).mem_nhds hs.2))
  have h1 (i : ι) (n : ℕ) (s : E) : ∃ t, s ∈ O i n → t ∈ V (c n) ∧ φ (c n) t = φ i s := by
    by_cases hs : s ∈ O i n
    · obtain ⟨-, t, ht⟩ := hs
      exact ⟨t, fun _ => ht⟩
    · exact ⟨s, fun h => absurd h hs⟩
  choose Θ hΘ using h1
  have hΘ' (i : ι) (n : ℕ) {s : E} (hs : s ∈ O i n) :
      HasFDerivAt (Θ i n) (fderiv ℝ (Θ i n) s) s ∧ (fderiv ℝ (Θ i n) s).det ≠ 0 := by
    obtain ⟨θ, θ', h1, h2, h3, h4⟩ :=
      change i (c n) s _ hs.1 (hΘ i n s hs).1 (hΘ i n s hs).2.symm
    have h5 := h2.congr_of_eventuallyEq (eventuallyEq_of_change hV hφ (h1 ▸ (hΘ i n s hs).1)
      h2.continuousAt h3 (((hO i n).eventually_mem hs).mono fun u hu => hΘ i n u hu))
    rw [h5.fderiv]
    exact ⟨h5, h4⟩
  -- the first parametrisation which covers a point
  have hN (i : ι) (s : E) : ∃ n, s ∈ O i n ∨ s ∉ V i := by
    by_cases hs : s ∈ V i
    · obtain ⟨n, rfl⟩ := hc i
      exact ⟨n, .inl ⟨hs, s, hs, rfl⟩⟩
    · exact ⟨0, .inr hs⟩
  let N (i : ι) (s : E) : ℕ := Nat.find (hN i s)
  have hNm (i : ι) : Measurable (N i) := measurable_find (hN i) fun n =>
    (hO i n).measurableSet.union (hV i).measurableSet.compl
  have hNO (i : ι) {s : E} (hs : s ∈ V i) : s ∈ O i (N i s) :=
    (Nat.find_spec (hN i s)).resolve_right (not_not.2 hs)
  have hNeq {i j : ι} {s t : E} (hs : s ∈ V i) (ht : t ∈ V j) (h : φ i s = φ j t) :
      N i s = N j t := by
    refine Nat.find_congr' fun {n} => ?_
    simp only [O, mem_inter_iff, mem_preimage, hs, ht, h, true_and, not_true_eq_false]
  let g (i : ι) (s : E) : ℝ := |(fderiv ℝ (Θ i (N i s)) s).det|
  have hgm (i : ι) : Measurable (g i) := by
    have h2 : Measurable fun p : ℕ × E => |(fderiv ℝ (Θ i p.1) p.2).det| :=
      measurable_from_prod_countable_right fun n =>
        (ContinuousLinearMap.continuous_det.abs).measurable.comp (measurable_fderiv ℝ (Θ i n))
    exact h2.comp ((hNm i).prodMk measurable_id)
  -- the measure
  let K (n : ℕ) : Set E := V (c n) ∩ {t | N (c n) t = n}
  have hK (n : ℕ) : MeasurableSet (K n) :=
    (hV _).measurableSet.inter (hNm _ (measurableSet_singleton n))
  let ψ (n : ℕ) : E → S := (K n).piecewise (φ (c n)) fun _ => φ (c n) 0
  have hVm (i : ι) {B : Set S} (hB : MeasurableSet B) : MeasurableSet (V i ∩ φ i ⁻¹' B) := by
    rw [← Subtype.image_preimage_coe]
    exact (hV i).measurableSet.subtype_image ((hφ i).continuous.measurable hB)
  have hψ (n : ℕ) : Measurable (ψ n) := fun B hB => by
    have h1 : φ (c n) ⁻¹' B ∩ K n = V (c n) ∩ φ (c n) ⁻¹' B ∩ K n := by
      rw [inter_right_comm, inter_eq_right.2 inter_subset_left, inter_comm]
    rw [piecewise_preimage, Set.ite, h1]
    exact ((hVm _ hB).inter (hK n)).union ((measurable_const hB).diff (hK n))
  let μ : Measure S := .sum fun n => (ν.restrict (K n)).map (ψ n)
  have hμ {B : Set S} (hB : MeasurableSet B) : μ B = ∑' n, ν (K n ∩ φ (c n) ⁻¹' B) := by
    rw [Measure.sum_apply _ hB]
    refine tsum_congr fun n => ?_
    rw [Measure.map_apply (hψ n) hB, Measure.restrict_apply (hψ n hB), inter_comm]
    congr 1
    ext s
    refine and_congr_right fun h1 => ?_
    rw [mem_preimage, mem_preimage, show ψ n s = φ (c n) s from piecewise_eq_of_mem _ _ _ h1]
  refine ⟨μ, g, fun i => ⟨(hV i).measurableSet, (hφ i).measurableEmbedding, fun _ => abs_nonneg _,
    (hgm i).aemeasurable, fun {A} hA hAV => ?_⟩, fun i s hs => abs_pos.2 (hΘ' i _ (hNO i hs)).2,
      fun i j s θ θ' hs ht hθ h => ?_⟩
  · have hφA : MeasurableSet (φ i '' A) := by
      have h1 := (hφ i).measurableEmbedding.measurableSet_image.2 (measurable_subtype_coe hA)
      rwa [domRestrict_eq, image_comp, Subtype.image_preimage_coe, inter_eq_right.2 hAV] at h1
    let D (n : ℕ) : Set E := A ∩ {s | N i s = n}
    have hD (n : ℕ) : MeasurableSet (D n) := hA.inter (hNm i (measurableSet_singleton n))
    have hDA : ⋃ n, D n = A := by
      rw [← inter_iUnion, inter_eq_left]
      exact fun s _ => mem_iUnion.2 ⟨_, rfl⟩
    have hDd : Pairwise (Function.onFun Disjoint D) := fun m n hmn =>
      disjoint_left.2 fun s hs hs' => hmn (hs.2.symm.trans hs'.2)
    have hsum := lintegral_iUnion hD hDd (fun s => ENNReal.ofReal (g i s)) (μ := ν)
    rw [hDA] at hsum
    rw [hμ hφA, hsum]
    refine tsum_congr fun n => ?_
    have hDO {s : E} (hs : s ∈ D n) : s ∈ O i n := by
      have h1 := hNO i (hAV hs.1)
      rwa [show N i s = n from hs.2] at h1
    have himg : K n ∩ φ (c n) ⁻¹' (φ i '' A) = Θ i n '' D n := by
      ext t
      constructor
      · rintro ⟨ht, s, hs, hst⟩
        have h1 : s ∈ D n := ⟨hs, (hNeq (hAV hs) ht.1 hst).trans ht.2⟩
        have h2 := hΘ i n s (hDO h1)
        exact ⟨s, h1, hinj _ h2.1 ht.1 (h2.2.trans hst)⟩
      · rintro ⟨s, hs, rfl⟩
        have h2 := hΘ i n s (hDO hs)
        exact ⟨⟨h2.1, (hNeq h2.1 (hAV hs.1) h2.2).trans hs.2⟩, s, hs.1, h2.2.symm⟩
    have hi : InjOn (Θ i n) (D n) := fun s hs t ht hst => hinj i (hAV hs.1) (hAV ht.1) <| by
      rw [← (hΘ i n s (hDO hs)).2, ← (hΘ i n t (hDO ht)).2, hst]
    rw [himg, ← lintegral_abs_det_fderiv_eq_addHaar_image ν (hD n)
      (fun s hs => (hΘ' i n (hDO hs)).1.hasFDerivWithinAt) hi]
    refine setLIntegral_congr_fun (hD n) fun s hs => ?_
    simp only [g, show N i s = n from hs.2]
  · have h1 := h.self_of_nhds
    have h2 : N i s = N j (θ s) := hNeq hs ht h1.symm
    set n := N j (θ s)
    have hi : s ∈ O i n := h2 ▸ hNO i hs
    have hj : θ s ∈ O j n := hNO j ht
    have h3 : Θ i n =ᶠ[𝓝 s] Θ j n ∘ θ := by
      filter_upwards [(hO i n).mem_nhds hi,
        hθ.continuousAt.eventually_mem ((hO j n).mem_nhds hj), h] with u hu hu' hu''
      exact hinj _ (hΘ i n u hu).1 (hΘ j n _ hu').1
        ((hΘ i n u hu).2.trans (hu''.symm.trans (hΘ j n _ hu').2.symm))
    have h4 := (hΘ' j n hj).1.comp s hθ
    have h5 (A B : E →L[ℝ] E) : (A ∘L B).det = A.det * B.det := LinearMap.det_comp _ _
    show |(fderiv ℝ (Θ i (N i s)) s).det| = _
    rw [h2, h3.fderiv_eq, h4.fderiv, h5, abs_mul, mul_comm]

end FurtherProofs.InstantonKnot
