import Canon.Lemmas.HigherFusion.Ribbon.Examples.CrossGradient
import Canon.Lemmas.HigherFusion.Ribbon.Examples.Slice
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# The signed count does not depend on the height

Let `c` be a point of a gap of `K`.  The signed count of the strands of a tube over `c` at a
height in an interval of `J` is the integral over the slice of `ρ(ψ₀, ψ₁)` times the horizontal
determinant, for a small bump `ρ` of integral one at `c`.  This integrand is the height
coordinate of a field without divergence, `α(ψ₀) β(ψ₁) (∇ψ₀ × ∇ψ₁)`, which vanishes on the sides
of the box of `J`, so by the divergence theorem the count is the same at all such heights.

## Main results

* `HigherFusion.TubeMap.exists_integral_slice_eq`: the count as an integral.
* `HigherFusion.TubeMap.sliceCount_eq_of_le`: independence of the height.
-/

open Set Filter Topology MeasureTheory HigherBord
open scoped ContDiff Matrix

noncomputable section

namespace HigherFusion.TubeMap

variable {J K : Cell} (f : TubeMap J K) {W : SpacePoint J.dim → ℤ}

/-- A tube read on a slice is evenly covered over a value where it is on all slices nearby. -/
theorem evenlyCoverable_slice {c : Fin 2 → ℝ} {z : ℝ} {s : ExtSimplex J.dim}
    (hc : K.GapFree c (ExtSimplex.map f.param s)) (hz : J.InnerHeight z s)
    (hreg : ∀ v ∈ fibreIn f.sliceMap f.sliceSet (c, z, s.1),
      (f.horizontalJac (slicePoint v)).det ≠ 0) :
    EvenlyCoverable (fun x => (f.sliceMap (x, z, s.1)).1)
      {x | (x, z, s.1) ∈ f.sliceSet} c := by
  obtain ⟨C, V, hC, hCU, hV, hsub⟩ := f.exists_compact_sliceMap hc hz
  have hcl : IsClosedEmbedding fun x : Fin 2 → ℝ => (x, z, s.1) :=
    (Isometry.isClosedEmbedding fun a b => by simp [Prod.edist_eq])
  refine ⟨fun x hx he => ?_, (fun x : Fin 2 → ℝ => (x, z, s.1)) ⁻¹' C,
    (fun a : Fin 2 → ℝ => (a, z, s.1)) ⁻¹' V, hcl.isCompact_preimage hC, fun x hx => hCU hx,
    (Continuous.prodMk_left (z, s.1)).continuousAt.preimage_mem_nhds hV,
    fun x hx => hsub ⟨hx.1, hx.2⟩⟩
  have hdet := hreg (x, z, s.1) ⟨hx, Prod.ext he rfl⟩
  have hsm : ContDiffAt ℝ ∞ (fun y : Fin 2 → ℝ => (f.sliceMap (y, z, s.1)).1) x :=
    ((f.contDiffOn_sliceMap.contDiffAt (f.isOpen_sliceSet.mem_nhds hx)).comp x
      (contDiffAt_id.prodMk contDiffAt_const)).fst
  have h := hsm.hasStrictFDerivAt (by simp)
  have hinj : Function.Injective (Matrix.toLin' (f.horizontalJac (slicePoint (x, z, s.1)))) :=
    (injective_iff_map_eq_zero _).2 fun a ha => Matrix.eq_zero_of_mulVec_eq_zero hdet ha
  let Le := (LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv
  have hLe : HasFDerivAt (fun y : Fin 2 → ℝ => (f.sliceMap (y, z, s.1)).1)
      (Le : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) x := by
    have h2 := hasFDerivAt_pi.2 fun i : Fin 2 =>
      (hasFDerivAt_apply i.castSucc _).comp x (f.hasFDerivAt_slice (x := x) (p := (z, s.1)) hx)
    refine h2.congr_fderiv (ContinuousLinearMap.ext fun a => funext fun i => ?_)
    exact f.toLin'_horizontalIncl _ a i
  rw [hLe.fderiv] at h
  exact ⟨h.toOpenPartialHomeomorph _, h.mem_toOpenPartialHomeomorph_source,
    fun y _ => by rw [h.toOpenPartialHomeomorph_coe]⟩

/-- The counts on a slice and on all slices agree. -/
theorem sliceCount_eq_fibreSum (c : Fin 2 → ℝ) (p : ℝ × (Fin (J.dim + 1) → ℝ)) :
    f.sliceCount W (c, p) = fibreSum (fun x => (f.sliceMap (x, p)).1)
      {x | (x, p) ∈ f.sliceSet}
      (fun x => f.strandSign (slicePoint (x, p)) * W (slicePoint (x, p))) c := by
  have hb : BijOn (fun x : Fin 2 → ℝ => (x, p))
      (fibreIn (fun x => (f.sliceMap (x, p)).1) {x | (x, p) ∈ f.sliceSet} c)
      (fibreIn f.sliceMap f.sliceSet (c, p)) := by
    refine ⟨fun x hx => ⟨hx.1, Prod.ext hx.2 rfl⟩,
      fun x _ y _ h => congrArg Prod.fst h, fun v hv => ?_⟩
    obtain rfl : v.2 = p := congrArg Prod.snd hv.2
    exact ⟨v.1, ⟨hv.1, congrArg Prod.fst hv.2⟩, rfl⟩
  exact (finsum_mem_eq_of_bijOn _ hb fun x _ => rfl).symm

/-- The integrand of the count on a slice: the weight, a density at the image and the horizontal
determinant. -/
def sliceDensity (W : SpacePoint J.dim → ℤ) (ρ : (Fin 2 → ℝ) → ℝ)
    (v : (Fin 2 → ℝ) × ℝ × (Fin (J.dim + 1) → ℝ)) : ℝ :=
  f.sliceSet.indicator (fun v => (W (slicePoint v) : ℝ) * ρ (f.sliceMap v).1 *
    (f.horizontalJac (slicePoint v)).det) v

/-- At a height where the strands cross, near enough to `c` the count is an integral: there is a
neighbourhood of `c` so that for every density supported in it the integral of the density of
the slice over a measurable set containing the slice is the count times the integral. -/
theorem exists_integral_slice_eq {c : Fin 2 → ℝ} {z : ℝ} {s : ExtSimplex J.dim}
    (hc : K.GapFree c (ExtSimplex.map f.param s)) (hz : J.InnerHeight z s)
    (hreg : ∀ v ∈ fibreIn f.sliceMap f.sliceSet (c, z, s.1),
      (f.horizontalJac (slicePoint v)).det ≠ 0)
    (hW : ∀ x ∈ f.U, W =ᶠ[𝓝 x] fun _ => W x)
    {S : Set (Fin 2 → ℝ)} (hSm : MeasurableSet S)
    (hS : ∀ x, (x, z, s.1) ∈ f.sliceSet → x ∈ S) :
    ∃ V ∈ 𝓝 c, ∀ ρ : (Fin 2 → ℝ) → ℝ, Function.support ρ ⊆ V →
      IntegrableOn (fun x => f.sliceDensity W ρ (x, z, s.1)) S →
      ∫ x in S, f.sliceDensity W ρ (x, z, s.1) =
        (f.sliceCount W (c, z, s.1) : ℝ) * ∫ u, ρ u := by
  classical
  set φ : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x => (f.sliceMap (x, z, s.1)).1
  set U : Set (Fin 2 → ℝ) := {x | (x, z, s.1) ∈ f.sliceSet}
  have hU : IsOpen U := f.isOpen_slice (z, s.1)
  have hφ : ContinuousOn φ U :=
    continuous_fst.comp_continuousOn (f.contDiffOn_sliceMap.continuousOn.comp
      (Continuous.prodMk_left (z, s.1)).continuousOn fun _ h => h)
  obtain ⟨hfin, hN⟩ := exists_even_cover hU hφ (f.evenlyCoverable_slice hc hz hreg)
  have hev : ∀ x ∈ fibreIn φ U c, {y | y ∈ U ∧
      f.strandSign (slicePoint (y, z, s.1)) = f.strandSign (slicePoint (x, z, s.1)) ∧
      (f.horizontalJac (slicePoint (y, z, s.1))).det ≠ 0 ∧
      W (slicePoint (y, z, s.1)) = W (slicePoint (x, z, s.1))} ∈ 𝓝 x := fun x hx => by
    have hd := hreg (x, z, s.1) ⟨hx.1, Prod.ext hx.2 rfl⟩
    have hp : ContinuousAt (fun y : Fin 2 → ℝ => slicePoint (y, z, s.1)) x :=
      (continuous_slicePoint.comp (Continuous.prodMk_left (z, s.1))).continuousAt
    have hcont : ContinuousAt (fun y => (f.horizontalJac (slicePoint (y, z, s.1))).det) x := by
      refine ((Continuous.continuousAt (by fun_prop : Continuous fun A : Matrix (Fin 3) (Fin 3) ℝ =>
          (A.submatrix Fin.castSucc Fin.castSucc : Matrix (Fin 2) (Fin 2) ℝ).det)).comp ?_)
      exact (f.continuousOn_spaceJacobian.continuousAt (f.isOpen.mem_nhds hx.1)).comp
        (f := fun y : Fin 2 → ℝ => slicePoint (y, z, s.1)) hp
    have hsign : ∀ᶠ y in 𝓝 x, f.strandSign (slicePoint (y, z, s.1)) =
        f.strandSign (slicePoint (x, z, s.1)) := by
      rcases hd.lt_or_gt with h | h
      · exact (hcont.eventually_lt continuousAt_const h).mono fun w hw => by
          simp [strandSign, sign_neg hw, sign_neg h]
      · exact (continuousAt_const.eventually_lt hcont h).mono fun w hw => by
          simp [strandSign, sign_pos hw, sign_pos h]
    filter_upwards [hU.mem_nhds hx.1, hsign, hcont.eventually_ne hd,
      hp.eventually (hW _ hx.1)] with y h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨N, V, hV, hcV, hcov, hdisj, hpiece⟩ := hN _ hev
  refine ⟨V, hV.mem_nhds hcV, fun ρ hρ hint => ?_⟩
  set F := hfin.toFinset with hF
  have hNS : (⋃ x ∈ F, N x) ⊆ S := fun y hy => by
    obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 hy
    exact hS y ((hpiece x (hfin.mem_toFinset.1 hx)).2.2.1 hy).1
  have hzero : ∀ y ∈ S \ ⋃ x ∈ F, N x, f.sliceDensity W ρ (y, z, s.1) = 0 := fun y hy => by
    by_cases hyU : y ∈ U
    · have : φ y ∉ V := fun h => hy.2 (by
        have := (Set.ext_iff.1 hcov y).1 ⟨hyU, h⟩
        simpa [hF] using this)
      have h0 : ρ (φ y) = 0 := Function.notMem_support.1 fun h => this (hρ h)
      rw [sliceDensity, indicator_of_mem (show (y, z, s.1) ∈ f.sliceSet from hyU)]
      simp only [φ] at h0
      rw [h0, mul_zero, zero_mul]
    · exact indicator_of_notMem (show (y, z, s.1) ∉ f.sliceSet from hyU) _
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hSm hNS hzero,
    integral_biUnion_finset F (fun x hx => (hpiece x (hfin.mem_toFinset.1 hx)).1.measurableSet)
      (fun x hx y hy hne => hdisj (hfin.mem_toFinset.1 hx) (hfin.mem_toFinset.1 hy) hne)
      fun x hx => hint.mono_set fun y hy => hNS (mem_biUnion (x := x) hx hy),
    sliceCount_eq_fibreSum, fibreSum, finsum_mem_eq_finite_toFinset_sum _ hfin, Int.cast_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨hNo, hxN, hNV, hbij⟩ := hpiece x (hfin.mem_toFinset.1 hx)
  have hderiv : ∀ y ∈ N x, HasFDerivWithinAt φ
      (LinearMap.toContinuousLinearMap
        (Matrix.toLin' (f.horizontalJac (slicePoint (y, z, s.1))))) (N x) y := fun y hy => by
    have h2 := hasFDerivAt_pi.2 fun i : Fin 2 => (hasFDerivAt_apply i.castSucc _).comp y
      (f.hasFDerivAt_slice (x := y) (p := (z, s.1)) (hNV hy).1)
    refine (h2.congr_fderiv ?_).hasFDerivWithinAt
    exact ContinuousLinearMap.ext fun a => funext fun i => f.toLin'_horizontalIncl _ a i
  have key := integral_image_eq_integral_abs_det_fderiv_smul volume hNo.measurableSet hderiv
    hbij.injOn ρ
  rw [hbij.image_eq, setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun u hu => Function.notMem_support.1 fun h => hu (hρ h))] at key
  rw [key, ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun hNo.measurableSet fun y hy => ?_
  obtain ⟨hyU, hsgn, hdet, hWy⟩ := hNV hy
  simp only [sliceDensity, smul_eq_mul, ContinuousLinearMap.det,
    LinearMap.coe_toContinuousLinearMap, LinearMap.det_toLin']
  rw [indicator_of_mem (show (y, z, s.1) ∈ f.sliceSet from hyU), Int.cast_mul, ← hsgn, ← hWy]
  change _ * ρ (φ y) * _ = _ * (_ * ρ (φ y))
  rcases hdet.lt_or_gt with h | h
  · simp [strandSign, sign_neg h, abs_of_neg h]
    ring
  · simp [strandSign, sign_pos h, abs_of_pos h]
    ring

/-- The part of the slab between two inner heights that lies over a small neighbourhood of a
point of a gap is compact in the set of the tube. -/
theorem exists_compact_slab {c : Fin 2 → ℝ} {z₁ z₂ : ℝ} {s : ExtSimplex J.dim}
    (hc : K.GapFree c (ExtSimplex.map f.param s))
    (hz : ∀ z ∈ Icc z₁ z₂, J.InnerHeight z s) :
    ∃ V ∈ 𝓝 c, ∃ C : Set (Fin 3 → ℝ), IsCompact C ∧ C ⊆ {y | (y, s) ∈ f.U} ∧
      ∀ y, (y, s) ∈ f.U → y (Fin.last 2) ∈ Icc z₁ z₂ →
        (fun i : Fin 2 => f.ψ (y, s) i.castSucc) ∈ V → y ∈ C := by
  refine isCompact_Icc.induction_on (p := fun T => ∃ V ∈ 𝓝 c, ∃ C : Set (Fin 3 → ℝ),
    IsCompact C ∧ C ⊆ {y | (y, s) ∈ f.U} ∧ ∀ y, (y, s) ∈ f.U → y (Fin.last 2) ∈ T →
      (fun i : Fin 2 => f.ψ (y, s) i.castSucc) ∈ V → y ∈ C) ?_ ?_ ?_ ?_
  · exact ⟨univ, univ_mem, ∅, isCompact_empty, empty_subset _, fun _ _ h => absurd h (by simp)⟩
  · rintro T T' hT ⟨V, hV, C, hC, hCU, h⟩
    exact ⟨V, hV, C, hC, hCU, fun y hy hyT => h y hy (hT hyT)⟩
  · rintro T T' ⟨V, hV, C, hC, hCU, h⟩ ⟨V', hV', C', hC', hCU', h'⟩
    exact ⟨V ∩ V', inter_mem hV hV', C ∪ C', hC.union hC', union_subset hCU hCU',
      fun y hy hyT hyV => hyT.elim (fun h0 => Or.inl (h y hy h0 hyV.1))
        fun h0 => Or.inr (h' y hy h0 hyV.2)⟩
  · intro z hzI
    obtain ⟨C, W', hC, hCU, hW', hsub⟩ := f.exists_compact_sliceMap hc (hz z hzI)
    obtain ⟨V, hV, V', hV', hVV'⟩ := mem_nhds_prod_iff.1 hW'
    have hcl : IsClosed {v : (Fin 2 → ℝ) × ℝ × (Fin (J.dim + 1) → ℝ) | v.2.2 = s.1} :=
      isClosed_eq (by fun_prop) continuous_const
    refine ⟨(fun w : ℝ => (w, s.1)) ⁻¹' V', mem_nhdsWithin_of_mem_nhds
      ((Continuous.prodMk_left s.1).continuousAt.preimage_mem_nhds hV'), V, hV,
      (fun v => (slicePoint v).1) '' (C ∩ {v | v.2.2 = s.1}),
      (hC.inter_right hcl).image (continuous_fst.comp continuous_slicePoint), ?_,
      fun y hy hyT hyV => ?_⟩
    · rintro _ ⟨v, ⟨hvC, hvs⟩, rfl⟩
      have h := hCU hvC
      rwa [sliceSet, mem_preimage, show slicePoint v = ((slicePoint v).1, s) from
        Prod.ext rfl (Subtype.ext (by
          have : v.2.2 = s.1 := hvs
          simp [slicePoint, spaceRetract, this, retractToSimplex_val]))] at h
    · have he : slicePoint (Fin.init y, y (Fin.last 2), s.1) = (y, s) := by
        rw [slicePoint_val, Fin.snoc_init_self]
      refine ⟨(Fin.init y, y (Fin.last 2), s.1), ⟨hsub ⟨?_, hVV' ⟨?_, hyT⟩⟩, rfl⟩,
        congrArg Prod.fst he⟩
      · rw [sliceSet, mem_preimage, he]
        exact hy
      · simp only [sliceMap, he]
        exact hyV

/-- The signed count is the same at two inner heights at which all strands over the point
cross. -/
theorem sliceCount_eq_of_le {c : Fin 2 → ℝ} {z₁ z₂ : ℝ} {s : ExtSimplex J.dim}
    (hc : K.GapFree c (ExtSimplex.map f.param s)) (h₁ : J.InnerHeight z₁ s)
    (h₂ : J.InnerHeight z₂ s) (hle : z₁ ≤ z₂)
    (hreg₁ : ∀ v ∈ fibreIn f.sliceMap f.sliceSet (c, z₁, s.1),
      (f.horizontalJac (slicePoint v)).det ≠ 0)
    (hreg₂ : ∀ v ∈ fibreIn f.sliceMap f.sliceSet (c, z₂, s.1),
      (f.horizontalJac (slicePoint v)).det ≠ 0)
    (hW : ∀ x ∈ f.U, W =ᶠ[𝓝 x] fun _ => W x) :
    f.sliceCount W (c, z₁, s.1) = f.sliceCount W (c, z₂, s.1) := by
  classical
  let lo : Fin 2 → ℝ := fun i => (J.I i.castSucc).a 0 s
  let hi : Fin 2 → ℝ := fun i => (J.I i.castSucc).b (Fin.last _) s
  let A : Fin 3 → ℝ := Fin.snoc lo z₁
  let B : Fin 3 → ℝ := Fin.snoc hi z₂
  let Us : Set (Fin 3 → ℝ) := {y | (y, s) ∈ f.U}
  have hUs : IsOpen Us := f.isOpen.preimage (Continuous.prodMk_left s)
  have hslice : ∀ x z, (x, z, s.1) ∈ f.sliceSet ↔ (Fin.snoc x z : Fin 3 → ℝ) ∈ Us := fun x z => by
    rw [sliceSet, mem_preimage, slicePoint_val]
    rfl
  have hS : ∀ z x, (x, z, s.1) ∈ f.sliceSet → x ∈ Icc lo hi := fun z x hx => by
    have hb := (f.subset ((hslice x z).1 hx)).1
    refine ⟨fun i => ?_, fun i => ?_⟩
    · simpa only [Fin.snoc_castSucc] using (hb i.castSucc).1.le
    · simpa only [Fin.snoc_castSucc] using (hb i.castSucc).2.le
  have hside : ∀ (i : Fin 2) y, (y i.castSucc = lo i ∨ y i.castSucc = hi i) → y ∉ Us :=
    fun i y hy hyU => hy.elim (fun h => ((f.subset hyU).1 i.castSucc).1.ne h.symm)
      fun h => ((f.subset hyU).1 i.castSucc).2.ne h
  obtain ⟨V, hV, C, hC, hCU, hVC⟩ := f.exists_compact_slab hc
    (z₁ := z₁) (z₂ := z₂) fun z hz => ⟨h₁.1.trans_le hz.1, hz.2.trans_lt h₂.2⟩
  obtain ⟨V₁, hV₁, hI₁⟩ := f.exists_integral_slice_eq hc h₁ hreg₁ hW measurableSet_Icc (hS z₁)
  obtain ⟨V₂, hV₂, hI₂⟩ := f.exists_integral_slice_eq hc h₂ hreg₂ hW measurableSet_Icc (hS z₂)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hV (inter_mem hV₁ hV₂))
  let a : ContDiffBump (c 0) := ⟨r / 4, r / 2, by linarith, by linarith⟩
  let b : ContDiffBump (c 1) := ⟨r / 4, r / 2, by linarith, by linarith⟩
  let ρ : (Fin 2 → ℝ) → ℝ := fun u => a (u 0) * b (u 1)
  have hρsupp : Function.support ρ ⊆ Metric.ball c r := fun u hu => by
    obtain ⟨hu0, hu1⟩ := mul_ne_zero_iff.1 hu
    have h0 : dist (u 0) (c 0) < r / 2 := by
      have : u 0 ∈ Function.support a := hu0
      rwa [a.support_eq] at this
    have h1 : dist (u 1) (c 1) < r / 2 := by
      have : u 1 ∈ Function.support b := hu1
      rwa [b.support_eq] at this
    rw [Metric.mem_ball, dist_pi_lt_iff hr]
    intro i
    fin_cases i
    · exact h0.trans (half_lt_self hr)
    · exact h1.trans (half_lt_self hr)
  let p : Fin 3 → (Fin 3 → ℝ) → ℝ := fun k y => f.ψ (y, s) k
  have hp : ∀ k, ∀ y ∈ Us, ContDiffAt ℝ 2 (p k) y := fun k y hy => by
    have h := (f.contDiffAt (x := (y, s)) hy).of_le (m := 2) (WithTop.coe_le_coe.2 le_top)
    have h' := (contDiffAt_pi.1 (h.comp y (contDiffAt_id.prodMk contDiffAt_const))) k
    refine h'.congr_of_eventuallyEq (Eventually.of_forall fun y' => ?_)
    change f.ψ (y', s) k = f.ψ (spaceRetract (y', s.1)) k
    rw [spaceRetract, retractToSimplex_val]
  let F : Fin 3 → (Fin 3 → ℝ) → ℝ := fun i y =>
    a (p 0 y) * b (p 1 y) * gradientCross (p 0) (p 1) i y
  let X : Fin 3 → (Fin 3 → ℝ) → ℝ := fun i => Us.indicator fun y => (W (y, s) : ℝ) * F i y
  have hin : ∀ i, ∀ y ∈ Us, X i =ᶠ[𝓝 y] fun y' => (W (y, s) : ℝ) * F i y' := fun i y hy => by
    filter_upwards [hUs.mem_nhds hy,
      (Continuous.prodMk_left s).continuousAt.eventually (hW (y, s) hy)] with y' h1 h2
    rw [show X i y' = (W (y', s) : ℝ) * F i y' from indicator_of_mem h1 _, h2]
  have hF : ∀ i, ∀ y ∈ Us, DifferentiableAt ℝ (fun y' => (W (y, s) : ℝ) * F i y') y :=
    fun i y hy => (differentiableAt_gradientCross (hp 0 y hy) (hp 1 y hy)
      (a.contDiff (n := 1) |>.differentiable one_ne_zero)
      (b.contDiff (n := 1) |>.differentiable one_ne_zero) i).const_mul _
  have hout : ∀ i, ∀ y ∈ Icc A B, y ∉ Us → X i =ᶠ[𝓝[Icc A B] y] 0 := fun i y _ hyU => by
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (hC.isClosed.isOpen_compl.mem_nhds fun h => hyU (hCU h)),
      self_mem_nhdsWithin] with y' h1 h2
    by_cases h : y' ∈ Us
    · have hI : y' (Fin.last 2) ∈ Icc z₁ z₂ := by
        simpa only [A, B, Fin.snoc_last, mem_Icc] using
          And.intro (h2.1 (Fin.last 2)) (h2.2 (Fin.last 2))
      have h0 : ρ (fun i : Fin 2 => p i.castSucc y') = 0 :=
        Function.notMem_support.1 fun h' => h1 (hVC y' h hI (hball (hρsupp h')).1)
      simp only [X, indicator_of_mem h, F, Pi.zero_apply]
      rw [show a (p 0 y') * b (p 1 y') = 0 from h0, zero_mul, mul_zero]
    · exact indicator_of_notMem h _
  have hcont : ∀ i, ContinuousOn (X i) (Icc A B) := fun i y hy => by
    by_cases hyU : y ∈ Us
    · exact (((hF i y hyU).continuousAt).congr (hin i y hyU).symm).continuousWithinAt
    · exact continuousWithinAt_const.congr_of_eventuallyEq (hout i y hy hyU)
        (indicator_of_notMem hyU _)
  let O : Set (Fin 3 → ℝ) := pi univ fun i => Ioo (A i) (B i)
  let X' : Fin 3 → (Fin 3 → ℝ) → (Fin 3 → ℝ) →L[ℝ] ℝ := fun i y =>
    if y ∈ O then fderiv ℝ (X i) y else 0
  have hO : ∀ y ∈ O, Icc A B ∈ 𝓝 y := fun y hy =>
    mem_of_superset ((isOpen_set_pi finite_univ fun i _ => isOpen_Ioo).mem_nhds hy)
      fun z hz => ⟨fun i => (hz i trivial).1.le, fun i => (hz i trivial).2.le⟩
  have hout' : ∀ i, ∀ y ∈ O, y ∉ Us → X i =ᶠ[𝓝 y] 0 := fun i y hy hyU => by
    have h := hout i y (mem_of_mem_nhds (hO y hy)) hyU
    rwa [nhdsWithin_eq_nhds.2 (hO y hy)] at h
  have hdiff : ∀ y ∈ O, ∀ i, HasFDerivAt (X i) (X' i y) y := fun y hy i => by
    simp only [X', if_pos hy]
    refine DifferentiableAt.hasFDerivAt ?_
    by_cases hyU : y ∈ Us
    · exact (hF i y hyU).congr_of_eventuallyEq (hin i y hyU)
    · exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq (hout' i y hy hyU)
  have hsum : ∀ y, ∑ i, X' i y (Pi.single i 1) = 0 := fun y => by
    by_cases hy : y ∈ O
    · simp only [X', if_pos hy]
      by_cases hyU : y ∈ Us
      · have hFd : ∀ i, DifferentiableAt ℝ (F i) y := fun i =>
          differentiableAt_gradientCross (hp 0 y hyU) (hp 1 y hyU)
            (a.contDiff (n := 1) |>.differentiable one_ne_zero)
            (b.contDiff (n := 1) |>.differentiable one_ne_zero) i
        rw [Finset.sum_congr rfl fun i _ =>
          congrArg (fun T : (Fin 3 → ℝ) →L[ℝ] ℝ => T (Pi.single i 1))
            ((hin i y hyU).fderiv_eq.trans (fderiv_const_mul (hFd i) _))]
        simp only [smul_apply, smul_eq_mul, ← Finset.mul_sum, F]
        rw [sum_fderiv_gradientCross (hp 0 y hyU) (hp 1 y hyU)
          (a.contDiff (n := 1) |>.differentiable one_ne_zero)
          (b.contDiff (n := 1) |>.differentiable one_ne_zero), mul_zero]
      · refine Finset.sum_eq_zero fun i _ => ?_
        rw [(hout' i y hy hyU).fderiv_eq, fderiv_zero]
        rfl
    · simp [X', hy]
  have hAB : A ≤ B := fun i => by
    induction i using Fin.lastCases with
    | last => simpa only [A, B, Fin.snoc_last] using hle
    | cast i =>
      simpa only [A, B, Fin.snoc_castSucc] using ((J.I i.castSucc).lt 0 s).le.trans
        ((J.I i.castSucc).b_mono _ _ (Fin.zero_le _) s)
  have hdiv := integral_divergence_of_hasFDerivAt_off_countable' A B hAB X X' ∅ countable_empty
    hcont (fun y hy i => hdiff y hy.1 i) (by simp only [hsum]; exact integrableOn_zero)
  simp only [hsum, integral_zero] at hdiv
  have hvan : ∀ (i : Fin 2) (w : ℝ) (x : Fin 2 → ℝ), (w = lo i ∨ w = hi i) →
      X i.castSucc (Fin.insertNth i.castSucc w x) = 0 := fun i w x hw =>
    indicator_of_notMem (hside i _ (by simpa using hw)) _
  have hlastX : ∀ x z, X (Fin.last 2) (Fin.snoc x z) = f.sliceDensity W ρ (x, z, s.1) :=
    fun x z => by
    by_cases hx : (Fin.snoc x z : Fin 3 → ℝ) ∈ Us
    · have hjac : ∀ k j, fderiv ℝ (p k) (Fin.snoc x z) (Pi.single j 1) =
          spaceJacobian f.ψ (Fin.snoc x z, s) k j := fun k j => by
        have h0 : HasFDerivAt (fun y => f.ψ (y, s)) (fderiv ℝ (fun y => f.ψ (y, s)) (Fin.snoc x z))
            (Fin.snoc x z) := (f.differentiableAt_slice (x := (Fin.snoc x z, s)) hx).hasFDerivAt
        have h := (hasFDerivAt_apply k _).comp _ h0
        rw [show fderiv ℝ (p k) (Fin.snoc x z) = _ from h.fderiv]
        simp [spaceJacobian, LinearMap.toMatrix'_apply]
      simp only [X, indicator_of_mem hx, sliceDensity,
        indicator_of_mem ((hslice x z).2 hx), horizontalJac, Matrix.det_fin_two, sliceMap,
        slicePoint_val, F, gradientCross, show (Fin.last 2 : Fin 3) + 1 = 0 from rfl,
        show (Fin.last 2 : Fin 3) + 2 = 1 from rfl, hjac, Matrix.submatrix_apply]
      simp only [p, ρ, Fin.castSucc_zero, Fin.castSucc_one]
      ring
    · simp only [X, indicator_of_notMem hx, sliceDensity,
        indicator_of_notMem (fun h => hx ((hslice x z).1 h))]
  rw [Fin.sum_univ_castSucc] at hdiv
  simp only [fun (i : Fin 2) (x : Fin 2 → ℝ) =>
      hvan i (B i.castSucc) x (Or.inr (by simp only [B, Fin.snoc_castSucc])),
    fun (i : Fin 2) (x : Fin 2 → ℝ) =>
      hvan i (A i.castSucc) x (Or.inl (by simp only [A, Fin.snoc_castSucc])),
    integral_zero, sub_self, Finset.sum_const_zero, zero_add, Fin.succAbove_last,
    Fin.insertNth_last', show A ∘ Fin.castSucc = lo from Fin.snoc_comp_castSucc,
    show B ∘ Fin.castSucc = hi from Fin.snoc_comp_castSucc,
    show A (Fin.last 2) = z₁ from Fin.snoc_last _ _,
    show B (Fin.last 2) = z₂ from Fin.snoc_last _ _, hlastX] at hdiv
  have hint : ∀ z ∈ Icc z₁ z₂,
      IntegrableOn (fun x => f.sliceDensity W ρ (x, z, s.1)) (Icc lo hi) := fun z hz => by
    simp only [← hlastX]
    refine ((hcont _).comp (Continuous.continuousOn ?_) fun x hx => ?_).integrableOn_compact
      isCompact_Icc
    · exact continuous_pi fun i => by
        induction i using Fin.lastCases with
        | last => simp only [Fin.snoc_last]; fun_prop
        | cast j => simp only [Fin.snoc_castSucc]; fun_prop
    · refine ⟨fun i => ?_, fun i => ?_⟩ <;> induction i using Fin.lastCases with
      | last => simp only [A, B, Fin.snoc_last]; first | exact hz.1 | exact hz.2
      | cast j => simp only [A, B, Fin.snoc_castSucc]; first | exact hx.1 j | exact hx.2 j
  have hρV : ∀ {V'}, Metric.ball c r ⊆ V' → Function.support ρ ⊆ V' := fun h => hρsupp.trans h
  rw [hI₁ ρ (hρV fun u hu => (hball hu).2.1) (hint z₁ (left_mem_Icc.2 hle)),
    hI₂ ρ (hρV fun u hu => (hball hu).2.2) (hint z₂ (right_mem_Icc.2 hle))] at hdiv
  have hρc : Continuous ρ :=
    (a.continuous.comp (continuous_apply 0)).mul (b.continuous.comp (continuous_apply 1))
  have hpos : 0 < ∫ u, ρ u :=
    hρc.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c r)
        (hρsupp.trans Metric.ball_subset_closedBall))
      (fun u => mul_nonneg a.nonneg b.nonneg) (x := c) (by simp [ρ, a.one_of_mem_closedBall,
        b.one_of_mem_closedBall, a.rIn_pos.le, b.rIn_pos.le])
  have := (sub_eq_zero.1 hdiv.symm)
  exact (by exact_mod_cast mul_right_cancel₀ hpos.ne' this : f.sliceCount W (c, z₂, s.1) = _).symm

end HigherFusion.TubeMap
