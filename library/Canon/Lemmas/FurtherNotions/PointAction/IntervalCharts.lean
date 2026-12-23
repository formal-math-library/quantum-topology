/-
Planes of a surface in which the intervals of banded points are straight.
-/
import Canon.Lemmas.Manifold.HalfLineShrink
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.FurtherNotions.PointAction.ArcFlow
import Canon.Lemmas.Skein.RogerYang.Independence.BoxChart
import Canon.WRT.BandedPoints

/-!
# Planes round the intervals of banded points

The intervals of the banded points of a surface lie in disjoint embedded planes, in which they are
the segment `[-1, 1]` of the first axis with its parameter.  Near its centre an interval is straight
in a chart, and the flow that shrinks the intervals spreads this chart over the whole interval.

## Main results

* `FurtherNotions.PointAction.exists_squeeze`: the plane is squeezed close to the segment.
* `FurtherNotions.PointAction.exists_intervalCharts`: the planes.
-/

open Set Function Filter Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.PointAction

/-- The plane is squeezed into a rectangle close to the segment `[-1, 1]`, and the points of the
segment are kept. -/
theorem exists_squeeze {δ : ℝ} (hδ : 0 < δ) :
    ∃ σ : ℂ → ℂ, IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ σ ∧ Injective σ ∧
      (∀ z, |(σ z).re| < 1 + δ ∧ |(σ z).im| < δ) ∧ ∀ t ∈ Icc (-1 : ℝ) 1, σ t = t := by
  let s : ℝ → ℝ := fun t => 1 + SmoothReparam.shrink δ (t - 1)
  have hs : ContDiff ℝ ∞ s :=
    contDiff_const.add ((SmoothReparam.contDiff_shrink δ).comp (contDiff_id.sub contDiff_const))
  have hsd : ∀ t, HasDerivAt s (deriv s t) t := fun t => (hs.differentiable (by simp) t).hasDerivAt
  have hspos : ∀ t, 0 < deriv s t := fun t => by
    simp only [s, deriv_const_add, deriv_comp_sub_const]
    exact SmoothReparam.deriv_shrink_pos hδ _
  have hs1 : ∀ t ≤ 1, s t = t := fun t ht => by
    simp only [s]
    rw [SmoothReparam.shrink_of_le hδ (by linarith), add_sub_cancel]
  have hslt : ∀ t, s t < 1 + δ := fun t => add_lt_add_right (SmoothReparam.shrink_lt hδ _) _
  let a : ℝ → ℝ := fun t => -s (-s t)
  have ha : ContDiff ℝ ∞ a := (hs.comp hs.neg).neg
  have had : ∀ t, HasDerivAt a (deriv s (-s t) * deriv s t) t := fun t => by
    have h : HasDerivAt (fun t => s (-s t)) (deriv s (-s t) * -deriv s t) t :=
      HasDerivAt.comp (h₂ := s) t (hsd _) (hsd t).fun_neg
    exact h.fun_neg.congr_deriv (by ring)
  have hapos : ∀ t, 0 < deriv s (-s t) * deriv s t := fun t => mul_pos (hspos _) (hspos _)
  have hmono : StrictMono a := strictMono_of_deriv_pos fun t => by rw [(had t).deriv]; exact hapos t
  have hid : ∀ t ∈ Icc (-1 : ℝ) 1, a t = t := fun t ht => by
    simp only [a, hs1 t ht.2, hs1 (-t) (by linarith [ht.1]), neg_neg]
  have hbound : ∀ t, |a t| < 1 + δ := fun t => by
    refine abs_lt.2 ⟨neg_lt_neg (hslt _), ?_⟩
    rcases le_total (-s t) 1 with h | h
    · simp only [a, hs1 _ h, neg_neg]
      exact hslt t
    · have := (strictMono_of_deriv_pos hspos).monotone h
      rw [hs1 1 le_rfl] at this
      simp only [a]
      linarith
  obtain ⟨κ, hκ, hκb⟩ : ∃ κ > 0, ∀ t, |κ * a t| < δ := ⟨δ / (1 + δ), by positivity, fun t => by
    have h0 : 0 < δ / (1 + δ) := by positivity
    rw [abs_mul, abs_of_pos h0]
    exact (mul_lt_mul_of_pos_left (hbound t) h0).trans_eq (div_mul_cancel₀ _ (by positivity))⟩
  let σ : ℂ → ℂ := fun z => ⟨a z.re, κ * a z.im⟩
  have hσ : ContDiff ℝ ∞ σ := Complex.equivRealProdCLM.symm.contDiff.comp
    ((ha.comp Complex.reCLM.contDiff).prodMk
      (contDiff_const.mul (ha.comp Complex.imCLM.contDiff)))
  refine ⟨σ, fun z => ?_, fun z w h => ?_, fun z => ⟨hbound _, hκb _⟩, fun t ht => ?_⟩
  · refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
      (Eventually.of_forall fun y => hσ.contMDiff y) ?_
    have hre : HasFDerivAt (fun w : ℂ => a w.re)
        ((deriv s (-s z.re) * deriv s z.re) • Complex.reCLM) z :=
      (had z.re).comp_hasFDerivAt z Complex.reCLM.hasFDerivAt
    have him : HasFDerivAt (fun w : ℂ => κ * a w.im)
        ((κ * (deriv s (-s z.im) * deriv s z.im)) • Complex.imCLM) z :=
      ((had z.im).const_mul κ).comp_hasFDerivAt z Complex.imCLM.hasFDerivAt
    have hd : HasFDerivAt σ _ z :=
      Complex.equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt.comp z (hre.prodMk him)
    have hκpos := fun t => (mul_pos hκ (hapos t)).ne'
    rw [mfderiv_eq_fderiv, hd.fderiv]
    refine Complex.equivRealProdCLM.symm.bijective.comp ⟨fun v w h => Complex.ext
      (mul_left_cancel₀ (hapos z.re).ne' (congrArg Prod.fst h))
      (mul_left_cancel₀ (hκpos z.im) (congrArg Prod.snd h)), fun v => ?_⟩
    exact ⟨⟨(deriv s (-s z.re) * deriv s z.re)⁻¹ * v.1,
      (κ * (deriv s (-s z.im) * deriv s z.im))⁻¹ * v.2⟩,
      Prod.ext (mul_inv_cancel_left₀ (hapos z.re).ne' v.1)
        (mul_inv_cancel_left₀ (hκpos z.im) v.2)⟩
  · exact Complex.ext (hmono.injective (congrArg Complex.re h))
      (hmono.injective (mul_left_cancel₀ hκ.ne' (congrArg Complex.im h)))
  · refine Complex.ext (hid t ht) ?_
    change κ * a 0 = 0
    rw [hid 0 (by norm_num), mul_zero]

/-- A plane of an oriented surface preserves the orientations, at least after a reflection in the
real axis. -/
theorem exists_preserves_comp {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M] (o : Orientation (𝓡 2) M)
    {F : ℂ → M} (hF : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ F) :
    ∃ L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ, (∀ t : ℝ, L !₂[t, 0] = t) ∧
      (Orientation.euclidean 2).Preserves o (F ∘ L) := by
  have : IsManifold (𝓡 2) 1 M := IsManifold.of_le (n := ∞) (by simp)
  let L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
    Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv
  have hL : ∀ t : ℝ, L !₂[t, 0] = t := fun t => by
    show Complex.orthonormalBasisOneI.repr.symm _ = _
    simp
  have hFL : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (F ∘ L) := fun x =>
    (L.toDiffeomorph.isLocalDiffeomorph x).comp _ _ (hF (L x))
  rcases (Orientation.euclidean 2).forall_preservesAt_or_forall_neg o (n := ∞) (by simp)
    isPreconnected_univ (fun x _ => hFL x) with h | h
  · exact ⟨L, hL, fun x => h x (mem_univ x)⟩
  let ρ : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (L.trans Complex.conjCLE).trans L.symm
  have hρ : (Orientation.euclidean 2).Preserves (-Orientation.euclidean 2) ρ :=
    (Orientation.euclidean_reverses_continuousLinearEquiv_iff ρ).2 (by
      have e : (ρ.toLinearEquiv : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
        (L.symm.toLinearEquiv : ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ∘ₗ
          (Complex.conjLIE.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) ∘ₗ
            (L.symm.toLinearEquiv.symm : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℂ) := rfl
      rw [e, LinearMap.det_conj, Complex.det_conjLIE]
      norm_num)
  refine ⟨L.trans Complex.conjCLE, fun t => (congrArg _ (hL t)).trans (Complex.conj_ofReal t), ?_⟩
  have e : F ∘ (L.trans Complex.conjCLE) = (F ∘ L) ∘ ρ := by
    funext x
    simp [ρ]
  rw [e]
  refine Orientation.Preserves.comp (fun x => ?_) hρ
    (fun x => (hFL x).mdifferentiableAt (by simp))
    (ρ.toDiffeomorph.contMDiff.mdifferentiable (by simp))
  have hx := h x (mem_univ x)
  rwa [← Orientation.preservesAt_neg_neg_iff,
    show - -o = o from Orientation.ext fun y => neg_neg (o.toFun y)] at hx

/-- **Planes round the intervals.**  The intervals of the banded points lie in disjoint embedded
positive planes, in which they are the segment `[-1, 1]` of the first axis with its parameter. -/
theorem exists_intervalCharts {S : BordismB.ExtendedSurface} (P : WRT.BandedPoints S) :
    ∃ E : Fin P.count → EuclideanSpace ℝ (Fin 2) → S.surface.carrier,
      (∀ i, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (E i)) ∧ (∀ i, Injective (E i)) ∧
      (Pairwise fun i j => Disjoint (range (E i)) (range (E j))) ∧
      (∀ i, (Orientation.euclidean 2).Preserves S.surface.orientation (E i)) ∧
      ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, E i !₂[t, 0] = P.interval i t := by
  obtain ⟨Θ, hΘ, h0, hadd, -, harc⟩ := exists_shrinkFlow P.contMDiffOn_interval
    P.mfderivWithin_interval_ne_zero P.interval_injective
  obtain ⟨σ, hσ, hσi, hσb', hσt⟩ := exists_squeeze one_pos
  have hσb : ∀ z, ‖σ z‖ < 3 := fun z => (Complex.norm_le_abs_re_add_abs_im _).trans_lt (by
    linarith [(hσb' z).1, (hσb' z).2])
  -- straight charts at the centres
  have hreg : ∀ i, Skein.RogerYang.IsRegularArc (P.interval i) (-1) 1 := fun i =>
    ⟨by norm_num, P.contMDiffOn_interval i, fun t ht h =>
      P.mfderivWithin_interval_ne_zero i t ht (ContinuousLinearMap.ext_ring h),
      fun s hs t ht h => (P.interval_injective i i s hs t ht h).2⟩
  choose r X hr hr1 hX hXs hXs' hXt using fun i => (hreg i).exists_boxChart
  -- disjoint neighbourhoods of the centres
  obtain ⟨O, hO, hdisj⟩ := (finite_range fun i => P.interval i 0).t2_separation
  have hsmall : ∀ i, ∀ᶠ T in atTop, ∀ z : ℂ, ‖z‖ < 3 →
      Real.exp (-T) • z ∈ (X i).source ∧ X i (Real.exp (-T) • z) ∈ O (P.interval i 0) := by
    intro i
    have hsrc : (0 : ℂ) ∈ (X i).source := by
      rw [hX i]
      simpa using hr i
    have hX0 : X i 0 = P.interval i 0 := by simpa using hXt i 0 (by simpa using hr i)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem ((X i).open_source.mem_nhds hsrc)
      (((X i).continuousAt hsrc).preimage_mem_nhds (by
        rw [hX0]; exact (hO _).2.mem_nhds (hO _).1)))
    have hlim : Tendsto (fun T : ℝ => Real.exp (-T) * 3) atTop (𝓝 (0 * 3)) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.mul_const 3
    rw [zero_mul] at hlim
    filter_upwards [hlim.eventually_lt_const hδ] with T hT z hz
    refine hball ?_
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hz.le (Real.exp_pos _).le) hT
  obtain ⟨T, hT, hT0⟩ := ((eventually_all.2 hsmall).and (eventually_ge_atTop 0)).exists
  let F : Fin P.count → ℂ → S.surface.carrier := fun i z => Θ (-T) (X i (Real.exp (-T) • σ z))
  have hleft : ∀ x, Θ T (Θ (-T) x) = x := fun x => by rw [← hadd, add_neg_cancel, h0]
  have hright : ∀ x, Θ (-T) (Θ T x) = x := fun x => by rw [← hadd, neg_add_cancel, h0]
  let D : S.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ S.surface.carrier :=
    { toFun := Θ (-T)
      invFun := Θ T
      left_inv := hleft
      right_inv := hright
      contMDiff_toFun := hΘ.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := hΘ.comp (contMDiff_const.prodMk contMDiff_id) }
  let c : ℂ ≃L[ℝ] ℂ :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 (Real.exp (-T)) (Real.exp_pos _).ne')
  have hF : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ (F i) := by
    intro i z
    have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (c ∘ σ) z :=
      (hσ z).comp _ _ (c.toDiffeomorph.isLocalDiffeomorph (σ z))
    have h2 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (X i) ((c ∘ σ) z) :=
      ⟨{ toPartialEquiv := (X i).toPartialEquiv
         open_source := (X i).open_source
         open_target := (X i).open_target
         contMDiffOn_toFun := hXs i
         contMDiffOn_invFun := hXs' i }, (hT i _ (hσb z)).1, fun _ _ => rfl⟩
    exact (h1.comp _ _ h2).comp _ _ (D.isLocalDiffeomorph _)
  have hFi : ∀ i, Injective (F i) := fun i z w h => hσi (c.injective
    ((X i).injOn (hT i _ (hσb z)).1 (hT i _ (hσb w)).1 (D.injective h)))
  have hFd : Pairwise fun i j => Disjoint (range (F i)) (range (F j)) := by
    intro i j hij
    rw [disjoint_left]
    rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    have hne : P.interval i 0 ≠ P.interval j 0 := fun h =>
      hij (P.interval_injective i j 0 (by norm_num) 0 (by norm_num) h).1
    refine disjoint_left.1 (hdisj (mem_range_self i) (mem_range_self j) hne)
      (hT i _ (hσb z)).2 ?_
    rw [← D.injective hw]
    exact (hT j _ (hσb w)).2
  have hFt : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, F i t = P.interval i t := by
    intro i t ht
    have he : Real.exp (-T) • σ t = ((Real.exp (-T) * t : ℝ) : ℂ) := by
      rw [hσt t ht, Complex.real_smul, Complex.ofReal_mul]
    have hsrc := (hT i _ (hσb t)).1
    rw [he, hX i] at hsrc
    show Θ (-T) (X i (Real.exp (-T) • σ t)) = _
    rw [he, hXt i (Real.exp (-T) * t) hsrc.1, ← harc i T hT0 t ht, hright]
  choose L hL hLo using fun i => exists_preserves_comp S.surface.orientation (hF i)
  refine ⟨fun i => F i ∘ L i, fun i x => ((L i).toDiffeomorph.isLocalDiffeomorph x).comp _ _
    (hF i (L i x)), fun i => (hFi i).comp (L i).injective, fun i j hij =>
      (hFd hij).mono (range_comp_subset_range _ _) (range_comp_subset_range _ _), hLo,
    fun i t ht => ?_⟩
  show F i (L i _) = _
  rw [hL, hFt i t ht]

end FurtherNotions.PointAction
