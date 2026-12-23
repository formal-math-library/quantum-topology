/-
An arc of a surface, laid into the zero section of an `I`-bundle, leaves the boundary inwards.
-/
import Canon.Lemmas.Manifold.HalfSpaceLocalInverse
import Canon.Lemmas.Manifold.IntervalBundle
import Canon.Lemmas.Manifold.PointsInto
import Canon.Lemmas.FurtherNotions.TransverseEnds.Push
import Canon.Manifold.IBundle

/-!
# Arcs in the zero section leave the boundary strictly inwards

Let `p : W → F` be a smooth `I`-bundle over a surface with zero section `s`.  An arc of `F` which is
transverse to the boundary at an end, laid into `W` by `s`, leaves the boundary of `W` strictly
inwards there: every function that supports `W` at the end grows along the arc with positive speed.

## Main results

* `FurtherNotions.ArcFraming.isSupportFunction_comp_section`: a function that supports `W` at a point of
  the zero section supports `F` when it is restricted to the section.
* `FurtherNotions.ArcFraming.apply_pos`: a function that supports a manifold with boundary grows in
  the directions that point into the manifold.
* `FurtherNotions.ArcFraming.derivWithin_section_pos`: the arc leaves the boundary strictly inwards.
-/

open Set Filter Topology
open scoped Manifold ContDiff

namespace FurtherNotions.ArcFraming

open TransverseEnds

section Section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F]
  {p : W → F} {s : F → W}

/-- A function that supports the total space of an `I`-bundle at a point of the zero section
supports the base when it is restricted to the section: it has a minimum along the fibre, so its
differential does not see the direction of the fibre. -/
theorem isSupportFunction_comp_section (hps : Manifold.IsIBundleWithZeroSection I J p s) {y : F}
    {f : W → ℝ} (hf : IsSupportFunction I univ (s y) f) :
    IsSupportFunction J univ y (f ∘ s) := by
  obtain ⟨T, hy, hT, hTs, hs⟩ := hps y
  have hsec := T.contMDiffOn_section_of_level hTs unitInterval.half (s := s) fun z hz =>
    ⟨(hs z hz).1, Subtype.ext (hs z hz).2⟩
  have hsy : ContMDiffAt J I ∞ s y := hsec.contMDiffAt (T.open_baseSet.mem_nhds hy)
  have hn := hf.nonneg
  rw [nhdsWithin_univ] at hn
  refine ⟨hf.contMDiffAt.comp y hsy, hf.apply_eq, ?_, fun h0 => hf.mfderiv_ne ?_⟩
  · rw [nhdsWithin_univ]
    exact hsy.continuousAt.eventually hn
  -- the function in the local trivialisation
  have hT1 : ∀ a ∈ T.baseSet, s a ∈ T.source ∧ T (s a) = (a, unitInterval.half) := fun a ha => by
    have h1 : s a ∈ T.source := T.mem_source.2 (by rwa [(hs a ha).1])
    exact ⟨h1, Prod.ext (by rw [T.coe_fst h1, (hs a ha).1]) (Subtype.ext (hs a ha).2)⟩
  have hΦs : ∀ a ∈ T.baseSet, T.toOpenPartialHomeomorph.symm (a, unitInterval.half) = s a :=
    fun a ha => by
      rw [← (hT1 a ha).2]
      exact T.toOpenPartialHomeomorph.left_inv (hT1 a ha).1
  have hΦ : ContMDiffAt (J.prod (𝓡∂ 1)) I ∞ T.toOpenPartialHomeomorph.symm
      (y, unitInterval.half) :=
    hTs.contMDiffAt (T.open_target.mem_nhds ((hT1 y hy).2 ▸ T.map_source (hT1 y hy).1))
  have hg : MDifferentiableAt (J.prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) (f ∘ T.toOpenPartialHomeomorph.symm)
      (y, unitInterval.half) :=
    (ContMDiffAt.comp (y, unitInterval.half) (by rw [hΦs y hy]; exact hf.contMDiffAt)
      hΦ).mdifferentiableAt (by simp)
  have hg1 : mfderiv J 𝓘(ℝ, ℝ)
      (fun a => (f ∘ T.toOpenPartialHomeomorph.symm) (a, unitInterval.half)) y = 0 := by
    have h1 : (fun a => (f ∘ T.toOpenPartialHomeomorph.symm) (a, unitInterval.half)) =ᶠ[𝓝 y]
        f ∘ s := by
      filter_upwards [T.open_baseSet.mem_nhds hy] with a ha
      exact congrArg f (hΦs a ha)
    exact h1.mfderiv_eq.trans h0
  have hg2 : mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ)
      (fun t => (f ∘ T.toOpenPartialHomeomorph.symm) (y, t)) unitInterval.half = 0 := by
    refine Manifold.HalfSpace.mfderiv_eq_zero_of_isLocalExtr
      (Icc_isInteriorPoint_interior (by norm_num [unitInterval.half]))
      (hg.comp _ (mdifferentiableAt_const.prodMk mdifferentiableAt_id)) (Or.inl ?_)
    have h1 : Tendsto (fun t => T.toOpenPartialHomeomorph.symm (y, t)) (𝓝 unitInterval.half)
        (𝓝 (s y)) := by
      have h2 : ContinuousAt (fun t => T.toOpenPartialHomeomorph.symm (y, t)) unitInterval.half :=
        hΦ.continuousAt.comp (f := fun t => (y, t)) (by fun_prop)
      rwa [ContinuousAt, hΦs y hy] at h2
    filter_upwards [h1.eventually hn] with t ht
    rw [Function.comp_apply, Function.comp_apply, hΦs y hy, hf.apply_eq]
    exact ht
  have hg0 : mfderiv (J.prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) (f ∘ T.toOpenPartialHomeomorph.symm)
      (y, unitInterval.half) = 0 := by
    ext v
    rw [mfderiv_prod_eq_add_apply hg, hg1, hg2]
    exact add_zero _
  have h1 : HasMFDerivAt (J.prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) (f ∘ T.toOpenPartialHomeomorph.symm) (T (s y))
      (0 : E' × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) := by
    rw [(hT1 y hy).2]
    exact hg0 ▸ hg.hasMFDerivAt
  have h2 := h1.comp (s y) ((hT.contMDiffAt (T.open_source.mem_nhds (hT1 y hy).1)).mdifferentiableAt
    (by simp)).hasMFDerivAt
  refine (h2.congr_of_eventuallyEq ?_).mfderiv.trans (ContinuousLinearMap.zero_comp _)
  filter_upwards [T.open_source.mem_nhds (hT1 y hy).1] with x hx
  exact (congrArg f (T.toOpenPartialHomeomorph.left_inv hx)).symm

end Section

/-- A function that supports a manifold with boundary at a point grows in the directions that point
into the manifold. -/
theorem apply_pos {m : ℕ} [NeZero m] {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace m) F] {y : F} {f : F → ℝ}
    (hf : IsSupportFunction (𝓡∂ m) univ y f) {D : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ}
    (hD : HasMFDerivAt (𝓡∂ m) 𝓘(ℝ, ℝ) f y D) {v : EuclideanSpace ℝ (Fin m)} (hv : 0 < v 0) :
    0 < D v := by
  have hz : extChartAt (𝓡∂ m) y y ∈ range (𝓡∂ m) := mem_range_self _
  have hn := hf.nonneg
  rw [nhdsWithin_univ] at hn
  have h1 := apply_sub_pos_of_mem_interior (𝓡∂ m).convex_range hz
    (c := extChartAt (𝓡∂ m) y y + v) ?_ hD.2 ?_ ?_ fun h0 => hf.mfderiv_ne (hD.mfderiv.trans h0)
  · rwa [add_sub_cancel_left] at h1
  · rw [range_modelWithCornersEuclideanHalfSpace] at hz
    rw [interior_range_modelWithCornersEuclideanHalfSpace]
    exact add_pos_of_nonneg_of_pos hz hv
  · exact (congrArg f (extChartAt_to_inv y)).trans hf.apply_eq
  · have h2 := continuousAt_extChartAt_symm (I := 𝓡∂ m) y
    rw [ContinuousAt, extChartAt_to_inv] at h2
    exact (h2.mono_left nhdsWithin_le_nhds).eventually hn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
  {p : W → F} {s : F → W}

/-- **An arc in the zero section leaves the boundary strictly inwards** at an end where it is
transverse to the boundary of the surface. -/
theorem derivWithin_section_pos (hps : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s) {γ : ℝ → F}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ (Icc 0 1)) {e : ℝ} (he : e = 0 ∨ e = 1)
    (hb : γ e ∈ (𝓡∂ 2).boundary F)
    (htr : mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (Icc 0 1) e (1 : ℝ) ∉
      Manifold.boundaryTangentSpace (𝓡∂ 2) (γ e)) {f : W → ℝ}
    (hf : IsSupportFunction I univ (s (γ e)) f) :
    0 < derivWithin (fun u => f (s (γ (e + (1 - 2 * e) * u)))) (Icc 0 1) 0 := by
  have hf' := isSupportFunction_comp_section hps hf
  have he1 : e ∈ Icc (0 : ℝ) 1 := by rcases he with rfl | rfl <;> simp
  have he2 : e + (1 - 2 * e) * 0 = e := by rw [mul_zero, add_zero]
  have ha : MapsTo (fun u => e + (1 - 2 * e) * u) (Icc 0 1) (Icc 0 1) := fun u hu => by
    rcases he with rfl | rfl
    · simpa using hu
    · exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have had : HasDerivWithinAt (fun u => e + (1 - 2 * e) * u) (1 - 2 * e) (Icc 0 1) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (1 - 2 * e)).const_add e).hasDerivWithinAt
  let G : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (Icc 0 1) e
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) (f ∘ s) (γ e)
  have hD : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℝ) (f ∘ s) (γ e) D :=
    (hf'.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
  have hG : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) γ (Icc 0 1) e G :=
    ((hγ e he1).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  have h1 : HasFDerivWithinAt ((f ∘ s) ∘ γ) (D.comp G) (Icc 0 1) e :=
    (hD.comp_hasMFDerivWithinAt e hG).hasFDerivWithinAt
  have hd : derivWithin (fun u => f (s (γ (e + (1 - 2 * e) * u)))) (Icc 0 1) 0 =
      D ((1 - 2 * e) • G 1) := by
    rw [← he2] at h1
    refine ((h1.comp_hasDerivWithinAt (0 : ℝ) had ha).derivWithin
      (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.2 zero_le_one))).trans ?_
    rw [ContinuousLinearMap.comp_apply, ← map_smul, smul_eq_mul, mul_one]
  have hnn : 0 ≤ D ((1 - 2 * e) • G 1) := hd ▸ hf'.derivWithin_nonneg
    (c := fun u => γ (e + (1 - 2 * e) * u)) (hγ.continuousOn.comp (by fun_prop) ha 0
      (left_mem_Icc.2 zero_le_one)) (congrArg γ he2) fun _ _ => mem_univ _
  have hv : ((1 - 2 * e) • G 1) 0 ≠ 0 := mul_ne_zero (by rcases he with rfl | rfl <;> norm_num)
    fun h0 => htr ((Manifold.mem_boundaryTangentSpace_iff hb (G 1)).2 h0)
  rw [hd]
  refine (lt_or_gt_of_ne hv).elim (fun h => absurd hnn (not_le.2 ?_)) (apply_pos hf' hD)
  have h2 := apply_pos hf' hD (v := -((1 - 2 * e) • G 1)) (neg_pos.2 h)
  rwa [map_neg, neg_pos] at h2

end FurtherNotions.ArcFraming
