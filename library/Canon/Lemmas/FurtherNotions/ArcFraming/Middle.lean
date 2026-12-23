/-
A band along an arc of a three-manifold that is given near the two ends.
-/
import Canon.Lemmas.Skein.CoreFraming
import Canon.Skein.BoundaryTangle
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Bands along an arc with given ends

A smooth map of the rectangle `[0, 1] × [-1, 1]` into a three-manifold, whose middle line is an
immersed arc, can be changed away from the two ends and off the middle line so that it is an
immersion at every inner point of this line, provided that it is one near the ends.  The change is
made in finitely many steps, as for closed curves in `Skein.CoreFraming`: in a chart that contains
the arc over a short interval, a generic vector times a weight is added, and the weight vanishes
on the middle line and off a small box about the interval.

## Main definitions and results

* `FurtherNotions.ArcFraming.bend`: one step of the construction.
* `FurtherNotions.ArcFraming.exists_bend`: what a step gains.
* `FurtherNotions.ArcFraming.exists_immersed_along_arc`: the band along the arc.
-/

open Set Filter Topology Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.ArcFraming

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {x : ℝ}

/-! ### One step -/

/-- The weight of a step: a bump function of the first coordinate times one of the second, times
the second coordinate. -/
def weight (f : ContDiffBump x) (k : ContDiffBump (0 : ℝ)) (q : ℝ × ℝ) : ℝ :=
  f q.1 * k q.2 * q.2

/-- The box outside which the weight of a step vanishes. -/
def box (f : ContDiffBump x) (k : ContDiffBump (0 : ℝ)) : Set (ℝ × ℝ) :=
  Metric.closedBall x f.rOut ×ˢ Metric.closedBall 0 k.rOut

/-- One step of the construction: where the values of the map `a` of the plane lie in the domain
of the chart `e`, the weight times the vector `v` is added in the chart. -/
def bend (e : OpenPartialHomeomorph W V) (a : ℝ × ℝ → W) (v : V) (f : ContDiffBump x)
    (k : ContDiffBump (0 : ℝ)) (q : ℝ × ℝ) : W :=
  open Classical in if a q ∈ e.source then e.symm (e (a q) + weight f k q • v) else a q

variable {e : OpenPartialHomeomorph W V} {a : ℝ × ℝ → W} {v : V} {f : ContDiffBump x}
  {k : ContDiffBump (0 : ℝ)} {q : ℝ × ℝ}

/-- The weight of a step is smooth. -/
theorem contDiff_weight (f : ContDiffBump x) (k : ContDiffBump (0 : ℝ)) :
    ContDiff ℝ ∞ (weight f k) :=
  ((f.contDiff.comp contDiff_fst).mul (k.contDiff.comp contDiff_snd)).mul contDiff_snd

/-- The weight of a step vanishes outside its box. -/
theorem weight_eq_zero (hq : q ∉ box f k) : weight f k q = 0 := by
  unfold weight
  by_cases h : q.1 ∈ Metric.closedBall x f.rOut
  · have h2 : q.2 ∉ Metric.closedBall (0 : ℝ) k.rOut := fun h2 => hq ⟨h, h2⟩
    rw [Metric.mem_closedBall, not_le] at h2
    rw [k.zero_of_le_dist h2.le, mul_zero, zero_mul]
  · rw [Metric.mem_closedBall, not_le] at h
    rw [f.zero_of_le_dist h.le, zero_mul, zero_mul]

/-- A step changes nothing where the weight vanishes. -/
theorem bend_of_weight_eq_zero (h : weight f k q = 0) : bend e a v f k q = a q := by
  unfold bend
  split_ifs with hq
  · rw [h, zero_smul, add_zero, e.left_inv hq]
  · rfl

/-- A step does not move the points of the axis. -/
theorem bend_axis (s : ℝ) : bend e a v f k (s, 0) = a (s, 0) :=
  bend_of_weight_eq_zero (mul_zero _)

/-- A step changes nothing near the points outside its box. -/
theorem bend_eventuallyEq (hq : q ∉ box f k) : bend e a v f k =ᶠ[𝓝 q] a := by
  have hC : IsClosed (box f k) := Metric.isClosed_closedBall.prod Metric.isClosed_closedBall
  filter_upwards [hC.isOpen_compl.mem_nhds hq] with q' hq'
  exact bend_of_weight_eq_zero (weight_eq_zero hq')

/-- Near a point that the continuous map `a` sends into the domain of the chart, a step adds the
weight times the vector in the chart. -/
theorem bend_eventuallyEq_symm (ha : ContinuousAt a q) (hq : a q ∈ e.source) :
    bend e a v f k =ᶠ[𝓝 q] fun q => e.symm (e (a q) + weight f k q • v) := by
  filter_upwards [ha.preimage_mem_nhds (e.open_source.mem_nhds hq)] with q' hq'
  exact if_pos hq'

/-- A step keeps the smoothness on a set that contains its box in the interior, if the values on
the box lie in the domain of the chart. -/
theorem contMDiffOn_bend (he : ContMDiffOn I 𝓘(ℝ, V) ∞ e e.source)
    (hes : ContMDiff 𝓘(ℝ, V) I ∞ e.symm) {S : Set (ℝ × ℝ)} (hS : box f k ⊆ interior S)
    (ha : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ a S) (hbox : ∀ q ∈ box f k, a q ∈ e.source) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (bend e a v f k) S := by
  intro q hq
  by_cases h : q ∈ box f k
  · have haq : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ a q :=
      ha.contMDiffAt (mem_interior_iff_mem_nhds.1 (hS h))
    have hκ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, V) ∞ (fun q => e (a q)) q :=
      (he.contMDiffAt (e.open_source.mem_nhds (hbox q h))).comp q haq
    have hw : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, V) ∞ (fun q : ℝ × ℝ => weight f k q • v) q :=
      ((contDiff_weight f k).smul contDiff_const).contMDiff.contMDiffAt
    exact ((hes.contMDiffAt.comp q (hκ.add hw)).congr_of_eventuallyEq
      (bend_eventuallyEq_symm haq.continuousAt (hbox q h))).contMDiffWithinAt
  · exact (ha q hq).congr_of_eventuallyEq (mem_nhdsWithin_of_mem_nhds (bend_eventuallyEq h))
      (bend_eventuallyEq h).eq_of_nhds

/-- The derivative of a step, read in the chart, at a point of the axis that `a` sends into the
domain of the chart: the second basis vector gets an additional multiple of `v`. -/
theorem fderiv_chart_comp_bend (he : ContMDiffOn I 𝓘(ℝ, V) ∞ e e.source) (het : e.target = univ)
    {s : ℝ} (ha : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ a (s, 0)) (hs : a (s, 0) ∈ e.source) :
    fderiv ℝ (e ∘ bend e a v f k) (s, 0) =
      fderiv ℝ (e ∘ a) (s, 0) + (f s • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v := by
  have hd : DifferentiableAt ℝ (e ∘ a) (s, 0) :=
    (CoreFraming.contDiffAt_chart_comp he ha hs).differentiableAt (by simp)
  have hw : HasFDerivAt (weight f k) (f s • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, 0) := by
    have hf : ContDiff ℝ 1 fun q : ℝ × ℝ => f q.1 * k q.2 :=
      (f.contDiff.comp contDiff_fst).mul (k.contDiff.comp contDiff_snd)
    have hk : k 0 = 1 := k.one_of_mem_closedBall (Metric.mem_closedBall_self k.rIn_pos.le)
    have h1 := (hf.differentiable one_ne_zero ((s, 0) : ℝ × ℝ)).hasFDerivAt.mul
      (hasFDerivAt_snd (𝕜 := ℝ) (p := ((s, 0) : ℝ × ℝ)))
    simp only [hk, mul_one, zero_smul, add_zero] at h1
    exact h1
  rw [← (hd.hasFDerivAt.add (hw.smul_const v)).fderiv]
  refine Filter.EventuallyEq.fderiv_eq ?_
  filter_upwards [bend_eventuallyEq_symm (v := v) (f := f) (k := k) ha.continuousAt hs] with q hq
  rw [Function.comp_apply, hq]
  exact e.right_inv (by rw [het]; exact mem_univ _)

/-- **One step of the construction.**  Let `a` be a smooth map of the rectangle that is the arc
`g` without stationary inner points on the middle line, and `e` a chart onto a vector space of
dimension at least three that contains the arc over the closed interval of radius `r` about `x`.
Then `a` can be changed over this interval so that its differential becomes injective at the points
of the middle line over the open interval, and stays so where it was. -/
theorem exists_bend [FiniteDimensional ℝ V] (hV : 2 < Module.finrank ℝ V)
    (he : ContMDiffOn I 𝓘(ℝ, V) ∞ e e.source) (hes : ContMDiff 𝓘(ℝ, V) I ∞ e.symm)
    (het : e.target = univ) {g : ℝ → W} (hg : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ g (Icc 0 1))
    (hreg : ∀ s ∈ Ioo (0 : ℝ) 1, mfderiv 𝓘(ℝ, ℝ) I g s ≠ 0)
    (ha : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ a bandRect) (h0 : ∀ s ∈ Icc (0 : ℝ) 1, a (s, 0) = g s)
    {r : ℝ} (hr : 0 < r) (hwin : Metric.closedBall x r ⊆ Ioo 0 1)
    (hge : ∀ s ∈ Metric.closedBall x r, g s ∈ e.source) :
    ∃ a' : ℝ × ℝ → W, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ a' bandRect ∧
      (∀ s ∈ Icc (0 : ℝ) 1, a' (s, 0) = g s) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I a (s, 0)) →
        Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I a' (s, 0))) ∧
      (∀ s ∈ Metric.ball x r, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I a' (s, 0))) ∧
      ∀ q : ℝ × ℝ, q.1 ∉ Metric.closedBall x r → a' q = a q := by
  -- a box over the interval that the map sends into the chart
  have hO : IsOpen (interior bandRect ∩ a ⁻¹' e.source) :=
    (ha.continuousOn.mono interior_subset).isOpen_inter_preimage isOpen_interior e.open_source
  have haxis : ∀ s ∈ Ioo (0 : ℝ) 1, ((s, 0) : ℝ × ℝ) ∈ interior bandRect := fun s hs => by
    rw [bandRect, interior_prod_eq, interior_Icc, interior_Icc]
    exact ⟨hs, by norm_num⟩
  have hmem : ∀ s ∈ Metric.closedBall x r, ((s, 0) : ℝ × ℝ) ∈ interior bandRect ∩ a ⁻¹' e.source :=
    fun s hs => ⟨haxis s (hwin hs), by
      rw [mem_preimage, h0 s (Ioo_subset_Icc_self (hwin hs))]
      exact hge s hs⟩
  obtain ⟨u, w, -, hw, hu, hw0, huw⟩ := generalized_tube_lemma (isCompact_closedBall x r)
    isCompact_singleton hO (t := {(0 : ℝ)}) (by
      rintro ⟨s, t⟩ ⟨hs, rfl⟩
      exact hmem s hs)
  obtain ⟨ρ, hρ, hρw⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hw.mem_nhds (hw0 (mem_singleton 0)))
  let f : ContDiffBump x := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let k : ContDiffBump (0 : ℝ) := ⟨ρ / 2, ρ, half_pos hρ, half_lt_self hρ⟩
  have hbox : box f k ⊆ interior bandRect ∩ a ⁻¹' e.source :=
    (prod_mono hu hρw).trans huw
  have hat : ∀ s ∈ Ioo (0 : ℝ) 1, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ a (s, 0) := fun s hs =>
    ha.contMDiffAt (mem_interior_iff_mem_nhds.1 (haxis s hs))
  -- the fields read in the chart
  have haxisd : ContDiff ℝ ∞ fun s : ℝ => ((s, 0) : ℝ × ℝ) := contDiff_id.prodMk contDiff_const
  have haO : ContDiffOn ℝ ∞ (e ∘ a) (interior bandRect ∩ a ⁻¹' e.source) := fun q hq =>
    (CoreFraming.contDiffAt_chart_comp he
      (ha.contMDiffAt (mem_interior_iff_mem_nhds.1 hq.1)) hq.2).contDiffWithinAt
  have hD : ContDiffOn ℝ 1 (fun s : ℝ => fderiv ℝ (e ∘ a) (s, 0)) (Metric.ball x r) :=
    (haO.fderiv_of_isOpen hO (m := 1) (by norm_cast)).comp
      (haxisd.of_le (by simp)).contDiffOn fun s hs => hmem s (Metric.ball_subset_closedBall hs)
  obtain ⟨v, hv⟩ := CoreFraming.exists_forall_add_smul_ne hV Metric.isOpen_ball
    (ν := fun s => fderiv ℝ (e ∘ a) (s, 0) (0, 1)) (T := fun s => fderiv ℝ (e ∘ a) (s, 0) (1, 0))
    (lam := f) (hD.clm_apply contDiffOn_const) (hD.clm_apply contDiffOn_const)
    f.contDiff.contDiffOn (fun s hs => (f.pos_of_mem_ball hs).ne')
  -- the velocity of the arc in the chart does not vanish
  have hT : ∀ s ∈ Metric.closedBall x r, fderiv ℝ (e ∘ a) (s, 0) (1, 0) ≠ 0 := by
    intro s hs h
    have hs' := hwin hs
    have h1 : HasFDerivAt (fun s : ℝ => (e ∘ a) (s, 0))
        ((fderiv ℝ (e ∘ a) (s, 0)).comp ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ))) s :=
      HasFDerivAt.comp (g := e ∘ a) (f := fun s : ℝ => ((s, 0) : ℝ × ℝ)) s
        ((CoreFraming.contDiffAt_chart_comp he (hat s hs') (hmem s hs).2).differentiableAt
          (by simp)).hasFDerivAt ((hasFDerivAt_id s).prodMk (hasFDerivAt_const (0 : ℝ) s))
    have h2 : (fun s : ℝ => (e ∘ a) (s, 0)) =ᶠ[𝓝 s] e ∘ g := by
      filter_upwards [Icc_mem_nhds hs'.1 hs'.2] with s' hs'
      rw [Function.comp_apply, Function.comp_apply, h0 s' hs']
    refine hreg s hs' (ContinuousLinearMap.ext_ring ?_)
    refine (CoreFraming.fderiv_chart_comp_eq_zero_iff he hes
      (hg.contMDiffAt (Icc_mem_nhds hs'.1 hs'.2)) (hge s hs)).1 ?_
    rw [← h2.fderiv_eq, h1.fderiv]
    exact h
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (bend e a v f k) bandRect :=
    contMDiffOn_bend he hes (hbox.trans inter_subset_left) ha fun q hq => (hbox hq).2
  have hinj : ∀ s ∈ Metric.closedBall x r,
      Function.Injective (fderiv ℝ (e ∘ bend e a v f k) (s, 0)) →
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (bend e a v f k) (s, 0)) := fun s hs =>
    (CoreFraming.injective_fderiv_chart_comp_iff he hes
      (hsm.contMDiffAt (mem_interior_iff_mem_nhds.1 (haxis s (hwin hs))))
      (by rw [bend_axis]; exact (hmem s hs).2)).1
  have hgain : ∀ s ∈ Metric.ball x r,
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (bend e a v f k) (s, 0)) := by
    intro s hs
    have hs' := Metric.ball_subset_closedBall hs
    refine hinj s hs' ((injective_iff_map_eq_zero _).2 ?_)
    rintro ⟨b, c⟩ hbc
    rw [fderiv_chart_comp_bend he het (hat s (hwin hs')) (hmem s hs').2] at hbc
    have hsplit : ((b, c) : ℝ × ℝ) = b • (1, 0) + c • (0, 1) := by ext <;> simp
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.coe_snd', smul_eq_mul] at hbc
    rw [hsplit, map_add, map_smul, map_smul] at hbc
    have hc : c = 0 := by
      by_contra hc
      refine hv s hs (-(b / c)) (smul_right_injective V hc ?_)
      simp only
      rw [smul_smul, mul_neg, mul_div_cancel₀ b hc, smul_add, smul_smul, neg_smul,
        eq_neg_iff_add_eq_zero, ← hbc, mul_comm c]
      abel
    subst hc
    rw [zero_smul, add_zero, mul_zero, zero_smul, add_zero] at hbc
    rw [(smul_eq_zero.1 hbc).resolve_right (hT s hs')]
    rfl
  refine ⟨bend e a v f k, hsm, fun s hs => by rw [bend_axis, h0 s hs], fun s hs h => ?_, hgain,
    fun q hq => bend_of_weight_eq_zero (weight_eq_zero fun hq' => hq hq'.1)⟩
  by_cases hsB : s ∈ Metric.closedBall x r
  · by_cases hsb : s ∈ Metric.ball x r
    · exact hgain s hsb
    · refine hinj s hsB ?_
      rw [fderiv_chart_comp_bend he het (hat s hs) (hmem s hsB).2,
        f.zero_of_le_dist (not_lt.1 hsb), zero_smul, ContinuousLinearMap.zero_smulRight, add_zero]
      exact (CoreFraming.injective_fderiv_chart_comp_iff he hes (hat s hs) (hmem s hsB).2).2 h
  · rw [(bend_eventuallyEq (e := e) (a := a) (v := v) (k := k)
      (q := (s, 0)) fun hq => hsB hq.1).mfderiv_eq]
    exact h

/-! ### The band -/

/-- Around every inner parameter of an arc in the interior of a three-manifold there are a smooth
chart onto `ℝ³` with smooth inverse and a short interval over which the arc lies in the domain of
the chart. -/
theorem exists_window [IsManifold I ∞ W] (hE : Module.finrank ℝ E = 3) {g : ℝ → W} {s₀ : ℝ}
    (hg : ContinuousAt g s₀) (hint : I.IsInteriorPoint (g s₀)) {η : ℝ} (hη : 0 < η) :
    ∃ (e : OpenPartialHomeomorph W (EuclideanSpace ℝ (Fin 3))) (r : ℝ),
      ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ e e.source ∧
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ e.symm ∧ e.target = univ ∧ 0 < r ∧ r ≤ η ∧
      ∀ s ∈ Metric.closedBall s₀ r, g s ∈ e.source := by
  have hfin : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  obtain ⟨L⟩ : Nonempty (EuclideanSpace ℝ (Fin 3) ≃L[ℝ] E) :=
    FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (by
      rw [finrank_euclideanSpace_fin, hE])
  obtain ⟨e, hxe, -, -, het, he, hes, -⟩ :=
    Manifold.exists_openPartialHomeomorph_of_isInteriorPoint L hint univ_mem
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hg.preimage_mem_nhds (e.open_source.mem_nhds hxe))
  exact ⟨e, min r η, he, hes, het, lt_min hr hη, min_le_right _ _, fun s hs =>
    hball (Metric.closedBall_subset_closedBall (min_le_left _ _) hs)⟩

/-- **A band along an arc with given ends.**  Let `g` be a smooth arc in a three-manifold, whose
inner points are interior points and not stationary, and `a₀` a smooth map of the rectangle that is
`g` on the middle line and an immersion at its inner points near the two ends.  Then some smooth map
of the rectangle agrees with `a₀` near the two ends and on the middle line, and is an immersion at
all inner points of this line. -/
theorem exists_immersed_along_arc [IsManifold I ∞ W] (hE : Module.finrank ℝ E = 3) {g : ℝ → W}
    (hg : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ g (Icc 0 1))
    (hreg : ∀ s ∈ Ioo (0 : ℝ) 1, mfderiv 𝓘(ℝ, ℝ) I g s ≠ 0)
    (hint : ∀ s ∈ Ioo (0 : ℝ) 1, I.IsInteriorPoint (g s)) {a₀ : ℝ × ℝ → W}
    (ha₀ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ a₀ bandRect)
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, a₀ (s, 0) = g s) {η : ℝ} (hη : 0 < η)
    (himm : ∀ s ∈ Ioo (0 : ℝ) 1, s < η ∨ 1 - η < s →
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I a₀ (s, 0))) :
    ∃ a : ℝ × ℝ → W, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ a bandRect ∧
      (∀ s ∈ Icc (0 : ℝ) 1, a (s, 0) = g s) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I a (s, 0))) ∧
      ∃ δ > 0, ∀ q : ℝ × ℝ, q.1 < δ ∨ 1 - δ < q.1 → a q = a₀ q := by
  classical
  have hK : ∀ s ∈ Icc η (1 - η), s ∈ Ioo (0 : ℝ) 1 := fun s hs =>
    ⟨hη.trans_le hs.1, by linarith [hs.2]⟩
  choose e r he hes het hr hrη hwin using fun s : Icc η (1 - η) =>
    exists_window (I := I) hE (hg.contMDiffAt (Icc_mem_nhds (hK s s.2).1 (hK s s.2).2)).continuousAt
      (hint s (hK s s.2)) (half_pos hη)
  obtain ⟨t, ht⟩ := isCompact_Icc.elim_finite_subcover
    (fun s : Icc η (1 - η) => Metric.ball (s : ℝ) (r s)) (fun s => Metric.isOpen_ball) fun s hs =>
      mem_iUnion.2 ⟨⟨s, hs⟩, Metric.mem_ball_self (hr ⟨s, hs⟩)⟩
  have hsub : ∀ s : Icc η (1 - η), ∀ u ∈ Metric.closedBall (s : ℝ) (r s),
      η / 2 ≤ u ∧ u ≤ 1 - η / 2 := by
    intro s u hu
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hu
    constructor <;> linarith [hu.1, hu.2, hrη s, s.2.1, s.2.2]
  have key : ∀ t : Finset (Icc η (1 - η)), ∃ a : ℝ × ℝ → W,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ a bandRect ∧ (∀ s ∈ Icc (0 : ℝ) 1, a (s, 0) = g s) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I a₀ (s, 0)) →
        Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I a (s, 0))) ∧
      (∀ u ∈ t, ∀ s ∈ Metric.ball (u : ℝ) (r u),
        Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I a (s, 0))) ∧
      ∀ q : ℝ × ℝ, q.1 < η / 2 ∨ 1 - η / 2 < q.1 → a q = a₀ q := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      exact ⟨a₀, ha₀, h0, fun s _ h => h, fun u hu => absurd hu (Finset.notMem_empty u),
        fun q _ => rfl⟩
    | insert u t _ ih =>
      obtain ⟨a, ha, hag, hkeep, hinj, hend⟩ := ih
      obtain ⟨a', ha', hag', hkeep', hgain, hend'⟩ := exists_bend (V := EuclideanSpace ℝ (Fin 3))
        (by rw [finrank_euclideanSpace_fin]; norm_num) (he u) (hes u) (het u) hg hreg ha hag (hr u)
        (fun s hs => ⟨by linarith [(hsub u s hs).1], by linarith [(hsub u s hs).2]⟩) (hwin u)
      refine ⟨a', ha', hag', fun s hs h => hkeep' s hs (hkeep s hs h), fun w hw s hs => ?_,
        fun q hq => ?_⟩
      · rcases Finset.mem_insert.1 hw with rfl | h
        · exact hgain s hs
        · have hs' := hsub w s (Metric.ball_subset_closedBall hs)
          exact hkeep' s ⟨by linarith, by linarith⟩ (hinj w h s hs)
      · rw [hend' q fun h => ?_, hend q hq]
        rcases hq with hq | hq
        · exact absurd hq (not_lt.2 (hsub u _ h).1)
        · exact absurd hq (not_lt.2 (hsub u _ h).2)
  obtain ⟨a, ha, hag, hkeep, hinj, hend⟩ := key t
  refine ⟨a, ha, hag, fun s hs => ?_, η / 2, half_pos hη, hend⟩
  by_cases h : s ∈ Icc η (1 - η)
  · obtain ⟨u, hu, hsu⟩ := mem_iUnion₂.1 (ht h)
    exact hinj u hu s hsu
  · refine hkeep s hs (himm s hs ?_)
    rw [mem_Icc, not_and_or, not_le, not_le] at h
    exact h

end FurtherNotions.ArcFraming
