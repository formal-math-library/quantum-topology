/-
Means over a layer of loops as combinations of means over discs.
-/
import Canon.Lemmas.InstantonFloer.Closed.HolonomyVariation
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.BoxDensity
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.LayerTerm
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.Transversal

/-!
# Means over a layer and over discs

A function which is constant along the loops of a layer has a mean over the layer, with the weight
of the loops.  With a partition of unity this mean is a combination of means over discs across the
loops, which does not depend on the function.

## Main definitions

* `FurtherProofs.PropertyP.LoopLayer.IsDisc L p`: discs across the loops.
* `FurtherProofs.PropertyP.IsDiscDensity μ`: their densities.

## Main results

* `FurtherProofs.PropertyP.LoopLayer.integral_weight_mul_mem`: the mean over the layer.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory InstantonFloer.Closed

noncomputable section

namespace FurtherProofs.PropertyP

/-- A smooth density without a sign on the open unit disc, with total mass one. -/
structure IsDiscDensity (μ : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ μ
  nonneg (y : EuclideanSpace ℝ (Fin 2)) : 0 ≤ μ y
  exists_eq_zero : ∃ r < 1, ∀ y, r ≤ ‖y‖ → μ y = 0
  integral_eq_one : ∫ y, μ y = 1

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]}

namespace LoopLayer

/-- The plane `p` lies across the loops of the layer: its points and the time are coordinates. -/
structure IsDisc {e : Fin 3 → (x : N) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} (L : LoopLayer he q)
    (p : EuclideanSpace ℝ (Fin 2) → N) : Prop where
  mem_region (y : EuclideanSpace ℝ (Fin 2)) : p y ∈ L.region
  isLocalDiffeomorph : IsLocalDiffeomorph 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞
    fun t : ℝ × EuclideanSpace ℝ (Fin 2) => L.flow ((2 * Real.pi)⁻¹ * t.1) (p t.2)

/-- The velocity of the loops. -/
theorem mfderiv_flow_mul {e : Fin 3 → (x : N) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} (L : LoopLayer he q) {x : N}
    (hx : x ∈ L.region) (c τ : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => L.flow (c * s) x) τ (1 : ℝ) =
      (c * L.speed) • e L.direction (L.flow (c * τ) x) := by
  set y := L.flow (c * τ) x
  have hy : y ∈ L.region := L.flow_mem _ hx
  have h0 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun s => L.flow s y) 0 :=
    ((L.contMDiffAt_flow 0 hy).comp (0 : ℝ) (f := fun s : ℝ => (s, y))
      (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp)
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun s => L.flow (c * s) y) (τ - τ) := by
    refine MDifferentiableAt.comp (τ - τ) (g := fun s => L.flow s y) (f := fun s => c * s) ?_
      (differentiableAt_id.const_mul c).mdifferentiableAt
    rwa [sub_self, mul_zero]
  have h2 : (fun s => L.flow (c * s) x) = (fun s => L.flow (c * s) y) ∘ fun s => s - τ :=
    funext fun s => by
      show _ = L.flow (c * (s - τ)) (L.flow (c * τ) x)
      rw [← L.flow_add _ _ hx, ← mul_add, sub_add_cancel]
  have h3 := (HasMFDerivAt.comp τ (f := fun s : ℝ => s - τ) h1.hasMFDerivAt
    ((hasFDerivAt_id τ).sub_const τ).hasMFDerivAt).mfderiv
  rw [h2]
  refine (congrArg (fun T : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => T (1 : ℝ)) h3).trans ?_
  refine (congrArg (fun t : ℝ => (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => L.flow (c * s) y) t :
    ℝ → EuclideanSpace ℝ (Fin 3)) (1 : ℝ)) (sub_self τ)).trans ((mfderiv_comp_mul h0 c).trans ?_)
  exact (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => c • v) (L.mfderiv_time hy)).trans
    (smul_smul _ _ _)

/-- The real part of the holonomy is continuous. -/
theorem continuousOn_re_holonomy {e : Fin 3 → (x : N) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {L : LoopLayer he q}
    {A : Fin 3 → N → ℍ[ℝ]} (hA : IsConnection (𝓡 3) q A) :
    ContinuousOn (fun x => (L.holonomy A x).re) L.region := fun x hx => by
  have h := (contMDiffAt_holonomy hA.path (z := (0, x)) hx).continuousAt.comp
    (Continuous.prodMk_right (0 : ℝ)).continuousAt
  exact (realPart.continuous.continuousAt.comp h).continuousWithinAt

variable {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o} {L : LoopLayer f.isFrame q}
  {p : EuclideanSpace ℝ (Fin 2) → N} {X : Type*} {S : Submodule ℝ (X → ℝ)} {F : X → N → ℝ} {x : N}

theorem IsDisc.continuous (hp : L.IsDisc p) : Continuous p := by
  refine (hp.isLocalDiffeomorph.contMDiff.continuous.comp (Continuous.prodMk_right (0 : ℝ))).congr
    fun y => ?_
  show L.flow (_ * 0) (p y) = _
  rw [mul_zero, L.flow_zero (hp.mem_region y)]

variable (hF : ∀ a, ContinuousOn (F a) L.region)
  (hS : ∀ p μ, L.IsDisc p → IsDiscDensity μ → (fun a => ∫ y, F a (p y) * μ y) ∈ S)
include hF hS

/-- Means over a disc with a density of any sign. -/
theorem IsDisc.integral_mul_mem (hp : L.IsDisc p) {μ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hμ : ContDiff ℝ ∞ μ) (hr : ∀ y, 1 / 2 ≤ ‖y‖ → μ y = 0) :
    (fun a => ∫ y, F a (p y) * μ y) ∈ S := by
  have hcs : ∀ {μ : EuclideanSpace ℝ (Fin 2) → ℝ} {r : ℝ}, (∀ y, r ≤ ‖y‖ → μ y = 0) →
      HasCompactSupport μ := fun {μ r} h => .intro (isCompact_closedBall 0 r) fun y hy =>
    h y (not_le.1 fun h1 => hy (mem_closedBall_zero_iff.2 h1)).le
  -- densities without a sign
  have h1 : ∀ μ : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ ∞ μ → (∀ y, 0 ≤ μ y) →
      (∀ y, 3 / 4 ≤ ‖y‖ → μ y = 0) → (fun a => ∫ y, F a (p y) * μ y) ∈ S := by
    intro μ hμ h0 hr
    rcases (integral_nonneg (μ := volume) (f := μ) h0).eq_or_lt with h | h
    · have h2 : μ = 0 := funext fun y => by
        by_contra hy
        exact (hμ.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (hcs hr) h0 hy).ne h
      simp only [h2, Pi.zero_apply, mul_zero, integral_zero]
      exact Submodule.zero_mem _
    · set M := ∫ y, μ y
      have h2 := S.smul_mem M (hS p (fun y => M⁻¹ * μ y) hp ⟨contDiff_const.mul hμ,
        fun y => mul_nonneg (inv_nonneg.2 h.le) (h0 y),
        ⟨3 / 4, by norm_num, fun y hy => by rw [hr y hy, mul_zero]⟩,
        by rw [integral_const_mul, inv_mul_cancel₀ h.ne']⟩)
      convert h2 using 1
      funext a
      rw [Pi.smul_apply, smul_eq_mul, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun y => ?_)
      field_simp
  -- the difference of two of them
  obtain ⟨C, hC⟩ := hμ.continuous.bounded_above_of_compact_support (hcs hr)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  have hb : ∀ y, 3 / 4 ≤ ‖y‖ → b y = 0 := fun y hy => b.zero_of_le_dist (by simpa using hy)
  have hr' : ∀ y, 3 / 4 ≤ ‖y‖ → μ y = 0 := fun y hy => hr y (le_trans (by norm_num) hy)
  have h2 := h1 (fun y => μ y + C * b y) (hμ.add (contDiff_const.mul b.contDiff)) (fun y => by
    rcases le_total ‖y‖ (1 / 2) with hy | hy
    · rw [b.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hy), mul_one]
      linarith [neg_abs_le (μ y), hC y, Real.norm_eq_abs (μ y)]
    · rw [hr y hy, zero_add]
      exact mul_nonneg hC0 b.nonneg) fun y hy => by rw [hr' y hy, hb y hy, mul_zero, add_zero]
  have h3 := h1 b b.contDiff (fun y => b.nonneg) hb
  have hi : ∀ a {g : EuclideanSpace ℝ (Fin 2) → ℝ}, Continuous g → HasCompactSupport g →
      Integrable fun y => F a (p y) * g y := fun a _ hg hg' =>
    (((hF a).comp_continuous hp.continuous hp.mem_region).mul
      hg).integrable_of_hasCompactSupport hg'.mul_left
  convert S.sub_mem h2 (S.smul_mem C h3) using 1
  funext a
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← integral_const_mul, ← integral_sub]
  · refine integral_congr_ae (.of_forall fun y => ?_)
    ring
  · exact hi a (hμ.continuous.add (continuous_const.mul b.continuous))
      (hcs (r := 3 / 4) fun y hy => by rw [hr' y hy, hb y hy, mul_zero, add_zero])
  · exact (hi a b.continuous (hcs hb)).const_mul C

variable (hF' : ∀ a s, ∀ x ∈ L.region, F a (L.flow s x) = F a x) (hs : L.speed ≠ 0)
  [CompactSpace N] [T2Space N] [MeasurableSpace N] [BorelSpace N]
include hF' hs

/-- Means near a point. -/
theorem exists_integral_mul_mem (hx : x ∈ L.region) :
    ∃ U : Set N, IsOpen U ∧ x ∈ U ∧ ∀ χ : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ → tsupport χ ⊆ U →
      (fun a => ∫ y, χ y * F a y ∂frameVolume f.toFun) ∈ S := by
  obtain ⟨p, -, hp, hp0, hφ⟩ := L.exists_transversal hs hx (inv_ne_zero Real.two_pi_pos.ne')
  have hpL : L.IsDisc p := ⟨hp, hφ⟩
  obtain ⟨U, hU, h1, h2⟩ := exists_box_density (f := f) hφ
  refine ⟨U, hU, ?_, fun χ hχ hχU => ?_⟩
  · rwa [Prod.fst_zero, Prod.snd_zero, mul_zero, hp0, L.flow_zero hx] at h1
  obtain ⟨ρ, hρ, hρc, hρ0, h3⟩ := h2 χ hχ hχU
  set μ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y => ∫ τ, ρ (τ, y)
  have hμ : ContDiff ℝ ∞ μ := PlaneIntegral.contDiff_integral (μ := volume)
    (F := fun z : EuclideanSpace ℝ (Fin 2) × ℝ => ρ (z.2, z.1))
    (hρ.comp (contDiff_snd.prodMk contDiff_fst)) (hρc.image continuous_fst) fun y τ hτ =>
      image_eq_zero_of_notMem_tsupport fun h => hτ ⟨_, h, rfl⟩
  convert hpL.integral_mul_mem hF hS hμ fun y hy => by simp only [μ, hρ0 (_, y) hy, integral_zero]
    using 1
  funext a
  rw [h3 (F a) ((hF a).mono (by
    rintro _ ⟨t, rfl⟩
    exact L.flow_mem _ (hp t.2)))]
  simp only [hF' a _ _ (hp _)]
  rw [Measure.volume_eq_prod, integral_prod_symm]
  · refine integral_congr_ae (.of_forall fun y => ?_)
    exact (integral_mul_const (F a (p y)) fun τ => ρ (τ, y)).trans (mul_comm _ _)
  · rw [← Measure.volume_eq_prod]
    exact (hρ.continuous.mul (((hF a).comp_continuous hpL.continuous hp).comp
      continuous_snd)).integrable_of_hasCompactSupport hρc.mul_right

/-- **The mean over the layer**, with the weight of the loops, is a combination of means over discs
across the loops. -/
theorem integral_weight_mul_mem : (fun a => ∫ y, L.weight y * F a y ∂frameVolume f.toFun) ∈ S := by
  have := isLocallyFiniteMeasure_frameVolume f.isFrame
  choose! U hU hxU hUm using fun x hx => exists_integral_mul_mem hF hS hF' hs (x := x) hx
  have hK : IsCompact (tsupport L.weight) := (isClosed_tsupport _).isCompact
  obtain ⟨t, ht, hKt⟩ := hK.elim_nhds_subcover U fun x hx =>
    (hU x (L.tsupport_weight_subset hx)).mem_nhds (hxU x (L.tsupport_weight_subset hx))
  obtain ⟨p, hp⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 3) hK.isClosed
    (fun x : t => U x) (fun x => hU x (L.tsupport_weight_subset (ht x x.2))) fun x hx => by
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hKt hx)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩
  convert S.sum_mem (t := Finset.univ) fun (i : t) _ => hUm i (L.tsupport_weight_subset (ht i i.2))
    (fun y => p i y * L.weight y) ((p i).contMDiff.mul L.contMDiff_weight)
      (tsupport_mul_subset_left.trans (hp i)) using 1
  funext a
  have hc : Continuous fun y => L.weight y * F a y := continuous_iff_continuousAt.2 fun y => by
    by_cases hy : y ∈ tsupport L.weight
    · exact L.contMDiff_weight.continuous.continuousAt.mul ((hF a).continuousAt
        (L.isOpen_region.mem_nhds (L.tsupport_weight_subset hy)))
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy] with z hz
      rw [hz, Pi.zero_apply, zero_mul]
  rw [Finset.sum_apply, ← integral_finsetSum _ fun i _ => ?_]
  · refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [mul_assoc, ← Finset.sum_mul]
    by_cases hy : y ∈ tsupport L.weight
    · have h := p.sum_eq_one hy
      rw [finsum_eq_sum_of_fintype] at h
      rw [h, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul, mul_zero]
  · simp only [mul_assoc]
    exact ((p i).contMDiff.continuous.mul hc).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

end LoopLayer

end FurtherProofs.PropertyP
