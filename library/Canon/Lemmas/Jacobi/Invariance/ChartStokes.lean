/-
The formula of Stokes on the compactified configurations.
-/
import Canon.Lemmas.Jacobi.Invariance.EdgeChart
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The formula of Stokes on the compactified configurations

The derivative in the parameter of a configuration space integral along an isotopy is minus the
sum over the walls of finitely many charts of the integrals of the form with the parameter in the
place of the coordinate that vanishes.

## Main definitions

* `Jacobi.Invariance.IsSectorWeight`
* `Jacobi.Invariance.Atlas`
* `Jacobi.Invariance.EdgeChart.wallTerm`

## Main results

* `Jacobi.Invariance.exists_atlas`
* `Jacobi.Invariance.hasDerivAt_setIntegral_density`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter MeasureTheory Metric
open scoped ContDiff Topology Classical Manifold

noncomputable section

namespace Jacobi.Invariance

open Convergence (Space Config configBasis)
open Compactification (BlowupSpace)

variable {Γ : CurveFamily} {u₀ : ℝ} {t s : ℕ} {V : Variation Γ u₀} {D : Diagram (Fin t) (Fin s)}
  {T : Finset (HalfEdge (Fin t) (Fin s))}

/-- A weight that depends on the parameters of the legs only through their places on the circle
and is constant on each part of the configurations. -/
structure IsSectorWeight (Γ : CurveFamily) (u₀ : ℝ) (t s : ℕ) (q : (Fin s → ℝ) → ℝ) : Prop where
  periodic : ∀ (θ : Fin s → ℝ) (k : Fin s → ℤ), q (fun l => θ l + k l * (2 * Real.pi)) = q θ
  locallyConstant : ∀ c : Config t s, Function.Injective (Diagram.knotPosition (Γ.curve u₀) c) →
    ∀ᶠ c' in 𝓝 c, q c'.1 = q c.1

theorem IsSectorWeight.exists_value {q : (Fin s → ℝ) → ℝ} (hq : IsSectorWeight Γ u₀ t s q)
    (K : CornerChart (HalfEdge (Fin t) (Fin s)) (compactified Γ u₀ t s)) :
    ∃ v, ∀ c ∈ chartConfigs K, q c.1 = v := by
  by_cases h : ∃ c₁, c₁ ∈ chartConfigs K
  · obtain ⟨c₁, hc₁⟩ := h
    refine ⟨q c₁.1, ?_⟩
    refine (chart_dichotomy K (fun c => q c.1 = q c₁.1) (fun c hc => ?_)
      (fun c hc c' hc' he => ?_)).resolve_right fun hn => hn c₁ hc₁ rfl
    · exact (hq.locallyConstant c hc.1).mono fun c' e => by rw [e]
    · have hb : blow Γ u₀ c = blow Γ u₀ c' := by
        rw [← K.e_g _ ⟨blow_mem hc.1, hc.2⟩, he, K.e_g _ ⟨blow_mem hc'.1, hc'.2⟩]
      obtain ⟨k, rfl⟩ := exists_shift_of_blow_eq hb
      rw [show (c + (((fun l => k l * (2 * Real.pi)) : Fin s → ℝ), (0 : Fin t → Space))).1 =
        fun l => c.1 l + k l * (2 * Real.pi) from rfl, hq.periodic]
  · exact ⟨0, fun c hc => absurd ⟨c, hc⟩ h⟩

/-- Finitely many edge charts with weights that add up to one. -/
structure Atlas (V : Variation Γ u₀) (D : Diagram (Fin t) (Fin s)) where
  /-- The names of the charts. -/
  ι : Type
  [fintype : Fintype ι]
  /-- The charts. -/
  chart : ι → EdgeChart V D
  /-- The weights. -/
  ρ : ι → BlowupSpace t s → ℝ
  smooth : ∀ i, ContDiff ℝ ∞ (ρ i)
  support : ∀ i, tsupport (ρ i) ⊆ (chart i).O
  sum_eq_one : ∀ z ∈ compactified Γ u₀ t s, ∑ i, ρ i z = 1

instance (𝔄 : Atlas V D) : Fintype 𝔄.ι := 𝔄.fintype

/-- Atlases exist. -/
theorem exists_atlas (V : Variation Γ u₀) (hD : D.IsLoopFree) : Nonempty (Atlas V D) := by
  have hC : IsCompact (compactified Γ u₀ t s) :=
    Compactification.isCompact_knotCompactification (Γ.periodic u₀)
  choose K hK using fun z : compactified Γ u₀ t s => exists_edgeChart V hD z.2
  obtain ⟨F, hF⟩ := hC.elim_finite_subcover (fun z => (K z).O) (fun z => (K z).isOpen_O)
    fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, hK ⟨z, hz⟩⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, BlowupSpace t s) hC.isClosed
    (fun i : {z // z ∈ F} => (K i.1).O) (fun i => (K i.1).isOpen_O) fun z hz => by
      obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (hF hz)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hzi⟩
  exact ⟨{
    ι := {z // z ∈ F}
    chart := fun i => K i.1
    ρ := fun i => ρ i
    smooth := fun i => contMDiff_iff_contDiff.1 (ρ i).contMDiff
    support := hρ
    sum_eq_one := fun z hz => by
      rw [← finsum_eq_sum_of_fintype]
      exact ρ.sum_eq_one hz }⟩

namespace EdgeChart

variable (K : EdgeChart V D) (hT : D.IsEdgeDirection T)

/-- The form with the parameter at a coordinate, integrated over the wall where it vanishes. -/
def wallTerm (P : BlowupSpace t s → ℝ) (j : HalfEdge (Fin t) (Fin s)) : ℝ :=
  ∫ y in orthant {i // i ≠ j} ∩ (fun y => insertAt j 0 y) ⁻¹' K.U,
    P (K.e (insertAt j 0 y)) * K.flux hT j (u₀, insertAt j 0 y)

/-- The weights pulled back to the coordinates and cut off. -/
theorem exists_cutoff {P : BlowupSpace t s → ℝ} (hP : ContDiff ℝ ∞ P)
    (hPO : tsupport P ⊆ K.O) :
    ∃ (Pc : (HalfEdge (Fin t) (Fin s) → ℝ) → ℝ) (δ : ℝ), 0 < δ ∧ ContDiff ℝ ∞ Pc ∧
      HasCompactSupport Pc ∧ tsupport Pc ⊆ K.U ∧
      closedBall u₀ δ ×ˢ tsupport Pc ⊆ K.nonsingular ∧ closedBall u₀ δ ⊆ V.J ∧
      ∀ x ∈ orthant (HalfEdge (Fin t) (Fin s)),
        (x ∈ K.U → Pc =ᶠ[𝓝 x] fun x => P (K.e x)) ∧ (x ∉ K.U → Pc x = 0) := by
  have hC : IsCompact (compactified Γ u₀ t s) :=
    Compactification.isCompact_knotCompactification (Γ.periodic u₀)
  set S := compactified Γ u₀ t s ∩ tsupport P
  have hS : IsCompact S := hC.inter_right (isClosed_tsupport P)
  set Kc := K.g '' S
  have hKc : IsCompact Kc := hS.image_of_continuousOn
    (K.contDiffOn_g.continuousOn.mono fun z hz => hPO hz.2)
  have hKsub : ({u₀} : Set ℝ) ×ˢ Kc ⊆ K.nonsingular := by
    rintro ⟨u, x⟩ ⟨hu, z, hz, hzx⟩
    simp only [mem_singleton_iff] at hu
    subst hu
    obtain ⟨hx, hxp⟩ := K.g_mem z ⟨hz.1, hPO hz.2⟩
    change K.g z = x at hzx
    subst hzx
    exact K.mem_nonsingular V.mem_J hx hxp
  obtain ⟨δ₁, hδ₁, hsub₁⟩ := (isCompact_singleton.prod hKc).exists_cthickening_subset_open
    K.isOpen_nonsingular hKsub
  obtain ⟨δ₂, hδ₂, hsub₂⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (V.isOpen_J.mem_nhds V.mem_J)
  set δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hsub := (cthickening_mono (min_le_left δ₁ δ₂) (({u₀} : Set ℝ) ×ˢ Kc)).trans hsub₁
  have hJ : closedBall u₀ δ ⊆ V.J := (closedBall_subset_closedBall (min_le_right δ₁ δ₂)).trans hsub₂
  have hbox : closedBall u₀ δ ×ˢ cthickening δ Kc ⊆ K.nonsingular := by
    rintro ⟨u, x⟩ ⟨hu, hx⟩
    rw [hKc.cthickening_eq_biUnion_closedBall hδ.le, mem_iUnion₂] at hx
    obtain ⟨x₀, hx₀, hx⟩ := hx
    refine hsub (mem_cthickening_of_dist_le (u, x) (u₀, x₀) δ _ ⟨rfl, hx₀⟩ ?_)
    exact max_le hu hx
  have hU : cthickening δ Kc ⊆ K.U := fun x hx =>
    (hbox (show (u₀, x) ∈ closedBall u₀ δ ×ˢ cthickening δ Kc from
      ⟨mem_closedBall_self hδ.le, hx⟩)).1.2
  obtain ⟨χ, hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    𝓘(ℝ, HalfEdge (Fin t) (Fin s) → ℝ) (isClosed_cthickening (δ := δ / 2) (E := Kc))
    (fun _ : Unit => thickening δ Kc) (fun _ => isOpen_thickening) fun x hx =>
      mem_iUnion.2 ⟨(), cthickening_subset_thickening' hδ (by linarith) Kc hx⟩
  have hχs : ContDiff ℝ ∞ (χ ()) := contMDiff_iff_contDiff.1 (χ ()).contMDiff
  have hχsupp : tsupport (χ ()) ⊆ cthickening δ Kc :=
    (hχ ()).trans (thickening_subset_cthickening δ Kc)
  set Pc : (HalfEdge (Fin t) (Fin s) → ℝ) → ℝ := fun x => χ () x * P (K.e x)
  have hsupp : tsupport Pc ⊆ cthickening δ Kc :=
    (tsupport_mul_subset_left).trans hχsupp
  refine ⟨Pc, δ, hδ, contDiff_iff_contDiffAt.2 fun x => ?_,
    HasCompactSupport.of_support_subset_isCompact hKc.cthickening
      ((subset_tsupport _).trans hsupp), hsupp.trans hU,
    (prod_mono_right hsupp).trans hbox, hJ, fun x hxp => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · by_cases hx : x ∈ cthickening δ Kc
    · exact hχs.contDiffAt.mul (hP.contDiffAt.comp x
        (K.contDiffOn_e.contDiffAt (K.isOpen_U.mem_nhds (hU hx))))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_cthickening.isOpen_compl).mem_nhds hx] with y hy
      simp [Pc, image_eq_zero_of_notMem_tsupport fun h => hy (hχsupp h)]
  · by_cases hxK : x ∈ Kc
    · filter_upwards [(isOpen_thickening (δ := δ / 2)).mem_nhds
        (self_subset_thickening (half_pos hδ) Kc hxK)] with y hy
      have h1 := χ.sum_eq_one (thickening_subset_cthickening _ _ hy)
      rw [finsum_unique] at h1
      show χ () y * P (K.e y) = P (K.e y)
      rw [show χ () y = 1 from h1, one_mul]
    · have he : K.e x ∉ tsupport P := fun h => hxK ⟨K.e x,
        ⟨(K.e_mem x hx hxp).1.1, h⟩, (K.e_mem x hx hxp).2⟩
      have hopen : IsOpen (K.U ∩ K.e ⁻¹' (tsupport P)ᶜ) :=
        K.contDiffOn_e.continuousOn.isOpen_inter_preimage K.isOpen_U
          (isClosed_tsupport P).isOpen_compl
      filter_upwards [hopen.mem_nhds ⟨hx, he⟩] with y hy
      simp [Pc, image_eq_zero_of_notMem_tsupport hy.2]
  · simp [Pc, image_eq_zero_of_notMem_tsupport fun h => hx (hU (hχsupp h))]

/-- **Stokes in one chart.** -/
theorem hasDerivAt_weighted (hD : D.IsLoopFree) {P : BlowupSpace t s → ℝ} (hP : ContDiff ℝ ∞ P)
    (hPO : tsupport P ⊆ K.O) {q : (Fin s → ℝ) → ℝ} {v : ℝ}
    (hv : ∀ c ∈ chartConfigs K.toCornerChart, q c.1 = v) :
    HasDerivAt (fun u => ∫ c in knotTupleDomain (Γ.curve u₀),
        q c.1 * P (blow Γ u₀ c) * V.movedDensity D hT (u, c))
      (-(K.ε * v * ∑ j, K.wallTerm hT P j) -
        ∫ c in knotTupleDomain (Γ.curve u₀),
          q c.1 * movedWeightTerm V D hT (fun c => P (blow Γ u₀ c)) c) u₀ ∧
    IntegrableOn (fun c => q c.1 * movedWeightTerm V D hT (fun c => P (blow Γ u₀ c)) c)
      (knotTupleDomain (Γ.curve u₀)) := by
  obtain ⟨Pc, δ, hδ, hPc, hPcc, hPcU, hbox, hJ, hPce⟩ := K.exists_cutoff hP hPO
  have hεε : K.ε * K.ε = 1 := by rcases K.ε_eq with e | e <;> simp [e]
  have hz : ∀ x, x ∉ tsupport Pc → Pc x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  -- the functions in the coordinates
  have hsmooth : ∀ f : ℝ × (HalfEdge (Fin t) (Fin s) → ℝ) → ℝ,
      ContDiffOn ℝ ∞ f K.nonsingular → ∀ u ∈ closedBall u₀ δ,
        ContDiff ℝ ∞ fun x => Pc x * f (u, x) := fun f hf u hu => by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x ∈ tsupport Pc
    · exact hPc.contDiffAt.mul ((hf.contDiffAt (K.isOpen_nonsingular.mem_nhds
        (hbox ⟨hu, hx⟩))).comp x (contDiffAt_const.prodMk contDiffAt_id))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport Pc).isOpen_compl.mem_nhds hx] with y hy
      simp [hz y hy]
  have hsuppf : ∀ (f : ℝ × (HalfEdge (Fin t) (Fin s) → ℝ) → ℝ) (u : ℝ),
      HasCompactSupport fun x => Pc x * f (u, x) := fun f u => hPcc.mul_right
  -- integrals over configurations as integrals over the orthant
  have hint : ∀ u ∈ closedBall u₀ δ,
      ∫ c in knotTupleDomain (Γ.curve u₀), q c.1 * P (blow Γ u₀ c) * V.movedDensity D hT (u, c) =
        K.ε * v * ∫ x in orthant (HalfEdge (Fin t) (Fin s)), Pc x * K.form hT (u, x) := by
    intro u hu
    have hout : ∀ c ∈ knotTupleDomain (Γ.curve u₀) \ K.domain,
        q c.1 * P (blow Γ u₀ c) * V.movedDensity D hT (u, c) = 0 := fun c hc => by
      rw [image_eq_zero_of_notMem_tsupport fun h => hc.2 ⟨hc.1, hPO h⟩, mul_zero, zero_mul]
    have huJ : u ∈ V.J := hJ hu
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (Variation.measurableSet_tupleDomain u₀)
      inter_subset_left hout]
    have hset : ∫ x in orthant (HalfEdge (Fin t) (Fin s)), Pc x * K.form hT (u, x) =
        ∫ x in K.U ∩ orthant (HalfEdge (Fin t) (Fin s)), P (K.e x) * K.form hT (u, x) := by
      rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_orthant
        inter_subset_right fun x hx => by rw [(hPce x hx.1).2 fun h => hx.2 ⟨h, hx.1⟩, zero_mul]]
      refine setIntegral_congr_fun (K.isOpen_U.measurableSet.inter measurableSet_orthant)
        fun x hx => ?_
      simp only [((hPce x hx.2).1 hx.1).eq_of_nhds]
    rw [hset, K.setIntegral_chart, ← integral_const_mul]
    refine setIntegral_congr_fun K.measurableSet_domain fun c hc => ?_
    simp only [hv c (K.domain_subset hc), K.movedDensity_chart hT huJ (K.domain_subset hc) hD,
      K.e_g _ ⟨blow_mem hc.1.2, hc.2⟩]
    linear_combination (-(v * P (blow Γ u₀ c) * chartJacobian Γ u₀ K.g c *
      K.form hT (u, K.g (blow Γ u₀ c)))) * hεε
  -- differentiation under the integral
  set dform : ℝ × (HalfEdge (Fin t) (Fin s) → ℝ) → ℝ := fun p => fderiv ℝ (K.form hT) p (1, 0)
  have hdform : ContDiffOn ℝ ∞ dform K.nonsingular :=
    ((K.contDiffOn_form hT).fderiv_of_isOpen K.isOpen_nonsingular (by simp)).clm_apply
      contDiffOn_const
  obtain ⟨B, hB⟩ := ((isCompact_closedBall u₀ δ).prod hPcc.isCompact).exists_bound_of_continuousOn
    (f := fun p => Pc p.2 * dform p)
    ((hPc.continuous.comp continuous_snd).continuousOn.mul (hdform.continuousOn.mono hbox))
  have hder : HasDerivAt
      (fun u => ∫ x in orthant (HalfEdge (Fin t) (Fin s)), Pc x * K.form hT (u, x))
      (∫ x in orthant (HalfEdge (Fin t) (Fin s)), Pc x * dform (u₀, x)) u₀ := by
    have hmeas : ∀ u ∈ closedBall u₀ δ,
        Continuous fun x => Pc x * K.form hT (u, x) := fun u hu =>
      (hsmooth _ (K.contDiffOn_form hT) u hu).continuous
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := ball u₀ δ)
      (μ := volume.restrict (orthant (HalfEdge (Fin t) (Fin s))))
      (F := fun u x => Pc x * K.form hT (u, x)) (F' := fun u x => Pc x * dform (u, x))
      (bound := (tsupport Pc).indicator fun _ => B) (ball_mem_nhds u₀ hδ) ?_ ?_ ?_ ?_ ?_ ?_).2
    · exact eventually_of_mem (ball_mem_nhds u₀ hδ) fun u hu =>
        (hmeas u (ball_subset_closedBall hu)).aestronglyMeasurable
    · exact ((hmeas u₀ (mem_closedBall_self hδ.le)).integrable_of_hasCompactSupport
        (hsuppf _ u₀)).integrableOn
    · exact (hsmooth _ hdform u₀ (mem_closedBall_self hδ.le)).continuous.aestronglyMeasurable
    · refine ae_of_all _ fun x u hu => ?_
      by_cases hx : x ∈ tsupport Pc
      · rw [indicator_of_mem hx]
        exact hB (u, x) ⟨ball_subset_closedBall hu, hx⟩
      · simp [hz x hx, indicator_of_notMem hx]
    · exact ((integrableOn_const (C := B) hPcc.isCompact.measure_lt_top.ne).integrable_indicator
        (isClosed_tsupport Pc).measurableSet).integrableOn
    · refine ae_of_all _ fun x u hu => ?_
      by_cases hx : x ∈ tsupport Pc
      · have hd := ((K.contDiffOn_form hT).contDiffAt (K.isOpen_nonsingular.mem_nhds
          (hbox (show (u, x) ∈ closedBall u₀ δ ×ˢ tsupport Pc from
            ⟨ball_subset_closedBall hu, hx⟩)))).differentiableAt (by simp)
        exact (hd.hasFDerivAt.comp_hasDerivAt u
          ((hasDerivAt_id u).prodMk (hasDerivAt_const u x))).const_mul (Pc x)
      · simp only [hz x hx, zero_mul]
        exact hasDerivAt_const u 0
  -- closedness and the walls
  set prod : HalfEdge (Fin t) (Fin s) → (HalfEdge (Fin t) (Fin s) → ℝ) → ℝ :=
    fun j x => Pc x * K.flux hT j (u₀, x)
  have hprod : ∀ j, ContDiff ℝ ∞ (prod j) := fun j =>
    hsmooth _ (K.contDiffOn_flux hT j) u₀ (mem_closedBall_self hδ.le)
  set A : (HalfEdge (Fin t) (Fin s) → ℝ) → ℝ := fun x =>
    ∑ j, fderiv ℝ Pc x (Pi.single j 1) * K.flux hT j (u₀, x)
  set B' : (HalfEdge (Fin t) (Fin s) → ℝ) → ℝ := fun x =>
    ∑ j, fderiv ℝ (prod j) x (Pi.single j 1)
  have hsplit : ∀ x, Pc x * dform (u₀, x) = B' x - A x := fun x => by
    simp only [A, B', ← Finset.sum_sub_distrib]
    by_cases hx : x ∈ tsupport Pc
    · have hq := hbox (show (u₀, x) ∈ closedBall u₀ δ ×ˢ tsupport Pc from
        ⟨mem_closedBall_self hδ.le, hx⟩)
      simp only [dform, K.form_closed hT hq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hf : DifferentiableAt ℝ (K.flux hT j) (u₀, x) :=
        ((K.contDiffOn_flux hT j).contDiffAt
          (K.isOpen_nonsingular.mem_nhds hq)).differentiableAt (by simp)
      have hmul := (hPc.differentiable (by simp) x).hasFDerivAt.mul
        (hf.hasFDerivAt.comp x (hasFDerivAt_prodMk_right u₀ x))
      rw [show fderiv ℝ (prod j) x = _ from hmul.fderiv]
      simp [frame]
      ring
    · have h0 : Pc =ᶠ[𝓝 x] fun _ => 0 :=
        eventually_of_mem ((isClosed_tsupport Pc).isOpen_compl.mem_nhds hx) hz
      have h1 : ∀ j, prod j =ᶠ[𝓝 x] fun _ => 0 := fun j =>
        h0.mono fun y hy => by simp [prod, hy]
      rw [hz x hx, zero_mul, eq_comm, Finset.sum_eq_zero]
      intro j _
      simp [(h1 j).fderiv_eq, h0.fderiv_eq]
  have hA : Continuous A := by
    refine continuous_finsetSum _ fun j _ => ?_
    refine continuous_iff_continuousAt.2 fun x => ?_
    have hd : ContinuousAt (fun x => fderiv ℝ Pc x (Pi.single j 1)) x :=
      ((hPc.continuous_fderiv (by simp)).clm_apply continuous_const).continuousAt
    by_cases hx : x ∈ tsupport Pc
    · exact hd.mul (((K.contDiffOn_flux hT j).continuousOn.continuousAt
        (K.isOpen_nonsingular.mem_nhds (hbox ⟨mem_closedBall_self hδ.le, hx⟩))).comp
          (Continuous.prodMk continuous_const continuous_id).continuousAt)
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [(isClosed_tsupport Pc).isOpen_compl.mem_nhds hx] with y hy
      have h0 : fderiv ℝ Pc y = 0 := Function.notMem_support.1 fun h =>
        hy (support_fderiv_subset ℝ h)
      simp [h0]
  have hAc : HasCompactSupport A := HasCompactSupport.intro hPcc.isCompact fun x hx => by
    have h0 : fderiv ℝ Pc x = 0 := Function.notMem_support.1 fun h => hx (support_fderiv_subset ℝ h)
    simp [A, h0]
  have hAi : IntegrableOn A (orthant (HalfEdge (Fin t) (Fin s))) :=
    (hA.integrable_of_hasCompactSupport hAc).integrableOn
  have hBi : ∀ j, Integrable fun x => fderiv ℝ (prod j) x (Pi.single j 1) := fun j =>
    (((hprod j).continuous_fderiv (by simp)).clm_apply continuous_const
      ).integrable_of_hasCompactSupport ((hsuppf _ u₀).fderiv_apply ℝ _)
  have hwall : ∀ j, ∫ x in orthant (HalfEdge (Fin t) (Fin s)),
      fderiv ℝ (prod j) x (Pi.single j 1) = -K.wallTerm hT P j := fun j => by
    rw [integral_orthant_fderiv j ((hprod j).of_le (by simp)) (hsuppf _ u₀), wallTerm]
    refine congrArg Neg.neg ?_
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_orthant
      inter_subset_left fun y hy => by
        show Pc (insertAt j 0 y) * K.flux hT j (u₀, insertAt j 0 y) = 0
        rw [(hPce _ ((insertAt_mem_orthant j 0 y).2 ⟨le_rfl, hy.1⟩)).2 fun h => hy.2 ⟨hy.1, h⟩,
          zero_mul]]
    refine setIntegral_congr_fun (measurableSet_orthant.inter
      (((continuous_insertAt j).comp (Continuous.prodMk continuous_const continuous_id)).measurable
        K.isOpen_U.measurableSet)) fun y hy => ?_
    simp only [prod, ((hPce _ ((insertAt_mem_orthant j 0 y).2 ⟨le_rfl, hy.1⟩)).1 hy.2).eq_of_nhds]
  -- the part with the differential of the weight
  have hweight : ∀ c ∈ K.domain, q c.1 * movedWeightTerm V D hT (fun c => P (blow Γ u₀ c)) c =
      K.ε * v * (K.ε * chartJacobian Γ u₀ K.g c * A (K.g (blow Γ u₀ c))) := fun c hc => by
    obtain ⟨hx, hxp⟩ := K.g_mem _ ⟨blow_mem hc.1.2, hc.2⟩
    rw [hv c (K.domain_subset hc), K.movedWeightTerm_chart hT hP (K.domain_subset hc) hD]
    rw [show (∑ j, fderiv ℝ (fun x => P (K.e x)) (K.g (blow Γ u₀ c)) (Pi.single j 1) *
        K.flux hT j (u₀, K.g (blow Γ u₀ c))) = A (K.g (blow Γ u₀ c)) by
      simp only [A, ((hPce _ hxp).1 hx).fderiv_eq]]
    linear_combination (-(v * chartJacobian Γ u₀ K.g c * A (K.g (blow Γ u₀ c)))) * hεε
  have hweight0 : ∀ c ∈ knotTupleDomain (Γ.curve u₀) \ K.domain,
      q c.1 * movedWeightTerm V D hT (fun c => P (blow Γ u₀ c)) c = 0 := fun c hc => by
    have hev : (fun c => P (blow Γ u₀ c)) =ᶠ[𝓝 c] fun _ => 0 := by
      filter_upwards [(contDiffAt_blow hc.1.2).continuousAt.preimage_mem_nhds
        ((isClosed_tsupport P).isOpen_compl.mem_nhds fun h => hc.2 ⟨hc.1, hPO h⟩)] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    simp [movedWeightTerm, hev.fderiv_eq]
  have hA' : IntegrableOn A (K.U ∩ orthant (HalfEdge (Fin t) (Fin s))) :=
    hAi.mono_set inter_subset_right
  refine ⟨?_, ?_⟩
  · refine (((hder.const_mul (K.ε * v))).congr_of_eventuallyEq
      (eventually_of_mem (closedBall_mem_nhds u₀ hδ) hint)).congr_deriv ?_
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := K.domain)
      (Variation.measurableSet_tupleDomain u₀) inter_subset_left hweight0, setIntegral_congr_fun K.measurableSet_domain hweight,
      integral_const_mul, ← K.setIntegral_chart]
    have hAU : ∫ x in K.U ∩ orthant (HalfEdge (Fin t) (Fin s)), A x =
        ∫ x in orthant (HalfEdge (Fin t) (Fin s)), A x := by
      refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_orthant
        inter_subset_right fun x hx => ?_).symm
      have h0 : fderiv ℝ Pc x = 0 := Function.notMem_support.1 fun h =>
        hx.2 ⟨hPcU (support_fderiv_subset ℝ h), hx.1⟩
      simp [A, h0]
    rw [hAU, setIntegral_congr_fun measurableSet_orthant fun x _ => hsplit x, integral_sub ?_ hAi,
      integral_finsetSum _ fun j _ => (hBi j).integrableOn, Finset.sum_congr rfl fun j _ => hwall j,
      Finset.sum_neg_distrib]
    · ring
    · exact integrable_finsetSum _ fun j _ => (hBi j).integrableOn
  · refine IntegrableOn.of_forall_sdiff_eq_zero ?_ (Variation.measurableSet_tupleDomain u₀) hweight0
    exact IntegrableOn.congr_fun ((K.integrableOn_chart hA').const_mul (K.ε * v))
      (fun c hc => (hweight c hc).symm) K.measurableSet_domain

end EdgeChart

/-- The total contribution of the walls of an atlas. -/
def Atlas.wallSum (𝔄 : Atlas V D) (hT : D.IsEdgeDirection T) (v : 𝔄.ι → ℝ) : ℝ :=
  ∑ i, (𝔄.chart i).ε * v i * ∑ j, (𝔄.chart i).wallTerm hT (𝔄.ρ i) j

/-- **Stokes on the compactified configurations.** -/
theorem hasDerivAt_setIntegral_density (hD : D.IsLoopFree) (hT : D.IsEdgeDirection T)
    (𝔄 : Atlas V D) {q : (Fin s → ℝ) → ℝ} {v : 𝔄.ι → ℝ}
    (hv : ∀ i, ∀ c ∈ chartConfigs (𝔄.chart i).toCornerChart, q c.1 = v i) :
    HasDerivAt (fun u => ∫ c in knotTupleDomain (Γ.curve u),
        q c.1 * D.knotConfigurationDensity T (Γ.curve u) c) (-𝔄.wallSum hT v) u₀ := by
  have hmain := fun i => (𝔄.chart i).hasDerivAt_weighted hT hD (𝔄.smooth i) (𝔄.support i) (hv i)
  have hmeas := Variation.measurableSet_tupleDomain (t := t) (s := s) (Γ := Γ) u₀
  have hint : ∀ u ∈ V.J, ∀ i, IntegrableOn
      (fun c => q c.1 * 𝔄.ρ i (blow Γ u₀ c) * V.movedDensity D hT (u, c))
      (knotTupleDomain (Γ.curve u₀)) := by
    intro u hu i
    obtain ⟨B, hB⟩ := (Compactification.isCompact_knotCompactification (t := t) (s := s)
      (Γ.periodic u₀)).exists_bound_of_continuousOn (𝔄.smooth i).continuous.continuousOn
    refine IntegrableOn.of_forall_sdiff_eq_zero (s := (𝔄.chart i).domain) ?_ hmeas fun c hc => by
      rw [image_eq_zero_of_notMem_tsupport fun h => hc.2 ⟨hc.1, 𝔄.support i h⟩, mul_zero,
        zero_mul]
    have h0 : IntegrableOn (fun c => V.movedDensity D hT (u, c)) (𝔄.chart i).domain :=
      (V.integrableOn_moved D hD hT hu).mono_set inter_subset_left
    refine IntegrableOn.congr_fun ((Integrable.bdd_mul h0 ?_ (c := B)
      ((ae_restrict_iff' (𝔄.chart i).measurableSet_domain).2 (ae_of_all _ fun c hc =>
        hB _ (blow_mem hc.1.2)))).const_mul (v i)) (fun c hc => ?_)
      (𝔄.chart i).measurableSet_domain
    · refine ContinuousOn.aestronglyMeasurable (fun c hc => ?_) (𝔄.chart i).measurableSet_domain
      exact ((𝔄.smooth i).continuous.continuousAt.comp
        (contDiffAt_blow hc.1.2).continuousAt).continuousWithinAt
    · simp only [hv i c ((𝔄.chart i).domain_subset hc)]
      ring
  have heq : ∀ u ∈ V.J, ∫ c in knotTupleDomain (Γ.curve u),
      q c.1 * D.knotConfigurationDensity T (Γ.curve u) c =
        ∑ i, ∫ c in knotTupleDomain (Γ.curve u₀),
          q c.1 * 𝔄.ρ i (blow Γ u₀ c) * V.movedDensity D hT (u, c) := by
    intro u hu
    rw [V.setIntegral_moved D hT hu, ← integral_finsetSum _ fun i _ => hint u hu i]
    refine setIntegral_congr_fun hmeas fun c hc => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, 𝔄.sum_eq_one _ (blow_mem hc.2), mul_one]
  refine ((HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => (hmain i).1).congr_of_eventuallyEq
    (eventually_of_mem (V.isOpen_J.mem_nhds V.mem_J) heq)).congr_deriv ?_
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    ← integral_finsetSum _ fun i _ => (hmain i).2, Atlas.wallSum,
    setIntegral_eq_zero_of_forall_eq_zero, sub_zero]
  intro c hc
  rw [← Finset.mul_sum]
  refine mul_eq_zero_of_right _ ?_
  have hone : (fun c => ∑ i, 𝔄.ρ i (blow Γ u₀ c)) =ᶠ[𝓝 c] fun _ => 1 :=
    (Compactification.eventually_injective (Γ.contDiff_curve u₀) hc.2).mono fun y hy =>
      𝔄.sum_eq_one _ (blow_mem hy)
  have hd : ∀ i, DifferentiableAt ℝ (fun c => 𝔄.ρ i (blow Γ u₀ c)) c := fun i =>
    ((𝔄.smooth i).contDiffAt.comp c (contDiffAt_blow hc.2)).differentiableAt (by simp)
  simp only [movedWeightTerm]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [← Finset.sum_mul, ← _root_.sum_apply, ← fderiv_fun_sum fun i _ => hd i,
    hone.fderiv_eq, fderiv_const_apply, _root_.zero_apply, zero_mul]

end Jacobi.Invariance
