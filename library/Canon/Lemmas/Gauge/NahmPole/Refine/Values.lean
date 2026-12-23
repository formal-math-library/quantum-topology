/-
Weighted forms are determined by their values.
-/
import Canon.Lemmas.Gauge.NahmPole.Refine.Bounds
import Canon.Lemmas.Gauge.Stabilizer

/-!
# Weighted forms through their values

The derivatives of a weighted form are the weak gradient of its values, so two forms with the same
values are equal, and a family with square integrable jets, values in the Lie algebra, the rule of
change for values and weak gradients is a weighted form.  The rules of change of coordinates and
trivialisations compose on triple overlaps.

## Main results

* `KapustinWitten.Atlas.IsWeightedForm.ae_eq_of_fst`: uniqueness from the values.
* `KapustinWitten.Atlas.isWeightedForm_of_isWeakGradientOn`: the criterion.
* `KapustinWitten.Atlas.change_trans`, `KapustinWitten.Atlas.jacobian_trans`,
  `KapustinWitten.Atlas.carry_trans`: composition on triple overlaps.
-/

open Set MeasureTheory Filter Topology
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten

/-- A weak gradient of a function with values in a subspace lies in it almost everywhere. -/
theorem IsWeakGradientOn.ae_mem {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {O : Set Coord} (hO : IsOpen O) {f : Coord → V}
    {g : Fin 4 → Coord → V} (hg : IsWeakGradientOn O f g) (hfi : LocallyIntegrableOn f O)
    (hgi : ∀ μ, LocallyIntegrableOn (g μ) O) {S : Submodule ℝ V}
    (hS : ∀ᵐ z, z ∈ O → f z ∈ S) (μ : Fin 4) : ∀ᵐ z, z ∈ O → g μ z ∈ S := by
  obtain ⟨p, hp⟩ := Submodule.ClosedComplemented.of_finiteDimensional S
  set L : V →L[ℝ] V := S.subtypeL.comp p
  have h := (hg.clm_apply hO (L := fun _ => L) contDiffOn_const hfi hgi).congr_ae (f' := f)
    (g' := fun μ z => L (g μ z))
    (hS.mono fun z hz hzO => congrArg Subtype.val (hp ⟨f z, hz hzO⟩))
    fun μ => Eventually.of_forall fun z _ => by simp
  have he := hg.ae_eq hO h hgi
    (fun ν => locallyIntegrableOn_clm_apply hO (M := fun _ => L) continuousOn_const (hgi ν)) μ
  filter_upwards [he] with z hz hzO
  rw [hz hzO]
  exact (p (g μ z)).2

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {o : Manifold.Orientation (𝓡∂ 4) W}

namespace Atlas

variable (𝒰 : Atlas P o)

/-- Changes of coordinates compose. -/
theorem change_trans {c d : Fin 𝒰.size} (e : Fin 𝒰.size) {z : Coord} (hd : z ∈ 𝒰.overlap c d) :
    𝒰.change d e (𝒰.change c d z) = 𝒰.change c e z :=
  congrArg (coords (𝒰.chart e)) (𝒰.param_change hd)

/-- Jacobians multiply on triple overlaps. -/
theorem jacobian_trans {c d e : Fin 𝒰.size} {z : Coord} (hd : z ∈ 𝒰.overlap c d)
    (he : z ∈ 𝒰.overlap c e) (μ ν : Fin 4) :
    𝒰.jacobian c e z μ ν = ∑ κ, 𝒰.jacobian c d z μ κ * 𝒰.jacobian d e (𝒰.change c d z) κ ν := by
  have hw : 𝒰.change c d z ∈ 𝒰.overlap d e := by
    refine ⟨𝒰.change_mem_region hd, ?_⟩
    rw [mem_preimage, 𝒰.param_change hd]
    exact he.2
  have h1 : DifferentiableAt ℝ (𝒰.change c d) z :=
    ((𝒰.contDiffOn_change c d).contDiffAt ((𝒰.isOpen_overlap c d).mem_nhds hd)).differentiableAt
      (by simp)
  have h2 : DifferentiableAt ℝ (𝒰.change d e) (𝒰.change c d z) :=
    ((𝒰.contDiffOn_change d e).contDiffAt ((𝒰.isOpen_overlap d e).mem_nhds hw)).differentiableAt
      (by simp)
  have heq : 𝒰.change c e =ᶠ[𝓝 z] fun y => 𝒰.change d e (𝒰.change c d y) :=
    eventually_of_mem ((𝒰.isOpen_overlap c d).mem_nhds hd) fun y hy => (𝒰.change_trans e hy).symm
  simp only [Atlas.jacobian, heq.fderiv_eq, fderiv_fun_comp z h2 h1,
    ContinuousLinearMap.comp_apply]
  rw [pi_eq_sum_univ' (fderiv ℝ (𝒰.change c d) z (Pi.single μ 1)), map_sum, Finset.sum_apply]
  simp [Pi.single_apply]

/-- Carrying values composes on triple overlaps. -/
theorem carry_trans {c d e : Fin 𝒰.size} {z : Coord} (hd : z ∈ 𝒰.overlap c d)
    (he : z ∈ 𝒰.overlap c e) (X : 𝔸) :
    𝒰.carry c d z (𝒰.carry d e (𝒰.change c d z) X) = 𝒰.carry c e z X := by
  have hc := 𝒰.source_subset c (param_mem_source hd.1.1.1)
  have hd' := 𝒰.source_subset d (𝒰.mem_source_of_mem_core hd.2)
  have he' := 𝒰.source_subset e (𝒰.mem_source_of_mem_core he.2)
  simp only [Atlas.carry, 𝒰.param_change hd]
  rw [← P.transition_mul (𝒰.triv c) (𝒰.triv d) (𝒰.triv e) _ ⟨⟨hc, hd'⟩, he'⟩,
    ← P.transition_mul (𝒰.triv e) (𝒰.triv d) (𝒰.triv c) _ ⟨⟨he', hd'⟩, hc⟩]
  simp only [mul_assoc]

/-- Carrying keeps the values in the Lie algebra. -/
theorem carry_mem [CompleteSpace 𝔸] {c d : Fin 𝒰.size} {z : Coord} (hz : z ∈ 𝒰.overlap c d)
    {X : 𝔸} (hX : X ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) :
    𝒰.carry c d z X ∈ Submodule.span ℝ (Gauge.lieAlgebra G) := by
  have hc := 𝒰.source_subset c (param_mem_source hz.1.1.1)
  have hd := 𝒰.source_subset d (𝒰.mem_source_of_mem_core hz.2)
  obtain ⟨h1, h2⟩ := 𝒰.gauge_mul_inverse hz
  exact Gauge.units_conj_mem_span_lieAlgebra
    ⟨P.transition (𝒰.triv c) (𝒰.triv d) (param (𝒰.chart c) z), 𝒰.gauge c d z, h1, h2⟩
    (P.transition_mem _ _ _ ⟨hc, hd⟩) (P.transition_mem _ _ _ ⟨hd, hc⟩) hX

variable {𝒰} {lam : ℝ} [FiniteDimensional ℝ 𝔸]

/-- **A weighted form is determined by its values.** -/
theorem IsWeightedForm.ae_eq_of_fst {j j' : Fin 𝒰.size → Coord → OneJet 𝔸}
    (h : 𝒰.IsWeightedForm lam j) (h' : 𝒰.IsWeightedForm lam j') {c : Fin 𝒰.size}
    (hj : MemLp (j c) 2 (volume.restrict (𝒰.region c)))
    (hj' : MemLp (j' c) 2 (volume.restrict (𝒰.region c)))
    (he : ∀ᵐ z ∂volume.restrict (𝒰.region c), (j c z).1 = (j' c z).1) :
    j c =ᵐ[volume.restrict (𝒰.region c)] j' c := by
  have hm := (𝒰.isOpen_region c).measurableSet
  obtain ⟨-, hi⟩ := locallyIntegrableOn_unweight (lam := lam) hj
  obtain ⟨-, hi'⟩ := locallyIntegrableOn_unweight (lam := lam) hj'
  have hg := ((h.isWeakGradientOn hj).congr_ae (f' := fun z => (unweight lam (z 3) (j' c z)).1)
    (((ae_restrict_iff' hm).1 he).mono fun z hz hzc => by simp [unweight, hz hzc])
    fun _ => Eventually.of_forall fun _ _ => rfl)
  have hd := fun μ => hg.ae_eq (𝒰.isOpen_region c) (h'.isWeakGradientOn hj') hi hi' μ
  rw [Filter.EventuallyEq, ae_restrict_iff' hm]
  filter_upwards [(ae_restrict_iff' hm).1 he, eventually_all.2 hd] with z hz hz' hzc
  rw [← weightJet_unweight lam hzc.2 (j c z), ← weightJet_unweight lam hzc.2 (j' c z)]
  refine congrArg _ (Prod.ext ?_ (funext fun μ => hz' μ hzc))
  simp [unweight, hz hzc]

/-- **The criterion for weighted forms.**  Square integrable jets with values in the Lie algebra,
the rule of change for values, and derivatives that are weak gradients. -/
theorem isWeightedForm_of_isWeakGradientOn {j : Fin 𝒰.size → Coord → OneJet 𝔸}
    (hj : ∀ c, MemLp (j c) 2 (volume.restrict (𝒰.region c)))
    (hV : ∀ c, ∀ᵐ z ∂volume.restrict (𝒰.region c),
      ∀ ν, (j c z).1 ν ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    (hg : ∀ c, IsWeakGradientOn (𝒰.region c) (fun z => (unweight lam (z 3) (j c z)).1)
      fun μ z => (unweight lam (z 3) (j c z)).2 μ)
    (hrule : ∀ c d, ∀ᵐ z ∂volume.restrict (𝒰.region c), param (𝒰.chart c) z ∈ 𝒰.core d → ∀ μ,
      z 3 ^ lam • (j c z).1 μ = ∑ ν, 𝒰.jacobian c d z μ ν •
        𝒰.carry c d z (𝒰.change c d z 3 ^ lam • (j d (𝒰.change c d z)).1 ν)) :
    𝒰.IsWeightedForm lam j := by
  have hc : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ 𝔸
  refine ⟨fun c => ?_, fun c χ hχ hχs hχU μ ν => ?_, hrule⟩
  · have hm := (𝒰.isOpen_region c).measurableSet
    obtain ⟨hi, hi'⟩ := locallyIntegrableOn_unweight (lam := lam) (hj c)
    have hVz := (ae_restrict_iff' hm).1 (hV c)
    have hd := fun μ => (hg c).ae_mem (𝒰.isOpen_region c) hi hi'
      (S := Submodule.pi univ fun _ : Fin 4 => Submodule.span ℝ (Gauge.lieAlgebra G))
      (hVz.mono fun z hz hzc ν _ => Submodule.smul_mem _ _ (hz hzc ν)) μ
    rw [ae_restrict_iff' hm]
    filter_upwards [hVz, eventually_all.2 hd] with z hz hz' hzc
    refine ⟨hz hzc, fun μ ν => ?_⟩
    have hne : z 3 ^ (lam - 1) ≠ 0 := (Real.rpow_pos_of_pos hzc.2 _).ne'
    have h1 : (unweight lam (z 3) (j c z)).2 μ ν ∈ Submodule.span ℝ (Gauge.lieAlgebra G) :=
      hz' μ hzc ν (mem_univ ν)
    simp only [unweight] at h1
    rw [Submodule.smul_mem_iff _ hne] at h1
    have h2 := Submodule.sub_mem _ h1
      (Submodule.smul_mem _ (if μ = 3 then lam else 0) (hz hzc ν))
    rwa [add_sub_cancel_right] at h2
  · obtain ⟨hi, hi'⟩ := locallyIntegrableOn_unweight (lam := lam) (hj c)
    let pr : (Fin 4 → 𝔸) →L[ℝ] 𝔸 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => 𝔸) ν
    have key := congrArg pr (hg c χ hχ hχs hχU μ)
    rw [map_neg, ← pr.integral_comp_comm (integrable_test_smul
        ((hχ.continuous_fderiv (by simp)).clm_apply continuous_const) (hχs.fderiv_apply ℝ _)
        ((tsupport_fderiv_apply_subset ℝ _).trans hχU) hi),
      ← pr.integral_comp_comm (integrable_test_smul hχ.continuous hχs hχU (hi' μ))] at key
    simp only [map_smul] at key
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
        simp [fderiv_of_notMem_tsupport ℝ fun hm => hz (hχU hm)],
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (f := fun z => χ z • (unweight lam (z 3) (j c z)).2 μ ν) fun z hz => by
        simp [image_eq_zero_of_notMem_tsupport fun hm => hz (hχU hm)]]
    exact key

end Atlas

end KapustinWitten

end
