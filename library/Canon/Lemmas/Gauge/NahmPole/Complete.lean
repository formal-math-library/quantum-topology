/-
Completeness of the weighted spaces of the Nahm pole.
-/
import Canon.Lemmas.Gauge.NahmPole.Overlap
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.Holder

/-!
# The weighted spaces are complete

The conditions that cut `y^λ H¹₀` and `y^λ L²` out of the families of square integrable jets and
values pass to limits: membership in the Lie algebra and the rules on overlaps along subsequences
that converge almost everywhere, the weak derivatives by continuity of the pairings.

## Main results

* `KapustinWitten.isClosed_edgeSobolevSubmodule`, `KapustinWitten.isClosed_edgeLebesgueSubmodule`.
* The instances `CompleteSpace (EdgeSobolev 𝒰 lam)` and `CompleteSpace (EdgeLebesgue 𝒰 lam)`.
* `KapustinWitten.EdgeSobolev.isWeightedForm_rep`: the representatives satisfy the conditions.
-/

open Set MeasureTheory Filter Topology
open scoped Manifold ContDiff ENNReal

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  {G : Submonoid 𝔸} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {o : Manifold.Orientation (𝓡∂ 4) W}
  {𝒰 : Atlas P o} {lam : ℝ}

/-- A real function square integrable on a region pairs continuously with square integrable
functions there. -/
theorem exists_clm_eq_integral_smul [CompleteSpace 𝔸] {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (L : V →L[ℝ] 𝔸)
    {f : α → ℝ} (hf : MemLp f 2 ν) :
    ∃ Φ : Lp V 2 ν →L[ℝ] 𝔸, ∀ u, Φ u = ∫ z, f z • L (u z) ∂ν := by
  refine ⟨((((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] 𝔸 →L[ℝ] 𝔸).bilinearComp
    (ContinuousLinearMap.id ℝ ℝ) L)).lpPairing ν 2 2 (hf.toLp f)), fun u => ?_⟩
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with z hz
  simp [hz]

/-- A continuous function with compact support in `0 < y`, times a power of `y`, is square
integrable. -/
theorem memLp_mul_rpow {f : Coord → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ {z | 0 < z 3}) (p : ℝ) (S : Set Coord) :
    MemLp (fun z => f z * z 3 ^ p) 2 (volume.restrict S) := by
  have hcont : Continuous fun z : Coord => f z * z 3 ^ p := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : z ∈ tsupport f
    · exact hf.continuousAt.mul
        ((continuous_apply 3).continuousAt.rpow_const (Or.inl (hs hz).ne'))
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with y hy
      rw [hy]
      simp
  exact hcont.memLp_of_hasCompactSupport hc.mul_right

namespace Atlas

/-- The conditions on a jet only see it almost everywhere. -/
theorem IsWeightedForm.congr {j j' : Fin 𝒰.size → Coord → OneJet 𝔸}
    (h : 𝒰.IsWeightedForm lam j) (he : ∀ c, j c =ᵐ[volume.restrict (𝒰.region c)] j' c) :
    𝒰.IsWeightedForm lam j' := by
  refine ⟨fun c => ?_, fun c χ h1 h2 h3 μ ν => ?_, fun c d => ?_⟩
  · filter_upwards [h.1 c, he c] with z hz e
    rwa [← e]
  · refine (integral_congr_ae ?_).trans
      ((h.2.1 c χ h1 h2 h3 μ ν).trans (congrArg Neg.neg (integral_congr_ae ?_)))
    · filter_upwards [he c] with z hz
      rw [hz]
    · filter_upwards [he c] with z hz
      rw [hz]
  · filter_upwards [h.2.2 c d, he c, 𝒰.ae_comp_change c d (he d)] with z hz e e' hd μ
    rw [← e, ← e' hd]
    exact hz hd μ

/-- The conditions on a value only see it almost everywhere. -/
theorem IsWeightedValue.congr {v v' : Fin 𝒰.size → Coord → Target 𝔸}
    (h : 𝒰.IsWeightedValue lam v) (he : ∀ c, v c =ᵐ[volume.restrict (𝒰.region c)] v' c) :
    𝒰.IsWeightedValue lam v' := by
  refine ⟨fun c => ?_, fun c d => ?_⟩
  · filter_upwards [h.1 c, he c] with z hz e
    rwa [← e]
  · filter_upwards [h.2 c d, he c, 𝒰.ae_comp_change c d (he d)] with z hz e e' hd
    rw [← e, ← e' hd]
    exact hz hd

theorem continuous_carry (c d : Fin 𝒰.size) (z : Coord) : Continuous (𝒰.carry c d z) := by
  unfold Atlas.carry
  fun_prop

variable [FiniteDimensional ℝ 𝔸]

/-- The conditions on a jet pass to limits in square mean. -/
theorem IsWeightedForm.of_tendsto
    {u : ℕ → (c : Fin 𝒰.size) → Lp (OneJet 𝔸) 2 (volume.restrict (𝒰.region c))}
    {v : (c : Fin 𝒰.size) → Lp (OneJet 𝔸) 2 (volume.restrict (𝒰.region c))}
    (hu : ∀ k, 𝒰.IsWeightedForm lam fun c => ⇑(u k c))
    (ht : ∀ c, Tendsto (fun k => u k c) atTop (𝓝 (v c))) :
    𝒰.IsWeightedForm lam fun c => ⇑(v c) := by
  have hV : IsClosed ((Submodule.span ℝ (Gauge.lieAlgebra G) : Submodule ℝ 𝔸) : Set 𝔸) :=
    Submodule.closed_of_finiteDimensional _
  refine ⟨fun c => ?_, fun c χ h1 h2 h3 μ ν => ?_, fun c d => ?_⟩
  · obtain ⟨ns, -, hns⟩ := (tendstoInMeasure_of_tendsto_Lp (ht c)).exists_seq_tendsto_ae
    filter_upwards [hns, ae_all_iff.2 fun i => (hu (ns i)).1 c] with z hz hz'
    exact ⟨fun ν => hV.mem_of_tendsto
        (((continuous_apply ν).comp continuous_fst).tendsto _ |>.comp hz)
        (Eventually.of_forall fun i => (hz' i).1 ν),
      fun μ ν => hV.mem_of_tendsto (((continuous_apply ν).comp
        ((continuous_apply μ).comp continuous_snd)).tendsto _ |>.comp hz)
        (Eventually.of_forall fun i => (hz' i).2 μ ν)⟩
  · have hS : 𝒰.region c ⊆ {z | 0 < z 3} := fun z hz => hz.2
    set L : OneJet 𝔸 →L[ℝ] 𝔸 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => 𝔸) ν).comp
      (ContinuousLinearMap.fst ℝ (Fin 4 → 𝔸) (Fin 4 → Fin 4 → 𝔸))
    set L' : OneJet 𝔸 →L[ℝ] 𝔸 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => 𝔸) ν).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => Fin 4 → 𝔸) μ).comp
        (ContinuousLinearMap.snd ℝ (Fin 4 → 𝔸) (Fin 4 → Fin 4 → 𝔸))) +
      (if μ = 3 then lam else 0) • L
    obtain ⟨Φ, hΦ⟩ := exists_clm_eq_integral_smul L (memLp_mul_rpow
      ((h1.continuous_fderiv (by simp)).clm_apply (continuous_const (y := Pi.single μ (1 : ℝ))))
      (h2.fderiv_apply ℝ _) (((tsupport_fderiv_apply_subset ℝ _).trans h3).trans hS) lam
      (𝒰.region c))
    obtain ⟨Ψ, hΨ⟩ := exists_clm_eq_integral_smul L'
      (memLp_mul_rpow h1.continuous h2 (h3.trans hS) (lam - 1) (𝒰.region c))
    have key : ∀ w : Lp (OneJet 𝔸) 2 (volume.restrict (𝒰.region c)),
        ((∫ z in 𝒰.region c,
            fderiv ℝ χ z (Pi.single μ 1) • (unweight lam (z 3) (w z)).1 ν) =
          -∫ z in 𝒰.region c, χ z • (unweight lam (z 3) (w z)).2 μ ν) ↔ Φ w = -Ψ w := by
      intro w
      rw [hΦ, hΨ]
      by_cases hμ : μ = 3 <;> simp [unweight, mul_smul, L, L', smul_add, hμ]
    refine (key (v c)).2 (tendsto_nhds_unique (((Φ.continuous.tendsto _).comp (ht c)).congr'
      (Eventually.of_forall fun k => (key (u k c)).1 ((hu k).2.1 c χ h1 h2 h3 μ ν)))
      ((Ψ.continuous.tendsto _).comp (ht c)).neg)
  · obtain ⟨ns, hmono, hns⟩ := (tendstoInMeasure_of_tendsto_Lp (ht c)).exists_seq_tendsto_ae
    obtain ⟨ms, hms', hms⟩ := (tendstoInMeasure_of_tendsto_Lp
      ((ht d).comp hmono.tendsto_atTop)).exists_seq_tendsto_ae
    filter_upwards [hns, 𝒰.ae_comp_change c d hms,
      ae_all_iff.2 fun i => (hu (ns (ms i))).2.2 c d] with z hz hz' hrule hd μ
    have hc := ((continuous_apply μ).comp continuous_fst).tendsto _ |>.comp
      (hz.comp hms'.tendsto_atTop)
    have hdd : ∀ κ, Tendsto (fun i => (u (ns (ms i)) d (𝒰.change c d z)).1 κ) atTop
        (𝓝 ((v d (𝒰.change c d z)).1 κ)) := fun κ =>
      ((continuous_apply κ).comp continuous_fst).tendsto _ |>.comp (hz' hd)
    exact tendsto_nhds_unique (((hc.const_smul _)).congr fun i => hrule i hd μ)
      (tendsto_finsetSum _ fun κ _ => (((𝒰.continuous_carry c d z).tendsto _).comp
        ((hdd κ).const_smul _)).const_smul _)

/-- The conditions on a value pass to limits in square mean. -/
theorem IsWeightedValue.of_tendsto
    {u : ℕ → (c : Fin 𝒰.size) → Lp (Target 𝔸) 2 (volume.restrict (𝒰.region c))}
    {v : (c : Fin 𝒰.size) → Lp (Target 𝔸) 2 (volume.restrict (𝒰.region c))}
    (hu : ∀ k, 𝒰.IsWeightedValue lam fun c => ⇑(u k c))
    (ht : ∀ c, Tendsto (fun k => u k c) atTop (𝓝 (v c))) :
    𝒰.IsWeightedValue lam fun c => ⇑(v c) := by
  have hV : IsClosed ((Submodule.span ℝ (Gauge.lieAlgebra G) : Submodule ℝ 𝔸) : Set 𝔸) :=
    Submodule.closed_of_finiteDimensional _
  have c1 : ∀ μ ν, Continuous fun p : Target 𝔸 => p.1 μ ν := fun μ ν =>
    (continuous_apply ν).comp ((continuous_apply μ).comp continuous_fst)
  have c2 : Continuous fun p : Target 𝔸 => p.2.1 := continuous_fst.comp continuous_snd
  have c3 : Continuous fun p : Target 𝔸 => p.2.2 := continuous_snd.comp continuous_snd
  refine ⟨fun c => ?_, fun c d => ?_⟩
  · obtain ⟨ns, -, hns⟩ := (tendstoInMeasure_of_tendsto_Lp (ht c)).exists_seq_tendsto_ae
    filter_upwards [hns, ae_all_iff.2 fun i => (hu (ns i)).1 c] with z hz hz'
    refine ⟨fun μ ν => ⟨tendsto_nhds_unique (((c1 ν μ).tendsto _).comp hz)
      ((((c1 μ ν).tendsto _).comp hz).neg.congr fun i => ((hz' i).1 μ ν).1.symm), ?_⟩, ?_, ?_⟩
    · exact hV.mem_of_tendsto (((c1 μ ν).tendsto _).comp hz)
        (Eventually.of_forall fun i => ((hz' i).1 μ ν).2)
    · exact hV.mem_of_tendsto ((c2.tendsto _).comp hz)
        (Eventually.of_forall fun i => (hz' i).2.1)
    · exact hV.mem_of_tendsto ((c3.tendsto _).comp hz)
        (Eventually.of_forall fun i => (hz' i).2.2)
  · obtain ⟨ns, hmono, hns⟩ := (tendstoInMeasure_of_tendsto_Lp (ht c)).exists_seq_tendsto_ae
    obtain ⟨ms, hms', hms⟩ := (tendstoInMeasure_of_tendsto_Lp
      ((ht d).comp hmono.tendsto_atTop)).exists_seq_tendsto_ae
    filter_upwards [hns, 𝒰.ae_comp_change c d hms,
      ae_all_iff.2 fun i => (hu (ns (ms i))).2 c d] with z hz hz' hrule hd
    have hc := hz.comp hms'.tendsto_atTop
    have hdd := hz' hd
    have hk := 𝒰.continuous_carry c d z
    refine ⟨fun μ ν => tendsto_nhds_unique
      ((((c1 μ ν).tendsto _).comp hc).const_smul _ |>.congr fun i => (hrule i hd).1 μ ν)
      (tendsto_finsetSum _ fun κ _ => tendsto_finsetSum _ fun l _ => ((hk.tendsto _).comp
        ((((c1 κ l).tendsto _).comp hdd).const_smul _)).const_smul _), ?_, ?_⟩
    · exact tendsto_nhds_unique
        (((c2.tendsto _).comp hc).const_smul _ |>.congr fun i => (hrule i hd).2.1)
        ((hk.tendsto _).comp (((c2.tendsto _).comp hdd).const_smul _))
    · exact tendsto_nhds_unique
        (((c3.tendsto _).comp hc).const_smul _ |>.congr fun i => (hrule i hd).2.2)
        ((hk.tendsto _).comp (((c3.tendsto _).comp hdd).const_smul _))

end Atlas

/-- The representatives of an element satisfy the conditions on jets. -/
theorem isWeightedForm_coe {F : (c : Fin 𝒰.size) →
      Lp (OneJet 𝔸 × OneJet 𝔸) 2 (volume.restrict (𝒰.region c))}
    [CompleteSpace 𝔸] (hF : F ∈ edgeSobolevSubmodule 𝒰 lam) :
    𝒰.IsWeightedForm lam (fun c z => (F c z).1) ∧ 𝒰.IsWeightedForm lam fun c z => (F c z).2 := by
  obtain ⟨j, e, h1, h2⟩ := hF
  exact ⟨h1.congr fun c => (e c).symm.mono fun z hz => congrArg Prod.fst hz,
    h2.congr fun c => (e c).symm.mono fun z hz => congrArg Prod.snd hz⟩

/-- The representatives of an element satisfy the conditions on values. -/
theorem isWeightedValue_coe {F : (c : Fin 𝒰.size) → Lp (Target 𝔸) 2 (volume.restrict (𝒰.region c))}
    (hF : F ∈ edgeLebesgueSubmodule 𝒰 lam) : 𝒰.IsWeightedValue lam fun c => ⇑(F c) := by
  obtain ⟨v, e, h⟩ := hF
  exact h.congr fun c => (e c).symm

variable [FiniteDimensional ℝ 𝔸]

/-- The space `y^λ L²` is closed among the families of square integrable values. -/
theorem isClosed_edgeLebesgueSubmodule :
    IsClosed (edgeLebesgueSubmodule 𝒰 lam : Set ((c : Fin 𝒰.size) →
      Lp (Target 𝔸) 2 (volume.restrict (𝒰.region c)))) :=
  isSeqClosed_iff_isClosed.1 fun _ v hu ht => ⟨fun c => ⇑(v c), fun _ => Filter.EventuallyEq.rfl,
    Atlas.IsWeightedValue.of_tendsto (fun k => isWeightedValue_coe (hu k))
      fun c => (tendsto_pi_nhds.1 ht) c⟩

instance : CompleteSpace (EdgeLebesgue 𝒰 lam) :=
  (isClosed_edgeLebesgueSubmodule (𝒰 := 𝒰) (lam := lam)).completeSpace_coe

variable [CompleteSpace 𝔸]

/-- The space `y^λ H¹₀` is closed among the families of square integrable jets. -/
theorem isClosed_edgeSobolevSubmodule :
    IsClosed (edgeSobolevSubmodule 𝒰 lam : Set ((c : Fin 𝒰.size) →
      Lp (OneJet 𝔸 × OneJet 𝔸) 2 (volume.restrict (𝒰.region c)))) := by
  refine isSeqClosed_iff_isClosed.1 fun u v hu ht => ?_
  set A := fun c : Fin 𝒰.size =>
    (ContinuousLinearMap.fst ℝ (OneJet 𝔸) (OneJet 𝔸)).compLpL 2 (volume.restrict (𝒰.region c))
  set B := fun c : Fin 𝒰.size =>
    (ContinuousLinearMap.snd ℝ (OneJet 𝔸) (OneJet 𝔸)).compLpL 2 (volume.restrict (𝒰.region c))
  have hA : ∀ (c : Fin 𝒰.size) (w : Lp (OneJet 𝔸 × OneJet 𝔸) 2 (volume.restrict (𝒰.region c))),
      (fun z => (w z).1) =ᵐ[volume.restrict (𝒰.region c)] ⇑(A c w) :=
    fun c w => ((ContinuousLinearMap.fst ℝ (OneJet 𝔸) (OneJet 𝔸)).coeFn_compLpL w).symm
  have hB : ∀ (c : Fin 𝒰.size) (w : Lp (OneJet 𝔸 × OneJet 𝔸) 2 (volume.restrict (𝒰.region c))),
      (fun z => (w z).2) =ᵐ[volume.restrict (𝒰.region c)] ⇑(B c w) :=
    fun c w => ((ContinuousLinearMap.snd ℝ (OneJet 𝔸) (OneJet 𝔸)).coeFn_compLpL w).symm
  refine ⟨fun c => ⇑(v c), fun c => Filter.EventuallyEq.rfl, ?_, ?_⟩
  · exact (Atlas.IsWeightedForm.of_tendsto
      (fun k => (isWeightedForm_coe (hu k)).1.congr fun c => hA c (u k c))
      fun c => ((A c).continuous.tendsto _).comp ((tendsto_pi_nhds.1 ht) c)).congr
      fun c => (hA c (v c)).symm
  · exact (Atlas.IsWeightedForm.of_tendsto
      (fun k => (isWeightedForm_coe (hu k)).2.congr fun c => hB c (u k c))
      fun c => ((B c).continuous.tendsto _).comp ((tendsto_pi_nhds.1 ht) c)).congr
      fun c => (hB c (v c)).symm

instance : CompleteSpace (EdgeSobolev 𝒰 lam) :=
  (isClosed_edgeSobolevSubmodule (𝒰 := 𝒰) (lam := lam)).completeSpace_coe

omit [FiniteDimensional ℝ 𝔸] in
/-- The representatives of an element of `y^λ H¹₀` satisfy the conditions on jets. -/
theorem EdgeSobolev.isWeightedForm_rep (f : EdgeSobolev 𝒰 lam) :
    𝒰.IsWeightedForm lam (fun c z => (f.rep c z).1) ∧
      𝒰.IsWeightedForm lam fun c z => (f.rep c z).2 :=
  isWeightedForm_coe f.2

end KapustinWitten
