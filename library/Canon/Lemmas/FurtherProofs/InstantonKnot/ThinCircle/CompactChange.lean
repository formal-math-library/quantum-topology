/-
Energy and changes of a connection with compact support.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Transgression
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.Sum

/-!
# Changes with compact support

The energy of a connection on a manifold with cylindrical ends, up to a late time, does not see
changes with compact support.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.eventually_energy_add_eq`.
-/

open scoped ContDiff Topology
open Set Filter MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {A : M → FormSpace}

/-- **The energy does not see changes with compact support.** -/
theorem QuaternionBundle.Ends.eventually_energy_add_eq {κ : Type*} [Fintype κ]
    {N : κ → SliceDatum I'} {ε : κ → ℝ} (W : F.Ends N ε) (hA : F.IsConnection A) {b : M → FormSpace}
    (hb : F.IsConnection b) (hc : HasCompactSupport b) :
    ∀ᶠ R in atTop, W.energy (A + b) R = W.energy A R := by
  have : SigmaCompactSpace M := ⟨⟨fun m => {x | W.time x ≤ m}, fun m =>
    W.isEndSystem.isCompact_le m, eq_univ_of_forall fun x =>
      mem_iUnion.2 (exists_nat_ge (W.time x))⟩⟩
  obtain ⟨R₀, hR₀⟩ := hc.isCompact.exists_bound_of_continuousOn
    W.isEndSystem.contMDiff.continuous.continuousOn
  filter_upwards [eventually_gt_atTop (max R₀ 0)] with R hR
  obtain ⟨h1, h2⟩ := max_lt_iff.1 hR
  have h3 {x : M} (hx : R ≤ W.time x) : x ∉ tsupport b := fun h =>
    (((le_abs_self _).trans (hR₀ x h)).trans_lt h1).not_ge hx
  have hAb := hA.add hb
  have h4 := (integral_chargeDensity_sub_eq_zero (F := F) hA hAb (by simpa using hc)).2
  have h5 {B : M → FormSpace} (hB : F.IsConnection B) :
      IntegrableOn (F.chargeDensity B) {x | W.time x ≤ R} T.volume :=
    (continuous_chargeDensity hB).continuousOn.integrableOn_compact (W.isEndSystem.isCompact_le R)
  have h6 : ∫ x in {x | W.time x ≤ R}, F.chargeDensity (A + b) x ∂T.volume =
      ∫ x in {x | W.time x ≤ R}, F.chargeDensity A x ∂T.volume := by
    rw [← sub_eq_zero, ← integral_sub (h5 hAb) (h5 hA),
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_, h4]
    have h7 : A + b =ᶠ[𝓝 x] A := by
      filter_upwards [(isClosed_tsupport b).isOpen_compl.mem_nhds (h3 (not_le.1 hx).le)] with y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
    rw [chargeDensity_congr h7, sub_self]
  rw [energy, energy, h6]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have h7 (y : (N k).Slice) : b ((W.toEnd k).toEnd.map (ε k * R, y)) = 0 := by
    have h8 : ε k * (ε k * R) = R := by rw [← mul_assoc, W.sign_mul_self, one_mul]
    refine image_eq_zero_of_notMem_tsupport (h3 ((W.isEndSystem.apply_map k (ε k * R, y)
      (((W.endAt k).mem_source_map _).2 ?_)).trans h8).ge)
    rwa [h8]
  have h8 : (W.toEnd k).slice (A + b) (ε k * R) = (W.toEnd k).slice A (ε k * R) := funext fun y =>
    PiLp.ext fun i => (congrArg (fun a : FormSpace => (A _ + a) i.succ) (h7 y)).trans (add_zero _)
  rw [h8]

end FurtherProofs.InstantonKnot
