/-
Perturbations which act on all flat connections.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Critical
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceFieldSum

/-!
# A lower bound at flat connections

The flat connections on a bundle over a closed orbifold of dimension three are compact up to gauge
transformations.  So if the gradient of a perturbation vanishes at none of them, it is bounded below.

## Main result

* `FurtherProofs.Orbifold.SliceTerm.exists_forall_le_norm`
-/

open scoped Manifold Quaternion NNReal
open Filter MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N]
  [BorelSpace N] [CompactSpace N] [T2Space N] [ConnectedSpace N] {T : MetricFrame I N 3}
  {F : QuaternionBundle T}

/-- **A lower bound** for the gradient of a perturbation at flat connections. -/
theorem SliceTerm.exists_forall_le_norm (S : SliceTerm F)
    (h : ∀ A, (0 : SliceTerm F).IsCritical A → S.toFun A ≠ 0) :
    ∃ c > 0, ∀ A, (0 : SliceTerm F).IsCritical A → ∃ x, c ≤ ‖S.toFun A x‖ := by
  by_contra! hcon
  choose B hB hBS using fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  obtain ⟨A, hA, hlim⟩ := (0 : SliceTerm F).exists_isCritical (l := hyperfilter ℕ)
    (fun n => (hB n).1) fun ε hε => .of_forall fun n x => by
      rw [((0 : SliceTerm F).isCritical_iff.1 (hB n)).2 x, norm_zero]
      exact hε.le
  obtain ⟨x, hx⟩ := Function.ne_iff.1 (h A hA)
  have hx : 0 < ‖S.toFun A x‖₊ := nnnorm_pos.2 hx
  have hx' : 0 < ‖S.toFun A x‖ := hx
  set m : ℝ≥0 := ‖S.toFun A x‖₊ / 2 / (S.bound + 1)
  have hm : m * (S.bound + 1) = ‖S.toFun A x‖ / 2 := div_mul_cancel₀ _ (by positivity)
  obtain ⟨n, ⟨u, hu, huA⟩, hn⟩ := ((hlim m (by positivity)).and
    (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const
      (half_pos hx')).filter_mono Nat.hyperfilter_le_atTop)).exists
  have h1 : ‖S.toFun (F.gaugeTransform u (B n)) x‖ = ‖S.toFun (B n) x‖ := by
    have hu1 : ‖u x‖ = 1 := hu.2 x
    simp only [PiLp.norm_eq_of_L2, S.toFun_gaugeTransform (hB n).1 hu, norm_mul, norm_inv, hu1,
      inv_one, one_mul, mul_one]
  have h2 := (SliceTerm.enorm_toFun_add_sub_le (S := S) hA.1
    (((hB n).1.gaugeTransform hu).sub hA.1) x).trans
      (S.majorant_le (c := m) (fun y => enorm_le_coe.2 (huA y)) x)
  rw [add_sub_cancel, ← ENNReal.coe_mul] at h2
  have h3 : ‖S.toFun (F.gaugeTransform u (B n)) x - S.toFun A x‖ ≤ m * S.bound := enorm_le_coe.1 h2
  have h4 : 0 ≤ (m : ℝ) := m.2
  linarith [hBS n x, norm_sub_norm_le (S.toFun A x) (S.toFun (F.gaugeTransform u (B n)) x),
    norm_sub_rev (S.toFun A x) (S.toFun (F.gaugeTransform u (B n)) x)]

end FurtherProofs.Orbifold
