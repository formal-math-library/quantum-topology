/-
A smooth extension of the identity of a compact group of matrices with tangent differential.
-/
import Canon.Lemmas.WittenVolume.SmoothLog
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Extending the identity of a group of unitary elements

A compact group of unitary elements of a C⋆-algebra has a smooth map of the algebra to itself that
is the identity on the group and whose differential at the group takes its values in the tangent
spaces.  Composed with a Sobolev loop in the group it shows that the logarithmic derivative of the
loop takes its values in the Lie algebra.

## Main results

* `LoopGauge.mem_lieAlgebra_of_hasDerivAt`: velocities at one of curves in a closed group.
* `LoopGauge.exists_tangentExtension`: the extension.
-/

open Filter Function Topology NormedSpace Set
open scoped ContDiff Manifold

noncomputable section

namespace LoopGauge

variable {A : Type*} [CStarAlgebra A] [FiniteDimensional ℝ A]

/-- The velocity at one of a curve in a closed group is in the Lie algebra. -/
theorem mem_lieAlgebra_of_hasDerivAt {K : Submonoid A} (hcl : IsClosed (K : Set A))
    (hinv : ∀ g ∈ K, ∃ h ∈ K, g * h = 1) {c : ℝ → A} {X : A}
    (hc : ∀ᶠ δ in 𝓝 0, c δ ∈ K) (h0 : c 0 = 1) (hd : HasDerivAt c X 0) :
    X ∈ Gauge.lieAlgebra K := by
  obtain ⟨𝔤, h𝔤⟩ := Gauge.exists_submodule_lieAlgebra hcl
  obtain ⟨log, hmem, hlog1, -, hexp, hdiff⟩ := Gauge.exists_log hcl hinv 𝔤 h𝔤
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  have hct : Tendsto c (𝓝 0) (𝓝 1) := h0 ▸ hd.continuousAt
  have hl : HasDerivAt (fun δ => log (c δ)) (fderiv ℝ log 1 X) 0 :=
    hdiff.self_of_nhds.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd h0.symm
  have hl' : HasDerivAt (fun δ => exp (log (c δ))) (fderiv ℝ log 1 X) 0 := by
    have he : HasFDerivAt (exp : A → A) (1 : A →L[ℝ] A) (0 : A) :=
      (hasStrictFDerivAt_exp_zero (𝕂 := ℝ)).hasFDerivAt
    exact he.comp_hasDerivAt_of_eq 0 hl (by rw [h0, hlog1])
  have heq : c =ᶠ[𝓝 0] fun δ => exp (log (c δ)) := by
    filter_upwards [hct.eventually hexp, hc] with δ h1 h2 using (h1 h2).symm
  have hX : X = fderiv ℝ log 1 X := hd.unique (hl'.congr_of_eventuallyEq heq)
  rw [hX, ← h𝔤]
  refine (𝔤.closed_of_finiteDimensional).mem_of_tendsto hl.tendsto_slope
    (Eventually.of_forall fun δ => ?_)
  rw [slope_def_module]
  exact 𝔤.smul_mem _ (𝔤.sub_mem (hmem _) (hmem _))

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] {ι : G →* A}

/-- **The extension.** -/
theorem exists_tangentExtension (hι : Continuous ι) (hinj : Injective ι)
    (hu : ∀ g, ι g ∈ unitary A) :
    ∃ P : A → A, ContDiff ℝ ∞ P ∧ (∀ g, P (ι g) = ι g) ∧
      ∀ g w, fderiv ℝ P (ι g) w * star (ι g) ∈ Gauge.lieAlgebra (MonoidHom.mrange ι) := by
  have hrange : IsCompact (range ι) := isCompact_range hι
  have hcl : IsClosed (MonoidHom.mrange ι : Set A) := by
    simpa using hrange.isClosed
  have hinv : ∀ x ∈ MonoidHom.mrange ι, ∃ y ∈ MonoidHom.mrange ι, x * y = 1 := by
    rintro _ ⟨g, rfl⟩
    exact ⟨ι g⁻¹, ⟨g⁻¹, rfl⟩, by rw [← map_mul, mul_inv_cancel, map_one]⟩
  have hstar : ∀ g, star (ι g) = ι g⁻¹ := fun g =>
    left_inv_eq_right_inv (Unitary.mem_iff.1 (hu g)).1
      (by rw [← map_mul, mul_inv_cancel, map_one])
  obtain ⟨𝔤, h𝔤⟩ := Gauge.exists_submodule_lieAlgebra hcl
  let bs := Module.finBasis ℝ 𝔤
  have hec : ∀ w, ∃ z, ι z = exp (WittenVolume.ofCoordCLM bs w) := fun w => by
    have h := (h𝔤 (WittenVolume.ofCoordCLM bs w)).1 (bs.equivFun.symm w).2 1
    rwa [one_smul] at h
  choose ec hec using hec
  obtain ⟨O, U, lg, hO, h1O, -, -, hlg, -, hlgι⟩ :=
    WittenVolume.exists_smoothLog hι hinj h𝔤 bs hec
  let V : G → Set A := fun g => (fun x => star (ι g) * x) ⁻¹' O
  have hV : ∀ g, IsOpen (V g) := fun g => hO.preimage (continuous_const.mul continuous_id)
  obtain ⟨S, hS⟩ := hrange.elim_finite_subcover V hV (by
    rintro _ ⟨g, rfl⟩
    exact mem_iUnion.2 ⟨g, by simpa [V, (Unitary.mem_iff.1 (hu g)).1] using h1O⟩)
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, A) hrange.isClosed
    (fun i : S => V i) (fun i => hV i) fun x hx => by
      obtain ⟨g, hgS, hg⟩ := mem_iUnion₂.1 (hS hx)
      exact mem_iUnion.2 ⟨⟨g, hgS⟩, hg⟩
  let r : S → A → A := fun i x =>
    ι i * exp (WittenVolume.ofCoordCLM bs (lg (star (ι i) * x)))
  have hr : ∀ i, ContDiffOn ℝ ∞ (r i) (V i) := fun i => contDiffOn_const.mul
    ((WittenVolume.contDiff_exp_ofCoord bs).comp_contDiffOn
      (hlg.comp (contDiff_const.mul contDiff_id).contDiffOn fun x hx => hx))
  have hrι : ∀ (i : S) (g : G), ι g ∈ V i → r i (ι g) = ι g := fun i g hg => by
    have hg' : ι ((i : G)⁻¹ * g) ∈ O := by rwa [map_mul, ← hstar]
    have h := (hlgι _ hg').2
    show ι i * exp (WittenVolume.ofCoordCLM bs (lg (star (ι i) * ι g))) = ι g
    rw [hstar, ← map_mul, ← hec, h, ← map_mul, mul_inv_cancel_left]
  have hρc : ∀ i, ContDiff ℝ ∞ (ρ i) := fun i => (ρ i).contMDiff.contDiff
  refine ⟨fun x => ∑ i, ρ i x • r i x, ?_, fun g => ?_, fun g w => ?_⟩
  · refine ContDiff.sum fun i _ => contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x ∈ tsupport (ρ i)
    · exact (hρc i).contDiffAt.smul ((hr i).contDiffAt ((hV i).mem_nhds (hρ i hx)))
    · exact (contDiffAt_const (c := (0 : A))).congr_of_eventuallyEq
        ((notMem_tsupport_iff_eventuallyEq.1 hx).mono fun y hy => by simp [hy])
  · have h1 : ∑ i, ρ i (ι g) = 1 := by
      rw [← finsum_eq_sum_of_fintype]
      exact ρ.sum_eq_one (mem_range_self g)
    calc ∑ i, ρ i (ι g) • r i (ι g) = ∑ i, ρ i (ι g) • ι g := by
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases h0 : ρ i (ι g) = 0
          · simp [h0]
          · rw [hrι i g (hρ i (subset_tsupport _ h0))]
      _ = ι g := by rw [← Finset.sum_smul, h1, one_smul]
  have hsum : fderiv ℝ (fun x => ∑ i, ρ i x) (ι g) = 0 := by
    refine IsLocalMax.fderiv_eq_zero (Eventually.of_forall fun x => ?_)
    show ∑ i, ρ i x ≤ ∑ i, ρ i (ι g)
    rw [← finsum_eq_sum_of_fintype, ← finsum_eq_sum_of_fintype]
    exact (ρ.sum_le_one x).trans (ρ.sum_eq_one (mem_range_self g)).ge
  have hterm : ∀ i, ∃ D : A →L[ℝ] A, HasFDerivAt (fun x => ρ i x • r i x)
      (ρ i (ι g) • D + (fderiv ℝ (ρ i) (ι g)).smulRight (ι g)) (ι g) ∧
      D w * star (ι g) ∈ 𝔤 := fun i => by
    by_cases h0 : ρ i (ι g) = 0
    · refine ⟨0, ?_, by simp⟩
      have hmin : fderiv ℝ (ρ i) (ι g) = 0 := IsLocalMin.fderiv_eq_zero
        (Eventually.of_forall fun x => by rw [h0]; exact ρ.nonneg i x)
      by_cases hx : ι g ∈ tsupport (ρ i)
      · refine (((hρc i).differentiable (by simp) _).hasFDerivAt.smul
          (((hr i).contDiffAt ((hV i).mem_nhds (hρ i hx))).differentiableAt (by simp)
            ).hasFDerivAt).congr_fderiv ?_
        ext v
        simp [h0, hmin]
      · refine ((hasFDerivAt_const (0 : A) (ι g)).congr_of_eventuallyEq
          ((notMem_tsupport_iff_eventuallyEq.1 hx).mono fun y hy => by simp [hy])).congr_fderiv ?_
        ext v
        simp [h0, hmin]
    have hgV : ι g ∈ V i := hρ i (subset_tsupport _ h0)
    have hD : HasFDerivAt (r i) (fderiv ℝ (r i) (ι g)) (ι g) :=
      (((hr i).contDiffAt ((hV i).mem_nhds hgV)).differentiableAt (by simp)).hasFDerivAt
    refine ⟨fderiv ℝ (r i) (ι g),
      (((hρc i).differentiable (by simp) _).hasFDerivAt.smul hD).congr_fderiv
        (by rw [hrι i g hgV]), ?_⟩
    rw [h𝔤]
    have hline : HasDerivAt (fun δ : ℝ => r i (ι g + δ • w) * star (ι g))
        (fderiv ℝ (r i) (ι g) w * star (ι g)) 0 :=
      (hD.comp_hasDerivAt_of_eq 0 (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (ι g))
        (by simp) |>.congr_deriv (by simp)).mul_const _
    refine mem_lieAlgebra_of_hasDerivAt hcl hinv (Eventually.of_forall fun δ => ?_)
      (by simp [hrι i g hgV, (Unitary.mem_iff.1 (hu g)).2]) hline
    simp only [r, ← hec, hstar, ← map_mul]
    exact ⟨_, rfl⟩
  choose D hD hDmem using hterm
  have hall := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => hD i
  rw [hall.fderiv]
  have hlin : (∑ i, fderiv ℝ (ρ i) (ι g)) = 0 := by
    rw [← hsum, fderiv_fun_sum fun i _ => (hρc i).differentiable (by simp) _]
  simp only [FunLike.coe_sum, Finset.sum_apply, _root_.add_apply,
    ContinuousLinearMap.smulRight_apply, Finset.sum_add_distrib, ← Finset.sum_smul,
    ← _root_.sum_apply, hlin, _root_.zero_apply, zero_smul, add_zero,
    FunLike.coe_smul, Pi.smul_apply, Finset.sum_mul, smul_mul_assoc]
  rw [← h𝔤]
  exact 𝔤.sum_mem fun i _ => 𝔤.smul_mem _ (hDmem i)

end LoopGauge
