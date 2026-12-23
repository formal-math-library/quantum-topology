/-
The gradient of a function of holonomies in a box is a smooth field.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Uniform.BoxField

/-!
# Smooth fields in a box

In a box, the gradient of an invariant function of the holonomies of one system of loops is a smooth
field of one-forms that depends on the connection.

## Main result

* `FurtherProofs.InstantonKnot.LoopSystem.exists_isSmoothTerm`.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.LoopSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] [MeasurableSpace N] [BorelSpace N] {T : MetricFrame I N 3}
  {F : QuaternionBundle T} {ι : Type} (S : LoopSystem F ι) [Fintype ι] [DecidableEq ι]
  {f : (ι → ℍ[ℝ]) → ℝ} {k : ι} (b : Box T (S.loop k)) {χ : ℝ × Plane → ℝ}

/-- **The gradient in a box** is a smooth slice field, with averages in the solid tori. -/
theorem exists_isSmoothTerm [T2Space N] [BoundarylessManifold I N] [SigmaCompactSpace N]
    (hf : ContDiff ℝ ∞ f) (hinv : ∀ u : ℍ[ℝ], ‖u‖ = 1 → ∀ x, f (fun k => u * x k * star u) = f x)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχb : tsupport χ ⊆ b.map.source)
    (hχt : ∀ p ∈ tsupport χ, p.1 ∈ Icc Real.pi (4 * Real.pi + S.width))
    (hχS : ∀ p ∈ tsupport χ, p.2 ∈ S.core) :
    ∃ P : SliceField F, (P.IsSmoothTerm ∧ DependsOn P.majorant.toFun S.tori) ∧
      ∀ A, P.toFun A = S.spread b fun p => χ p • S.field f k A p := by
  have hS : tsupport χ ⊆ S.domain := fun p hp => S.mem_domain
    ⟨(neg_nonpos.2 S.width_pos.le).trans (Real.pi_pos.le.trans (hχt p hp).1), (hχt p hp).2⟩
    (hχS p hp)
  have h1 : IsTemperedBox (⊤ : Subalgebra ℝ≥0 (Unit → ℝ≥0)) (fun _ => b) fun _ => χ :=
    { contDiff := fun _ => hχ
      hasCompactSupport := fun _ => hχc
      tsupport_subset := fun _ => hχb
      mem_Icc := fun _ p => hχt p
      mem_core := fun _ p => hχS p
      exists_spread_le :=
        let ⟨C, hC⟩ := S.exists_enorm_spread_smul_le b hχ hχc hχb
        ⟨fun _ => C, Algebra.mem_top, fun _ => hC⟩
      exists_orderSize_spread_le := fun m =>
        let ⟨C, hC⟩ := S.exists_orderSize_spread_smul_le b hχ hχc hχb hS m
        ⟨fun _ => C, Algebra.mem_top, fun _ => hC⟩
      exists_volume_le :=
        let ⟨C, _, hC⟩ := b.exists_restrict_image_le (S.contMDiff_loop k).continuous hχc hχb
        ⟨fun _ => C, Algebra.mem_top, fun _ => hC⟩ }
  have h2 (p) (hp : p ∈ tsupport χ) : 0 < 1 - ‖p.2‖ := sub_pos.2 (S.norm_lt (hχS p hp))
  obtain ⟨C, hC⟩ := hχc.isCompact.exists_bound_of_continuousOn (f := fun p => (1 - ‖p.2‖)⁻¹)
    ((continuous_const.sub continuous_snd.norm).continuousOn.inv₀ fun p hp => (h2 p hp).ne')
  obtain ⟨P, hP, -⟩ := (S.isEstimated hf hinv k).exists_sliceField h1 ⟨fun _ => C.toNNReal,
    Algebra.mem_top, fun _ p hp => (inv_mul_cancel₀ (h2 p hp).ne').ge.trans
      (mul_le_mul_of_nonneg_right ((le_abs_self _).trans ((hC p hp).trans (Real.le_coe_toNNReal C)))
        (h2 p hp).le)⟩
  exact ⟨P (), ⟨(hP ()).1, (hP ()).2.1⟩, (hP ()).2.2⟩

end FurtherProofs.InstantonKnot.LoopSystem
