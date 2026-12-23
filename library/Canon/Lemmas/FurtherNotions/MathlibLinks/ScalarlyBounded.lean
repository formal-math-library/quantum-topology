import Canon.FieldTheory.ConvenientSpace
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# Scalarly bounded sets are bounded

In a locally convex space over the reals a set on which every continuous linear functional is
bounded is bounded in the sense of von Neumann: each neighbourhood of zero absorbs it.  This is
Mackey's theorem, a consequence of the uniform boundedness principle.

## Main results

* `FurtherNotions.MathlibLinks.isScalarlyBounded_strongDual_iff`: for the family of all continuous
  functionals `IsScalarlyBounded` is `Bornology.IsVonNBounded`.
-/

namespace FurtherNotions.MathlibLinks

/-- A set in a seminormed space on which every continuous functional is bounded is bounded. -/
theorem exists_norm_le_of_dual {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {B : Set E}
    (h : ∀ f : StrongDual ℝ E, ∃ C, ∀ x ∈ B, |f x| ≤ C) : ∃ C, ∀ x ∈ B, ‖x‖ ≤ C := by
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun b : B => NormedSpace.inclusionInDoubleDual ℝ E b)
    fun f => by
      obtain ⟨C, hC⟩ := h f
      exact ⟨C, fun b => hC b b.2⟩
  refine ⟨C, fun x hx => ?_⟩
  obtain ⟨g, hg, hgx⟩ := exists_dual_vector'' ℝ x
  have h1 : ‖x‖ = NormedSpace.inclusionInDoubleDual ℝ E x g := hgx.symm
  calc ‖x‖ ≤ ‖NormedSpace.inclusionInDoubleDual ℝ E x g‖ := by rw [← h1]; exact le_abs_self _
    _ ≤ ‖NormedSpace.inclusionInDoubleDual ℝ E x‖ * ‖g‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ C * 1 := mul_le_mul (hC ⟨x, hx⟩) hg (norm_nonneg _) ((norm_nonneg _).trans (hC ⟨x, hx⟩))
    _ = C := mul_one C

/-- A seminorm is bounded on a set as soon as every linear functional that it bounds is. -/
theorem exists_seminorm_le_of_dual {V : Type*} [AddCommGroup V] [Module ℝ V] (p : Seminorm ℝ V)
    {B : Set V}
    (h : ∀ f : V →ₗ[ℝ] ℝ, (∃ C, ∀ x, |f x| ≤ C * p x) → ∃ C, ∀ x ∈ B, |f x| ≤ C) :
    ∃ C, ∀ x ∈ B, p x ≤ C := by
  let _ : SeminormedAddCommGroup V := p.toAddGroupSeminorm.toSeminormedAddCommGroup
  let _ : NormedSpace ℝ V := ⟨fun c x => (map_smul_eq_mul p c x).le⟩
  exact exists_norm_le_of_dual fun f => h f ⟨‖f‖, fun x => f.le_opNorm x⟩

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V]

/-- In a locally convex space a set is bounded under every continuous linear functional exactly
when each neighbourhood of zero absorbs it. -/
theorem isScalarlyBounded_strongDual_iff (B : Set V) :
    IsScalarlyBounded (fun (f : StrongDual ℝ V) (x : V) => f x) B ↔
      Bornology.IsVonNBounded ℝ B := by
  constructor
  · intro hB
    have hp := with_gaugeSeminormFamily (𝕜 := ℝ) (E := V)
    refine hp.isVonNBounded_iff_seminorm_bounded.2 fun i => ?_
    obtain ⟨C, hC⟩ := exists_seminorm_le_of_dual (gaugeSeminormFamily ℝ V i) (B := B)
      fun f ⟨C, hf⟩ => by
        refine hB ⟨f, continuous_of_continuousAt_zero f ?_⟩
        have h0 : Filter.Tendsto (fun x => C * gaugeSeminormFamily ℝ V i x) (nhds 0) (nhds 0) := by
          simpa using ((hp.continuous_seminorm i).tendsto 0).const_mul C
        rw [ContinuousAt, map_zero]
        exact squeeze_zero_norm hf h0
    exact ⟨|C| + 1, by positivity, fun x hx => by linarith [hC x hx, le_abs_self C]⟩
  · intro hB f
    obtain ⟨C, hC⟩ := (NormedSpace.isVonNBounded_iff ℝ).1 (hB.image f) |>.exists_norm_le
    exact ⟨C, fun x hx => hC _ ⟨x, hx, rfl⟩⟩

end FurtherNotions.MathlibLinks
