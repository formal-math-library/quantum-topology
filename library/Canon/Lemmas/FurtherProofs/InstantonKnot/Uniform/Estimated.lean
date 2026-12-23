/-
Families of systems of loops whose estimates have constants in a growth class.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.FormOrder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.LoopConstant
import Canon.Lemmas.FurtherProofs.InstantonKnot.Uniform.FieldMap

/-!
# Estimates of systems of loops

The gradients of the functions of holonomies are bounded in terms of the constants in some estimates
of the loops, of the forms along the loops and of the gradients as functions of paths.  For one
system there are such constants.  For a tempered family of systems they lie in the growth class.

## Main definition

* `FurtherProofs.InstantonKnot.LoopSystem.IsEstimated D S f k`: these estimates, with constants in
  a growth class.

## Main results

* `FurtherProofs.InstantonKnot.LoopSystem.isEstimated`: one system.
* `FurtherProofs.InstantonKnot.LoopSystem.IsTempered.isEstimated`: tempered families.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Set Manifold MeasureTheory Metric

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Finitely many families of constants in a growth class have a common bound there. -/
theorem exists_growth_ge {Λ : Type*} {D : Subalgebra ℝ≥0 (Λ → ℝ≥0)} {s : Set (Λ → ℝ≥0)}
    (hs : s.Finite) (hD : s ⊆ D) : ∃ C ∈ D, ∀ c ∈ s, c ≤ C :=
  ⟨∑ c ∈ hs.toFinset, c, D.sum_mem fun _ hc => hD (hs.mem_toFinset.1 hc), fun _ hc =>
    Finset.single_le_sum (f := id) (fun _ _ => zero_le) (hs.mem_toFinset.2 hc)⟩

namespace LoopSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] [MeasurableSpace N] [BorelSpace N] {T : MetricFrame I N 3}
  {F : QuaternionBundle T}

/-- The systems of loops `S α` and the gradients of the functions `f α` of their holonomies along
the loops `k α` have estimates with constants in the growth class `D`. -/
structure IsEstimated {Λ : Type*} {ι : Λ → Type} [∀ α, Fintype (ι α)] [∀ α, DecidableEq (ι α)]
    (D : Subalgebra ℝ≥0 (Λ → ℝ≥0)) (S : ∀ α, LoopSystem F (ι α)) (f : ∀ α, (ι α → ℍ[ℝ]) → ℝ)
    (k : ∀ α, ι α) : Prop where
  contDiff (α : Λ) : ContDiff ℝ ∞ (f α)
  card_mem : (fun α => (Fintype.card (ι α) : ℝ≥0)) ∈ D
  exists_hasLoopBound : ∃ C ∈ D, ∀ α j, HasLoopBound T ((S α).loop j) (5 * Real.pi) (C α)
  exists_isFormBound (m : ℕ) : ∃ C ∈ D, ∀ α, (S α).IsFormBound m (C α)
  hasUniformDerivs_fieldMap (n : ℕ) : HasUniformDerivs D n fun α => (S α).fieldMap (f α) (k α)
  exists_norm_mul_carried_sub_le : ∃ C ∈ D, ∀ (α : Λ) (φ φ' z z' : ℍ[ℝ]) (x x' : ι α → ℍ[ℝ]),
    ‖z‖ = 1 → ‖z'‖ = 1 → (∀ j, ‖x j‖ = 1) → (∀ j, ‖x' j‖ = 1) →
      ‖φ' * (z * holonomyWeight (f α) (k α) x * star z) -
          z' * holonomyWeight (f α) (k α) x' * star z' * φ'‖ ≤
        C α * (‖φ' * z - z' * φ‖ + ∑ j, ‖φ * x j - x' j * φ‖)

/-- **One system of loops** has estimates. -/
theorem isEstimated [T2Space N] [BoundarylessManifold I N] {ι : Type} [Fintype ι] [DecidableEq ι]
    (S : LoopSystem F ι) {f : (ι → ℍ[ℝ]) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hinv : ∀ u : ℍ[ℝ], ‖u‖ = 1 → ∀ x, f (fun k => u * x k * star u) = f x) (k : ι) :
    IsEstimated (⊤ : Subalgebra ℝ≥0 (Unit → ℝ≥0)) (fun _ => S) (fun _ => f) fun _ => k where
  contDiff _ := hf
  card_mem := Algebra.mem_top
  exists_hasLoopBound :=
    let ⟨C, hC⟩ := InstantonKnot.exists_hasLoopBound T S.contMDiff_loop
      (fun j _ hp => S.injective_mfderiv j hp) (5 * Real.pi)
    ⟨fun _ => C, Algebra.mem_top, fun _ => hC⟩
  exists_isFormBound m :=
    let ⟨C, hC⟩ := S.exists_isFormBound m
    ⟨fun _ => C, Algebra.mem_top, fun _ => hC⟩
  hasUniformDerivs_fieldMap n := (S.hasBoundedDerivs_fieldMap k hf n).uniform
  exists_norm_mul_carried_sub_le :=
    let ⟨C, hC0, hC⟩ := InstantonKnot.exists_norm_mul_carried_sub_le hf hinv k
    ⟨fun _ => ⟨C, hC0⟩, Algebra.mem_top, fun _ => hC⟩

variable {Λ : Type*} {ι : Λ → Type} [∀ α, Fintype (ι α)] [∀ α, DecidableEq (ι α)]
  {D : Subalgebra ℝ≥0 (Λ → ℝ≥0)} {S : ∀ α, LoopSystem F (ι α)} {f : ∀ α, (ι α → ℍ[ℝ]) → ℝ}

/-- **Tempered families of systems** have estimates in the growth class. -/
theorem IsTempered.isEstimated (h : IsTempered D S f) (k : ∀ α, ι α) : IsEstimated D S f k where
  contDiff := h.contDiff
  card_mem := h.card_mem
  exists_hasLoopBound := by
    obtain ⟨C₁, hC₁, h₁⟩ := h.exists_map_le
    obtain ⟨C₂, hC₂, h₂⟩ := h.exists_mfderiv_le
    refine ⟨1 + C₁ + C₂, D.add_mem (D.add_mem D.one_mem hC₁) hC₂, fun α j =>
      ⟨(S α).contMDiff_loop j, le_self_add.trans le_self_add, (h₁ α j).trans ?_, fun p hp v => ?_⟩⟩
    · gcongr
      exact le_add_self.trans le_self_add
    · obtain ⟨a, ha, haC⟩ := h₂ α j p hp v
      refine ⟨a, ha, fun i => (haC i).trans ?_⟩
      gcongr
      exact le_add_self
  exists_isFormBound := h.exists_form_le
  hasUniformDerivs_fieldMap := h.hasUniformDerivs_fieldMap k
  exists_norm_mul_carried_sub_le := h.exists_norm_mul_carried_sub_le k

/-- Bounds of the forms along the loops up to an order. -/
theorem IsEstimated.exists_forall_isFormBound {k : ∀ α, ι α} (h : IsEstimated D S f k) (m : ℕ) :
    ∃ C ∈ D, ∀ α, ∀ i ≤ m, (S α).IsFormBound i (C α) := by
  choose C hC h' using h.exists_isFormBound
  refine ⟨∑ i ∈ Finset.range (m + 1), C i, D.sum_mem fun i _ => hC i, fun α i hi =>
    (h' i α).mono ?_⟩
  rw [Finset.sum_apply]
  exact Finset.single_le_sum (f := fun i => C i α) (fun _ _ => zero_le)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hi))

end LoopSystem

end FurtherProofs.InstantonKnot
