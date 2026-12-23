/-
Bounds of the terms of families of perturbations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.Universal
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Perturbation

/-!
# Bounds of the terms of a family

The terms of a family of perturbations of the equation of anti-self-duality are perturbations.  The
bounds of their averages are uniform for the parameters near a given one, also if the perturbations
from a Banach space are further parameters.

## Main results

* `FurtherProofs.InstantonKnot.Family.exists_perturbation_bound`: the terms of a family.
* `FurtherProofs.InstantonKnot.Family.exists_universal_bound`: the terms with variable
  perturbations.
-/

open scoped Manifold ContDiff NNReal Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {Λ : Type*} [TopologicalSpace Λ]

/-- The averages have one bound for the parameters near each one. -/
private def IsBoundedNear (Q : Λ → Perturbation F) : Prop :=
  ∀ l₀, ∃ C : ℝ≥0, ∀ᶠ l in 𝓝 l₀, (Q l).majorant.bound ≤ C

private theorem IsBoundedNear.add {Q R : Λ → Perturbation F} (hQ : IsBoundedNear Q)
    (hR : IsBoundedNear R) : IsBoundedNear fun l => Q l + R l := fun l₀ => by
  obtain ⟨C, hC⟩ := hQ l₀
  obtain ⟨D, hD⟩ := hR l₀
  exact ⟨C + D, (hC.and hD).mono fun l h => add_le_add h.1 h.2⟩

private theorem IsBoundedNear.smul {Q : Λ → Perturbation F} (hQ : IsBoundedNear Q) {a : Λ → ℝ}
    (ha : Continuous a) : IsBoundedNear fun l => a l • Q l := fun l₀ => by
  obtain ⟨C, hC⟩ := hQ l₀
  refine ⟨(1 + (‖a l₀‖₊ + 1)) * C, ?_⟩
  filter_upwards [hC, ha.nnnorm.continuousAt.eventually_lt continuousAt_const
    (lt_add_of_pos_right ‖a l₀‖₊ one_pos)] with l h1 h2
  exact mul_le_mul' (add_le_add le_rfl h2.le) h1

private theorem exists_sum {ι : Type*} {R : ι → Λ → Perturbation F} (hR : ∀ i, IsBoundedNear (R i))
    {a : ι → Λ → ℝ} (ha : ∀ i, Continuous (a i)) (s : Finset ι) :
    ∃ Q : Λ → Perturbation F, IsBoundedNear Q ∧
      (∀ l A x, (Q l).toFun A x = ∑ i ∈ s, a i l • (R i l).toFun A x) ∧
        ∀ π : M → ℝ, (∀ i l, (R i l).IsLocalOver π) → ∀ l, (Q l).IsLocalOver π := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨0, fun l₀ => ⟨0, .of_forall fun _ => le_rfl⟩, fun _ _ _ => rfl,
      fun _ _ _ _ _ _ _ => rfl⟩
  | cons i s hi ih =>
    obtain ⟨Q, hQ, h, h'⟩ := ih
    refine ⟨_, ((hR i).smul (ha i)).add hQ, fun l A x => ?_, fun π hπ l f g x hfg =>
      congrArg₂ (· + ·) (congrArg (_ * ·) (hπ i l f g x hfg)) (h' π hπ l f g x hfg)⟩
    rw [Finset.sum_cons, ← h]
    rfl

namespace Family

variable {Λ X Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup X]
  [NormedSpace ℝ X] {ι : Type} [Fintype ι]

/-- **The terms of a family** with bounds for the parameters near each one.  They only depend on the
connection on fibres over which the terms of the family are local. -/
theorem exists_perturbation_bound (P : Family F Λ) : ∃ Q : Λ → Perturbation F,
    (∀ l, (Q l).toFun = P.term l) ∧
      (∀ l₀, ∃ C : ℝ≥0, ∀ᶠ l in 𝓝 l₀, (Q l).majorant.bound ≤ C) ∧
        ∀ π : M → ℝ, P.fixedTerm.IsLocalOver π → (∀ m, (P.localTerm m).IsLocalOver π) →
          ∀ l, (Q l).IsLocalOver π := by
  obtain ⟨Q, hQ, h, h'⟩ := exists_sum (R := fun m _ => P.localTerm m)
    (fun m l₀ => ⟨_, .of_forall fun _ => le_rfl⟩) (fun m => (P.contDiff_coefficient m).continuous)
      Finset.univ
  exact ⟨fun l => P.fixedTerm + Q l, fun l => funext fun A => funext fun x =>
    congrArg (P.fixedTerm.toFun A x + ·) (h l A x),
      IsBoundedNear.add (fun l₀ => ⟨_, .of_forall fun _ => le_rfl⟩) hQ,
        fun π h0 hπ l f g x hfg => congrArg₂ (· + ·) (h0 f g x hfg)
          (h' π (fun m _ => hπ m) l f g x hfg)⟩

/-- **The terms with variable perturbations** with bounds for the parameters near each one. -/
theorem exists_universal_bound [BoundarylessManifold I M] (P : Family F Λ)
    (D : PerturbationSpace F X) {b : ι → Λ → ℝ} (hb : ∀ i, Continuous (b i))
    (c : Λ → (M → FormSpace) → Φ) : ∃ Q : Λ × (ι → X) → Perturbation F,
      (∀ l, (Q l).toFun = (P.universal D b c).term l) ∧
        ∀ l₀, ∃ C : ℝ≥0, ∀ᶠ l in 𝓝 l₀, (Q l).majorant.bound ≤ C := by
  obtain ⟨Q, hQ, h, -⟩ := P.exists_perturbation_bound
  have h1 (i : ι) : IsBoundedNear fun l : Λ × (ι → X) => D.perturbation (l.2 i) := fun l₀ => by
    refine ⟨(1 + (‖l₀.2 i‖₊ + 1)) * ∑' j, (D.term j).majorant.bound, ?_⟩
    have h2 : Continuous fun l : Λ × (ι → X) => ‖l.2 i‖₊ := by fun_prop
    filter_upwards [h2.continuousAt.eventually_lt continuousAt_const
      (lt_add_of_pos_right ‖l₀.2 i‖₊ one_pos)] with l hl
    exact (NNReal.tsum_mul_left (1 + ‖l.2 i‖₊) _).trans_le
      (mul_le_mul' (add_le_add le_rfl hl.le) le_rfl)
  obtain ⟨R, hR, h', -⟩ := exists_sum h1 (fun i => (hb i).comp continuous_fst) Finset.univ
  refine ⟨fun l => Q l.1 + R l, fun l => funext fun A => funext fun x => ?_,
    IsBoundedNear.add (fun l₀ => ?_) hR⟩
  · refine (congrArg₂ (· + ·) (congrFun₂ (hQ l.1) A x) (h' l A x)).trans ?_
    simp [Finset.sum_apply]
  · obtain ⟨C, hC⟩ := h l₀.1
    exact ⟨C, continuous_fst.continuousAt.eventually hC⟩

end Family

end FurtherProofs.InstantonKnot
