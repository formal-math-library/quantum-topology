/-
Families of systems of loops whose data have bounds in a growth class.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SliceTerm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.Spread
import Canon.Lemmas.FurtherProofs.InstantonKnot.Uniform.Basic

/-!
# Tempered families of systems of loops

For infinitely many systems of loops the estimates of the functions of their holonomies hold with
constants that grow.  They lie in a growth class if the constants in some simple estimates of the
data do so.

## Main definitions

* `FurtherProofs.InstantonKnot.LoopSystem.IsTempered D S f`: the estimates of the loops and of the
  functions.
* `FurtherProofs.InstantonKnot.LoopSystem.IsTemperedBox D b χ`: the estimates of parts of the
  solid tori.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Set Manifold MeasureTheory Metric

noncomputable section

namespace FurtherProofs.InstantonKnot.LoopSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] [MeasurableSpace N] [BorelSpace N] {T : MetricFrame I N 3}
  {F : QuaternionBundle T} {Λ : Type*} {ι : Λ → Type}

/-- The systems of loops `S α` and the invariant functions `f α` of their holonomies have data with
bounds in the growth class `D`. -/
structure IsTempered [∀ α, Fintype (ι α)] (D : Subalgebra ℝ≥0 (Λ → ℝ≥0))
    (S : ∀ α, LoopSystem F (ι α)) (f : ∀ α, (ι α → ℍ[ℝ]) → ℝ) : Prop where
  contDiff (α : Λ) : ContDiff ℝ ∞ (f α)
  apply_conj (α : Λ) (u : ℍ[ℝ]) : ‖u‖ = 1 → ∀ x, f α (fun j => u * x j * star u) = f α x
  card_mem : (fun α => (Fintype.card (ι α) : ℝ≥0)) ∈ D
  exists_function_le (m : ℕ) : ∃ C ∈ D, ∀ (α : Λ) (x : ι α → ℍ[ℝ]), ‖x‖ ≤ 1 →
    ‖iteratedFDeriv ℝ m (f α) x‖₊ ≤ C α
  norm_monodromy_le (α : Λ) (j : ι α) (y : Plane) : ‖(S α).monodromy j y‖ ≤ 1
  exists_monodromy_le (m : ℕ) : ∃ C ∈ D, ∀ (α : Λ) (j : ι α) (y : Plane),
    ‖iteratedFDeriv ℝ m ((S α).monodromy j) y‖₊ ≤ C α
  exists_form_le (m : ℕ) : ∃ C ∈ D, ∀ (α : Λ) (j : ι α) (A : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]),
    F.forms.cylinder.IsSmooth (fun q : ℝ × N => A q.1 q.2) → ∀ (t : ℝ) (p : ℝ × Plane),
      ‖iteratedFDeriv ℝ m (fun z : ℝ × (ℝ × Plane) => (S α).form j (A z.1) z.2) (t, p)‖ₑ ≤
        C α * F.forms.cylinder.orderSize m (fun q => A q.1 q.2) (t, (S α).loop j p)
  exists_map_le : ∃ C ∈ D, ∀ (α : Λ) (j : ι α),
    (volume.restrict (Icc 0 (5 * Real.pi) ×ˢ closedBall (0 : Plane) 1)).map ((S α).loop j) ≤
      (C α : ℝ≥0∞) • T.volume
  exists_mfderiv_le : ∃ C ∈ D, ∀ (α : Λ) (j : ι α), ∀ p ∈ Icc 0 (5 * Real.pi) ×ˢ closedBall 0 1,
    ∀ v : ℝ × Plane, ∃ c : Fin 3 → ℝ, mfderiv 𝓘(ℝ, ℝ × Plane) I ((S α).loop j) p v =
      ∑ i, c i • T.frame i ((S α).loop j p) ∧ ∀ i, |c i| ≤ C α * ‖v‖
  exists_core_le : ∃ C ∈ D, ∀ (α : Λ) (y : Plane), y ∈ (S α).core → 1 ≤ C α * (1 - ‖y‖)

/-- The boxes `b α` of single loops of the systems `S α` and the functions `χ α` with supports in
the sources of the boxes have bounds in the growth class `D`. -/
structure IsTemperedBox (D : Subalgebra ℝ≥0 (Λ → ℝ≥0)) {S : ∀ α, LoopSystem F (ι α)}
    {k : ∀ α, ι α} (b : ∀ α, Box T ((S α).loop (k α))) (χ : Λ → ℝ × Plane → ℝ) : Prop where
  contDiff (α : Λ) : ContDiff ℝ ∞ (χ α)
  hasCompactSupport (α : Λ) : HasCompactSupport (χ α)
  tsupport_subset (α : Λ) : tsupport (χ α) ⊆ (b α).map.source
  mem_Icc (α : Λ) {p : ℝ × Plane} : p ∈ tsupport (χ α) →
    p.1 ∈ Icc Real.pi (4 * Real.pi + (S α).width)
  mem_core (α : Λ) {p : ℝ × Plane} : p ∈ tsupport (χ α) → p.2 ∈ (S α).core
  exists_spread_le : ∃ C ∈ D, ∀ (α : Λ) (w : ℝ × Plane → ℍ[ℝ]) (R : ℝ≥0∞) (x : N),
    (∀ p ∈ tsupport (χ α), (S α).loop (k α) p = x → ‖w p‖ₑ ≤ R) →
      ‖(S α).spread (b α) (fun p => χ α p • w p) x‖ₑ ≤ C α * R
  exists_orderSize_spread_le (m : ℕ) : ∃ C ∈ D, ∀ (α : Λ) (w : ℝ → ℝ × Plane → ℍ[ℝ]),
    (ContDiff ℝ ∞ fun z : ℝ × (ℝ × Plane) => w z.1 z.2) → ∀ (t : ℝ) (x : N) (R B : ℝ≥0), 1 ≤ R →
      (∀ p ∈ tsupport (χ α), (S α).loop (k α) p = x → ∀ i ≤ m,
        ‖iteratedFDeriv ℝ i (fun z : ℝ × (ℝ × Plane) => w z.1 z.2) (t, p)‖ₑ ≤ B * R ^ i) →
        F.forms.cylinder.orderSize m
          (fun q => (S α).spread (b α) (fun p => χ α p • w q.1 p) q.2) (t, x) ≤ C α * B * R ^ m
  exists_volume_le : ∃ C ∈ D, ∀ α : Λ, T.volume.restrict ((S α).loop (k α) '' tsupport (χ α)) ≤
    (C α : ℝ≥0∞) • (volume.restrict (tsupport (χ α))).map ((S α).loop (k α))

end FurtherProofs.InstantonKnot.LoopSystem
