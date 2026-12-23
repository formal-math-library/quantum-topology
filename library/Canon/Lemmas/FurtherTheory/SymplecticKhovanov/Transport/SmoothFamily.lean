import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.Lines
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Tame families over paths are smooth families

Over a smooth path in the base of a tame family the members form a smooth family of complex
submanifolds, and the sublevel sets of the norm in it are compact.  If the path leaves the base at
its end, the points of the last member where the equation is not regular are critical.

## Main results

* `SeidelSmith.Transport.IsTameFamily.isSmoothFamilyAt`
* `SeidelSmith.Transport.IsTameFamily.isCompact_sublevel`
* `SeidelSmith.Transport.IsTameFamily.isRelativeVanishingCycle`
-/

open EmbeddedKahler Function Set Filter Topology
open scoped ContDiff InnerProductSpace

namespace SeidelSmith.Transport.IsTameFamily

variable {B E W : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup W] [NormedSpace ℂ W]
  {G : B × E → W} {O : Set B} {β : ℝ → B}

section Equation

variable [FiniteDimensional ℂ W] (h : IsTameFamily G O) (hβ : ContDiff ℝ ∞ β) {s : ℝ} {y : E}
include h hβ

/-- The members over a smooth path have equations, which are independent where that of the family
is regular. -/
theorem exists_isEquationAt (s : ℝ) (y : E) (I : Set ℝ) :
    ∃ (k : ℕ) (g : ℝ × E → Fin k → ℂ), IsEquationAt (fun s => level G (β s)) I s y g ∧
      ∀ t x, Surjective (fderiv ℂ (fun x => g (t, x)) x) ↔ Surjective (slope G (β t, x)) := by
  let e : W ≃L[ℂ] (Fin (Module.finrank ℂ W) → ℂ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  have he : ContDiff ℝ ∞ e := e.contDiff.restrict_scalars ℝ
  refine ⟨_, fun p => e (G (β p.1, p.2)), .of_forall fun p => ⟨?_, ?_, fun _ => ?_⟩, fun t x => ?_⟩
  · exact (he.comp (h.contDiff.comp ((hβ.comp contDiff_fst).prodMk contDiff_snd))).contDiffAt
  · exact e.differentiableAt.comp p.2 (h.differentiable (β p.1) p.2)
  · exact (map_eq_zero_iff e e.injective).symm
  · have h1 : HasFDerivAt (fun x => e (G (β t, x))) _ x :=
      e.hasFDerivAt.comp x (h.differentiable (β t) x).hasFDerivAt
    rw [h1.fderiv]
    exact Surjective.of_comp_iff' e.bijective _

/-- Near its points over the base the members over a smooth path form a smooth family. -/
theorem isSmoothFamilyAt (hs : β s ∈ O) (hy : y ∈ level G (β s)) (I : Set ℝ) :
    IsSmoothFamilyAt (fun s => level G (β s)) I s y := by
  obtain ⟨k, g, hg, hg'⟩ := h.exists_isEquationAt hβ s y I
  exact ⟨k, g, hg, (hg' s y).2 (h.surjective _ hs y hy)⟩

/-- If the path leaves the base at its end, the points where the equation is not regular are
critical. -/
theorem isCriticalAt {r : ℝ} (hO : ∀ t ∈ Ico r s, β t ∈ O) (hy : y ∈ level G (β s))
    (hs : ¬ Surjective (slope G (β s, y))) :
    IsCriticalAt (fun s => level G (β s)) (Icc r s) s y := by
  obtain ⟨k, g, hg, hg'⟩ := h.exists_isEquationAt hβ s y (Icc r s)
  exact ⟨hy, k, g, hg, fun h1 => hs ((hg' s y).1 h1), .of_forall fun p hp hps hpy =>
    (hg' p.1 p.2).2 (h.surjective _ (hO _ ⟨hp.1, hps⟩) _ hpy)⟩

/-- **Relative vanishing cycles exist at all times**, for compact sets of critical points at the end
of the path. -/
theorem isRelativeVanishingCycle {r : ℝ} (hr : r < 1) (hO : ∀ t ∈ Ico r 1, β t ∈ O) {K : Set E}
    (hK : IsCompact K)
    (hc : ∀ k ∈ K, k ∈ level G (β 1) ∧ ¬ Surjective (slope G (β 1, k))) :
    IsRelativeVanishingCycle (fun s => level G (β s)) K r
      (vanishingSet (fun s => level G (β s)) K r) :=
  ⟨hr, fun _ hs _ hy => h.isSmoothFamilyAt hβ (hO _ hs) hy _, hK, fun k hk =>
    h.isCriticalAt hβ hO (hc k hk).1 (hc k hk).2, rfl⟩

end Equation

/-- The points of bounded norm over a compact path form a compact set. -/
theorem isCompact_sublevel [FiniteDimensional ℂ E] (h : IsTameFamily G O) (hβ : Continuous β)
    (a : ℝ) :
    IsCompact {p : ℝ × E | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ level G (β p.1) ∧ ‖p.2‖ ^ 2 / 4 ≤ a} := by
  have := FiniteDimensional.proper ℂ E
  have h1 : IsClosed {p : ℝ × E | G (β p.1, p.2) = 0} := isClosed_eq
    (h.contDiff.continuous.comp ((hβ.comp continuous_fst).prodMk continuous_snd)) continuous_const
  have h2 : IsClosed {p : ℝ × E | ‖p.2‖ ^ 2 / 4 ≤ a} := isClosed_le (by fun_prop) continuous_const
  refine (isCompact_Icc.prod (isCompact_closedBall (0 : E) (a + 1))).of_isClosed_subset
    ((isClosed_Icc.preimage continuous_fst).inter (h1.inter h2)) fun p hp => ⟨hp.1, ?_⟩
  rw [mem_closedBall_zero_iff]
  nlinarith [sq_nonneg (‖p.2‖ - 2), hp.2.2]

end SeidelSmith.Transport.IsTameFamily
