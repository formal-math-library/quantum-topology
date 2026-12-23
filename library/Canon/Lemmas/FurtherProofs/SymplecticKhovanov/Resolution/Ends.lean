import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Gradings.Phase
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.LinkInverse
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.Arcs
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Gradings and ends of links

## Main results

* `SymplecticKhovanov.eqOn_of_isGrading`: gradings that are close at one point agree.
* `SymplecticKhovanov.isExactFor_of_isGradedLagrangian`: closed exact submanifolds have global
  primitives.
* `SymplecticKhovanov.LinkedAlong.congr_left`: links only depend on the values of the gradings.
-/

open Set EmbeddedKahler SeidelSmith Topology Filter
open FurtherTheory.SymplecticKhovanov FurtherProofs.SeidelSmith
open scoped ContDiff Manifold

noncomputable section

namespace SymplecticKhovanov

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}
  {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {L : Set E} {a b : E → ℝ}

/-- Gradings of a connected submanifold that are close at one point agree. -/
theorem eqOn_of_isGrading (ha : IsGrading η L a) (hb : IsGrading η L b) (hL : IsPreconnected L)
    {x : E} (hx : x ∈ L) (h : |a x - b x| < 1) : EqOn a b L := by
  have hc : ∀ {a : E → ℝ}, IsGrading η L a → ContinuousOn (fun y => 2 * Real.pi * a y) L :=
    fun h => continuousOn_const.mul h.1
  have h0 : ∀ y ∈ L, Circle.exp (2 * Real.pi * a y) = Circle.exp (2 * Real.pi * b y) :=
    fun y hy => phase_unique (ha.2 y hy) (hb.2 y hy)
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (h0 x hx)
  have h1 : a x - b x = m := by
    refine mul_left_cancel₀ Real.two_pi_pos.ne' ?_
    linear_combination hm
  have h2 : m = 0 := by
    rw [h1] at h
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast h)
  intro y hy
  exact mul_left_cancel₀ Real.two_pi_pos.ne' (Circle.isCoveringMap_exp.eqOn_of_comp_eqOn hL (hc ha)
    (hc hb) h0 hx (by simpa [h2] using hm) hy)

/-- A closed exact submanifold has a global primitive. -/
theorem isExactFor_of_isGradedLagrangian [FiniteDimensional ℂ E] {Y : Set E}
    (h : IsGradedLagrangian Y η L a) (hL : IsClosed L) : IsExactFor (fun p => ‖p‖ ^ 2 / 4) L := by
  obtain ⟨-, -, -, ⟨U, f, hU, hLU, hf, hf'⟩, -⟩ := h
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  obtain ⟨χ, h0, h1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, E) (n := ⊤)
    hU.isClosed_compl hL (disjoint_compl_left_iff_subset.2 hLU)
  refine ⟨fun x => χ x * f x, contDiff_iff_contDiffAt.2 fun x => ?_, fun y hy v hv => ?_⟩
  · by_cases hx : x ∈ U
    · exact χ.contMDiff.contDiff.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds hx))
    · refine contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [h0.filter_mono (nhds_le_nhdsSet hx)] with z hz
      rw [hz, zero_mul]
  · have h2 : (fun x => χ x * f x) =ᶠ[𝓝 y] f := by
      filter_upwards [h1.filter_mono (nhds_le_nhdsSet hy)] with z hz
      rw [hz, one_mul]
    rw [h2.fderiv_eq, hf' y hy v hv]
    simpa using potentialForm_flat 1 y v

end General

section Links

variable {m : ℕ} {x y : UnorderedConfigurationSpace (Fin (2 * m)) ℂ} {p : Path x y}
  {K K' : Set (Slice m)} {a a' b : Slice m → ℝ}

theorem _root_.SeidelSmith.LinkedAlong.congr_left (h : LinkedAlong p K a K' a') (hb : EqOn b a K) :
    LinkedAlong p K b K' a' := by
  obtain ⟨c, q, Φ, f, θ, hc, hq, H, hΦ, hf, h0, h1⟩ := h
  exact ⟨c, q, Φ, f, θ, hc, hq, H, hΦ, hf, fun y hy => (h0 y hy).trans (hb hy).symm, h1⟩

theorem _root_.SeidelSmith.LinkedAlong.isSubmanifold_right (h : LinkedAlong p K a K' a') :
    IsCompact K' ∧ HigherBord.IsSubmanifold (2 * m) K' := by
  obtain ⟨c, q, Φ, f, θ, -, -, -, -, hf, -, rfl, -⟩ := h
  have h1 := hf.member (right_mem_Icc.2 zero_le_one)
  exact ⟨h1.isCompact, h1.isSubmanifold⟩

end Links

variable {n : ℕ} {c : Fin (2 * n) → ℂ} {k : Fin (2 * n)} {p q x : ℂ} {Γ : Set ℂ}
  {A : Set (Slice n)} {Q : Slice n}

/-- The points over the ends of an arc. -/
theorem arcPole_mem (hQ : Q ∈ A) (hx : x ∈ Γ) (h : x ^ 3 + p * x - q = 0) :
    arcPole c k p x Q ∈ arcBundle c k p q Γ A := by
  refine ⟨Q, hQ, _, ⟨x, hx, 0, 1, by simp, by simp [h], rfl⟩, ?_⟩
  simp [arcPole, blockAdjoint]

end SymplecticKhovanov
