/-
Conormality by bounds on compact sets.
-/
import Canon.Published3.NahmPole.Conormal
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Conormality by bounds on compact sets

The bounds near each boundary point that define conormality of a function on a relatively open part
of the half space `y ≥ 0` amount to bounds on the compact subsets.
-/

open Set Filter KapustinWitten
open scoped ContDiff Topology

namespace Published3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The conormal derivatives of a function that is smooth on an open set are smooth there. -/
theorem contDiffOn_conormalDeriv {O : Set Coord} (hO : IsOpen O) {f : Coord → E}
    (hf : ContDiffOn ℝ ∞ f O) : ∀ l, ContDiffOn ℝ ∞ (conormalDeriv l f) O
  | [] => hf
  | μ :: l => by
    have h := ((contDiffOn_conormalDeriv hO hf l).fderiv_of_isOpen hO (m := ∞)
      (by simp)).clm_apply (contDiffOn_const (c := (Pi.single μ 1 : Coord)))
    refine ContDiffOn.smul ?_ h
    split_ifs
    exacts [(contDiff_apply ℝ ℝ 3).contDiffOn, contDiffOn_const]

/-- The part `y > 0` of a relatively open part of the half space is open. -/
theorem isOpen_inter_pos {S : Set Coord} (hS : ∃ U : Set Coord, IsOpen U ∧ S = U ∩ {z | 0 ≤ z 3}) :
    IsOpen (S ∩ {z | 0 < z 3}) := by
  obtain ⟨U, hU, rfl⟩ := hS
  have : U ∩ {z : Coord | 0 ≤ z 3} ∩ {z | 0 < z 3} = U ∩ {z | 0 < z 3} := by
    ext z
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, le_of_lt (show 0 < z 3 from h.2)⟩, h.2⟩⟩
  rw [this]
  exact hU.inter (isOpen_lt continuous_const (continuous_apply 3))

/-- **Conormality by bounds on compact sets**: on a relatively open part `S` of the half space, a
function that is smooth where `y > 0` is conormal of order `a` with `k` derivatives exactly if on
each compact subset of `S` every conormal derivative of order at most `k` is bounded by a multiple
of `y^a`. -/
theorem isConormalOn_iff_isCompact {k : ℕ∞} {a : ℝ} {S : Set Coord} {f : Coord → E}
    (hS : ∃ U : Set Coord, IsOpen U ∧ S = U ∩ {z | 0 ≤ z 3}) :
    IsConormalOn k a S f ↔ ContDiffOn ℝ ∞ f (S ∩ {z | 0 < z 3}) ∧
      ∀ l : List (Fin 4), (l.length : ℕ∞) ≤ k → ∀ K ⊆ S, IsCompact K →
        ∃ C : ℝ, ∀ z ∈ K, 0 < z 3 → ‖conormalDeriv l f z‖ ≤ C * z 3 ^ a := by
  refine ⟨fun ⟨_, hf, h⟩ => ⟨hf, fun l hl K hKS hK => ?_⟩, fun ⟨hf, h⟩ => ⟨hS, hf, ?_⟩⟩
  · refine hK.induction_on (p := fun s => ∃ C : ℝ, ∀ z ∈ s, 0 < z 3 →
      ‖conormalDeriv l f z‖ ≤ C * z 3 ^ a) ⟨0, by simp⟩ (fun s t hst ⟨C, hC⟩ =>
        ⟨C, fun z hz => hC z (hst hz)⟩) (fun s t ⟨C, hC⟩ ⟨D, hD⟩ => ⟨max C D, ?_⟩) fun x hx => ?_
    · rintro z (hz | hz) hy
      · exact (hC z hz hy).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hy.le a))
      · exact (hD z hz hy).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hy.le a))
    · rcases (show 0 ≤ x 3 by obtain ⟨U, -, rfl⟩ := hS; exact (hKS hx).2).eq_or_lt with h0 | h0
      · obtain ⟨C, hC⟩ := h l hl x (hKS hx) h0.symm
        rw [eventually_nhdsWithin_iff] at hC
        refine ⟨K ∩ {z | z ∈ S ∩ {z | 0 < z 3} → ‖conormalDeriv l f z‖ ≤ C * z 3 ^ a},
          inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hC), C,
          fun z hz hy => hz.2 ⟨hKS hz.1, hy⟩⟩
      · have hx' : x ∈ S ∩ {z | 0 < z 3} := ⟨hKS hx, h0⟩
        have hc : ContinuousAt (fun z : Coord => ‖conormalDeriv l f z‖ * z 3 ^ (-a)) x :=
          (((contDiffOn_conormalDeriv (isOpen_inter_pos hS) hf l).continuousOn.continuousAt
            ((isOpen_inter_pos hS).mem_nhds hx')).norm).mul
            ((continuous_apply 3).continuousAt.rpow_const (Or.inl h0.ne'))
        refine ⟨{z | ‖conormalDeriv l f z‖ * z 3 ^ (-a) ≤ ‖conormalDeriv l f x‖ * x 3 ^ (-a) + 1},
          mem_nhdsWithin_of_mem_nhds (hc.eventually (eventually_le_nhds (lt_add_one _))),
          ‖conormalDeriv l f x‖ * x 3 ^ (-a) + 1, fun z hz hy => ?_⟩
        calc ‖conormalDeriv l f z‖ = ‖conormalDeriv l f z‖ * z 3 ^ (-a) * z 3 ^ a := by
              rw [mul_assoc, ← Real.rpow_add hy, neg_add_cancel, Real.rpow_zero, mul_one]
          _ ≤ _ := mul_le_mul_of_nonneg_right hz (Real.rpow_nonneg hy.le a)
  · intro l hl z₀ hz₀ h0
    obtain ⟨U, hU, rfl⟩ := hS
    obtain ⟨r, hr, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hz₀.1)
    obtain ⟨C, hC⟩ := h l hl (Metric.closedBall z₀ r ∩ {z | 0 ≤ z 3})
      (inter_subset_inter_left _ hb)
      ((isCompact_closedBall z₀ r).inter_right (isClosed_le continuous_const (continuous_apply 3)))
    refine ⟨C, ?_⟩
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds z₀ hr)] with z hz hz'
    exact hC z ⟨hz', hz.1.2⟩ hz.2

end Published3
