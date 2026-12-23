import Canon.Lemmas.FurtherProofs.SeidelSmith.Braids.SymmetricTwist
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.Nested
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.Relations

/-!
# Two arcs side by side

An arc over two points with a small arc on its left is isotopic to the arc with a small arc on its
right: both are made from two nested arcs by half twists, and these differ by a motion that stays
symmetric to the imaginary axis.

## Main results

* `SeidelSmith.exists_isNested`: the nested matching has graded submanifolds.
* `SeidelSmith.carries_of_isNested`: symmetric half twists keep them.
* `SeidelSmith.IsArc.carries_one_of_isNested`: two arcs side by side.
-/

open Braid EmbeddedKahler FurtherTheory.SymplecticKhovanov Function Set SymplecticKhovanov
open scoped ContDiff

namespace SeidelSmith

variable {n : ℕ}

/-- The nested matching of the symmetric points has graded submanifolds. -/
theorem exists_isNested (hn : 1 ≤ n) : ∃ A : GradedSubmanifold n,
    IsNestedMatchingLagrangian n (symmetricPoints n) A.carrier := by
  have ht := strictMono_symmetricPoints n
  have h0 := sum_symmetricPoints n
  have hμ := Complex.ofReal_injective.comp ht.injective
  have hη := isVolumeFormOn_fibre hn hμ
  obtain ⟨L, hL⟩ := exists_isNestedMatchingLagrangian ht
  have h1 := isExactPath_of_isNested hL
  have h2 := isSpherePower_of_isNested hL
  obtain ⟨_, _⟩ := simplyConnected_of_isSpherePower h2
  obtain ⟨-, hLY, -, -, hLω, -⟩ := isCompactExactLagrangian_of_isNested hn hL
  have hLT : ∀ y, tangent L y ≤ tangent (fibre n fun k => (symmetricPoints n k : ℂ)) y := fun y =>
    Submodule.span_mono (tangentConeAt_mono hLY)
  obtain ⟨θ, hθ⟩ := exists_isGrading h1.isSubmanifold (η := fibreVolume n)
    (hη.1.mono fun p hp => ⟨hLY hp.1, fun i => hLT _ (hp.2 i)⟩)
    fun y hy v hv hvT => (isRegularFibre_fibre hn hμ).apply_ne_zero (finrank_slice_eq_add n) hη
      (hLY hy) hv (fun i => hLT y (hvT i)) fun i j => hLω y hy _ (hvT i) _ (hvT j)
  exact ⟨⟨L, θ, h1, hθ, h2⟩, hL⟩

/-- **A symmetric half twist** of points on the left and on the right keeps the nested matching and
its grading. -/
theorem carries_of_isNested (hn : 1 ≤ n) {A : GradedSubmanifold n}
    (hA : IsNestedMatchingLagrangian n (symmetricPoints n) A.carrier) (i : Fin (n - 1)) :
    Carries (BraidGroup.σ (n := 2 * n) ⟨i.val, by omega⟩ *
      (BraidGroup.σ (n := 2 * n) ⟨2 * n - 2 - i.val, by omega⟩)⁻¹) A A := by
  have ht := strictMono_symmetricPoints n
  obtain ⟨hA, t, hAt⟩ := GradedSubmanifold.eq_of_isNested hn hA
  obtain ⟨γ, hγ, hs⟩ := exists_symmetric_isBraidLoop i ht symmetricPoints_rev
  obtain ⟨p, hp⟩ := exists_hasTrace_loop hγ.1 (isConfigurationOf_real ht)
  have h0 : γ 0 = fun k => (symmetricPoints n k : ℂ) := hγ.1.2.1
  have h1 : fibre n (γ 1) = fibre n fun k => (symmetricPoints n k : ℂ) :=
    fibre_eq_of_range_eq (Complex.ofReal_injective.comp ht.injective)
      (hγ.1.2.2.2 1 (right_mem_Icc.2 zero_le_one)).1 hγ.1.2.2.1
  have H := areJoined_mirror hn hγ.1.1 hγ.1.2.2.2 hs (t := t) (by
    rw [h0, ← hA]
    exact ⟨continuousOn_const, fun y hy => hAt y hy ▸ A.isGrading.2 y hy⟩)
  rw [h1, h0, ← hA] at H
  obtain ⟨f, θ, hf, h2, h3, h4⟩ := H
  refine ⟨γ, _, p, hγ, hp, γ, p, hγ.1.1, hp, .refl p, f, θ, hf, fun y hy => ?_, h3, fun y hy => ?_⟩
  · rw [h2 y hy, hAt y hy]
  · rw [← h4 y hy, hAt _ (h3 ▸ mem_image_of_mem _ hy)]

/-- **Two arcs side by side**: a small arc may stand on either side of an arc over two points. -/
theorem IsArc.carries_one_of_isNested {A : GradedSubmanifold 1} {L M : GradedSubmanifold 2}
    (hA : IsNestedMatchingLagrangian 1 (symmetricPoints 1) A.carrier) (h : IsArc 0 A L)
    (h' : IsArc 2 A M) : Carries 1 L M := by
  obtain ⟨N, hN⟩ := exists_isNested (n := 2) (by norm_num)
  obtain ⟨m, hm⟩ := exists_isArc_of_isNested le_rfl hA hN
  have h1 := h.carries_pass le_rfl (by norm_num) hm true
  have h2 := hm.carries_pass le_rfl (by norm_num) h' false
  have h3 := (carries_of_isNested (by norm_num) hN ⟨0, by norm_num⟩).inv.shift m
  have h4 : FreeGroup.mk [((1 : Fin 3), false), (2, false)] * ((.of 0 * (.of 2)⁻¹)⁻¹ *
      .mk [(0, true), (1, true)]) = 1 := by decide
  rw [← map_one (BraidGroup.mk 4), ← h4, map_mul, map_mul, map_inv, map_mul, map_inv]
  exact (h1.mul h3).mul h2

end SeidelSmith
