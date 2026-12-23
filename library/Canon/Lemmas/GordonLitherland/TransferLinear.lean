/-
Transfer linking numbers are linear in the first loop.
-/
import Canon.Lemmas.GordonLitherland.Setup
import Canon.Lemmas.Knot.GordonLitherland.Transfer

/-!
# Linearity of transfer linking numbers

The two-sided push-off of a loop of a surface runs off the surface, so a relation between the
linking numbers of loops of the surface with all closed curves off it is one between their
transfer linking numbers with every loop of the surface.

## Main results

* `Knot.GordonLitherland.transferLinkingNumber_eq_sum`.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Knot.GordonLitherland

variable {F C : Set E3}

/-- **Linearity in the first loop.**  If a loop links every closed curve off the surface like a
rational combination of other loops, its transfer linking number with any loop of the surface is
the same combination of theirs. -/
theorem transferLinkingNumber_eq_sum (hF : IsCompact F) (hint : ∀ p ∈ F \ C, IsSurfaceAt F p)
    (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p) {ι : Type*} [Fintype ι] {a : ι → ℝ → E3}
    {q : ι → ℚ} {x b : ℝ → E3} (hb : IsLoopIn F b)
    (hrel : ∀ z : ℝ → E3, IsLoopIn Fᶜ z →
      (curveLinkingNumber x z : ℚ) = ∑ i, q i * curveLinkingNumber (a i) z)
    {t : ℤ} (ht : IsTransferLinkingNumber F x b t) {T : ι → ℤ}
    (hT : ∀ i, IsTransferLinkingNumber F (a i) b (T i)) :
    (t : ℚ) = ∑ i, q i * T i := by
  obtain ⟨ν, hν, hev⟩ := ht
  have hi : ∀ i, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      curveLinkingNumber (a i) (fun t => b (2 * t) + ε • ν (2 * t)) +
        curveLinkingNumber (a i) (fun t => b (2 * t) - ε • ν (2 * t)) = 2 * T i := fun i => by
    obtain ⟨μ, hμ, hμev⟩ := hT i
    rcases hν.eq_or_eq_neg hint hedge hb.mem hμ with rfl | rfl
    · exact hμev
    · refine hμev.mono fun ε hε => ?_
      simp only [Pi.neg_apply, smul_neg, sub_neg_eq_add, ← sub_eq_add_neg] at hε
      rw [← hε, add_comm]
  obtain ⟨δ, hδ, hoff⟩ := exists_pos_forall_add_smul_normal_notMem hF hint hedge
  obtain ⟨ε, hε, h0, hall⟩ := ((eventually_mem_set.2 (Ioo_mem_nhdsGT hδ)).and
    (hev.and (eventually_all.2 hi))).exists
  have hper := hν.periodic_double hint hedge hb.mem hb.periodic
  have hbper : Function.Periodic (fun t => b (2 * t)) (2 * Real.pi) := fun s => by
    have h := (hb.periodic.nat_mul 2) (2 * s)
    push_cast at h
    show b (2 * (s + 2 * Real.pi)) = b (2 * s)
    rw [mul_add, h]
  have hsm : ∀ s : ℝ, ContDiff ℝ ∞ fun t => b (2 * t) + s • ν (2 * t) := fun s =>
    (hb.contDiff.comp (contDiff_const.mul contDiff_id)).add
      ((hν.1.comp (contDiff_const.mul contDiff_id)).const_smul s)
  have hplus : IsLoopIn Fᶜ fun t => b (2 * t) + ε • ν (2 * t) :=
    ⟨hsm ε, fun s => by simp only [show b (2 * (s + 2 * Real.pi)) = b (2 * s) from hbper s,
      show ν (2 * (s + 2 * Real.pi)) = ν (2 * s) from hper s],
      fun s => hoff _ (hb.mem _) _ (hν.2 _) ε hε⟩
  have hminus : IsLoopIn Fᶜ fun t => b (2 * t) - ε • ν (2 * t) := by
    refine ⟨?_, fun s => by simp only [show b (2 * (s + 2 * Real.pi)) = b (2 * s) from hbper s,
      show ν (2 * (s + 2 * Real.pi)) = ν (2 * s) from hper s], fun s => ?_⟩
    · simpa only [neg_smul, ← sub_eq_add_neg] using hsm (-ε)
    · have h := hoff _ (hb.mem (2 * s)) (-ν (2 * s))
        ⟨by rw [norm_neg]; exact (hν.2 _).1, fun w hw => by
          rw [inner_neg_left, (hν.2 _).2 w hw, neg_zero]⟩ ε hε
      rwa [smul_neg, ← sub_eq_add_neg] at h
  have key : (2 : ℚ) * t = ∑ i, q i * (2 * (T i : ℚ)) := by
    have h2 : ((2 * t : ℤ) : ℚ) = ∑ i, q i * ((2 * T i : ℤ) : ℚ) := by
      rw [← h0, Int.cast_add, hrel _ hplus, hrel _ hminus, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hall i, Int.cast_add, mul_add]
    exact_mod_cast h2
  rw [Finset.sum_congr rfl fun i _ => mul_left_comm (q i) 2 _, ← Finset.mul_sum] at key
  linarith

end Knot.GordonLitherland
