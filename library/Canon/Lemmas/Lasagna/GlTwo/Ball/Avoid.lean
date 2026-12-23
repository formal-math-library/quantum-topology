/-
Paths of small balls that avoid a link and finitely many points.
-/
import Canon.Lemmas.Lasagna.GlTwo.SpaceTheory
import Canon.Lemmas.Knot.Isotopy
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Paths of small balls

The cones over a link from two points are thin, so in a convex open set two broken segments through
a generic point join two points off the link, and small balls run along them.

## Main results

* `Lasagna.GlTwo.exists_ball_path`.
-/

open Set Filter Metric
open scoped ContDiff Topology

noncomputable section

namespace Lasagna.GlTwo

/-- In an open convex set some point sees two given points off a link and a finite set. -/
theorem exists_segments_avoiding {O : Set R3} (hO : IsOpen O) (L : SpaceLink) {S : Set R3}
    (hS : S.Finite) {p q : R3} (hp : p ∈ O) :
    ∃ v ∈ O, ∀ r : ℝ, r ≠ 0 → p + r • (v - p) ∉ L.2.carrier ∪ S ∧
      q + r • (v - q) ∉ L.2.carrier ∪ S := by
  let β : Fin L.1 ⊕ S → ℝ → R3 := Sum.elim (fun i => L.2 i) fun b _ => b.1
  have hβ : ∀ j, ContDiff ℝ 1 (β j) := fun j => match j with
    | .inl i => (L.2.contDiff i).of_le (by simp)
    | .inr _ => contDiff_const
  let g : Bool × (Fin L.1 ⊕ S) → ℝ × ℝ → R3 :=
    fun k z => cond k.1 p q + z.1 • (β k.2 z.2 - cond k.1 p q)
  have : Finite S := hS.to_subtype
  have : Countable (Bool × (Fin L.1 ⊕ S)) := Finite.to_countable
  have hd : Dense (⋃ k, range (g k))ᶜ := by
    refine dense_compl_of_dimH_lt_finrank ?_
    refine lt_of_le_of_lt ?_ (Nat.cast_lt.2
      (show 2 < Module.finrank ℝ R3 by simp))
    rw [dimH_iUnion]
    refine iSup_le fun k => (ContDiff.dimH_range_le ?_).trans (by simp)
    exact contDiff_const.add (contDiff_fst.smul (((hβ k.2).comp contDiff_snd).sub contDiff_const))
  obtain ⟨v, hvO, hv⟩ := hd.inter_open_nonempty O hO ⟨p, hp⟩
  simp only [mem_compl_iff, mem_iUnion, not_exists, mem_range] at hv
  have key : ∀ (e : Bool) (r : ℝ), r ≠ 0 →
      cond e p q + r • (v - cond e p q) ∉ L.2.carrier ∪ S := by
    intro e r hr hmem
    have hne : ∀ j t, β j t ≠ cond e p q + r • (v - cond e p q) := fun j t he =>
      hv (e, j) (r⁻¹, t) (by simp [g, he, inv_smul_smul₀ hr])
    rcases hmem with h | h
    · obtain ⟨i, t, e'⟩ := mem_iUnion.1 h
      exact hne (.inl i) t e'
    · exact hne (.inr ⟨_, h⟩) 0 rfl
  exact ⟨v, hvO, fun r hr => ⟨key true r hr, key false r hr⟩⟩

/-- **Small balls run in a convex open set from one point to another off a link and a finite
set.** -/
theorem exists_ball_path {O : Set R3} (hO : IsOpen O) (hc : Convex ℝ O) (L : SpaceLink)
    {S : Set R3} (hS : S.Finite) {p q : R3} (hp : p ∈ O) (hq : q ∈ O)
    (hp' : p ∉ L.2.carrier ∪ S) (hq' : q ∉ L.2.carrier ∪ S) :
    ∃ (γ : ℝ → R3) (η : ℝ), ContDiff ℝ ∞ γ ∧ 0 < η ∧ γ 0 = p ∧ γ 1 = q ∧
      ∀ u ∈ Icc (0 : ℝ) 1, closedBall (γ u) η ⊆ O \ (L.2.carrier ∪ S) := by
  obtain ⟨v, hv, hseg⟩ := exists_segments_avoiding hO L hS (q := q) hp
  let σ : ℝ → ℝ := Real.smoothTransition
  let γ : ℝ → R3 := fun u => p + σ (2 * u) • (v - p) + σ (2 * u - 1) • (q - v)
  have hσ : ∀ u, σ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hγ : ContDiff ℝ ∞ γ := (contDiff_const.add ((Real.smoothTransition.contDiff.comp
      (contDiff_const.mul contDiff_id)).smul contDiff_const)).add
    ((Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).smul contDiff_const)
  have hmem : ∀ u, γ u ∈ O \ (L.2.carrier ∪ S) := fun u => by
    rcases le_total u (1 / 2) with hu | hu
    · have e : γ u = p + σ (2 * u) • (v - p) := by
        simp [γ, σ, Real.smoothTransition.zero_of_nonpos (by linarith : 2 * u - 1 ≤ 0)]
      rw [e]
      refine ⟨hc.add_smul_sub_mem hp hv (hσ _), ?_⟩
      rcases eq_or_ne (σ (2 * u)) 0 with h | h
      · simpa [h] using hp'
      · exact (hseg _ h).1
    · have e : γ u = q + (1 - σ (2 * u - 1)) • (v - q) := by
        simp [γ, σ, Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ 2 * u)]
        module
      rw [e]
      refine ⟨hc.add_smul_sub_mem hq hv ⟨by linarith [(hσ (2 * u - 1)).2],
        by linarith [(hσ (2 * u - 1)).1]⟩, ?_⟩
      rcases eq_or_ne (1 - σ (2 * u - 1)) 0 with h | h
      · simpa [h] using hq'
      · exact (hseg _ h).2
  obtain ⟨η, hη, hsub⟩ := (isCompact_Icc.image hγ.continuous).exists_cthickening_subset_open
    (hO.sdiff (L.2.isClosed_carrier.union hS.isClosed))
    (by rintro _ ⟨u, -, rfl⟩; exact hmem u)
  refine ⟨γ, η, hγ, hη, by simp [γ, σ], ?_, fun u hu =>
    (closedBall_subset_cthickening (mem_image_of_mem γ hu) η).trans hsub⟩
  simp [γ, σ, Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 by norm_num),
    Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 - 1 by norm_num)]

end Lasagna.GlTwo

end
