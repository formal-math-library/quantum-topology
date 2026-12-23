/-
Turned poles off a link and finitely many points, and paths of them.
-/
import Canon.Lemmas.Lasagna.DiffeoIsotopy.SpaceMap
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Paths of poles off a link

The parameters of the turned poles that lie on a link of the sphere or in a finite set form a
set covered by finitely many curves, so they leave two segments free between any two others.

## Main definitions and results

* `Lasagna.PoleOff`, `Lasagna.exists_poleOff`, `Lasagna.exists_path_poleOff`.
-/

open scoped Manifold ContDiff Topology
open Metric Knot Set

noncomputable section

namespace Lasagna

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {S : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- The turned pole of `c` lies neither on `L` nor in `S`. -/
def PoleOff (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (S : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (c : EuclideanSpace ℝ (Fin 3)) : Prop :=
  (∀ i t, L i t ≠ turnedPole c) ∧ turnedPole c ∉ S

/-- Near every vector there is one off the cones from two given points over the parameters that
are not off. -/
theorem exists_segments_poleOff (hS : S.Finite) (c c' : EuclideanSpace ℝ (Fin 3)) :
    ∃ v, ∀ r : ℝ, r ≠ 0 → PoleOff L S (c + r • (v - c)) ∧ PoleOff L S (c' + r • (v - c')) := by
  let β : Fin n ⊕ S → ℝ → EuclideanSpace ℝ (Fin 4) :=
    Sum.elim (fun i t => L i t) fun b _ => b.1
  have hβ : ∀ j, ContDiff ℝ ∞ (β j) := fun j => match j with
    | .inl i => ((contMDiff_coe_sphere (n := 3)).comp (L.contMDiff i)).contDiff
    | .inr b => contDiff_const
  let f : EuclideanSpace ℝ (Fin 3) → Fin n ⊕ S → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun a j q => a + q.1 • (poleCoord (β j q.2) - a)
  let g : (Fin n ⊕ S) ⊕ (Fin n ⊕ S) → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
    Sum.elim (f c) (f c')
  let s : (Fin n ⊕ S) ⊕ (Fin n ⊕ S) → Set (ℝ × ℝ) :=
    fun k => {q | β (k.elim id id) q.2 3 ≠ -1}
  have : Finite S := hS.to_subtype
  have : Countable ((Fin n ⊕ S) ⊕ (Fin n ⊕ S)) := Finite.to_countable
  have hd : Dense (⋃ k, g k '' s k)ᶜ := by
    refine dense_compl_of_dimH_lt_finrank ?_
    refine lt_of_le_of_lt ?_ (Nat.cast_lt.2
      (show 2 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) by simp))
    rw [dimH_iUnion]
    refine iSup_le fun k => ?_
    refine (dimH_image_le_of_locally_lipschitzOn fun q hq => ?_).trans
      ((dimH_mono (subset_univ _)).trans_eq
        ((Real.dimH_univ_eq_finrank (ℝ × ℝ)).trans (by simp [Module.finrank_prod])))
    have h : ∀ a j, β j q.2 3 ≠ -1 → ContDiffAt ℝ 1 (f a j) q := fun a j hj =>
      contDiffAt_const.add (contDiffAt_fst.smul ((((contDiffAt_poleCoord hj).of_le (by simp)).comp
        q (((hβ j).of_le (by simp)).contDiffAt.comp q contDiffAt_snd)).sub contDiffAt_const))
    obtain ⟨K, t, ht, hK⟩ := (match k, hq with
      | .inl j, hq => h c j hq
      | .inr j, hq => h c' j hq : ContDiffAt ℝ 1 (g k) q).exists_lipschitzOnWith
    exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hK⟩
  obtain ⟨v, hv⟩ := hd.nonempty
  simp only [mem_compl_iff, mem_iUnion, not_exists] at hv
  have key : ∀ (a : EuclideanSpace ℝ (Fin 3)),
      (∀ j, ∀ q : ℝ × ℝ, β j q.2 3 ≠ -1 → f a j q ≠ v) →
      ∀ r : ℝ, r ≠ 0 → PoleOff L S (a + r • (v - a)) := by
    intro a ha r hr
    have hne : ∀ j t, β j t ≠ turnedPole (a + r • (v - a)) := fun j t e => by
      refine ha j (r⁻¹, t) ?_ ?_
      · rw [e]
        exact turnedPole_apply_three_ne _
      · show a + r⁻¹ • (poleCoord (β j t) - a) = v
        rw [e, poleCoord_turnedPole, add_sub_cancel_left, inv_smul_smul₀ hr, add_sub_cancel]
    exact ⟨fun i t e => hne (.inl i) t (congrArg Subtype.val e),
      fun hb => hne (.inr ⟨_, hb⟩) 0 rfl⟩
  exact ⟨v, fun r hr => ⟨key c (fun j q hq e => hv (.inl j) ⟨q, hq, e⟩) r hr,
    key c' (fun j q hq e => hv (.inr j) ⟨q, hq, e⟩) r hr⟩⟩

/-- Some turned pole lies off the link and the finite set. -/
theorem exists_poleOff (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (hS : S.Finite) : ∃ c, PoleOff L S c := by
  obtain ⟨v, hv⟩ := exists_segments_poleOff (L := L) hS 0 0
  exact ⟨_, (hv 1 one_ne_zero).1⟩

/-- **Two turned poles off the link and the finite set are joined by a smooth path of others.** -/
theorem exists_path_poleOff (hS : S.Finite) {c c' : EuclideanSpace ℝ (Fin 3)}
    (hc : PoleOff L S c) (hc' : PoleOff L S c') :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 3),
      ContDiff ℝ ∞ γ ∧ γ 0 = c ∧ γ 1 = c' ∧ ∀ u, PoleOff L S (γ u) := by
  obtain ⟨v, hv⟩ := exists_segments_poleOff (L := L) hS c c'
  let ρ : ℝ → ℝ := Real.smoothTransition
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun u =>
    c + ρ (2 * u) • (v - c) + ρ (2 * u - 1) • (c' - v)
  refine ⟨γ, ?_, ?_, ?_, fun u => ?_⟩
  · exact (contDiff_const.add ((Real.smoothTransition.contDiff.comp
      (contDiff_const.mul contDiff_id)).smul contDiff_const)).add
      ((Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const)).smul contDiff_const)
  · simp [γ, ρ]
  · simp [γ, ρ, Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 by norm_num),
      Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 - 1 by norm_num)]
  · rcases le_total u (1 / 2) with hu | hu
    · have e : γ u = c + ρ (2 * u) • (v - c) := by
        simp [γ, ρ, Real.smoothTransition.zero_of_nonpos (by linarith : 2 * u - 1 ≤ 0)]
      rw [e]
      rcases eq_or_ne (ρ (2 * u)) 0 with h | h
      · simpa [h] using hc
      · exact (hv _ h).1
    · have e : γ u = c' + (1 - ρ (2 * u - 1)) • (v - c') := by
        simp [γ, ρ, Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ 2 * u)]
        module
      rw [e]
      rcases eq_or_ne (1 - ρ (2 * u - 1)) 0 with h | h
      · simpa [h] using hc'
      · exact (hv _ h).2

end Lasagna

end
