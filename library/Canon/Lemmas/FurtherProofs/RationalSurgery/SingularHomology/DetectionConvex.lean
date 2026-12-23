/-
Local homology of convex sets in a normed space and in a half space.
-/
import Canon.Lemmas.SingularHomology.PairExcision
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.RingTheory.LocalRing.Defs

/-!
# Local homology of convex sets in a normed space and in a half space

Geometry for the detection theorem for top-degree homology of manifolds with boundary (Hatcher,
Lemma 3.27, with coefficients): the homology of a real normed space `E` relative to the
complement of a compact convex set, and the complement of such a set in a closed half space
`{p | 0 ≤ ℓ p}` of `E`.

## Main results

* `AlgebraicTopology.relativeHomology.isIso_map_sdiff_of_starLike`: if `S` and the complement of
  `C` in `S` are preserved by the radial pushes away from a point `a` of the bounded set `C`, then
  `H_i(S, S ∖ C; R) → H_i(S, S ∖ a; R)` is an isomorphism.
-/

open CategoryTheory Limits Set

universe u v

namespace FurtherProofs.RationalSurgery.AlgebraicTopology

open _root_.AlgebraicTopology

variable (R : Type v) [CommRing R] {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Radial push to infinity.**  Let `C` be a bounded subset of a real normed space, `a` a point
of `C`, and `S` a set such that the radial pushes `p ↦ a + t • (p - a)`, `t ≥ 1`, preserve
`S ∖ {a}` and `S ∖ C`.  Then the inclusion of pairs `(S, S ∖ C) → (S, S ∖ {a})` induces
isomorphisms on relative homology: pushing the points of `S ∖ {a}` radially out of a ball which
contains `C` is a homotopy inverse of the inclusion `S ∖ C → S ∖ {a}`. -/
theorem relativeHomology.isIso_map_sdiff_of_starLike {S C : Set E} {a : E} (haC : a ∈ C)
    (hCb : Bornology.IsBounded C)
    (hS : ∀ p ∈ S, p ≠ a → ∀ t : ℝ, 1 ≤ t → a + t • (p - a) ∈ S)
    (hC : ∀ p ∈ S, p ∉ C → ∀ t : ℝ, 1 ≤ t → a + t • (p - a) ∉ C)
    (hB : MapsTo (ContinuousMap.id E) (S \ C) (S \ {a})) (i : ℕ) :
    IsIso (relativeHomology.map R (ContinuousMap.id E) (sdiff_subset : S \ C ⊆ S)
      (sdiff_subset : S \ {a} ⊆ S) (mapsTo_id S) hB i) := by
  obtain ⟨ρ, hρ⟩ := hCb.subset_ball a
  have hρ0 : 0 < ρ := by
    have h := hρ haC
    rwa [Metric.mem_ball, dist_self] at h
  have hne : ∀ p : ↥(S \ {a}), 0 < ‖(p : E) - a‖ := fun p =>
    norm_pos_iff.2 (sub_ne_zero.2 p.2.2)
  -- the stretching factor
  let μ : ↥(S \ {a}) → ℝ := fun p => max 1 (ρ / ‖(p : E) - a‖)
  have hμc : Continuous μ :=
    continuous_const.max (continuous_const.div
      ((continuous_subtype_val.sub continuous_const).norm) fun p => (hne p).ne')
  have hμ1 : ∀ p, 1 ≤ μ p := fun p => le_max_left _ _
  have hpush : ∀ p : ↥(S \ {a}), ∀ c : ℝ, 1 ≤ c → a + c • ((p : E) - a) ∈ S \ {a} := by
    intro p c hc
    refine ⟨hS p p.2.1 p.2.2 c hc, fun h => ?_⟩
    have h0 : c • ((p : E) - a) = 0 := by simpa using h
    rcases smul_eq_zero.1 h0 with h1 | h1
    · linarith
    · exact p.2.2 (sub_eq_zero.1 h1)
  have hpush' : ∀ p : ↥(S \ C), ∀ c : ℝ, 1 ≤ c → a + c • ((p : E) - a) ∈ S \ C := fun p c hc =>
    ⟨hS p p.2.1 (fun h => p.2.2 (h ▸ haC)) c hc, hC p p.2.1 p.2.2 c hc⟩
  have hfar : ∀ p : ↥(S \ {a}), a + μ p • ((p : E) - a) ∈ S \ C := by
    intro p
    refine ⟨(hpush p _ (hμ1 p)).1, fun h => ?_⟩
    have h1 := hρ h
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (zero_le_one.trans (hμ1 p))] at h1
    have h2 : ρ ≤ μ p * ‖(p : E) - a‖ :=
      calc ρ = ρ / ‖(p : E) - a‖ * ‖(p : E) - a‖ := by rw [div_mul_cancel₀ _ (hne p).ne']
        _ ≤ μ p * ‖(p : E) - a‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
    linarith
  let incl : C(↥(S \ C), ↥(S \ {a})) := restrictPair (ContinuousMap.id E) hB
  let f : C(↥(S \ {a}), ↥(S \ C)) :=
    ⟨fun p => ⟨a + μ p • ((p : E) - a), hfar p⟩,
      (continuous_const.add (hμc.smul (continuous_subtype_val.sub continuous_const))).subtype_mk _⟩
  let H₁ : ContinuousMap.Homotopy (ContinuousMap.id ↥(S \ {a})) (incl.comp f) :=
    { toFun := fun x => ⟨a + (1 + (x.1 : ℝ) * (μ x.2 - 1)) • ((x.2 : E) - a),
        hpush x.2 _ (by nlinarith [x.1.2.1, hμ1 x.2])⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_const.add (Continuous.smul ?_ ?_)) _
        · exact continuous_const.add ((continuous_subtype_val.comp continuous_fst).mul
            ((hμc.comp continuous_snd).sub continuous_const))
        · exact (continuous_subtype_val.comp continuous_snd).sub continuous_const
      map_zero_left := fun p => Subtype.ext (by simp)
      map_one_left := fun p => Subtype.ext (by
        change a + (1 + ((1 : unitInterval) : ℝ) * (μ p - 1)) • ((p : E) - a) =
          a + μ p • ((p : E) - a)
        rw [Set.Icc.coe_one, one_mul, add_sub_cancel]) }
  let H₂ : ContinuousMap.Homotopy (ContinuousMap.id ↥(S \ C)) (f.comp incl) :=
    { toFun := fun x => ⟨a + (1 + (x.1 : ℝ) * (μ (incl x.2) - 1)) • ((x.2 : E) - a),
        hpush' x.2 _ (by nlinarith [x.1.2.1, hμ1 (incl x.2)])⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_const.add (Continuous.smul ?_ ?_)) _
        · exact continuous_const.add ((continuous_subtype_val.comp continuous_fst).mul
            ((hμc.comp (incl.continuous.comp continuous_snd)).sub continuous_const))
        · exact (continuous_subtype_val.comp continuous_snd).sub continuous_const
      map_zero_left := fun p => Subtype.ext (by simp)
      map_one_left := fun p => Subtype.ext (by
        change a + (1 + ((1 : unitInterval) : ℝ) * (μ (incl p) - 1)) • ((p : E) - a) =
          a + μ (incl p) • ((p : E) - a)
        rw [Set.Icc.coe_one, one_mul, add_sub_cancel]) }
  exact relativeHomology.isIso_map_of_quasiIso R (ContinuousMap.id E) _ _ (mapsTo_id S) hB
    (quasiIso_singularChainMap_restrictPair_id_self R _)
    (quasiIso_singularChainMap_of_homotopyEquiv R _
      { toFun := incl
        invFun := f
        left_inv := ⟨H₂.symm⟩
        right_inv := ⟨H₁.symm⟩ } (fun _ => rfl)) i

end FurtherProofs.RationalSurgery.AlgebraicTopology
