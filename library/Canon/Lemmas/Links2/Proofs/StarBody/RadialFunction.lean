/-
The radial extent of the proofs and the official radial function.
-/
import Canon.Other.Proofs.Lemmas.Topology.StarBody
import Canon.Published2.StarBody

/-!
# The radial function of a set

The proofs measure how far a set `K` reaches in the direction of a vector `u` by a real number
(`Canon.radialExtent`), the official radial function by an extended non-negative one.  The first is
the second, read as a real number, for every set and every vector; where `K` contains points of the
ray as far out as one likes, the official value is `∞` and the real number is `0`.

## Main results

* `Published2.Links.StarBody.radialExtent_eq`: the real number is read off the radial function.
* `Published2.Links.StarBody.ofReal_radialExtent_eq_iff`: when it gives the radial function back.
-/

open Published2.StarBody
open scoped ENNReal NNReal

namespace Published2.Links.StarBody

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The radial function.**  The radial extent of a set in the direction of a vector is the real
number underlying the radial function of the set at the vector. -/
theorem radialExtent_eq (K : Set V) (u : V) :
    Canon.radialExtent K u = (radialFunction K u).toReal := by
  have h : radialFunction K u = sSup ((↑) '' {a : ℝ≥0 | (a : ℝ) • u ∈ K}) := sSup_image.symm
  rw [h, ENNReal.toReal_sSup _ (by rintro _ ⟨a, -, rfl⟩; exact ENNReal.coe_ne_top),
    Set.image_image, Canon.radialExtent]
  congr 1
  ext a
  exact ⟨fun ⟨ha, h⟩ => ⟨⟨a, ha⟩, h, rfl⟩, by rintro ⟨b, hb, rfl⟩; exact ⟨b.2, hb⟩⟩

/-- The radial extent gives the radial function back exactly in the directions in which the points
of the set stay within a bounded distance. -/
theorem ofReal_radialExtent_eq_iff (K : Set V) (u : V) :
    ENNReal.ofReal (Canon.radialExtent K u) = radialFunction K u ↔
      BddAbove {a : ℝ | 0 ≤ a ∧ a • u ∈ K} := by
  rw [radialExtent_eq, ENNReal.ofReal_toReal_eq_iff]
  constructor
  · intro h
    refine ⟨(radialFunction K u).toReal, fun a ha => ?_⟩
    refine (ENNReal.ofReal_le_iff_le_toReal h).1 ((ENNReal.ofReal_eq_coe_nnreal ha.1).trans_le ?_)
    exact le_iSup₂_of_le (f := fun (a : ℝ≥0) (_ : (a : ℝ) • u ∈ K) => (a : ℝ≥0∞)) ⟨a, ha.1⟩ ha.2
      le_rfl
  · rintro ⟨B, hB⟩
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := B)) (iSup₂_le fun a ha => ?_)
    exact (ENNReal.ofReal_coe_nnreal (p := a)).symm.trans_le
      (ENNReal.ofReal_le_ofReal (hB ⟨a.2, ha⟩))

end Published2.Links.StarBody
