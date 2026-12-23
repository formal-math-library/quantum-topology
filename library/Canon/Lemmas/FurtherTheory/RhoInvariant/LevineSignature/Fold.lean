/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Duality.Support
import Canon.Lemmas.TopologicalTheories.Rank.Base.Seam.Setting
import Canon.Lemmas.RelativeCohomology.Homotopy

/-!
# The fold of the open seam

The fold `(x, s) ↦ (x, |s|)` of the open seam is homotopic to a map into the points near the upper
end, through points that are never lower.  So the pull back by the fold of a cocycle supported in a
set `C` away from the upper end is the coboundary of a cochain supported in the points that lie
below `C`, up to the sign of the height.

## Main definitions and results

* `FurtherTheory.RhoInvariant.seamFold`: the fold.
* `FurtherTheory.RhoInvariant.folded C`, `FurtherTheory.RhoInvariant.below C`: the points over `C`
  and below `C`.
* `FurtherTheory.RhoInvariant.exists_fold_primitive`: the primitive.
-/

open Set AlgebraicTopology FarTopology.Rank.Base
open Surface (StandardCut.carrier StandardCut.level)

noncomputable section

namespace FurtherTheory.RhoInvariant

variable {g : ℕ}

/-- The fold of the open seam onto the part of non-negative height. -/
def seamFold (g : ℕ) : C(seamInterior g, seamInterior g) :=
  ⟨fun y => ⟨(y.1.1, |y.1.2|), y.2.1, by linarith [abs_nonneg y.1.2], abs_lt.2 y.2.2⟩,
    by fun_prop⟩

/-- The fold followed by a lift of the low points to the height `t`. -/
def seamLift (g : ℕ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    C(unitInterval × seamInterior g, seamInterior g) :=
  ⟨fun p => ⟨(p.2.1.1, max |p.2.1.2| ((p.1 : ℝ) * t)), p.2.2.1,
    lt_max_of_lt_left (by linarith [abs_nonneg p.2.1.2]),
    max_lt (abs_lt.2 p.2.2.2) (by nlinarith [p.1.2.1, p.1.2.2, ht.1, ht.2])⟩, by fun_prop⟩

/-- The points of the band whose fold is in `C`. -/
def folded (C : Set (StandardCut.carrier g × ℝ)) : Set (StandardCut.carrier g × ℝ) :=
  {q | (q.1, |q.2|) ∈ C}

/-- The points of the band whose height is in absolute value at most that of a point of `C` over
the same point of the surface. -/
def below (C : Set (StandardCut.carrier g × ℝ)) : Set (StandardCut.carrier g × ℝ) :=
  {q | ∃ s, |q.2| ≤ s ∧ (q.1, s) ∈ C}

/-- The points over `C` lie below `C`. -/
theorem folded_subset_below (C : Set (StandardCut.carrier g × ℝ)) : folded C ⊆ below C :=
  fun q hq => ⟨|q.2|, le_rfl, hq⟩

/-- The points below a compact set are compact. -/
theorem isCompact_below {C : Set (StandardCut.carrier g × ℝ)} (hC : IsCompact C) :
    IsCompact (below C) := by
  have h : below C = (fun p : (StandardCut.carrier g × ℝ) × ℝ => (p.1.1, p.2 * p.1.2)) ''
      ((C ∩ {q | 0 ≤ q.2}) ×ˢ Icc (-1) 1) := by
    ext ⟨x, u⟩
    constructor
    · rintro ⟨s, hs, hC⟩
      have hs' : |u| ≤ s := hs
      have hs0 : 0 ≤ s := (abs_nonneg u).trans hs'
      refine ⟨((x, s), u / s), ⟨⟨hC, hs0⟩, abs_le.1 ?_⟩, Prod.ext rfl ?_⟩
      · rw [abs_div, abs_of_nonneg hs0]
        exact div_le_one_of_le₀ hs' hs0
      · rcases hs0.eq_or_lt with h | h
        · subst h
          simpa using (abs_nonpos_iff.1 hs').symm
        · exact div_mul_cancel₀ u h.ne'
    · rintro ⟨⟨⟨y, s⟩, v⟩, ⟨⟨hC, hs⟩, hv⟩, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      refine ⟨s, ?_, hC⟩
      show |v * s| ≤ s
      rw [abs_mul, abs_of_nonneg (show 0 ≤ s from hs)]
      exact mul_le_of_le_one_left hs (abs_le.2 hv)
  rw [h]
  exact ((hC.inter_right (isClosed_le continuous_const continuous_snd)).prod isCompact_Icc).image
    (by fun_prop)

/-- The points over a compact set are compact. -/
theorem isCompact_folded {C : Set (StandardCut.carrier g × ℝ)} (hC : IsCompact C) :
    IsCompact (folded C) :=
  (isCompact_below hC).of_isClosed_subset (hC.isClosed.preimage (by fun_prop))
    (folded_subset_below C)

variable {R : Type} [CommRing R]

/-- **The primitive of a folded cocycle.** -/
theorem exists_fold_primitive {C : Set (StandardCut.carrier g × ℝ)} {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (hC : ∀ q ∈ C, q.2 < t) {φ : singularCochain (seamInterior g) R 2}
    (hφ : singularCoboundary R (seamInterior g) R 2 φ = 0)
    (hφC : IsVanishingOn φ (Subtype.val ⁻¹' Cᶜ)) :
    ∃ ζ : singularCochain (seamInterior g) R 1,
      singularCoboundary R (seamInterior g) R 1 ζ = singularCochainMap R R 2 (seamFold g) φ ∧
        IsVanishingOn ζ (Subtype.val ⁻¹' (below C)ᶜ) := by
  set S : Set (seamInterior g) := Subtype.val ⁻¹' (below C)ᶜ
  set T : Set (seamInterior g) := Subtype.val ⁻¹' Cᶜ
  let f₁ : C(seamInterior g, seamInterior g) := (seamLift g ht).comp ⟨fun y => (1, y), by fun_prop⟩
  have hH : ∀ τ, ∀ y ∈ S, seamLift g ht (τ, y) ∈ T := fun τ y hy h =>
    hy ⟨_, le_max_left _ _, h⟩
  have hf : MapsTo (seamFold g) S T := fun y hy h => hy ⟨_, le_rfl, h⟩
  have h1 : ∀ y, f₁ y ∈ T := fun y h => by
    have h2 := hC _ h
    change max |y.1.2| (1 * t) < t at h2
    linarith [le_max_right |y.1.2| (1 * t)]
  have hg : MapsTo f₁ S T := fun y _ => h1 y
  have key := relativeCohomology.map_eq_of_homotopy R R 2 (S := S) (T := T) hf hg (seamLift g ht)
    (fun y => Subtype.ext (Prod.ext rfl (by
      show max |y.1.2| (0 * t) = |y.1.2|
      rw [zero_mul, max_eq_left (abs_nonneg _)])))
    (fun _ => rfl) hH
  let φ' : relativeCocycles R (seamInterior g) R T 2 :=
    ⟨φ, mem_relativeCocycles_iff.2 ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => hφC σ hσ, hφ⟩⟩
  have h : relativeCohomology.map R R 2 (seamFold g) hf (Submodule.Quotient.mk φ') =
    relativeCohomology.map R R 2 f₁ hg (Submodule.Quotient.mk φ') := by rw [key]
  rw [relativeCohomology.map_mk, relativeCohomology.map_mk,
    relativeCohomology.mk_eq_mk_iff] at h
  obtain ⟨ζ, hζ, hd⟩ := mem_relativeCoboundaries_succ_iff.1 h
  refine ⟨ζ, hd.trans ?_, mem_relativeCochains_iff_forall.1 hζ⟩
  have h0 : singularCochainMap R R 2 f₁ φ = 0 := funext fun σ => hφC _ fun t => h1 _
  exact (congrArg (fun ψ => singularCochainMap R R 2 (seamFold g) φ - ψ) h0).trans (sub_zero _)

end FurtherTheory.RhoInvariant
