/-
The classes of generators in one colour of a complex with labels.
-/
import Canon.Lemmas.FloerAnalysis.SURG.ClassSplitting
import Canon.Lemmas.KnotFloer.ZeroSurgery.TriangleCount

/-!
# The classes of one colour

Let the differential of a complex keep an integer label of the generators, and let a value of the
generators be an affine function of the label.  If only the classes with small values have
homology, then each residue of the labels modulo a large number contains one such class at most,
so that two residues far from each other cannot both have homology at small values.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_hatRank_colour`: the homology of a residue.
* `FurtherTheorems.ZeroSurgery.false_of_colours`: two residues.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Surgery KnotFloer.SurgeryFormula Module

noncomputable section

namespace FurtherTheorems.ZeroSurgery

variable {X : Type*} [Finite X] {c : X → X → ℤ → ZMod 2} {ℓ : X → ℤ}
  (hc : ∀ x y n, n < 0 → c x y n = 0) (hℓ : ∀ x y n, c x y n ≠ 0 → ℓ y = ℓ x)

include hc hℓ

/-- **The hat homology of a residue** of the labels with only one class that has any. -/
theorem exists_hatRank_colour {m : ℕ} {t : ZMod m}
    (ht : 0 < hatRank fun x y : {x // (ℓ x : ZMod m) = t} => c x y)
    (huniq : ∀ x y, (ℓ x : ZMod m) = t → (ℓ y : ZMod m) = t →
      hatRank (fun x' y' : {x' // ℓ x' = ℓ x} => c x' y') ≠ 0 →
      hatRank (fun x' y' : {x' // ℓ x' = ℓ y} => c x' y') ≠ 0 → ℓ x = ℓ y) :
    ∃ x, (ℓ x : ZMod m) = t ∧ hatRank (fun x y : {x // (ℓ x : ZMod m) = t} => c x y) =
      hatRank fun x' y' : {x' // ℓ x' = ℓ x} => c x' y' := by
  classical
  let lab : {x // (ℓ x : ZMod m) = t} → range ℓ := fun x => ⟨ℓ x, mem_range_self x.1⟩
  have := (finite_range ℓ).fintype
  have hsingle : ∀ x y : {x // (ℓ x : ZMod m) = t},
      Plus.hatMap (fun x y : {x // (ℓ x : ZMod m) = t} => c x y) (Finsupp.single x 1) y = c x y 0 :=
    Plus.hatMap_single fun x y n => hc x y n
  have hsum := finrank_differentialHomology_eq_sum_classes
    (δ := Plus.hatMap fun x y : {x // (ℓ x : ZMod m) = t} => c x y) (lab := lab) fun x y h =>
      Subtype.ext (hℓ _ _ 0 (hsingle x y ▸ h))
  have hpart : ∀ x : {x // (ℓ x : ZMod m) = t}, finrank (ZMod 2) (differentialHomology
      (levelComponent lab lab {lab x}
        (Plus.hatMap fun x y : {x // (ℓ x : ZMod m) = t} => c x y))) =
      hatRank fun x' y' : {x' // ℓ x' = ℓ x} => c x' y' := fun x => by
    refine (hatRank_eq_finrank (fun _ _ n => hc _ _ n)
      ⟨fun y => ⟨⟨y.1, (congrArg _ y.2).trans x.2⟩, Subtype.ext y.2⟩,
        fun y => ⟨y.1.1, congrArg Subtype.val y.2⟩, fun _ => rfl, fun _ => rfl⟩
      fun y z => ?_).symm
    exact (levelComponent_single _ _ _).trans (hsingle _ _)
  have hzero : ∀ l : range ℓ, (∀ x, lab x ≠ l) → finrank (ZMod 2) (differentialHomology
      (levelComponent lab lab {l}
        (Plus.hatMap fun x y : {x // (ℓ x : ZMod m) = t} => c x y))) = 0 := fun l hl => by
    have : IsEmpty {x // lab x ∈ ({l} : Set (range ℓ))} := ⟨fun x => hl x.1 x.2⟩
    have : Subsingleton (differentialHomology (levelComponent lab lab {l}
        (Plus.hatMap fun x y : {x // (ℓ x : ZMod m) = t} => c x y))) :=
      (homologyMk_surjective _).subsingleton
    exact finrank_zero_of_subsingleton
  change hatRank (fun x y : {x // (ℓ x : ZMod m) = t} => c x y) = _ at hsum
  obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum ▸ ht.ne')
  obtain ⟨x, rfl⟩ : ∃ x, lab x = l := by
    by_contra h
    exact hl (hzero l (not_exists.1 h))
  refine ⟨x, x.2, hsum.trans ((Finset.sum_eq_single (lab x) (fun l _ hne => ?_)
    fun h => absurd (Finset.mem_univ _) h).trans (hpart x))⟩
  by_contra h
  obtain ⟨y, rfl⟩ : ∃ y, lab y = l := by
    by_contra h'
    exact h (hzero l (not_exists.1 h'))
  exact hne (Subtype.ext (huniq y x y.2 x.2 (hpart y ▸ h) (hpart x ▸ hl)))

/-- **Two residues at the distance `2 g - 2`** do not both have much hat homology, when it is small
in the classes of value `2 g - 2` and zero in those of larger values. -/
theorem false_of_colours {v : X → ℤ} {e : ℤ} (he : e ≠ 0)
    (hv : ∀ x y, v x - v y = 2 * e * (ℓ y - ℓ x)) {g : ℤ}
    (h0 : ∀ x, 2 * g - 2 < |v x| → hatRank (fun x' y' : {x' // ℓ x' = ℓ x} => c x' y') = 0)
    (h2 : ∀ x, |v x| = 2 * g - 2 → hatRank (fun x' y' : {x' // ℓ x' = ℓ x} => c x' y') ≤ 2)
    {m : ℕ} (hm : 4 * g < m) {a b : ℤ} (hab : a - b = 2 * g - 2)
    (ha : 2 < hatRank fun x y : {x // (ℓ x : ZMod m) = a} => c x y)
    (hb : 2 < hatRank fun x y : {x // (ℓ x : ZMod m) = b} => c x y) : False := by
  have he1 : 1 ≤ |e| := Int.one_le_abs he
  have hle : ∀ x y, 2 * |ℓ x - ℓ y| ≤ |v x| + |v y| := fun x y => by
    have h := abs_sub (v x) (v y)
    rw [hv, abs_mul, abs_mul, abs_two, abs_sub_comm] at h
    nlinarith [abs_nonneg (ℓ x - ℓ y)]
  have hclass : ∀ t : ℤ, 2 < hatRank (fun x y : {x // (ℓ x : ZMod m) = t} => c x y) →
      ∃ x, (ℓ x : ZMod m) = t ∧ |v x| < 2 * g - 2 := fun t ht => by
    obtain ⟨x, hx, e⟩ := exists_hatRank_colour hc hℓ (pos_of_gt ht) fun x y hx hy hx0 hy0 => by
      have h1 := not_lt.1 (mt (h0 x) hx0)
      have h2 := not_lt.1 (mt (h0 y) hy0)
      have h3 := hle x y
      refine sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd (m := (m : ℤ)) ?_ (by omega))
      exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (hy.trans hx.symm)
    refine ⟨x, hx, lt_of_le_of_ne (not_lt.1 fun h => ?_) fun h => ?_⟩
    · have := h0 x h
      omega
    · have := h2 x h
      omega
  obtain ⟨x, hx, hvx⟩ := hclass a ha
  obtain ⟨y, hy, hvy⟩ := hclass b hb
  have h3 := hle x y
  have hdvd : (m : ℤ) ∣ (ℓ x - ℓ y) - (a - b) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hx, hy]
    ring
  have h4 := abs_lt.1 (show |ℓ x - ℓ y| < 2 * g - 2 by omega)
  have h5 := Int.eq_zero_of_abs_lt_dvd hdvd (abs_lt.2 ⟨by omega, by omega⟩)
  omega

end FurtherTheorems.ZeroSurgery

end
