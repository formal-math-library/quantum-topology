/-
Homotopies of maps to a space are invertible.
-/
import Canon.Lemmas.FurtherTheory.LinkManifold.SpacesOver

/-!
# Homotopies are invertible

A morphism over the identity of a space is a homotopy of maps to `L`.  The reversed homotopy is its
inverse, up to a path of morphisms.

## Main results

* `FurtherTheory.OverLink.LCOver.joined_comp_reverse`: the homotopy followed by the reversed one is
  joined to the identity.
-/

open CategoryTheory Topology
open scoped NNReal unitInterval

noncomputable section

namespace FurtherTheory.OverLink.LCOver

variable {L : Type} [TopologicalSpace L] {X : LCSpace} {f g : C(X.carrier, L)}
  (i : (⟨X, f⟩ : LCOver L) ⟶ ⟨X, g⟩)

/-- The length of a homotopy of maps out of `X`. -/
abbrev len : C(X.carrier, ℝ≥0) := Hom.length i

/-- The values of a homotopy of maps out of `X`. -/
abbrev val : C(ℝ≥0 × X.carrier, L) := Hom.path i

/-- The reversed homotopy. -/
def reverse (hi : Hom.map i = .id X.carrier) : (⟨X, g⟩ : LCOver L) ⟶ ⟨X, f⟩ :=
  ⟨(.id X.carrier, len i, (val i).comp ⟨fun q => (len i q.2 - q.1, q.2), by fun_prop⟩),
    fun p => by
      change val i (len i p - 0, p) = g p
      rw [tsub_zero, Hom.path_of_le i _ p le_rfl, hi]
      rfl, fun t p ht => by
      change val i (len i p - t, p) = f p
      rw [tsub_eq_zero_of_le (show len i p ≤ t from ht)]
      exact Hom.path_zero i p⟩

/-- The reversed homotopy of the reversed homotopy is the homotopy. -/
theorem reverse_reverse (hi : Hom.map i = .id X.carrier) : reverse (reverse i hi) rfl = i := by
  refine Hom.ext hi.symm rfl (ContinuousMap.ext fun ⟨t, p⟩ => ?_)
  change val i (len i p - (len i p - t), p) = _
  rcases le_total t (len i p) with ht | ht
  · rw [tsub_tsub_cancel_of_le ht]
  · rw [tsub_eq_zero_of_le ht, tsub_zero, Hom.path_of_le i _ p le_rfl, Hom.path_of_le i _ p ht]

/-- The homotopy run through up to a time, and back. -/
def back (s : I) : (⟨X, f⟩ : LCOver L) ⟶ ⟨X, f⟩ :=
  ⟨(.id X.carrier, .const _ (2 * unitInterval.toNNReal s) * len i, (val i).comp
    ⟨fun q => (min q.1 (2 * unitInterval.toNNReal s * len i q.2 - q.1), q.2), by fun_prop⟩),
      fun p => by
      change val i (min 0 _, p) = f p
      rw [min_eq_left zero_le]
      exact Hom.path_zero i p, fun t p ht => by
      change val i (min t (2 * unitInterval.toNNReal s * len i p - t), p) = f p
      rw [tsub_eq_zero_of_le (show 2 * unitInterval.toNNReal s * len i p ≤ t from ht),
        min_eq_right zero_le]
      exact Hom.path_zero i p⟩

/-- The homotopy run through up to a time and back depends continuously on the time. -/
theorem continuous_back : Continuous (back i) := by
  have hs : Continuous fun q : I × (ℝ≥0 × X.carrier) => unitInterval.toNNReal q.1 :=
    unitInterval.toNNReal_continuous.comp continuous_fst
  refine Continuous.subtype_mk (continuous_const.prodMk (Continuous.prodMk ?_ ?_)) _
  · exact (ContinuousMap.continuous_const'.comp
      (continuous_const.mul unitInterval.toNNReal_continuous)).mul continuous_const
  · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact (val i).continuous.comp ((continuous_snd.fst.min (((continuous_const.mul hs).mul
      ((len i).continuous.comp continuous_snd.snd)).sub continuous_snd.fst)).prodMk
        continuous_snd.snd)

/-- At the beginning the homotopy is constant. -/
theorem back_zero : back i 0 = 𝟙 (⟨X, f⟩ : LCOver L) := by
  refine Hom.ext rfl (ContinuousMap.ext fun p => ?_) (ContinuousMap.ext fun ⟨t, p⟩ => ?_)
  · change 2 * unitInterval.toNNReal 0 * len i p = 0
    simp
  · change val i (min t (2 * unitInterval.toNNReal 0 * len i p - t), p) = f p
    simpa using Hom.path_zero i p

/-- At the end the whole homotopy is run through, and back. -/
theorem back_one (hi : Hom.map i = .id X.carrier) : back i 1 = i ≫ reverse i hi := by
  have h2 : ∀ p, 2 * unitInterval.toNNReal 1 * len i p = len i p + len i p := fun p => by
    simp [two_mul]
  refine Hom.ext ?_ (ContinuousMap.ext fun p => ?_) (ContinuousMap.ext fun ⟨t, p⟩ => ?_)
  · exact hi.symm
  · change 2 * unitInterval.toNNReal 1 * len i p = len i p + len i (Hom.map i p)
    rw [hi, h2]
    rfl
  · change val i (min t (2 * unitInterval.toNNReal 1 * len i p - t), p) =
      Hom.compFun i (reverse i hi) (t, p)
    rw [h2]
    rcases le_total t (len i p) with ht | ht
    · rw [min_eq_left (le_tsub_of_add_le_left (add_le_add ht ht))]
      exact (if_pos ht).symm
    · rw [Hom.compFun_of_le i _ ht, hi, min_eq_right (tsub_le_iff_left.2 (add_le_add ht ht))]
      change _ = val i (len i p - (t - len i p), p)
      rw [tsub_tsub_eq_add_tsub_of_le ht]

/-- The homotopy followed by the reversed one is joined to the identity. -/
theorem joined_comp_reverse (hi : Hom.map i = .id X.carrier) :
    Joined (𝟙 (⟨X, f⟩ : LCOver L)) (i ≫ reverse i hi) :=
  ⟨⟨⟨back i, continuous_back i⟩, back_zero i, back_one i hi⟩⟩

end FurtherTheory.OverLink.LCOver
