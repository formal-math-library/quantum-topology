/-
CAT(0) orthoscheme cones by induction on the rank.
-/
import Canon.Lemmas.Geometry.CATZero.RadialCATZero
import Canon.Lemmas.Geometry.OrthoschemeCone.SliceMetric

/-!
# The induction on the rank

The slice of an interval is locally CAT(0) off the origin by the shorter intervals. So when no
slice has a short loop, given the shorter intervals, all cones are CAT(0).

## Main results

* `Geometry.OrthoschemeCone.hasGeodesics_and_isCATZeroSet_univ`: the induction.
-/

open Set

namespace Geometry.OrthoschemeCone

variable {P : Type*} [PartialOrder P] [Fintype P] {N : ℕ} {r : P → ℕ}

/-- **CAT(0) cones by induction on the rank.** The cones of the intervals below the rank
difference `k + 1` are geodesic and CAT(0) if, given those of shorter intervals, no slice of
such an interval has a short loop. -/
theorem hasGeodesics_and_isCATZeroSet_univ (hr : StrictMono r) (hN : ∀ z, r z ≤ N) {k : ℕ}
    (hloop : ∀ a b : P, a < b → r b ≤ r a + k →
      (∀ a' b' : P, a' < b' → r b' + r a < r b + r a' →
        Metric.HasGeodesics (OrthoschemeCone N r a' b') ∧
          Metric.IsCATZeroSet (univ : Set (OrthoschemeCone N r a' b'))) →
      Metric.HasGeodesics (Slice N r a b) →
        ∀ θ ζ, ¬ (sliceRadial (a := a) (b := b) hr hN).IsShortLoop θ ζ)
    {a b : P} (hab : a < b) (hk : r b ≤ r a + k) :
    Metric.HasGeodesics (OrthoschemeCone N r a b) ∧
      Metric.IsCATZeroSet (univ : Set (OrthoschemeCone N r a b)) := by
  suffices key : ∀ j ≤ k, ∀ a b : P, a < b → r b - r a = j →
      Metric.HasGeodesics (OrthoschemeCone N r a b) ∧
        Metric.IsCATZeroSet (univ : Set (OrthoschemeCone N r a b)) from
    key _ (by omega) a b hab rfl
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hjk a b hab hj
    have hlt := hr hab
    have := Slice.properSpace (a := a) (b := b) hr hN
    have hG := Slice.hasGeodesics hr hN hab
    refine ⟨OrthoschemeCone.hasGeodesics hr hN, isCATZeroSet_univ_of_slice hr hN hab ?_⟩
    refine Metric.RadialStructure.isCATZeroSet_univ_of_forall_not_isShortLoop
      (R := sliceRadial hr hN) hG
      (fun _ _ h => Slice.eq_of_dist_eq_zero hr hN h)
      (fun y hy => Slice.exists_isCATZeroSet_ball hr hN hab (fun v hav hvb => ?_)
        fun e => hy.ne' (by rw [e, dist_self]))
      (hloop a b hab (by omega) (fun a' b' hab' h' => ?_) hG)
    · have h₁ := hr hav
      have h₂ := hr hvb
      exact ⟨(ih (r v - r a) (by omega) (by omega) a v hav rfl).2,
        (ih (r b - r v) (by omega) (by omega) v b hvb rfl).2⟩
    · have h₁ := hr hab'
      exact ih (r b' - r a') (by omega) (by omega) a' b' hab' rfl

end Geometry.OrthoschemeCone
