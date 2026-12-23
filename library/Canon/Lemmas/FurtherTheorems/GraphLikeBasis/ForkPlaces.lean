/-
The strands of two banded points on one arc.
-/
import Canon.Lemmas.Skein.StripGraph.Cells

/-!
# The strands of two banded points on one arc

A wide interval has two banded points on its left and right quarters.

## Main definitions

* `FurtherTheorems.GraphLikeBasis.forkPlaces`: the places of the strands of the two points.

## Main results

* `FurtherTheorems.GraphLikeBasis.sub_mem_range_forkPlaces`,
  `FurtherTheorems.GraphLikeBasis.add_mem_range_forkPlaces`: the strands on each quarter are those of
  its point.
-/

open Set Skein

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

/-- The places on a wide interval of the strands of its two points, `a` strands of the left point
and `b` of the right one. -/
def forkPlaces (a b : ℕ) : Fin (a + b) → ℝ :=
  Fin.addCases (fun k => (cableCentre a k - 2) / 4) fun k => (cableCentre b k + 2) / 4

variable {a b : ℕ}

@[simp]
theorem forkPlaces_castAdd (k : Fin a) :
    forkPlaces a b (k.castAdd b) = (cableCentre a k - 2) / 4 := by
  simp [forkPlaces]

@[simp]
theorem forkPlaces_natAdd (k : Fin b) :
    forkPlaces a b (k.natAdd a) = (cableCentre b k + 2) / 4 := by
  simp [forkPlaces]

/-- The strands on the left quarter are those of the left point. -/
theorem sub_mem_range_forkPlaces {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    (t - 2) / 4 ∈ range (forkPlaces a b) ↔ t ∈ range (cableCentre a) := by
  constructor
  · rintro ⟨k, hk⟩
    revert hk
    refine k.addCases (fun k hk => ?_) (fun k hk => ?_)
    · rw [forkPlaces_castAdd] at hk
      exact ⟨k, by linarith⟩
    · rw [forkPlaces_natAdd] at hk
      linarith [ht.2, (cableCentre_mem_Ioo k).1]
  · rintro ⟨k, rfl⟩
    exact ⟨k.castAdd b, forkPlaces_castAdd k⟩

/-- The strands on the right quarter are those of the right point. -/
theorem add_mem_range_forkPlaces {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    (t + 2) / 4 ∈ range (forkPlaces a b) ↔ t ∈ range (cableCentre b) := by
  constructor
  · rintro ⟨k, hk⟩
    revert hk
    refine k.addCases (fun k hk => ?_) (fun k hk => ?_)
    · rw [forkPlaces_castAdd] at hk
      linarith [ht.1, (cableCentre_mem_Ioo k).2]
    · rw [forkPlaces_natAdd] at hk
      exact ⟨k, by linarith⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k.natAdd a, forkPlaces_natAdd k⟩

end FurtherTheorems.GraphLikeBasis
