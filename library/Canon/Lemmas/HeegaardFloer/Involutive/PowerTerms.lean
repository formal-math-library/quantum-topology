/-
The involutive correction terms by powers of `U`.
-/
import Canon.Lemmas.HeegaardFloer.Involutive.Cone

/-!
# The involutive correction terms by powers of `U`

A homogeneous class of the involutive homology lies in `Q L`, for the localisation `L` at `U`,
exactly when a power of `U` carries it into the image of `Q`.  So both correction terms are read
from the classes that no power of `U` kills.

## Main results

* `HeegaardFloer.Involutive.isLowerCorrectionTerm_iff_pow`
* `HeegaardFloer.Involutive.isUpperCorrectionTerm_iff_pow`
-/

open scoped Polynomial
open Polynomial

namespace HeegaardFloer.Involutive

variable {B : Type*} {U δ ι : Module.End (ZMod 2) (B →₀ ZMod 2)} {gr : B → ℤ} {c d : ℚ}

/-- **The lower correction term** is the greatest degree of a homogeneous class `v` which no power
of `U` kills and for which no `U ^ n v` lies in the image of `Q`. -/
theorem isLowerCorrectionTerm_iff_pow : IsLowerCorrectionTerm U δ gr ι c d ↔
    IsGreatest {q : ℚ | ∃ (k : ℤ) (v : homology U δ ι),
      v ∈ homologyPiece (coneU U) (differential δ ι) (grading gr) k ∧
      (∀ n : ℕ, (X ^ n : (ZMod 2)[X]) • v ≠ 0) ∧
      (∀ n : ℕ, (X ^ n : (ZMod 2)[X]) • v ∉ LinearMap.range (qMap U δ ι)) ∧ q = k + c} d := by
  refine iff_of_eq (congrArg (IsGreatest · d) (Set.ext fun q => exists₂_congr fun k v =>
    and_congr_right fun _ => ?_))
  rw [Cone.mem_qLocalized, ← and_assoc]
  refine and_congr_left fun _ => ⟨fun h => ⟨fun n hn => h ⟨n, 0, ?_⟩, fun n hn => ?_⟩, fun h => ?_⟩
  · rw [hn, map_zero]
  · obtain ⟨w, hw⟩ := hn
    exact h ⟨n, w, hw.symm⟩
  · rintro ⟨n, w, hw⟩
    exact h.2 n ⟨w, hw.symm⟩

/-- **The upper correction term** is one more than the greatest degree of a homogeneous class `v`
which no power of `U` kills and for which some `U ^ m v` lies in the image of `Q`. -/
theorem isUpperCorrectionTerm_iff_pow : IsUpperCorrectionTerm U δ gr ι c d ↔
    IsGreatest {q : ℚ | ∃ (k : ℤ) (v : homology U δ ι),
      v ∈ homologyPiece (coneU U) (differential δ ι) (grading gr) k ∧
      (∀ n : ℕ, (X ^ n : (ZMod 2)[X]) • v ≠ 0) ∧
      (∃ m : ℕ, (X ^ m : (ZMod 2)[X]) • v ∈ LinearMap.range (qMap U δ ι)) ∧ q = k + c + 1} d := by
  refine iff_of_eq (congrArg (IsGreatest · d) (Set.ext fun q => exists₂_congr fun k v =>
    and_congr_right fun _ => ?_))
  rw [Cone.mem_qLocalized, Ne, Cone.toLocalized_eq_zero, not_exists]
  exact and_congr_right fun _ => and_congr_left fun _ =>
    exists_congr fun m => exists_congr fun w => eq_comm

end HeegaardFloer.Involutive
