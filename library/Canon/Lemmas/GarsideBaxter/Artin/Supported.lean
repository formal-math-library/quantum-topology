import Mathlib.Data.Real.Basic

/-!
# Vectors supported in a word

* `GarsideBaxter.IsSupported`: vectors that vanish outside the letters of a word.
-/

namespace GarsideBaxter

variable {B : Type*}

/-- A vector is supported in a word when it vanishes outside its letters. -/
def IsSupported (l : List B) (x : B → ℝ) : Prop :=
  ∀ b, b ∉ l → x b = 0

/-- Supports only depend on the set of letters. -/
theorem isSupported_congr {l l' : List B} (h : ∀ b, b ∈ l ↔ b ∈ l') (x : B → ℝ) :
    IsSupported l x ↔ IsSupported l' x :=
  forall_congr' fun b => by rw [h b]

/-- A vector supported in a word is supported in a longer one. -/
theorem IsSupported.mono {l l' : List B} {x : B → ℝ} (h : IsSupported l x) (hl : l ⊆ l') :
    IsSupported l' x :=
  fun b hb => h b fun hb' => hb (hl hb')

end GarsideBaxter
