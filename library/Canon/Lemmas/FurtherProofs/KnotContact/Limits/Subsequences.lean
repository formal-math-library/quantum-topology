/-
Subsequences of discs have the same limit.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.Unique

/-!
# Limits of subsequences

Discs that converge to a building of two levels do so along every subsequence.

## Main definition

* `KnotContact.Compactness.StarLimit.comp`: the limit of a subsequence.
-/

noncomputable section

namespace KnotContact.Compactness

variable {ι : Type*} {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {k : ℕ}
  {T : ℕ → Target} {a : ℕ → Fin k → ℝ} {u : ℕ → ℂ → Phase} {c : ι} {e : Fin k → ι}

/-- The same building is the limit of a subsequence. -/
def StarLimit.comp (s : StarLimit 𝒯 L R V T a u c e) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    StarLimit 𝒯 L R V T a u c e where
  __ := s
  index n := s.index (φ n)
  strictMono_index := s.strictMono_index.comp hφ
  shift n := s.shift (φ n)
  unit n := s.unit (φ n)
  factor n := s.factor (φ n)
  pos n := s.pos (φ n)
  tendsto_target := s.tendsto_target.comp hφ.tendsto_atTop
  place n := s.place (φ n)
  size n := s.size (φ n)
  lowerFactor n := s.lowerFactor (φ n)
  radius n := s.radius (φ n)
  tendsto_lowerTarget i hi := (s.tendsto_lowerTarget i hi).comp hφ.tendsto_atTop
  tendstoStar := s.tendstoStar.comp hφ.tendsto_atTop

end KnotContact.Compactness

end
