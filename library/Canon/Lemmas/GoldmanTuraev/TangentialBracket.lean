/-
The bracket of tuples of series is the commutator of the derivations that they define.
-/
import Canon.GoldmanTuraev.KashiwaraVergne

/-!
# The bracket of tangential derivations

## Main result

* `GoldmanTuraev.tupleDer_tderLieRing_bracket`
-/

namespace GoldmanTuraev

open KV

/-- **The Lie algebra `tder(A)` acts by derivations**: the bracket of two tuples of series defines
the commutator of their derivations `xᵢ ↦ [xᵢ, uᵢ]` and `xᵢ ↦ [xᵢ, vᵢ]`. -/
theorem tupleDer_tderLieRing_bracket {K : Type*} [Field K] {n : ℕ} (u v : Fin n → Ass K (Fin n)) :
    tupleDer (tderLieRing.bracket u v) = tupleDer u * tupleDer v - tupleDer v * tupleDer u :=
  (tupleDer_mul_sub_mul u v).symm

end GoldmanTuraev
