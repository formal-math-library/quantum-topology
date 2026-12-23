/-
Existence of the quantised moduli spaces.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.QuantumModuli

/-!
# Existence of the quantised moduli spaces

The moduli space of flat `SU(n)`-connections with its prequantum line bundle carries the complex
structure of every point of Teichmüller space.

## Main results

* `FurtherTheory.Faithful.nonempty_prequantumModuli`: the line bundle.
* `FurtherTheory.Faithful.nonempty_quantumModuli`
-/

open QuantumRep.SUn

namespace FurtherTheory.Faithful

/-- **Existence of the prequantum line bundle** over the moduli space. -/
theorem nonempty_prequantumModuli {g n : ℕ} (hg : 2 ≤ g) (hn : 0 < n) (d : ZMod n) :
    Nonempty (PrequantumModuli g n d) := by
  obtain ⟨L, hL⟩ := Supplements.exists_hasChernForm hg hn.ne' d
  exact ⟨{ L with
    out := hn.ne'
    isAmpleGenerator := Supplements.isAmpleGenerator_of_hasChernForm hL }⟩

/-- **The quantised moduli spaces exist.** -/
theorem nonempty_quantumModuli {g n : ℕ} (hg : 2 ≤ g) (hn : 0 < n) (d : ZMod n) :
    Nonempty (QuantumModuli g n d) := by
  obtain ⟨P⟩ := nonempty_prequantumModuli hg hn d
  obtain ⟨Q, -⟩ := exists_quantumModuli P
  exact ⟨Q⟩

end FurtherTheory.Faithful
