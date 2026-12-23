/-
The HOMFLY-PT invariants coloured by symmetric powers through the quantum groups of `gl_N`.
-/
import Canon.Lemmas.SharedLemmasB.SatelliteHomflyValues
import Canon.Lemmas.Checks.Homfly.GeneralLinearValue
import Canon.Lemmas.QuiverSeries.SkeinModel.SatelliteValue

/-!
# Invariants coloured by symmetric powers through `gl_N`

The library defines the HOMFLY-PT invariants coloured by symmetric powers by satellites in the skein
of space.  In the sources they are the invariants of the quantum groups of type `A` as functions of
the rank.  The two agree.

## Main results

* `Homfly.isSymmetricColouredHomfly_iff_generalLinear`
-/

namespace Homfly

open QuantumInvariant
open LMOV.Cable (rankParam exists_isColouredHomfly_colouredValue)
open scoped Manifold

variable {k : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}

/-- The link with framing zero has one invariant of `gl_N` for the colour `S^r`. -/
theorem existsUnique_isGeneralLinearValue (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k)
    (n r : ℕ) :
    ∃! y, IsGeneralLinearValue n L (fun _ => 0) (fun _ => symmetricColour r) y := by
  have hA : ∀ _ : Fin k, (symmetricColour r).colLen 0 ≤ n + 1 := fun _ =>
    (SymColour.colLen_symmetricColour r).trans (Nat.le_add_left 1 n)
  simp only [IsGeneralLinearValue, if_pos hA]
  exact existsUnique_isGlLinkValue two_ne_zero
    (not_isOfFinOrder_of_transcendental rankParam SymColour.transcendental_t.1) _
    fun _ i j hij => Nat.cast_le.2 ((symmetricColour r).rowLen_anti i j hij)

/-- **The invariants coloured by symmetric powers through `gl_N`.**  A sequence `P` is that of the
link `L` if and only if for every `r` and every `N ≥ 1` the value of `P r` at `a = q ^ N` is the
Reshetikhin–Turaev invariant of `L` with framing zero for the quantum group of `gl_N`, every
component coloured by the simple module of highest weight `(r, 0, …, 0)`, the `r`-th symmetric
power of the vector module. -/
theorem isSymmetricColouredHomfly_iff_generalLinear {P : ℕ → AQField} :
    IsSymmetricColouredHomfly L P ↔ ∀ r n : ℕ, ∃ y : RatFunc ℚ,
      IsGeneralLinearValue n L (fun _ => 0) (fun _ => symmetricColour r) y ∧
        HasValueAtRank (n + 1) (P r) y := by
  have key : ∀ {P : ℕ → AQField}, IsSymmetricColouredHomfly L P → ∀ r n : ℕ, ∃ y : RatFunc ℚ,
      IsGeneralLinearValue n L (fun _ => 0) (fun _ => symmetricColour r) y ∧
        HasValueAtRank (n + 1) (P r) y := fun {P} hP r n => by
    obtain ⟨m, word, lab, -, -, -, -, hW⟩ := exists_isColouredHomfly_colouredValue L
    obtain ⟨y, hy, -⟩ := existsUnique_isGeneralLinearValue L n r
    have h := isColouredHomfly_iff_generalLinear.1 hW n _ _ _ hy
    rw [SharedLemmasB.colouredHomfly_symmetricColour hW hP] at h
    exact ⟨y, hy, by simpa using h⟩
  refine ⟨key, fun h => ?_⟩
  obtain ⟨P', hP'⟩ := QuiverSeries.SkeinModel.exists_isSymmetricColouredHomfly L
  obtain rfl : P = P' := funext fun r =>
    SymColour.eq_of_forall_exists_specialises (L := RatFunc ℚ) fun B => by
      obtain ⟨y, hy, hP⟩ := h r B
      obtain ⟨y', hy', hP''⟩ := key hP' r B
      obtain rfl := (existsUnique_isGeneralLinearValue L B r).unique hy hy'
      refine ⟨_, _, _, ?_, ?_, LMOV.Assembly.specialises_of_hasValueAtRank hP,
        LMOV.Assembly.specialises_of_hasValueAtRank hP''⟩
      · rw [Units.val_pow_eq_pow_val]
        exact SymColour.transcendental_t.2.pow B.succ_pos
      · simp only [Int.natAbs_natCast]
        omega
  exact hP'

end Homfly
