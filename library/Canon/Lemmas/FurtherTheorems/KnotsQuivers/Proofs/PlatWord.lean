/-
The coloured invariants of a rational link are those of a plat word, up to curls.
-/
import Canon.KnotsQuivers.Proofs.RationalLink

/-!
# The coloured invariants of a rational link from a plat word

A rational link is a plat on four strands.  Its reduced invariants are the sequence
`QuiverSeries.RibbonSkein.platSeq` of the word of the plat, times a power of the factor of a curl.

## Main results

* `FurtherTheorems.KnotsQuivers.exists_platSeq_eq`
-/

noncomputable section

open Homfly QuiverSeries QuiverSeries.RibbonSkein QuiverSeries.SkeinModel
open KnotsQuivers (rowCableTrace_eq_platSeq symmetricUnknotValue_eq_symTrace)
open scoped Manifold

namespace FurtherTheorems.KnotsQuivers

/-- The reduced invariants of a rational link are those of the word of a plat, times a power of the
factor of a curl. -/
theorem exists_platSeq_eq {c : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) c}
    (hL : Knot.IsRationalLink L) {P : ℕ → AQField} (hP : IsReducedSymmetricColouredHomfly L P) :
    ∃ (W : List (Fin (2 * 2 - 1) × Bool)) (e : ℤ), Kontsevich.Plat.IsPlatWord W ∧
      ∀ r, P r = twistFactor (AQField.q : AQField) (AQField.a : AQField) r ^ e *
        platSeq (AQField.q : AQField) (AQField.a : AQField) W r := by
  obtain ⟨W, hW, hWc⟩ := exists_platSlabs_curlEq hL
  obtain ⟨k, w, e₀, hfc⟩ :=
    (⟨L.toSphere, fun _ => 0⟩ : Knot.IntFramedLink (𝓡 3)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) c).exists_isFramedClosure
  obtain ⟨f₀, L₀, hL₀, hiso, -, -⟩ := id hfc
  obtain ⟨e, hcurl⟩ := hWc hL₀ (Knot.Link.isotopic_toSphere_iff.1 hiso)
  refine ⟨W, e, hW, fun r => mul_right_cancel₀ (symmetricUnknotValue_ne_zero r)
    (SymColour.eq_of_forall_exists_specialises (L := RatFunc ℚ) fun B => ?_)⟩
  -- at `a = u ^ n`, `q = u` with `n` odd both sides are the value of a closed braid
  set n := 2 * B + 1 with hn
  set t : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
  set u := SLnSkein.qParam n t with hu
  have hn2 : 0 < 2 * n := by omega
  have huQ : Transcendental ℚ (u : RatFunc ℚ) := by
    simpa [hu, SLnSkein.qParam, t] using SymColour.transcendental_t.2.pow hn2
  have huZ : @Transcendental ℤ (RatFunc ℚ) _ _ (Ring.toIntAlgebra _) (u : RatFunc ℚ) :=
    (transcendental_int_unit_pow (u := t) SymColour.transcendental_t.1).1 _ hn2
  have hq : ∀ m, 0 < m → (u : RatFunc ℚ) ^ m ≠ 1 :=
    fun m hm => (transcendental_int_unit_pow huZ).2 m hm.ne'
  obtain ⟨f, hf, hsat⟩ := specialises_rowCableTrace hP hfc r huZ (show 0 < n by omega)
  refine ⟨u, n, _, huQ, by simp; omega, hsat, ?_⟩
  rw [rowCableTrace_eq_platSeq ⟨B, hn⟩ t hq hW hcurl hf r, symmetricUnknotValue_eq_symTrace]
  have hsq := SymColour.specialises_q u (n : ℤ)
  have hsa := SymColour.specialises_a u (n : ℤ)
  rw [zpow_natCast] at hsa
  have hne := Units.ne_zero (u ^ n)
  exact (((specialises_twistFactor hsq hsa r).zpow
      (mul_ne_zero (pow_ne_zero _ hne) (pow_ne_zero _ u.ne_zero)) e).mul
    (specialises_platSeq hsq u.ne_zero hq hsa hne W r)).mul
      (specialises_symTrace hsq u.ne_zero hq hsa hne 0 r)

end FurtherTheorems.KnotsQuivers
