import Canon.Lemmas.Checks.Hyperbolic.HoroballNeighbourhoods
import Canon.Lemmas.Hyperbolic.ClosedHoroballs
import Canon.Lemmas.Hyperbolic.CuspRegion
import Canon.Published3.Hyperbolic.CuspNeighbourhood

/-!
# Horoball neighbourhoods of the cusps in the two parts of the library

`Hyperbolic.CompleteStructure.deepCusp g T` is the image of the points above height `T` in a
coordinate `g` of hyperbolic 3-space.  If the closed horoball of height one covers a cusp, this is
the official neighbourhood of height `T` of the cusp.  The coordinates
`Hyperbolic.CompleteStructure.IsCuspCoordinates` of the proofs only make the open horoballs of
height one embedded; then every greater height may be taken as the unit.

## Main results

* `Published3.Links.CuspNeighbourhood.deepCusp_eq_cuspNeighbourhood`
* `Published3.Links.CuspNeighbourhood.exists_deepCusp_eq_cuspNeighbourhood`
-/

namespace Published3.Links.CuspNeighbourhood

open _root_.Hyperbolic _root_.Hyperbolic.CompleteStructure

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)

/-- **The neighbourhoods of a cusp agree** if the closed horoball of height one covers the cusp. -/
theorem deepCusp_eq_cuspNeighbourhood {g : Matrix.SpecialLinearGroup (Fin 2) ℂ}
    (hg : S.IsCuspHoroball g) (T : ℝ) :
    S.deepCusp g T = Published3.Hyperbolic.cuspNeighbourhood S hg T :=
  rfl

variable {S} {k : ℕ} {m l : Fin k → S.Γ} {g : Fin k → Matrix.SpecialLinearGroup (Fin 2) ℂ}
  {a b : Fin k → ℂ}

/-- **The neighbourhoods of the cusps agree** for the coordinates of the cusps in the proofs: with
any height `r > 1` as the unit, the closed horoball of height one covers the cusp, and the set
`deepCusp` of height `T` is the official neighbourhood of height `T / r`. -/
theorem exists_deepCusp_eq_cuspNeighbourhood (h : S.IsCuspCoordinates m l g a b) (i : Fin k)
    {r : ℝ} (hr : 1 < r) :
    ∃ hg : S.IsCuspHoroball (g i * dilationMatrix r (one_pos.trans hr)),
      ∀ T, S.deepCusp (g i) T = Published3.Hyperbolic.cuspNeighbourhood S hg (T / r) := by
  obtain ⟨K, hK, hcov⟩ := h.exists_cover
  let B : S.CuspBasis k := ⟨m, l, g, a, b, h.linearIndependent, h.shift_meridian,
    h.shift_longitude, h.eq_of_nonempty, K, hK, hcov⟩
  have hB : B.IsHoroballSystem fun i => g i * dilationMatrix r (one_pos.trans hr) :=
    S.closed_cusps_mul_dilationMatrix h.linearIndependent h.shift_meridian h.shift_longitude
      h.eq_of_nonempty hK hcov (fun _ => r) fun _ => hr
  refine ⟨((Checks.HoroballNeighbourhoods.isHoroballSystem_iff B _).1 hB).isCuspHoroball i,
    fun T => congrArg (S.proj '' ·) ?_⟩
  have h1 := image_dilationMatrix_smul_setOf_lt r (one_pos.trans hr) (T / r)
  rw [mul_div_cancel₀ _ (one_pos.trans hr).ne'] at h1
  rw [← h1, Set.image_image]
  exact Set.image_congr fun p _ => (mul_smul (g i) _ p).symm

end Published3.Links.CuspNeighbourhood
