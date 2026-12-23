/-
Hitchin's tensor on the moduli space of rank two and genus two.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Moduli
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.HitchinFrames

/-!
# Hitchin's tensor in genus two

The moduli space of flat `SU(2)`-connections on a closed surface of genus two has homogeneous
coordinates in which Hitchin's tensor is polynomial.

## Main result

* `FurtherTheory.Faithful.exists_isHitchinFrame_genusTwo`
-/

open FlatConnection QuantumRep.SUn

noncomputable section

namespace FurtherTheory.Faithful

variable (Q : QuantumModuli 2 2 0)

/-- **Hitchin's tensor is polynomial** in some homogeneous coordinates near every point of
Teichmüller space. -/
theorem exists_isHitchinFrame_genusTwo {N : ℕ} (C : TeichmullerCoordinates 2 N)
    (y₀ : EuclideanSpace ℝ (Fin N)) :
    ∃ W, y₀ ∈ W ∧ ∃ Z q, IsHitchinFrame (m := 4) Q C W Z q := by
  have := nonempty_irrTotal Q
  obtain ⟨U, x, β, F, hU, hy₀, hF, hx, hs, -⟩ :=
    exists_isProjectiveFamily_szego Q C.isTeichmullerPoint_lift C.contDiff_lift y₀
  exact hF.exists_isHitchinFrame hU hy₀ hx hs

end FurtherTheory.Faithful

end
