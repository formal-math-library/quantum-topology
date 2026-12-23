import Canon.Lemmas.Jacobi.Compactification.Blowup

/-!
# Blown-up configurations and the blow-up map

The points `Jacobi.Compactification.IsBlowupPoint`, given by the places of the vertices and their
directions, are the values of the map `Jacobi.knotBlowupMap` at the configurations on the knot.
-/

namespace Published3.Links.BlowupPoint

open Jacobi Jacobi.Compactification

/-- For a closed curve `γ` of period `2π` the blown-up configurations are exactly the values of
the blow-up map at the configurations of distinct points on `γ` and in space. -/
theorem isBlowupPoint_iff {t s : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : Function.Periodic γ (2 * Real.pi)) (z : BlowupSpace t s) :
    IsBlowupPoint γ z ↔ ∃ c ∈ knotTupleDomain γ, knotBlowupMap γ c = z :=
  (mem_blowup_image_iff hγ).symm

end Published3.Links.BlowupPoint
