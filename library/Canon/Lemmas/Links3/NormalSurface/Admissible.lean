import Canon.Lemmas.NormalSurface.Gluing.CompatibleCoordinates
import Canon.Lemmas.NormalSurface.Gluing.CoordinateEquations
import Canon.Lemmas.NormalSurfaces.Counting.Bridge
import Canon.Published3.NormalSurface.Admissible

/-!
# Haken's theorem on normal coordinates

* `Published3.NormalSurface.isAdmissible_iff`: a vector belongs to a normal surface exactly when it
  satisfies the matching equations and the quadrilateral conditions.
-/

open NormalSurfaces TetrahedralGluing

namespace Published3.NormalSurface

variable {n : ℕ} {G : PartialGluing n} {x : Fin n × Fin 7 → ℕ}

/-- The coordinates of a normal surface satisfy the matching equations and the quadrilateral
conditions. -/
theorem satisfiesMatching_of_hasNormalCoordinates {S : Set G.space}
    (h : HasNormalCoordinates G S x) : SatisfiesMatching G x ∧ HasOneSquareType x := by
  have hy := hasPieceCoordinates_foldMap_preimage G (hasNormalCoordinates_iff_pieces.1 h)
  refine ⟨fun t a u σ hp b hb => ?_, fun t k l hk hl hxk hxl => ?_⟩
  · have harc := (mirrorDouble G).arcSum_eq_of_hasPieceCoordinates hy ((t, false), a) b
    rw [show (mirrorDouble G).partner ((t, false), a) = ((u.1, false), u.2) from
        congrArg Prod.fst (mirrorPair_of_some G hp),
      show (mirrorDouble G).vertexMap ((t, false), a) = σ from
        congrArg Prod.snd (mirrorPair_of_some G hp), arcSum_mirrorCoordinates,
      arcSum_mirrorCoordinates] at harc
    have hb' : σ b ≠ u.2 := fun eb =>
      hb (σ.injective (eb.trans (G.pairing_opposite _ _ _ hp).symm))
    rw [← arcSum_extendCoordinates x t hb, ← arcSum_extendCoordinates x u.1 hb']
    exact harc
  · by_contra hkl
    rcases HasPieceCoordinates.isCompatible (mirrorDouble G) hy
      (fun t => octagons_extendCoordinates x t.1) (t, false) (k.castLE (by norm_num))
      (l.castLE (by norm_num)) hk hl (fun e => hkl (Fin.castLE_injective _ e)) with h0 | h0
    · exact hxk ((extendCoordinates_castLE x t k).symm.trans h0)
    · exact hxl ((extendCoordinates_castLE x t l).symm.trans h0)

/-- **Haken's theorem**: a vector belongs to a normal surface exactly when it satisfies the matching
equations and the quadrilateral conditions. -/
theorem isAdmissible_iff : IsAdmissible G x ↔ SatisfiesMatching G x ∧ HasOneSquareType x :=
  ⟨fun ⟨_, h⟩ => satisfiesMatching_of_hasNormalCoordinates h,
    fun h => exists_hasNormalCoordinates h.1 h.2⟩

end Published3.NormalSurface
