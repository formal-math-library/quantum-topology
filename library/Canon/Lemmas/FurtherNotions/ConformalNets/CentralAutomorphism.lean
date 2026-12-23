/-
Central unitaries as automorphisms of sectors.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.Halves

/-!
# Central unitaries as automorphisms of sectors

A central unitary of the algebra of the upper half circle of a defect acts on every sector of the
defect by an automorphism over the identities.

## Main results

* `FurtherNotions.ConformalNets.exists_centralIso`: the automorphism.
-/

open CategoryTheory ConformalNet FieldTheoryResults.ConformalNets
open ConformalNet.BiInterval (standard isUpper_standard isLower_standard_reverse)

noncomputable section

namespace FurtherNotions.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

/-- **A central unitary of the upper half circle** acts by an automorphism over identities. -/
theorem exists_centralIso {A B : FiniteNet} {D E : Defect A B} (H : DefectSector D E)
    {x : (D.net.alg standard).Elements} (hx : ∀ y, x * y = y * x) (h₁ : star x * x = 1) :
    ∃ z : (⟨A, B, D, E, H⟩ : SectorObj) ≅ ⟨A, B, D, E, H⟩,
      SectorObj.upperFunctor.map z.hom = 𝟙 (⟨A, B, D⟩ : DefectObj) ∧
        SectorObj.lowerFunctor.map z.hom = 𝟙 (⟨A, B, E⟩ : DefectObj) ∧
        (∀ v, SectorHom.toCLM z.hom v = H.sector.upper _ isUpper_standard x v) ∧
          ∀ v, ‖SectorHom.toCLM z.hom v‖ = ‖v‖ := by
  let π := H.sector.upper _ isUpper_standard
  have h₂ : π x ∈ unitary (H.sector.space →L[ℂ] H.sector.space) :=
    ⟨by rw [← map_star, ← map_mul, h₁, map_one], by
      rw [← map_star, ← map_mul, hx, h₁, map_one]⟩
  let W := Unitary.linearIsometryEquiv ⟨π x, h₂⟩
  have hu (y v) : W (π y v) = π y (W v) :=
    congrArg (fun T : H.sector.space →L[ℂ] H.sector.space => T v)
      ((map_mul π x y).symm.trans ((congrArg π (hx y)).trans (map_mul π y x)))
  have hl (y v) : W (H.sector.lower _ isLower_standard_reverse y v) =
      H.sector.lower _ isLower_standard_reverse y (W v) :=
    congrArg (fun T : H.sector.space →L[ℂ] H.sector.space => T v)
      (H.sector.upper_lower_comm isUpper_standard isLower_standard_reverse
        (by norm_num [standard, BiInterval.reverse]) (by norm_num [standard, BiInterval.reverse])
        x y)
  obtain ⟨z, h, h', hz⟩ := exists_sectorIso_of_halves (H := H) (K := H) (DefectIsoOver.id D.net)
    (DefectIsoOver.id E.net) W hu hl
  exact ⟨z, h, h', hz, fun v => (congrArg norm (hz v)).trans (W.norm_map v)⟩

end FurtherNotions.ConformalNets
