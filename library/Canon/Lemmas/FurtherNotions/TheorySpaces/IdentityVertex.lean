import Canon.Lemmas.CobordismProgram.SpectrumMaps.RealisationUnit
import Canon.Lemmas.FurtherNotions.TheorySpaces.EquivariantSpace

/-!
# The identity of a spectrum with an action as an equivariant map

The constant families give an equivariant map from a spectrum with an action to every spectrum of
families. It corresponds to the vertex of the homotopy fixed points that the identity gives, and it
is a level equivalence when the parameters are contractible.

## Main definitions

* `CobordismProgram.familyAction.unit M F`: the constant families.
* `CobordismProgram.identityVertex F`: the identity, as a homotopy fixed point.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat FurtherNotions.TheorySpaces

noncomputable section

namespace CobordismProgram

open coherentMapsSpace

variable {G : Type} [Group G] {F F' : Action SSet.Spectrum.{0} G}

/-- The equivariant map from a spectrum to a spectrum of families that gives the constant
families. -/
def familyAction.unit (M : Action SSet.{0} G) (F : Action SSet.Spectrum.{0} G) :
    F ⟶ familyAction F M where
  hom := familySpectrum.unit M.V F.V
  comm g := (familySpectrum.unit_map (M.ρ g⁻¹) (F.ρ g)).symm

/-- The constant families are compatible with maps of parameters. -/
theorem familyAction.unit_map {M M' : Action SSet.{0} G} (κ : M' ⟶ M) :
    unit M F ≫ map F κ = unit M' F :=
  Action.hom_ext _ _ ((familySpectrum.unit_map κ.hom (𝟙 F.V)).trans (Category.id_comp _))

/-- The identity of a spectrum with an action, as a homotopy fixed point. -/
def identityVertex (F : Action SSet.Spectrum.{0} G) : (equivariantSpace F F) _⦋0⦌ :=
  SSet.yonedaEquiv (equivariantSpace.homEquiv Δ[0] F F (familyAction.unit _ F))

/-- The constant families give the identity. -/
theorem homEquiv_unit (K : SSet.{0}) : equivariantSpace.homEquiv K F F (familyAction.unit _ F) =
    SSet.const (identityVertex F) := by
  let k : K ⟶ Δ[0] := SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)
  rw [← familyAction.unit_map ((universalAction G).map k), equivariantSpace.homEquiv_comp_map,
    ← SSet.yonedaEquiv.symm_apply_apply (equivariantSpace.homEquiv Δ[0] F F _),
    SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  rfl

/-- The constant families are natural in the target. -/
theorem familyAction.homEquiv_unit_naturality (M : Action SSet.{0} G) (h : F ⟶ F') :
    homEquiv (unit M F') ≫ conjugationAction.map h (𝟙 F') =
      homEquiv (unit M F) ≫ conjugationAction.map (𝟙 F) h := by
  have e := (familySpectrum.homEquiv_comp_map (familySpectrum.unit M.V F.V) (𝟙 M.V)
    h.hom).symm.trans ((congrArg familySpectrum.homEquiv (familySpectrum.unit_map (𝟙 M.V)
      h.hom)).trans (familySpectrum.homEquiv_comp h.hom (familySpectrum.unit M.V F'.V)))
  refine Action.hom_ext _ _ ((congrArg (familySpectrum.homEquiv (familySpectrum.unit M.V F'.V) ≫ ·)
    (conjugationAction.map_hom h)).trans (e.symm.trans ((Category.id_comp _).trans ?_)))
  exact congrArg (familySpectrum.homEquiv (familySpectrum.unit M.V F.V) ≫ ·)
    ((congrArg (· ≫ coherentMapsSpace.map F.V h.hom) (restriction_id F.V F.V)).trans
      (Category.id_comp _)).symm

/-- The identity is natural. -/
theorem map_identityVertex (h : F ⟶ F') :
    (equivariantSpace.map h (𝟙 F')).app _ (identityVertex F') =
      (equivariantSpace.map (𝟙 F) h).app _ (identityVertex F) := by
  let a := (fixedPointsAdjunction G).homEquiv (Δ[0] : SSet.{0})
  have e : ∀ {E E' F F' : Action SSet.Spectrum.{0} G} (f : E' ⟶ E) (h : F ⟶ F')
      (φ : (universalAction G).obj Δ[0] ⟶ conjugationAction E F),
      (equivariantSpace.map f h).app _ (SSet.yonedaEquiv (a _ φ)) =
        SSet.yonedaEquiv (a _ (φ ≫ conjugationAction.map f h)) := fun f h φ =>
    congrArg SSet.yonedaEquiv ((fixedPointsAdjunction G).homEquiv_naturality_right φ _).symm
  exact (e h (𝟙 F') _).trans ((congrArg (fun φ => SSet.yonedaEquiv (a _ φ))
    (familyAction.homEquiv_unit_naturality _ h)).trans (e (𝟙 F) h _).symm)

end CobordismProgram
