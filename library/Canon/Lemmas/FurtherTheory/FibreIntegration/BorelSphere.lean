/-
The atlas of the sphere bundle `EG ×_G ℂP^1 → BG` and its angular cochains.
-/
import Canon.Khovanov.UniversalFrobenius.Equivariant
import Canon.Lemmas.FurtherTheory.FibreIntegration.GysinSequence
import Canon.Lemmas.FurtherTheory.FibreIntegration.SphereLine
import Canon.Lemmas.Khovanov.Equivariant.PointClass

/-!
# The Borel bundle of an action on the projective line

Over the open set of `BG` where the `i`-th weight is not zero, the bundle `EG ×_G ℂP^1 → BG` is a
product, so it has a sphere atlas, and a global angular cochain in the sense of
`KhovanovB.IsGlobalAngularCochain` is angular for this atlas.

## Main definitions

* `FurtherTheory.borelAtlas`: the atlas.

## Main results

* `FurtherTheory.exists_isAngular`: a global angular cochain is angular for the atlas.
-/

open AlgebraicTopology KhovanovB MulAction Topology Set
open scoped LinearAlgebra.Projectivization

noncomputable section

namespace FurtherTheory

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (X : Type)
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- A representative of a class of a domain lies over the domain. -/
theorem mk_normalRep_mem (i : ℕ) (b : ↥(BorelChart.domain G i)) (x : X) :
    borelProjection X (BorelConstruction.mk (BorelChart.normalRep i b) x) ∈
      BorelChart.domain G i := by
  change MilnorJoin.proj G (BorelChart.normalRep i b) ∈ BorelChart.domain G i
  rw [(BorelChart.normalRep_spec i b).2.2]
  exact b.2

/-- The class of a representative, as a map to the part over a domain. -/
def chartToFun (i : ℕ) (z : ↥(BorelChart.domain G i) × X) :
    ↥((borelProjection (G := G) X) ⁻¹' BorelChart.domain G i) :=
  ⟨BorelConstruction.mk (BorelChart.normalRep i z.1) z.2, mk_normalRep_mem G X i z.1 z.2⟩

/-- The coordinates of a point over a domain. -/
def chartInvFun (i : ℕ) (y : ↥((borelProjection (G := G) X) ⁻¹' BorelChart.domain G i)) :
    ↥(BorelChart.domain G i) × X :=
  (⟨borelProjection X y.1, y.2⟩, BorelChart.fibreCoord i y)

/-- A chart of `EG ×_G X` over a domain of `BG`. -/
def borelChart (i : ℕ) : ↥(BorelChart.domain G i) × X ≃ₜ
    ↥((borelProjection (G := G) X) ⁻¹' BorelChart.domain G i) where
  toFun := chartToFun G X i
  invFun := chartInvFun G X i
  left_inv z := Prod.ext (Subtype.ext (BorelChart.normalRep_spec i z.1).2.2)
    (BorelChart.fibreCoord_mk_normalRep z.1 z.2 _)
  right_inv y := Subtype.ext (BorelChart.mk_normalRep_fibreCoord y)
  continuous_toFun := (BorelChart.continuous_mk.comp
    (((BorelChart.continuous_normalRep i).comp continuous_fst).prodMk continuous_snd)).subtype_mk _
  continuous_invFun := ((((borelProjection (G := G) X).continuous.comp
    continuous_subtype_val).subtype_mk _)).prodMk (BorelChart.continuous_fibreCoord i)

/-- The atlas of `EG ×_G X → BG`. -/
def borelAtlas : SphereAtlas (borelProjection (G := G) X) X where
  U := BorelChart.domain G
  isOpen := BorelChart.isOpen_domain
  cover := BorelChart.iUnion_domain
  chart := borelChart G X
  proj_chart i z := (BorelChart.normalRep_spec i z.1).2.2

variable {G} [MulAction G (ℙ ℂ (Fin 2 → ℂ))] [ContinuousSMul G (ℙ ℂ (Fin 2 → ℂ))]

/-- The class of a point as a sphere class. -/
theorem exists_pointClass_isSphereClass :
    ∃ (w : singularCohomologyB ℤ (ℙ ℂ (Fin 2 → ℂ)) ℤ 2) (e₀ : ℙ ℂ (Fin 2 → ℂ)),
      IsPointClass w ∧ IsSphereClass ℤ 2 w e₀ :=
  let ⟨_, hw⟩ := existsUnique_isPointClass.exists
  let ⟨e₀, he⟩ := exists_isSphereClass_pointClass hw
  ⟨_, e₀, hw, he⟩

/-- A global angular cochain is angular for the atlas, for the class of a point. -/
theorem exists_isAngular {ψ : singularCochain (borelSpace G (ℙ ℂ (Fin 2 → ℂ))) ℤ 2}
    (hψ : IsGlobalAngularCochain ψ) {w : singularCohomologyB ℤ (ℙ ℂ (Fin 2 → ℂ)) ℤ 2}
    (hw : IsPointClass w) : ∃ ε, (borelAtlas G (ℙ ℂ (Fin 2 → ℂ))).IsAngular w ψ ε := by
  obtain ⟨⟨ε, hε, hd⟩, hfib⟩ := hψ
  refine ⟨ε, hε, hd, fun i x => ?_⟩
  obtain ⟨h, hp⟩ := hfib (BorelChart.normalRep i x)
  exact ⟨h, existsUnique_isPointClass.unique hp hw⟩

end FurtherTheory

end
