/-
The state sum at the ends of a chain of H-moves.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.Gauge.VertexChange
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.HStep
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.NumberedSum
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.RankFree
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.RankedStateSum

/-!
# The state sum along chains of H-moves

The state sum is the scalar sum of the symbols of the category, which is free of the ranking,
depends on the colouring only through its class and is kept by each step of a chain.

## Main results

* `SpineCalculus.stateSum_eq_of_isHMoveConnected`
-/

open CategoryTheory MonoidalCategory TuraevViro RelativeModular
open scoped Manifold

universe w₁ w v u

namespace SpineCalculus

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {G : Type w₁} [AddCommGroup G] {𝒞 : G → ObjectProperty C} {X : Set G}
  {d b : C → k}
  (hC : IsAmbidextrousSpherical k 𝒞 X d) (hb : IsStateSumWeight k 𝒞 X b)
  {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M}

include hC hb in
/-- The state sums at the ends of a chain of H-moves agree, for any admissible colourings of one
class and any data. -/
theorem stateSum_eq_of_isHMoveConnected {L : Set M} (φ : FirstCohomologyClass M G)
    (H₁ : HTriangulation M L) (Φ₁ : H₁.Colouring G) (hΦ₁ : Φ₁.IsAdmissible X)
    (ε₁ : H₁.EdgeDirection) (π₁ : H₁.tri.Tet → Equiv.Perm (Fin 4))
    (hπ₁ : H₁.tri.IsPositiveNumbering o π₁) (A₁ : RepresentativeSystem k 𝒞 X)
    (B₁ : ∀ c ∈ H₁.states Φ₁ ε₁ A₁, H₁.FaceBases k 𝒞 X d c ε₁ π₁)
    (H₂ : HTriangulation M L) (Φ₂ : H₂.Colouring G) (hΦ₂ : Φ₂.IsAdmissible X)
    (ε₂ : H₂.EdgeDirection) (π₂ : H₂.tri.Tet → Equiv.Perm (Fin 4))
    (hπ₂ : H₂.tri.IsPositiveNumbering o π₂) (A₂ : RepresentativeSystem k 𝒞 X)
    (B₂ : ∀ c ∈ H₂.states Φ₂ ε₂ A₂, H₂.FaceBases k 𝒞 X d c ε₂ π₂)
    (r₁ : Φ₁.Represents φ) (r₂ : Φ₂.Represents φ) (hconn : IsHMoveConnected L H₁ H₂) :
    H₁.stateSum o d b Φ₁ hΦ₁ ε₁ π₁ hπ₁ A₁ B₁ hC.1 hb =
      H₂.stateSum o d b Φ₂ hΦ₂ ε₂ π₂ hπ₂ A₂ B₂ hC.1 hb := by
  classical
  let rk₁ : (toTetComplex H₁ hπ₁).Vertex ↪ ℕ :=
    (Fintype.equivFin _).toEmbedding.trans Fin.valEmbedding
  let rk₂ : (toTetComplex H₂ hπ₂).Vertex ↪ ℕ :=
    (Fintype.equivFin _).toEmbedding.trans Fin.valEmbedding
  have hfree := isRankFree_symbolSystem hC hb A₁
  rw [stateSum_eq_rankedSum hC hb H₁ Φ₁ hΦ₁ ε₁ hπ₁ A₁ A₁ B₁ rk₁,
    stateSum_eq_rankedSum hC hb H₂ Φ₂ hΦ₂ ε₂ hπ₂ A₂ A₁ B₂ rk₂]
  exact rankedSum_eq_of_isHMoveConnected o _ hfree φ
    (fun H π hπ rk Φ Φ' => rankedSum_eq_of_represents _ hC.small hfree φ H π hπ rk Φ Φ')
    (exists_rankedSum_eq_of_isHStep _ hfree hC.small φ) hconn hΦ₁ hΦ₂ r₁ r₂ hπ₁ hπ₂ rk₁ rk₂

end SpineCalculus
