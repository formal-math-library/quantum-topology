import Canon.DefectTQFT.HQFT.StateSumTheory
import Canon.Lemmas.FurtherTheory.DefectTQFT.ColourSystem
import Canon.Lemmas.FurtherNotions.TuraevViro.FlatLabels
import Mathlib.Tactic.Eqns

/-!
# State sums of triangulated cobordisms as state sums of ordered complexes

The state sum of a triangulated cobordism is the one of the ordered complex of the triangulation
with the subcomplexes of the two bases.

* `DefectTQFT.orientedGradedStateSum`: the state sum with holonomies of a triangulated space with
  signs of its tetrahedra, relative to two subcomplexes.
* `FurtherTheory.labelledStateSum_eq_fusionStateSum`, `FurtherTheory.stateSum_eq_fusionStateSum`,
  `FurtherTheory.gradedStateSum_eq_orientedGradedStateSum`.
-/

open CategoryTheory MonoidalCategory TensorCat HQFT DefectTQFT
open FurtherTheory (fusionStateSum)

universe u w w' v' v₁ u₁

noncomputable section

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {C : Type u₁}
  [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] {G : Type w'} [Group G]

/-- The state sum, with the holonomies `α` on its edges, of the triangulation `T` with the signs
`sign` of its tetrahedra for an orientation, relative to the subcomplexes that `f₀` and `f₁` carry
into it: the dimension is that of the neutral component, and in the model the tetrahedra have the
signs opposite to those of the orientation. -/
def DefectTQFT.orientedGradedStateSum {n : G → ℕ}
    (S : ∀ a, Fin (n a) → {Y : C // IsSimpleObject k Y}) {M : Type u} [TopologicalSpace M]
    (T : TriangulationB M) (sign : T.Simplex 3 → ℤˣ)
    (α : T.complex.toPreAbstractSimplicialComplex.OrdEdge → G) {n₀ n₁ : ℕ}
    (K₀ : PreAbstractSimplicialComplex (Fin n₀)) (α₀ : K₀.OrdEdge → G)
    (f₀ : Fin n₀ → Fin T.numVertices) (K₁ : PreAbstractSimplicialComplex (Fin n₁))
    (α₁ : K₁.OrdEdge → G) (f₁ : Fin n₁ → Fin T.numVertices) :
    Matrix (Colouring k (fun j : Σ a, Fin (n a) => S j.1 j.2) K₁ (allowed n α₁))
      (Colouring k (fun j : Σ a, Fin (n a) => S j.1 j.2) K₀ (allowed n α₀)) k :=
  fusionStateSum k (fun j : Σ a, Fin (n a) => S j.1 j.2)
    (fun a => (Finset.univ : Finset (Fin (n a))).map ⟨Sigma.mk a, sigma_mk_injective⟩)
    T.complex.toPreAbstractSimplicialComplex (fun e => (α e)⁻¹)
    (T.signedOrderings fun s => -sign s) K₀ (fun e => (α₀ e)⁻¹) f₀ K₁ (fun e => (α₁ e)⁻¹) f₁

namespace FurtherTheory

variable {W : XCobordism.{u} X x 2} {T₀ : TriangulationB W.xBase₀.M}
  {T₁ : TriangulationB W.xBase₁.M} (F : CobordismTriangulation W T₀ T₁)

/-- The state sum of a triangulated cobordism, with the orientation of Balsam and Kirillov, is that
of the complex of the triangulation, with the labels that the map gives to the edges. -/
theorem labelledStateSum_eq_fusionStateSum (φ : FundamentalGroup.Concat X x →* G)
    (δ : ∀ v, Path (W.charMap (F.T.vertex v)) x) {J : Type*}
    (S : J → {Y : C // IsSimpleObject k Y}) (I : G → Finset J) :
    F.labelledStateSum φ δ S I =
      fusionStateSum k S I F.T.complex.toPreAbstractSimplicialComplex
        (fun e => (edgeLabel φ F.T W.charMap δ e)⁻¹) (F.T.signedOrderings fun s => -F.sign s)
        T₀.complex.toPreAbstractSimplicialComplex
        (fun e => (edgeLabel φ F.T W.charMap δ (F.isSubtriangulation₀.edge e))⁻¹) F.ι₀
        T₁.complex.toPreAbstractSimplicialComplex
        (fun e => (edgeLabel φ F.T W.charMap δ (F.isSubtriangulation₁.edge e))⁻¹) F.ι₁ :=
  rfl

/-- Without a grading, too, it is that of the complex of the triangulation. -/
theorem stateSum_eq_fusionStateSum {n : ℕ} (S : Fin n → {Y : C // IsSimpleObject k Y}) :
    F.stateSum S = fusionStateSum k S (fun _ : Unit => Finset.univ)
      F.T.complex.toPreAbstractSimplicialComplex (fun _ => 1)
      (F.T.signedOrderings fun s => -F.sign s)
      T₀.complex.toPreAbstractSimplicialComplex (fun _ => 1) F.ι₀
      T₁.complex.toPreAbstractSimplicialComplex (fun _ => 1) F.ι₁ :=
  labelledStateSum_eq_fusionStateSum (W := W.map (ContinuousMap.const X PUnit.unit.{1}) rfl)
    { F with } 1 (fun _ => .refl _) S fun _ => Finset.univ

/-- The state sum with holonomies of a triangulated cobordism is that of the triangulated space
with the signs of the orientation. -/
theorem gradedStateSum_eq_orientedGradedStateSum {n : G → ℕ}
    (S : ∀ a, Fin (n a) → {Y : C // IsSimpleObject k Y})
    (φ : FundamentalGroup.Concat X x ≃* G) (ε : ∀ v, Path (W.charMap (F.T.vertex v)) x)
    (α₀ : T₀.complex.toPreAbstractSimplicialComplex.OrdEdge → G)
    (α₁ : T₁.complex.toPreAbstractSimplicialComplex.OrdEdge → G) :
    F.gradedStateSum S φ ε α₀ α₁ =
      orientedGradedStateSum S F.T F.sign (edgeLabel (φ : _ →* G) F.T W.charMap ε)
        T₀.complex.toPreAbstractSimplicialComplex α₀ F.ι₀
        T₁.complex.toPreAbstractSimplicialComplex α₁ F.ι₁ := by
  classical
  unfold CobordismTriangulation.gradedStateSum
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    exact labelledStateSum_eq_fusionStateSum ..
  · ext c₁ c₀
    refine (ite_eq_right_iff.2 fun hI => mul_eq_zero_of_right _ (Finset.sum_eq_zero fun c _ =>
      if_neg fun hc => h ⟨funext fun e => ?_, funext fun e => ?_⟩)).symm
    · exact inv_injective (FurtherNotions.label_eq_of_restricts hI hc.1 rfl)
    · exact inv_injective (FurtherNotions.label_eq_of_restricts hI hc.2 rfl)

attribute [eqns stateSum_eq_fusionStateSum] CobordismTriangulation.stateSum

end FurtherTheory

end
