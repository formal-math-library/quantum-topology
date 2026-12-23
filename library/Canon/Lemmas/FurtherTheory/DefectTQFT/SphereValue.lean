import Canon.Lemmas.FurtherTheory.DefectTQFT.ClosedStateSum
import Canon.Lemmas.FurtherTheory.DefectTQFT.FlatSphere
import Canon.Lemmas.FurtherTheory.DefectTQFT.SphereStateSum

/-!
# The state sum of the three-sphere with flat labels

With flat labels in the group on the edges of the boundary of the 4-simplex the state sum of a
graded fusion category is the inverse of the dimension of its neutral component.

* `FurtherTheory.mem_faces_sphere`: the simplices of the triangulation.
* `FurtherTheory.relativeStateSum_flatSphere`: the value.
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex
open DefectTQFT DefectTQFT.SphereCobordism

universe w w' v₁ u₁

noncomputable section

namespace FurtherTheory

/-- The simplices of the triangulation of the sphere: the sets of at most four of the five
vertices. -/
theorem mem_faces_sphere (s : Finset (Fin 5)) :
    s ∈ triangulation.faces ↔ s.Nonempty ∧ s.card ≤ 4 :=
  Iff.of_eq (congrArg (fun K : PreAbstractSimplicialComplex (Fin 5) => s ∈ K.faces)
    complex_triangulation)

theorem isSingularManifold_sphere :
    triangulation.complex.toPreAbstractSimplicialComplex.IsSingularManifold :=
  complex_triangulation ▸ isSingularManifold_skeleton (Fintype.card_fin 5)

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}

/-- **The value.**  With flat labels the state sum of the sphere is the inverse of the dimension
of the neutral component. -/
theorem relativeStateSum_flatSphere (hγ : γ.IsGFusion k) {n : G → ℕ}
    {S : ∀ a, Fin (n a) → {Y : C // IsSimpleObject k Y}}
    (hS : ∀ a, γ.IsRepresentativeSimples k a fun i => (S a i : C))
    (α : triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge → G)
    (hα : ∀ t : triangulation.complex.toPreAbstractSimplicialComplex.OrdTriangle,
      α t.edge1 = α t.edge2 * α t.edge0)
    (K₀ K₁ : PreAbstractSimplicialComplex (Fin 0)) (A₀ : K₀.OrdEdge → Finset (Σ a, Fin (n a)))
    (A₁ : K₁.OrdEdge → Finset (Σ a, Fin (n a))) (ι₀ ι₁ : Fin 0 → Fin triangulation.numVertices)
    (c₀ : Colouring k (fun j : Σ a, Fin (n a) => S j.1 j.2) K₀ A₀)
    (c₁ : Colouring k (fun j : Σ a, Fin (n a) => S j.1 j.2) K₁ A₁) :
    relativeStateSum k (fun j : Σ a, Fin (n a) => S j.1 j.2)
        ((Finset.univ : Finset (Fin (n 1))).map ⟨Sigma.mk 1, sigma_mk_injective⟩)
        triangulation.complex.toPreAbstractSimplicialComplex
        (fun e => (Finset.univ : Finset (Fin (n (α e)⁻¹))).map
          ⟨Sigma.mk (α e)⁻¹, sigma_mk_injective⟩)
        (triangulation.signedOrderings fun s => -sign s) K₀ A₀ ι₀ K₁ A₁ ι₁ c₁ c₀ =
      (PivotalCategoryB.categoryDim k fun i => (S 1 i : C))⁻¹ :=
  let oT : triangulation.Orientation 3 :=
    (Manifold.sphereTriangulationOrientation 3).mapHomeomorph
      (Manifold.ModelChange.homeomorph _ _ _)
  (relativeStateSum_eq_gradedStateSum S triangulation oT isSingularManifold_sphere α K₀ K₁ A₀ A₁
    ι₀ ι₁ c₀ c₁).trans
      (FlatSphere.gradedStateSum_of_five_vertices hγ hS triangulation oT rfl mem_faces_sphere α hα)

end FurtherTheory

end
