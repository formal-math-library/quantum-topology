/-
The contraction of the networks of the 4-simplices and the official weights.
-/
import Canon.Bridge.Proofs.CraneYetter.StateSum
import Canon.Lemmas.Links2.Proofs.Triangulation.CombinatorialFour
import Canon.Other.Proofs.Lemmas.StateSum.CraneYetterBasis
import Canon.Published2.CraneYetter.Weight

/-!
# The contraction of the networks of a labelled 4-manifold

Let the triangles and the tetrahedra of an ordered oriented combinatorial 4-manifold be labelled by
simple objects of a ribbon category. The proofs multiply the networks of all 4-simplices and
contract over the tetrahedra: `Canon.StateSum.networkContraction`. Officially every tetrahedron also
carries two basis vectors, and such a colouring has a weight, `Published2.CraneYetter.weight`. The
weights of all colourings with the given labels add up to the contraction times the factors of the
labels.

## Main results

* `Published2.Links.CraneYetter.finsum_fifteenJ`: the official 15j symbols add up to the
  contraction.
* `Published2.Links.CraneYetter.finsum_weight`: the weights with given labels.
-/

universe w v u i t w'

open CategoryTheory MonoidalCategory TensorCat Canon.StateSum CraneYetter.Bridge

namespace Published2.Links.CraneYetter

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [Canon.IsFiniteSemisimpleSpherical k C]
  {ι : Type i} {J : ι → C} (B : VertexBases k J)

/-- For a triangulation with numbered vertices the official 15j symbols of all colourings with the
labels `f` and `t` add up to the contraction. -/
theorem finsum_fifteenJ_triangulation [Fintype ι] [DecidableEq ι] [IsSemisimple C]
    (hJ : Canon.IsCompleteSimpleFamily k J) {X : Type w'} [TopologicalSpace X]
    {T : TriangulationB X} (hT : Canon.SimplicialComplex.IsCombinatorialFourManifold T.complex)
    (o : T.Orientation 4)
    (f : T.complex.toPreAbstractSimplicialComplex.OrdTriangle → ι)
    (t : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron → ι) :
    ∑ᶠ p, ∏ᶠ ξ, _root_.CraneYetter.fifteenJ k (otherTwist C) J B o ⟨f, t, p⟩ ξ =
      networkContraction k J (M := combinatorialFourManifold T hT o) (f ∘ triangleEquiv)
        (t ∘ tetrahedronEquiv) := by
  classical
  rw [← sum_colours_eq B, ← finsum_eq_sum_of_fintype]
  refine finsum_eq_of_bijective _ (Equiv.prodCongr
    (Equiv.piCongrLeft' (fun τ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron =>
      Fin (Module.finrank k (J (f τ.face0) ⊗ J (f τ.face2) ⟶ J (t τ)))) tetrahedronEquiv.symm)
    (Equiv.piCongrLeft' (fun τ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron =>
      Fin (Module.finrank k (J (f τ.face1) ⊗ J (f τ.face3) ⟶ J (t τ))))
        tetrahedronEquiv.symm)).bijective fun p => ?_
  exact finprod_fifteenJ_eq_prod_fourSimplexValue (θ := otherTwist C) (fun _ => rfl) hT o B hJ
    (isRibbon_otherTwist C) ⟨f, t, p⟩

variable {V : Type t} [DecidableEq V] [Fintype V] (N : Canon.OrientedCombinatorialFourManifold V)

/-- The simplices of the manifold with numbered vertices are those of the manifold. -/
noncomputable def unnumber (n : ℕ) :
    (orderedComplex (Triangulation.triangulation N)).Simplex n ≃ N.Simplex n :=
  (simplexEquiv _ n).trans (Triangulation.tupleEquiv N n)

/-- The vertices keep their numbers. -/
theorem unnumber_val {n : ℕ} (s : (orderedComplex (Triangulation.triangulation N)).Simplex n) :
    (unnumber N n s).1 = fun i => (Triangulation.numbering N).symm (s.1 i) :=
  funext fun i => congrArg (Triangulation.numbering N).symm (vertex_simplexEquiv s i)

/-- The same bijection, given by the vertices. -/
noncomputable def vertexwise (n : ℕ) :
    (orderedComplex (Triangulation.triangulation N)).Simplex n ≃ N.Simplex n :=
  .ofBijective (fun s => ⟨fun i => (Triangulation.numbering N).symm (s.1 i),
    unnumber_val N s ▸ (unnumber N n s).2⟩) <| by
    have h : (fun s : (orderedComplex (Triangulation.triangulation N)).Simplex n =>
        (⟨fun i => (Triangulation.numbering N).symm (s.1 i),
          unnumber_val N s ▸ (unnumber N n s).2⟩ : N.Simplex n)) = unnumber N n :=
      funext fun s => Subtype.ext (unnumber_val N s).symm
    exact (congrArg Function.Bijective h).mpr (unnumber N n).bijective

/-- The two bijections agree. -/
theorem vertexwise_eq (n : ℕ) : vertexwise N n = unnumber N n :=
  Equiv.ext fun s => Subtype.ext (unnumber_val N s).symm

/-- A triangle of the manifold with numbered vertices is the triangle of the manifold on its three
vertices. -/
theorem triangle_vertexwise (σ) :
    (vertexwise N 2 σ).triangle 0 1 2 (by decide) = unnumber N 2 σ := by
  rw [← vertexwise_eq]
  exact Subtype.ext (funext fun i => by fin_cases i <;> rfl)

include B in
/-- Numbering the vertices in their order does not change the contraction. -/
theorem networkContraction_unnumber (f : N.Simplex 2 → ι) (t : N.Simplex 3 → ι) :
    networkContraction k J (M := combinatorialFourManifold _
      (Triangulation.isCombinatorialFourManifold_triangulation N)
        (Triangulation.signOrientation N)) (f ∘ unnumber N 2) (t ∘ unnumber N 3) =
      networkContraction k J f t := by
  classical
  rw [← funext (triangle_vertexwise N), ← vertexwise_eq, ← sum_colours_eq B, ← sum_colours_eq B]
  refine (Fintype.sum_equiv (Equiv.prodCongr
    (Equiv.piCongrLeft' (fun τ : N.Simplex 3 => Fin (Module.finrank k
      (J (f (τ.triangle 1 2 3 (by decide))) ⊗ J (f (τ.triangle 0 1 3 (by decide))) ⟶ J (t τ))))
        (vertexwise N 3).symm)
    (Equiv.piCongrLeft' (fun τ : N.Simplex 3 => Fin (Module.finrank k
      (J (f (τ.triangle 0 2 3 (by decide))) ⊗ J (f (τ.triangle 0 1 2 (by decide))) ⟶ J (t τ))))
        (vertexwise N 3).symm)) _ _ fun q => ?_).symm
  refine (Fintype.prod_equiv (vertexwise N 4) _ _ fun ξ => ?_).symm
  have hs : (combinatorialFourManifold _ (Triangulation.isCombinatorialFourManifold_triangulation N)
      (Triangulation.signOrientation N)).sign ξ = N.sign (vertexwise N 4 ξ) := by
    rw [vertexwise_eq]
    rfl
  exact if_congr (iff_of_eq (congrArg (· = 1) hs)) rfl rfl

/-- The triangles of the manifold are the increasing triples of vertices that span a face. -/
noncomputable def ordTriangleEquiv : (Triangulation.triangulation
    N).complex.toPreAbstractSimplicialComplex.OrdTriangle ≃ N.Simplex 2 :=
  triangleEquiv.symm.trans (unnumber N 2)

/-- The tetrahedra of the manifold are the increasing quadruples of vertices that span a face. -/
noncomputable def ordTetrahedronEquiv : (Triangulation.triangulation
    N).complex.toPreAbstractSimplicialComplex.OrdTetrahedron ≃ N.Simplex 3 :=
  tetrahedronEquiv.symm.trans (unnumber N 3)

variable [Fintype ι] [DecidableEq ι] [IsSemisimple C] (hJ : Canon.IsCompleteSimpleFamily k J)

include hJ in
/-- **The official 15j symbols add up to the contraction.** For every ordered oriented combinatorial
4-manifold with labels `f` on its triangles and `t` on its tetrahedra, the products of the official
15j symbols of all colourings with these labels add up to the contraction of the networks. -/
theorem finsum_fifteenJ (f : N.Simplex 2 → ι) (t : N.Simplex 3 → ι) :
    ∑ᶠ p, ∏ᶠ ξ, _root_.CraneYetter.fifteenJ k (otherTwist C) J B (Triangulation.signOrientation N)
        ⟨f ∘ ordTriangleEquiv N, t ∘ ordTetrahedronEquiv N, p⟩ ξ =
      networkContraction k J f t := by
  rw [finsum_fifteenJ_triangulation B hJ
    (Triangulation.isCombinatorialFourManifold_triangulation N), ← networkContraction_unnumber B N]
  exact congrArg₂ (networkContraction k J)
    (funext fun σ => congrArg (f ∘ unnumber N 2) (triangleEquiv.symm_apply_apply σ))
    (funext fun τ => congrArg (t ∘ unnumber N 3) (tetrahedronEquiv.symm_apply_apply τ))

include hJ in
/-- **The weights with given labels.** For every ordered oriented combinatorial 4-manifold with
labels `f` on its triangles and `t` on its tetrahedra, the official weights of all colourings with
these labels add up to the contraction of the networks times the factors of the labels: a power of
the total dimension, the dimensions of the triangles and the inverse dimensions of the
tetrahedra. -/
theorem finsum_weight (f : N.Simplex 2 → ι) (t : N.Simplex 3 → ι) :
    ∑ᶠ p, Published2.CraneYetter.weight k (otherTwist C) J B (Triangulation.signOrientation N)
        ⟨f ∘ ordTriangleEquiv N, t ∘ ordTetrahedronEquiv N, p⟩ =
      familyDimension k J ^ ((Fintype.card V : ℤ) - Fintype.card (N.Simplex 1)) *
        (∏ σ, Canon.qdim k (J (f σ))) * (∏ τ, (Canon.qdim k (J (t τ)))⁻¹) *
          networkContraction k J f t := by
  have hq : ∀ a, ribbonScalarDim k (otherTwist C) (J a) = Canon.qdim k (J a) := fun a =>
    (qdim_eq_ribbonScalarDim (fun _ => rfl) _).symm
  have he : Nat.card (Triangulation.triangulation
      N).complex.toPreAbstractSimplicialComplex.OrdEdge = Fintype.card (N.Simplex 1) := by
    rw [← Nat.card_congr edgeEquiv, Nat.card_congr (unnumber N 1), Nat.card_eq_fintype_card]
  have h₁ : ∏ᶠ σ, ribbonScalarDim k (otherTwist C) (J ((f ∘ ordTriangleEquiv N) σ)) =
      ∏ σ, Canon.qdim k (J (f σ)) := by
    simp only [hq]
    rw [← finprod_eq_prod_of_fintype, ← finprod_comp_equiv (ordTriangleEquiv N)]
    rfl
  have h₂ : ∏ᶠ τ, (ribbonScalarDim k (otherTwist C) (J ((t ∘ ordTetrahedronEquiv N) τ)))⁻¹ =
      ∏ τ, (Canon.qdim k (J (t τ)))⁻¹ := by
    simp only [hq]
    rw [← finprod_eq_prod_of_fintype, ← finprod_comp_equiv (ordTetrahedronEquiv N)]
    rfl
  have h₀ : ∑ᶠ a : ι, ribbonScalarDim k (otherTwist C) (J a) ^ 2 = familyDimension k J := by
    simp only [hq]
    exact finsum_eq_sum_of_fintype _
  rw [← finsum_fifteenJ B N hJ f t, ← h₀, ← h₁, ← h₂, ← he, mul_finsum]
  rfl

end Published2.Links.CraneYetter
