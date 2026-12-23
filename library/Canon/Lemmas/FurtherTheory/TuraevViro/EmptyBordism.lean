import Canon.DefectTQFT.FusionStateSum.Bordism
import Canon.Lemmas.FurtherTheory.DefectTQFT.ClosedTriangulation

/-!
# The bordism without points

The unit of a field theory is its own square, by the bordism without points, whose state sum is `1`.

* `FurtherTheory.stateSum_of_isEmpty`: the state sum.
* `FurtherTheory.map_unit_mul_unit`: the square of the unit.
-/

open CategoryTheory MonoidalCategory DefectTQFT Functor.LaxMonoidal

universe u v₁ u₁

noncomputable section

namespace FurtherTheory

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]
  {N : ℕ} {S : Fin N → {Y : C // IsSimpleObject k Y}}

/-- The state sum of a bordism without points is `1`. -/
theorem stateSum_of_isEmpty (hC : IsFiniteSemisimpleSpherical k C)
    (hS : ∀ Y : C, IsSimpleObject k Y → ∃! i, Nonempty (Y ≅ (S i : C)))
    {X Y : BordismB.ClosedOrientedManifold 2} [IsEmpty X.carrier] [IsEmpty Y.carrier]
    (W : BordismB X Y) [IsEmpty W.carrier]
    (c₂ : (EmptyModel.triangulation Y).Colouring k S)
    (c₁ : (EmptyModel.triangulation X).Colouring k S) :
    (EmptyModel.cylinder W).stateSum S c₂ c₁ = 1 := by
  classical
  have : Subsingleton ((EmptyModel.cylinder W).Colouring k S) :=
    BordismStateSum.subsingleton_colouring rfl _
  have : IsEmpty (EmptyModel.triangulation
      Y).toTriangulation.complex.toPreAbstractSimplicialComplex.OrdEdge :=
    ⟨fun e => e.1.1.elim0⟩
  have : IsEmpty (EmptyModel.cylinder
      W).toTriangulation.complex.toPreAbstractSimplicialComplex.OrdEdge :=
    ⟨fun e => e.1.1.elim0⟩
  have : IsEmpty (EmptyModel.cylinder
      W).toTriangulation.complex.toPreAbstractSimplicialComplex.OrdTetrahedron :=
    ⟨fun σ => σ.1.1.elim0⟩
  let c : (EmptyModel.cylinder W).Colouring k S :=
    ⟨fun e => e.1.1.elim0, fun t => t.1.1.elim0⟩
  refine (if_pos ⟨hC, hS⟩).trans ?_
  rw [Fintype.sum_subsingleton _ c, if_pos ⟨⟨fun e => e.1.1.elim0, fun t => t.1.1.elim0⟩,
    ⟨fun e => e.1.1.elim0, fun t => t.1.1.elim0⟩⟩]
  rw [finprod_of_isEmpty, finprod_of_isEmpty, finprod_of_isEmpty,
    show (EmptyModel.triangulation Y).toTriangulation.numVertices = 0 from rfl,
    show (EmptyModel.cylinder W).toTriangulation.numVertices = 0 from rfl]
  simp

/-- The unit of a field theory is its own square. -/
theorem map_unit_mul_unit (T : BordismB.TQFT 2 (ModuleCat.{u} k)) :
    letI := T.laxBraided
    (T.map (λ_ (𝟙_ (BordismB.ClosedOrientedManifold 2))).hom).hom
      ((μ T.toFunctor _ _).hom ((ε T.toFunctor).hom 1 ⊗ₜ (ε T.toFunctor).hom 1)) =
        (ε T.toFunctor).hom 1 := by
  let := T.laxBraided
  have h := congrArg (fun g => g.hom ((1 : k) ⊗ₜ[k] (ε T.toFunctor).hom (1 : k)))
    (left_unitality T.toFunctor (𝟙_ (BordismB.ClosedOrientedManifold 2)))
  exact h.symm.trans (one_smul k _)

/-- In colourings on which the bordisms act by their state sums, the unit and its square have the
same value. -/
theorem apply_unit_mul_unit (hC : IsFiniteSemisimpleSpherical k C)
    (hS : ∀ Y : C, IsSimpleObject k Y → ∃! i, Nonempty (Y ≅ (S i : C)))
    (T : BordismB.TQFT 2 (ModuleCat.{u} k)) :
    letI := T.laxBraided
    ∀ (ι : ∀ {X : BordismB.ClosedOrientedManifold 2} (τ : OrderedTriangulation X),
      T.obj X →ₗ[k] (τ.Colouring k S → k)),
    (∀ (X Y : BordismB.ClosedOrientedManifold 2) (W : BordismB X Y)
      (τ₁ : OrderedTriangulation X) (τ₂ : OrderedTriangulation Y)
      (t : BordismTriangulation W τ₁ τ₂) (y : T.obj X),
        ι τ₂ ((T.map (BordismB.Hom.mk W)).hom y) = Matrix.mulVec (t.stateSum S) (ι τ₁ y)) →
    ∀ c c', ι (EmptyModel.triangulation (BordismB.ClosedOrientedManifold.empty 2))
        ((ε T.toFunctor).hom 1) c =
      ι (EmptyModel.triangulation ((BordismB.ClosedOrientedManifold.empty 2) ⊗
          (BordismB.ClosedOrientedManifold.empty 2) : BordismB.ClosedOrientedManifold 2))
        ((μ T.toFunctor _ _).hom ((ε T.toFunctor).hom 1 ⊗ₜ (ε T.toFunctor).hom 1)) c' := by
  classical
  intro ι hmap c c'
  let E := BordismB.ClosedOrientedManifold.empty 2
  let W : BordismB (E ⊗ E) E := BordismB.ofDiffeo (BordismB.ClosedOrientedManifold.emptySum E)
    (BordismB.ClosedOrientedManifold.preserves_emptySum E)
  have : IsEmpty W.carrier := (BordismB.cylinderDiffeomorph (E ⊗ E)).toEquiv.isEmpty
  let : Unique ((EmptyModel.triangulation (E ⊗ E)).Colouring k S) :=
    ⟨⟨c'⟩, fun _ => (BordismStateSum.subsingleton_colouring rfl _).elim _ _⟩
  have h := congrFun (hmap _ _ W _ _ (EmptyModel.cylinder W)
    ((μ T.toFunctor _ _).hom ((ε T.toFunctor).hom 1 ⊗ₜ (ε T.toFunctor).hom 1))) c
  rw [show BordismB.Hom.mk W = (λ_ E).hom from rfl] at h
  erw [map_unit_mul_unit T] at h
  rw [h, Matrix.mulVec, dotProduct, Fintype.sum_unique, stateSum_of_isEmpty hC hS, one_mul]
  rfl

end FurtherTheory

end
