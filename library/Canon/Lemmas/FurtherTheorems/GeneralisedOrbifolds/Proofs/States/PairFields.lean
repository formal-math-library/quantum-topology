/-
Coloured surfaces and the spaces that the pairs of a bordism span.
-/
import Canon.Lemmas.Bordism.BentCylinderReverse
import Canon.Lemmas.DefectTQFT.Orbifold.SurfaceWithPunctures
import Canon.Lemmas.FurtherTheory.DefectTQFT.ClosedTriangulation
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Pairs.Topology.Proofs.Fields
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Exchange.Weights
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.SystemSpanning
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.UnionSpanning
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Moves.OnePair
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.States.BordismPairs
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.Relative.Uniqueness

/-!
# The pairs of a connected bordism span

Every surface has a Lagrangian and a triangulation; the empty surface has one triangulation with
colours, and its space is a line.  The second maps of the pairs of a connected class of bordisms
span all linear maps, and so do those of two balls.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.nonempty_lagrangianTriangulation`,
  `FurtherTheorems.GeneralisedOrbifolds.exists_eq_colouredSurface`: surfaces with colours.
* `FurtherTheorems.GeneralisedOrbifolds.exists_mem_span_bordismPairs`: connected classes of bordisms.
* `FurtherTheorems.GeneralisedOrbifolds.exists_mem_span_bordismPairs_caps`: two balls.
-/

open CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.SpecialOrbifoldDatum
  DefectTQFT.SpecialOrbifoldDatum.CrossingObject FieldTheoryResults.Orbifold DGGPR
open Supplements (surfaceWithPunctures)
open BordismB (ballClass capClass)
open BordismB.ClosedOrientedManifold (exactPairing)
open AlgebraicTopology (singularCohomologyB)
open scoped Manifold

universe v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

section Surfaces

/-- **Every surface has a Lagrangian and a triangulation.** -/
theorem nonempty_lagrangianTriangulation (M : BordismB.ClosedOrientedManifold 2) :
    Nonempty (LagrangianTriangulation.{u} M) := by
  obtain ⟨L, hL⟩ := M.exists_isLagrangianB
  obtain ⟨τ⟩ := FurtherTheory.BordismStateSum.nonempty_orderedTriangulation M
  exact ⟨⟨L, hL, τ⟩⟩

/-- **The empty surface has one triangulation with colours.** -/
theorem exists_eq_colouredSurface (X : Type u) :
    ∃ o : ColouredSurface X (𝟙_ (BordismB.ClosedOrientedManifold 2)), ∀ c, c = o := by
  have he : IsEmpty (𝟙_ (BordismB.ClosedOrientedManifold 2)).carrier :=
    inferInstanceAs (IsEmpty (BordismB.ClosedOrientedManifold.empty 2).carrier)
  have := singularCohomologyB.subsingleton_of_isEmpty
    (X := (𝟙_ (BordismB.ClosedOrientedManifold 2)).carrier) ℝ ℝ 1
  have hs : ∀ τ : OrderedTriangulation (𝟙_ (BordismB.ClosedOrientedManifold 2)),
      IsEmpty (τ.toTriangulation.Simplex 2) := fun τ => by
    have h0 := FurtherTheory.BordismStateSum.numVertices_eq_zero τ
    refine ⟨fun s => ?_⟩
    obtain ⟨i, -⟩ := τ.toTriangulation.nonempty_of_mem s.1 s.2.1
    exact (Fin.cast h0 i).elim0
  obtain ⟨τ⟩ := nonempty_lagrangianTriangulation.{u} (𝟙_ (BordismB.ClosedOrientedManifold 2))
  refine ⟨⟨τ, fun s => ((hs _).false s).elim⟩, fun c => ?_⟩
  obtain ⟨⟨L, hL, ⟨T, hT, ε, hε⟩⟩, x⟩ := c
  obtain ⟨L', hL', ⟨T', hT', ε', hε'⟩⟩ := τ
  obtain rfl : L = L' := Subsingleton.elim _ _
  obtain rfl : T = T' := eq_of_isEmpty _ _
  obtain rfl : ε = ε' := funext fun s => ((hs ⟨T, hT, ε, hε⟩).false s).elim
  congr 1
  exact funext fun s => ((hs ⟨T, hT, ε, hε⟩).false s).elim

/-- A decorated surface on the empty surface is the empty one. -/
theorem eq_decoratedSurface_empty {C : Type u}
    {L : Submodule ℝ (singularCohomologyB ℝ (BordismB.ClosedOrientedManifold.empty 2).carrier ℝ 1)}
    {hL : (BordismB.ClosedOrientedManifold.empty 2).IsLagrangianB L}
    {m : Set (MarkedPoint C (BordismB.ClosedOrientedManifold.empty 2))} {hm : m.Finite}
    {hi : Set.InjOn MarkedPoint.pt m} :
    (⟨⟨BordismB.ClosedOrientedManifold.empty 2, L, hL⟩, m, hm, hi⟩ : DecoratedSurface C) =
      DecoratedSurface.empty := by
  have := singularCohomologyB.subsingleton_of_isEmpty
    (X := (BordismB.ClosedOrientedManifold.empty 2).carrier) ℝ ℝ 1
  obtain rfl : L = ⊥ := Subsingleton.elim _ _
  obtain rfl : m = ∅ := Set.eq_empty_of_forall_notMem fun p => isEmptyElim p.pt
  rfl

end Surfaces

section Neck

/-- **A neck that is cut**: when a bordism from `S` to itself factors through the empty manifold,
its bent form is a disjoint union. -/
theorem exists_coevaluation_comp_eq {m : ℕ} {S : BordismB.ClosedOrientedManifold m}
    {f : S ⟶ 𝟙_ (BordismB.ClosedOrientedManifold m)} (hf : BordismB.Hom.IsConnected f)
    (g : 𝟙_ (BordismB.ClosedOrientedManifold m) ⟶ S) :
    ∃ b : 𝟙_ (BordismB.ClosedOrientedManifold m) ⟶ S.reverse, BordismB.Hom.IsConnected b ∧
      (exactPairing S).coevaluation' ≫ (f ≫ g) ▷ S.reverse =
        (λ_ (𝟙_ (BordismB.ClosedOrientedManifold m))).inv ≫ (g ⊗ₘ b) := by
  obtain ⟨V, rfl, _⟩ := hf
  obtain ⟨j₁, j₂, h⟩ := BordismB.exists_isGluing_bendIn V
  have e : (exactPairing S).coevaluation' ≫ BordismB.Hom.mk V ▷ S.reverse =
      BordismB.Hom.mk V.bendIn := BordismB.Hom.mk_comp_mk_eq_of_isGluing h
  refine ⟨BordismB.Hom.mk V.bendIn ≫ (λ_ _).hom, ⟨_, (BordismB.Hom.mk_comp_ofDiffeo _ _ _).symm,
    ‹ConnectedSpace V.carrier›⟩, ?_⟩
  rw [comp_whiskerRight, reassoc_of% e, tensorHom_def', ← leftUnitor_inv_naturality_assoc]
  simp

/-- The reverse of a connected class of bordisms is connected. -/
theorem isConnected_reverse {m : ℕ} {M N : BordismB.ClosedOrientedManifold m} {f : M ⟶ N}
    (hf : BordismB.Hom.IsConnected f) :
    BordismB.Hom.IsConnected (BordismB.Hom.reverse f : N ⟶ M) := by
  obtain ⟨W, rfl, h⟩ := hf
  exact ⟨W.reverse, (BordismB.Hom.reverse_mk W).symm, h⟩

/-- The same for the other bent form. -/
theorem exists_comp_evaluation_eq {m : ℕ} {S : BordismB.ClosedOrientedManifold m}
    (f : S ⟶ 𝟙_ (BordismB.ClosedOrientedManifold m))
    {g : 𝟙_ (BordismB.ClosedOrientedManifold m) ⟶ S} (hg : BordismB.Hom.IsConnected g) :
    ∃ b : S.reverse ⟶ 𝟙_ (BordismB.ClosedOrientedManifold m), BordismB.Hom.IsConnected b ∧
      ((f ≫ g) ▷ S.reverse) ≫ (BraidedCategory.exactPairing_swap S S.reverse).evaluation' =
        (f ⊗ₘ b) ≫ (λ_ (𝟙_ (BordismB.ClosedOrientedManifold m))).hom := by
  obtain ⟨b, hb, h⟩ :=
    exists_coevaluation_comp_eq (isConnected_reverse hg) (BordismB.Hom.reverse f)
  refine ⟨BordismB.Hom.reverse b, isConnected_reverse hb, ?_⟩
  have h' := congrArg BordismB.Hom.reverse h
  have e : BordismB.Hom.reverse (exactPairing S).coevaluation' =
      (BraidedCategory.exactPairing_swap S S.reverse).evaluation' :=
    (BordismB.Hom.reverse_mk_bendIn_cylinder S).trans
      (BordismB.Hom.mk_bendOut_relabelIn_sumComm S)
  rwa [BordismB.Hom.reverse_comp_eq, BordismB.Hom.reverse_comp_eq,
    BordismB.Hom.reverse_whiskerRight, BordismB.Hom.reverse_tensorHom, BordismB.Hom.reverse_comp_eq,
    BordismB.Hom.reverse_reverse, BordismB.Hom.reverse_reverse,
    BordismB.Hom.reverse_leftUnitor_inv, e] at h'

end Neck

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C]

/-- **The space of the empty surface is a line.** -/
theorem finrank_obj_marked_empty [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {r : k}
    (Z : RTTheory k θ r) (o : ColouredSurface C (𝟙_ (BordismB.ClosedOrientedManifold 2))) :
    Module.finrank k (Z.obj o.marked) = 1 :=
  (congrArg (fun S => Module.finrank k (Z.obj S)) eq_decoratedSurface_empty).trans
    (Z.unit.toLinearEquiv.finrank_eq.symm.trans (Module.finrank_self k))

variable [MonoidalPreadditive C] [MonoidalLinear k C] [IsIdempotentComplete C]

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory CrossingObject.monoidalPreadditive
  CrossingObject.monoidalLinear

/-- **Every map of a coloured system is the second one of a pair.** -/
theorem exists_mem_strandPairs [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {r r' : k}
    {D : SpecialOrbifoldDatum k θ} (Z : RTTheory k θ r) (Z' : RTTheory k (orbifoldTwist D) r')
    {S S' : DecoratedSurface D.CrossingObject} {V : BordismB S.surface S'.surface} {n : ℤ}
    {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)} (hT : T.IsOriented V.orientation)
    {w : Fin T.card → Fin 4 → Fin 4 → ℕ} (hw : IsCentreWeighting T w)
    {d : T.DualData D.CrossingObject} (hd : HasSmoothEnds (S := S) (S' := S') (V := V) d)
    {z : Z'.obj S ⟶ Z'.obj S'} (hz : d.IsGraphMap (S := S) (S' := S') Z'.map n z) :
    ∃ y, (y, z) ∈ strandPairs (S := S) (S' := S') (V := V) Z Z' n T := by
  obtain ⟨y, hy⟩ := HasSmoothEnds.exists_isGraphMap (S := strandSurface D S)
    (S' := strandSurface D S') (V := V) (obj := Z.obj) Z.map hT (hasSmoothEnds_strandData hd w) n
  exact ⟨_, d, w, hw, hd, hz, y, hy, rfl⟩

variable [IsAlgClosed k] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {r r' : k}
  {D : SpecialOrbifoldDatum k θ}

/-- If the graphs in a bordism span, every map is the second one of a combination of pairs. -/
theorem exists_mem_span_bordismPairs_of_graphMaps (Z : RTTheory k θ r)
    (hθ' : TensorCat.IsModular k (orbifoldTwist D))
    (hr' : r' ^ 2 = TensorCat.premodularDim k (orbifoldTwist D))
    (Z' : RTTheory k (orbifoldTwist D) r') {M N : BordismB.ClosedOrientedManifold 2}
    (W : BordismB M N) (a : ColouredSurface D.CrossingObject M)
    (b : ColouredSurface D.CrossingObject N)
    (hW : Submodule.span k (Set.range fun T : CobordismGraph
        (S := surfaceWithPunctures a.surface a.triangulation a.colour)
        (S' := surfaceWithPunctures b.surface b.triangulation b.colour) W =>
      Z'.map (⟨W, T, 0⟩ : DecoratedCobordism
        (surfaceWithPunctures a.surface a.triangulation a.colour)
        (surfaceWithPunctures b.surface b.triangulation b.colour))) = ⊤)
    (z : Z'.obj a.marked ⟶ Z'.obj b.marked) :
    ∃ y, (y, z) ∈ Submodule.span k (bordismPairs Z Z' (BordismB.Hom.mk W) a b) := by
  let _ : RigidCategory D.CrossingObject := BraidedCategory.rigidCategoryOfRightRigidCategory
  obtain ⟨t, ht⟩ := exists_bordismTriangulation W a.triangulation b.triangulation
  obtain ⟨e, e', h⟩ := exists_systemMap (S := a.surface) (S' := b.surface) hθ' hr' Z' t a.colour
    b.colour 0
  obtain ⟨w, hw⟩ := exists_isCentreWeighting (orbifoldSystem t)
  have hs : (⊤ : Submodule k _).map (Linear.homCongr k e e').symm.toLinearMap ≤
      (Submodule.span k (bordismPairs Z Z' (BordismB.Hom.mk W) a b)).map
        (LinearMap.snd k (Z.obj (strandSurface D a.marked) ⟶ Z.obj (strandSurface D b.marked))
          (Z'.obj a.marked ⟶ Z'.obj b.marked)) := by
    rw [← hW, Submodule.map_span_le]
    rintro _ ⟨T, rfl⟩
    obtain ⟨M, c, h₀, h₁, hc⟩ := h T
    obtain ⟨y, hy⟩ := exists_mem_strandPairs (S := a.marked) (S' := b.marked) (V := W) Z Z'
      (isOriented_orbifoldSystem t) hw
      (hasSmoothEnds_facesData (S := a.surface) (S' := b.surface) t h₀ h₁ c) hc
    exact ⟨_, Submodule.subset_span ⟨W, t, 0, rfl, ht, hy⟩, rfl⟩
  obtain ⟨⟨y, _⟩, hy, rfl⟩ := hs ⟨Linear.homCongr k e e' z, trivial,
    (Linear.homCongr k e e').symm_apply_apply z⟩
  exact ⟨y, hy⟩

variable (hθ : TensorCat.IsModular k θ) (hr : r ^ 2 = TensorCat.premodularDim k θ)
  (hD : D.IsSimple) (hr' : r' = D.sqrtDim r) (Z : RTTheory k θ r)
  (Z' : RTTheory k (orbifoldTwist D) r')

include hθ hr hD hr'

/-- **The second maps of the pairs of a connected bordism span.** -/
theorem exists_mem_span_bordismPairs {M N : BordismB.ClosedOrientedManifold 2} {f : M ⟶ N}
    (hf : BordismB.Hom.IsConnected f) (a : ColouredSurface D.CrossingObject M)
    (b : ColouredSurface D.CrossingObject N) (z : Z'.obj a.marked ⟶ Z'.obj b.marked) :
    ∃ y, (y, z) ∈ Submodule.span k (bordismPairs Z Z' f a b) := by
  obtain ⟨-, hθ', -, hr₂, -⟩ := exists_structure hθ hr hD
  rw [← hr'] at hr₂
  obtain ⟨W, rfl, _⟩ := hf
  exact exists_mem_span_bordismPairs_of_graphMaps Z hθ' hr₂ Z' W a b
    (span_graphMaps_eq_top hθ' hr₂ Z'
      (S := surfaceWithPunctures a.surface a.triangulation a.colour)
      (S' := surfaceWithPunctures b.surface b.triangulation b.colour) W 0) z

/-- **So do those of two balls.** -/
theorem exists_mem_span_bordismPairs_caps
    (o : ColouredSurface D.CrossingObject (𝟙_ (BordismB.ClosedOrientedManifold 2)))
    (c : ColouredSurface D.CrossingObject (BordismB.ClosedOrientedManifold.sphere 2 ⊗
      (BordismB.ClosedOrientedManifold.sphere 2).reverse))
    (z : Z'.obj c.marked ⟶ Z'.obj o.marked) :
    ∃ y, (y, z) ∈ Submodule.span k (bordismPairs Z Z'
      (((capClass ≫ ballClass) ▷ (BordismB.ClosedOrientedManifold.sphere 2).reverse) ≫
        (BraidedCategory.exactPairing_swap (BordismB.ClosedOrientedManifold.sphere 2)
          (BordismB.ClosedOrientedManifold.sphere 2).reverse).evaluation') c o) := by
  obtain ⟨-, hθ', -, hr₂, -⟩ := exists_structure hθ hr hD
  rw [← hr'] at hr₂
  obtain ⟨b, hb, e⟩ := exists_comp_evaluation_eq capClass BordismB.isConnected_ballClass
  obtain ⟨W, hW⟩ := Quotient.exists_rep ((capClass ⊗ₘ b) ≫
    (λ_ (𝟙_ (BordismB.ClosedOrientedManifold 2))).hom)
  have h₀ : Subsingleton
      (singularCohomologyB ℝ (BordismB.ClosedOrientedManifold.sphere 2).carrier ℝ 1) :=
    AlgebraicTopology.subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
  have h₁ : Subsingleton
    (singularCohomologyB ℝ (BordismB.ClosedOrientedManifold.sphere 2).reverse.carrier ℝ 1) := h₀
  rw [e, ← hW]
  exact exists_mem_span_bordismPairs_of_graphMaps Z hθ' hr₂ Z' W c o
    (span_graphMaps_union_of_subsingleton Z' hθ' hr₂ BordismB.isConnected_capClass hb hW.symm 0) z

end FurtherTheorems.GeneralisedOrbifolds

end
