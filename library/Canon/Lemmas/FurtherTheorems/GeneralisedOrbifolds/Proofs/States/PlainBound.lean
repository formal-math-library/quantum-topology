import Canon.DefectTQFT.Orbifold.Closure.Proofs

/-!
# The bound of the state sum by the theory of the bimodules with crossings

For a simple special orbifold datum over a modular category the state sum of a plain surface has
at most the dimension which the graph theory of the category of bimodules with crossings gives the
surface: every closing of vectors of the images has the number of the closing of their partners.

## Main results

* `finrank_range_cylinder_le`: the image of the state sum of a trivial cylinder is no bigger than
  the space of the graph theory of the bimodules with crossings.
-/

open CategoryTheory MonoidalCategory DGGPR DefectTQFT FieldTheoryResults.Orbifold
open DefectTQFT.SpecialOrbifoldDatum.CrossingObject (monoidalCategory braidedCategory
  rightRigidCategory)
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

attribute [local instance] monoidalCategory braidedCategory rightRigidCategory

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C} {r : k}
  {D : SpecialOrbifoldDatum k θ}

/-- **The state sum is no bigger than the theory of the bimodules with crossings.** -/
theorem finrank_range_cylinder_le (hC : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) (hD : D.IsSimple) {Z : RTTheory k θ r}
    (Z' : RTTheory k (orbifoldTwist D) (D.sqrtDim r)) {V : StateValues D Z}
    (hV : IsStateSum D Z V)
    (hcomp : ∀ {S S' S'' : BordismB.ExtendedSurface} (W : BordismB.ExtendedBordismB S S')
      (W' : BordismB.ExtendedBordismB S' S'') (X : BordismB.ExtendedBordismB S S'')
      (j₁ : W.toBordismB.carrier → X.toBordismB.carrier)
      (j₂ : W'.toBordismB.carrier → X.toBordismB.carrier), W.IsGluing W' X j₁ j₂ →
      ∀ τ σ τ', V W τ σ ≫ V W' σ τ' = V X τ τ')
    (hunion : ∀ {S T S' T' : BordismB.ExtendedSurface} (W : BordismB.ExtendedBordismB S T)
      (W' : BordismB.ExtendedBordismB S' T') (τ : OrderedTriangulation S.surface)
      (σ : OrderedTriangulation T.surface) (τ' : OrderedTriangulation S'.surface)
      (σ' : OrderedTriangulation T'.surface) (τ'' : OrderedTriangulation (S.sum S').surface)
      (σ'' : OrderedTriangulation (T.sum T').surface),
      (∃ a b, OrderedTriangulation.IsSum (X := S.surface) (Y := S'.surface) τ'' τ τ' a b) →
      (∃ a b, OrderedTriangulation.IsSum (X := T.surface) (Y := T'.surface) σ'' σ σ' a b) →
      ∀ (h : (D.dualSurface S τ).sum (D.dualSurface S' τ') = D.dualSurface (S.sum S') τ'')
        (h' : (D.dualSurface T σ).sum (D.dualSurface T' σ') = D.dualSurface (T.sum T') σ''),
        (V W τ σ ⊗ₘ V W' τ' σ') ≫ (Z.μ _ _).hom ≫ eqToHom (congrArg Z.obj h') =
          (Z.μ _ _).hom ≫ eqToHom (congrArg Z.obj h) ≫ V (W.sum W') τ'' σ'')
    (S : BordismB.ExtendedSurface) (τ : OrderedTriangulation S.surface) :
    Module.finrank k (LinearMap.range (V (trivialCylinder S) τ τ).hom) ≤
      Module.finrank k (Z'.obj (DecoratedSurface.ofExtended S)) := by
  obtain ⟨-, h2, -, h4, -, -⟩ := exists_structure hC hr hD
  obtain ⟨σ, y, hclose⟩ :=
    FurtherProofs.Orbifold.hasPartners_of_references hC hr hD hV hcomp Z' fun g =>
      (FurtherProofs.Orbifold.eventually_exists_leafValue D hC.1.2 g).mono
      fun _ hN _ hδe _ _ A v hlayer G =>
        exists_leafReference D A v G fun G₁ G' hG' =>
          hN hδe A v hlayer G₁ G' hG'
  let A := fun a : Σ g, hV.imageSpace (atomSurface g) => atomSurface a.1
  let p : ∀ a, hV.imageSpace (A a) × Z'.obj (DecoratedSurface.ofExtended (A a)) :=
    fun a => (a.2, y a.1 a.2)
  have H := hV.isPlainTheory_image hcomp hunion
  have H' := isPlainTheory_plainBordism Z'
  have hne : ∃ N : BordismB.ExtendedBordismB BordismB.ExtendedSurface.empty
      BordismB.ExtendedSurface.empty, ConnectedSpace N.toBordismB.carrier ∧
      Z'.unit.inv.hom ((Z'.map (plainBordism N)).hom (Z'.unit.hom.hom (1 : k))) ≠ (0 : k) :=
    ⟨⟨BordismB.sphere 2, 0⟩,
      FurtherProofs.Orbifold.connectedSpace_plain_sphere (C := D.CrossingObject),
      fun h0 => FurtherProofs.Orbifold.map_plain_sphere_ne_zero h2 h4 Z'
        (ModuleCat.hom_ext (LinearMap.ext_ring h0))⟩
  -- the number of a list in the images is the number in the state sum
  have hnum : ∀ l (W : BordismB.ExtendedBordismB (listSurface A l)
        BordismB.ExtendedSurface.empty) τ
      (h : DecoratedSurface.empty = D.dualSurface BordismB.ExtendedSurface.empty τ),
      (eqToHom (congrArg Z.obj h.symm) ≫ Z.unit.inv).hom
          ((V W (hV.listTriangulation A (fun a => σ a.1) l) τ).hom
            (hV.listValue A (fun a => σ a.1)
              (fun a => (hV.triangulationIncl (A a) (σ a.1)).hom (p a).1) l)) =
        hV.imageUnit.inv.hom ((hV.imageMap W).hom
          (pairList hV.imageTensor hV.imageUnit
            (fun S T => Z'.μ _ _ ≪≫ eqToIso (congrArg Z'.obj (ofExtended_sum S T))) Z'.unit
            A p l).1) := fun l W τ h => by
    have hu : hV.triangulationIncl BordismB.ExtendedSurface.empty τ ≫
        eqToHom (congrArg Z.obj h.symm) ≫ Z.unit.inv = hV.imageUnit.inv := by
      rw [← cancel_epi hV.imageUnit.hom, ← Category.assoc, hV.imageUnit_incl τ h,
        Iso.hom_inv_id, Category.assoc, eqToHom_trans_assoc]
      simp
    rw [hV.listValue_eq_incl A (fun a => σ a.1) p l, ← hu,
      ← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply,
      reassoc_of% (hV.imageMap_incl W (hV.listTriangulation A (fun a => σ a.1) l) τ)]
  have hall := fun l W => closing_eq_of_connected H H' A
    (fun a => inferInstanceAs (ConnectedSpace (BordismB.ClosedOrientedManifold.carrier
      (SkeinStructure.GraphBasis.Model.surface a.1)))) p
    (fun l W hW => (hnum l W (hV.base _) (hV.dualSurface_empty _)).symm.trans
      ((hclose l W hW (hV.base _) (hV.dualSurface_empty _)).trans
        (congrArg (fun x => Z'.unit.inv.hom ((Z'.map (plainBordism W)).hom x))
          (hV.listVector_eq_pairList A p l))))
    hne l W
  have hM : ∀ S : BordismB.ExtendedSurface, ConnectedSpace S.surface.carrier → ∃ g,
      ∃ e : (atomSurface g).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier,
        (atomSurface g).surface.orientation.Preserves S.surface.orientation e := fun S _ => by
    obtain ⟨g, e, he⟩ := SkeinStructure.GraphBasis.Model.exists_diffeomorph S.surface
    exact ⟨g, e.symm, Manifold.Orientation.Preserves.diffeomorph_symm he⟩
  exact (hV.finrank_range_cylinder S τ).trans_le
    (finrank_le_of_closings H H' atomSurface hM y hall S)

end FurtherTheorems.GeneralisedOrbifolds
