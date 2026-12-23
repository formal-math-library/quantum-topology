import Canon.Lemmas.Algebra.Homology.DerivedCategory.PerfectModule
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Connection
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.DerivedTransfer
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.GlobalDimension
import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.TransferExt
import Canon.Lemmas.ClassicalLanglands.LocalFrame.AdaptedConnection
import Canon.Lemmas.LanglandsStatement.Whittaker.ShriekTransfer

/-!
# The shriek image of a holonomic module along a map of smooth affine schemes

Let `A → B` be a map of smooth algebras with coordinates over a field of characteristic zero, let
`G` be an exact functor from complexes of D-modules over `A` to those over `B` that preserves
sums and takes the free module to the transfer module, as inverse image does, and let `M` be a
holonomic module over `B`. Then `Hom(M, G -)` is corepresented by a compact object, built from
the free module: the shriek image of `M`. No properness and no finiteness of the map is needed.

## Main results

* `DerivedGeometry.CoordinateSystem.factorsFiniteSums_single`: compactness of finite modules.
* `DerivedGeometry.CoordinateSystem.exists_shriek`: the corepresenting object.
* `DerivedGeometry.CoordinateSystem.exists_shriek_of_finite`: for connections.
-/

noncomputable section

open CategoryTheory Category Limits Triangulated MulOpposite

universe u

namespace DerivedGeometry

variable {k A B : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A] [Algebra.Smooth k A]
  [CommRing B] [Algebra k B] [Algebra.Smooth k B] [Algebra A B] [IsScalarTower k A B]

variable (k A B) in
/-- The transfer module in degree zero of the derived category. -/
abbrev transferObject [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k B))] :
    DerivedCategory (ModuleCat.{u} (differentialOperators k B)) :=
  (DerivedCategory.singleFunctor _ 0).obj
    (ModuleCat.of (differentialOperators k B) (transferOperators k A B))

variable {n d : ℕ} (c : CoordinateSystem k A (Fin n)) (c' : CoordinateSystem k B (Fin d))

namespace CoordinateSystem

include c in
/-- The operators of a smooth algebra with coordinates are noetherian on both sides. -/
theorem isNoetherianRing_differentialOperators :
    IsNoetherianRing (differentialOperators k A) ∧
      IsNoetherianRing (differentialOperators k A)ᵐᵒᵖ := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  exact ⟨isNoetherianRing_iff.2
      (c.differentialFrame.isNoetherian_of_finite (differentialOperators k A)),
    isNoetherianRing_iff.2
      (c.differentialFrame.transpose.isNoetherian_of_finite (differentialOperators k A)ᵐᵒᵖ)⟩

include c' in
/-- A finitely generated module over the operators is compact. -/
theorem factorsFiniteSums_single
    [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k B))]
    (M : ModuleCat.{u} (differentialOperators k B)) [Module.Finite (differentialOperators k B) M] :
    CompactThick.factorsFiniteSums.{u} _ ((DerivedCategory.singleFunctor _ 0).obj M) := by
  have : IsRegularRing B := (Algebra.smooth_iff_isRegularRing k B).1 inferInstance
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  have := c'.isNoetherianRing_differentialOperators.1
  let compact := CompactThick.factorsFiniteSums.{u}
    (DerivedCategory (ModuleCat.{u} (differentialOperators k B)))
  have : compact.IsStableUnderRetracts := ⟨fun h hY J Z _ f => by
    obtain ⟨s, hs⟩ := hY Z (h.r ≫ f)
    exact ⟨s, by rw [← cancel_epi h.r, ← assoc, hs]⟩⟩
  exact DerivedCategory.prop_single_of_hasProjectiveDimensionLT compact
    DerivedCategory.factorsFiniteSums_free (d + 1) M
    (DifferentialFrame.hasProjectiveDimensionLT c'.isCoordinate_differentialFrame
      (fun _ _ => inferInstance) (fun P _ => c'.height_add_ringKrullDim_quotient_mvPolynomial P) M)

variable [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k A))]
  [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k B))]
  (G : DerivedCategory (ModuleCat.{u} (differentialOperators k A)) ⥤
    DerivedCategory (ModuleCat.{u} (differentialOperators k B)))
  [G.CommShift ℤ] [G.IsTriangulated] [∀ J : Type u, PreservesColimitsOfShape (Discrete J) G]
  (e : G.obj (DerivedCategory.freeObject (differentialOperators k A)) ≅ transferObject k A B)
  (he : ∀ r : differentialOperators k A,
    G.map ((DerivedCategory.singleFunctor _ 0).map (FilteredAlgebra.rightScalar (op r))) ≫ e.hom =
      e.hom ≫ (DerivedCategory.singleFunctor _ 0).map
        (DifferentialFrame.transferAction (differentialOperators k B) (transferOperators k A B)
          (op r)))

include he c c' in
/-- **The shriek image of a holonomic module.** For a functor that is inverse image on the free
module, the maps from a holonomic module are corepresented by a compact object built from the
free module. -/
theorem exists_shriek (M : ModuleCat.{u} (differentialOperators k B))
    (hM : c'.differentialFrame.HasCharDimLE M d) :
    ∃ (S : DerivedCategory (ModuleCat.{u} (differentialOperators k A)))
      (η : (DerivedCategory.singleFunctor _ 0).obj M ⟶ G.obj S),
      G.IsUniversalArrowTo η ∧
      CompactThick.factorsFiniteSums.{u} _ S ∧
      ∀ (P : ObjectProperty (DerivedCategory (ModuleCat.{u} (differentialOperators k A))))
        [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] [P.IsStableUnderRetracts],
          P (DerivedCategory.freeObject _) → P S := by
  have : IsRegularRing A := (Algebra.smooth_iff_isRegularRing k A).1 inferInstance
  have : IsRegularRing B := (Algebra.smooth_iff_isRegularRing k B).1 inferInstance
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  have := c.isNoetherianRing_differentialOperators.2
  have : Module.Finite (differentialOperators k B) M := hM.1
  have : Module.Flat B (transferOperators k A B) := c.flat_transferOperators
  have hspan := DifferentialFrame.exists_hom_transfer_span c'.differentialFrame
    c.differentialFrame.transpose (c.isTransferModule c')
    (fun r => (IsScalarTower.algebraMap_apply k A B r).symm) c.transpose_coeff_algebraMap
    c.coord (fun i j => c.deriv_coord i j) (fun r => (mulOperator (k := k)).commutes r) c'.coord
    (fun i j => c'.deriv_coord i j) c'.isCoordinate_differentialFrame (fun _ _ => inferInstance)
    (fun P _ => c'.height_add_ringKrullDim_quotient_mvPolynomial P) hM
  let F := DerivedCategory.singleFunctor (ModuleCat.{u} (differentialOperators k B)) 0
  let ε : ∀ j : ℤ, G.obj ((DerivedCategory.freeObject (differentialOperators k A))⟦j⟧) ≅
      (transferObject k A B)⟦j⟧ := fun j =>
    (G.commShiftIso j).app _ ≪≫ (shiftFunctor _ j).mapIso e
  have hε : ∀ (j : ℤ) (r : differentialOperators k A),
      G.map ((shiftFunctor _ j).map
          ((DerivedCategory.singleFunctor _ 0).map (FilteredAlgebra.rightScalar (op r)))) ≫
        (ε j).hom = (ε j).hom ≫ (shiftFunctor _ j).map (F.map
          (DifferentialFrame.transferAction (differentialOperators k B)
            (transferOperators k A B) (op r))) := fun j r => by
    simp only [ε, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom]
    erw [← assoc, G.commShiftIso_hom_naturality]
    rw [assoc, assoc, ← Functor.map_comp, he, Functor.map_comp]
  have hzero : ∀ j : ℤ, j < 0 ∨ (d : ℤ) < j →
      ∀ x : F.obj M ⟶ G.obj ((DerivedCategory.freeObject (differentialOperators k A))⟦j⟧),
        x = 0 := fun j hj x => by
    obtain ⟨m, g, hm, hg⟩ := hspan j
    obtain ⟨r, hr⟩ := hg (x ≫ (ε j).hom)
    obtain rfl := hm hj
    rw [← cancel_mono (ε j).hom, hr, Fin.sum_univ_zero, zero_comp]
  refine DerivedCategory.exists_perfect_universal G (N := n + 2) (fun N _ _ _ => ?_)
    (c'.factorsFiniteSums_single M) (fun j => ?_) 0 d (fun j hj => hzero j (Or.inl hj))
    fun j hj => hzero j (Or.inr hj)
  · exact DifferentialFrame.hasProjectiveDimensionLT (Φ := c.differentialFrame.transpose)
      (c.differentialFrame.isCoordinate_transpose c.isCoordinate_differentialFrame)
      (fun _ _ => inferInstance) (fun P _ => c.height_add_ringKrullDim_quotient_mvPolynomial P) _
  · obtain ⟨m, g, -, hg⟩ := hspan j
    refine ⟨m, fun l => g l ≫ (ε j).inv, fun x => ?_⟩
    obtain ⟨r, hr⟩ := hg (x ≫ (ε j).hom)
    refine ⟨fun l => (r l).unop, ?_⟩
    rw [← cancel_mono (ε j).hom, hr, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [assoc, assoc, hε, Iso.inv_hom_id_assoc]
    rfl

include he c c' in
/-- **The shriek image of a connection.** -/
theorem exists_shriek_of_finite (M : ModuleCat.{u} (differentialOperators k B)) [Module B M]
    (hsmul : ∀ (b : B) (m : M), b • m = c'.differentialFrame.coeff b • m) [Module.Finite B M] :
    ∃ (S : DerivedCategory (ModuleCat.{u} (differentialOperators k A)))
      (η : (DerivedCategory.singleFunctor _ 0).obj M ⟶ G.obj S),
      G.IsUniversalArrowTo η ∧
      CompactThick.factorsFiniteSums.{u} _ S ∧
      ∀ (P : ObjectProperty (DerivedCategory (ModuleCat.{u} (differentialOperators k A))))
        [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] [P.IsStableUnderRetracts],
          P (DerivedCategory.freeObject _) → P S :=
  c.exists_shriek c' G e he M
    (c'.differentialFrame.hasCharDimLE_of_finite hsmul (CoordinateSystem.ringKrullDim_le c'))

end CoordinateSystem

end DerivedGeometry

end
