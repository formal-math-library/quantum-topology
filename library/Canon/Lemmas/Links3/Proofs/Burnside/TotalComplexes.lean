import Canon.Lemmas.Burnside.CubeArrowFunctor
import Canon.Lemmas.Links3.Proofs.Burnside.ElementComplexes
import Canon.Lemmas.Links3.Proofs.Burnside.TotalBoundary
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.RealizationCohomology.Cells
import Canon.Published3.Burnside.TotalComplex

/-!
# The total complex of a functor on the cube

Let `L` be a functor from the cube to the Burnside category.  The proofs work with two complexes:
the complex of the elements of `L` over the vertices, which is the official total complex, and the
complex of the cubes of a realisation of `L`, which has one generator for each element and each
chain of objects below its vertex.  The second complex has larger groups and the same homology.

## Main results

* `Published3.Links.TotalComplexes.vertexComplexIso`: the complex of the elements.
* `Published3.Links.TotalComplexes.exists_quasiIso_cubicalComplex`: the complex of the cubes.
* `Published3.Links.TotalComplexes.exists_isEmpty_iso_cubicalComplex`: the two complexes can differ.
-/

open CategoryTheory Burnside
open Canon.LinkHomology.RealizationCohomology
open Published3.BurnsideFunctor (totalComplex)

namespace Published3.Links.TotalComplexes

open ElementComplexes TotalBoundary

variable {n k : ℕ} {L : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{0}}
  (hdd : ∀ q x, cubicalBoundary (toCubeFunctor L) k q
    (cubicalBoundary (toCubeFunctor L) k (q + 1) x) = 0)

/-- **The complex of a functor on the cube** is the official total complex, for the standard signs
of the edges. -/
noncomputable def vertexComplexIso :
    chainComplex (vertexComplex hdd) ≅ totalComplex L isCubeSignAssignment_vertexSign k :=
  HomologicalComplex.Hom.isoOfComponents (fun q => (chainEquiv L k q).toModuleIso) fun i j hij => by
    obtain rfl : j + 1 = i := hij
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    have hd : (totalComplex L isCubeSignAssignment_vertexSign k).d (j + 1) j =
        ModuleCat.ofHom (BurnsideFunctor.boundary L vertexSign k j) := by
      dsimp only [totalComplex]
      exact ChainComplex.of_d _ _ _
    rw [hd]
    exact (boundary_chainEquiv L k j x).trans
      (congrArg (chainEquiv L k j) (Canon.ElementComplex.ofBasis_d j x).symm)

/-- **The cubical complex of a realisation** has the homology of the official total complex. -/
theorem exists_quasiIso_cubicalComplex :
    ∃ f : totalComplex L isCubeSignAssignment_vertexSign k ⟶ chainComplex (cubicalComplex hdd),
      QuasiIso f := by
  have := quasiIso_map_iff.2 (isHomologyIso_fundHom hdd)
  exact ⟨(vertexComplexIso hdd).inv ≫ map (fundHom hdd), inferInstance⟩

/-- **The two complexes can differ.**  If the vertex `1` of the cube of dimension one has an element
and the vertex `0` has none, the total complex starts in degree one, but the element is also a cube
of dimension zero. -/
theorem exists_isEmpty_iso_cubicalComplex :
    ∃ (L : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube 1)) FiniteSet.{0})
      (hdd : ∀ q x, cubicalBoundary (toCubeFunctor L) 0 q
        (cubicalBoundary (toCubeFunctor L) 0 (q + 1) x) = 0),
      IsEmpty (totalComplex L isCubeSignAssignment_vertexSign 0 ≅
        chainComplex (cubicalComplex hdd)) := by
  let L := cubeArrowFunctor (X := ⟨Unit, inferInstance⟩) (Y := ⟨Empty, inferInstance⟩)
    ⟨Empty, inferInstance, Empty.elim, Empty.elim⟩
  have hdd : ∀ q x, cubicalBoundary (toCubeFunctor L) 0 q
      (cubicalBoundary (toCubeFunctor L) 0 (q + 1) x) = 0 := fun q x => by
    have : IsEmpty (CubeIndex (toCubeFunctor L) 0 (q + 1 + 1)) := ⟨fun z => by
      have := length_le z
      have := z.2
      omega⟩
    rw [Subsingleton.elim x 0, map_zero, map_zero]
  refine ⟨L, hdd, ⟨fun e => ?_⟩⟩
  let z : CubeIndex (toCubeFunctor L) 0 0 :=
    CubeIndex.mk (v := fun _ => true) (Chain.empty _) () rfl
  have h0 : ∀ c : (totalComplex L isCubeSignAssignment_vertexSign 0).X 0, c = 0 :=
    fun c => funext fun ⟨⟨v⟩, hv⟩ => by
      obtain rfl : v = fun _ => false := funext fun i => Bool.eq_false_iff.2 <|
        Finset.filter_eq_empty_iff.1
          ((Finset.card_eq_zero (s := Finset.univ.filter fun i => v i = true)).1 hv)
          (Finset.mem_univ i)
      exact Finsupp.ext fun x => (x : Empty).elim
  have h1 := ConcreteCategory.congr_hom (HomologicalComplex.congr_hom e.inv_hom_id 0)
    (Finsupp.single z (1 : ℤ))
  have h2 : (Finsupp.single z 1 : CubeIndex (toCubeFunctor L) 0 0 →₀ ℤ) = 0 :=
    h1.symm.trans ((congrArg (e.hom.f 0) (h0 _)).trans (map_zero (e.hom.f 0).hom))
  exact Finsupp.single_ne_zero.2 one_ne_zero h2

end Published3.Links.TotalComplexes
