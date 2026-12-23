import Canon.Lemmas.InfinityCat.UnitObjects
import Canon.Lemmas.LanglandsSpectral.SL.AlgebraGroundMaps
import Canon.Lemmas.LanglandsSpectral.SL.AlgebrasInSections
import Canon.Lemmas.LanglandsSpectral.SL.FreeObjectMaps

/-!
# Maps out of free algebras over a semifree algebra

The section of the algebras over themselves consists of coCartesian edges.  So if restriction to
the ground ring is fully faithful on this section, it is an equivalence on the maps to the section
out of an algebra pushed forward from the ground ring that has arrows from and to the section
which are invertible below, respectively after restriction.

## Main results

* `LanglandsSpectral.isCoCartesianEdge_map_unitAlgebras`
* `LanglandsSpectral.isHomotopyEquivalence_mapSpaceMap_free`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  DerivedGeometry InfinityCat

noncomputable section

namespace LanglandsSpectral

variable (k : Type u) [CommRing k] [Algebra ℚ k]

/-- The tuples of the algebras over themselves are those of the section of powers. -/
theorem unitAlgebras_comp_algebraTuples :
    NFin.{u + 1} ◁ unitAlgebras k ≫ algebraTuples k =
      (β_ NFin.{u + 1} (DGAlgebra k)).hom ≫ UnitPower.section_ k := by
  rw [algebraTuples, ← MonoidalClosed.uncurry_natural_left, algebraFamilyFunctor, unitAlgebras,
    Subcomplex.lift_ι_assoc, lift_fst, MonoidalClosed.uncurry_curry]

/-- **The section of the algebras over themselves consists of coCartesian edges.** -/
theorem isCoCartesianEdge_map_unitAlgebras {R S : (DGAlgebra k) _⦋0⦌} (w : Edge R S) :
    IsCoCartesianEdge (algebraFamilyProj k) (w.map (unitAlgebras k)).edge := by
  refine (isCoCartesianEdge_algebraFamily_iff _).2 fun l => ?_
  refine cast (congrArg (IsCoCartesianEdge _) ?_)
    (UnitPower.isCoCartesianEdge_section (w.edge, NFin.{u + 1}.σ 0 l))
  exact (congrArg (fun φ => φ.app (op ⦋1⦌) (NFin.{u + 1}.σ 0 l, w.edge))
    (unitAlgebras_comp_algebraTuples k)).symm

/-- **Restriction is an equivalence on the maps from free algebras to the section.** -/
theorem isHomotopyEquivalence_mapSpaceMap_free
    {U : (algebraFamily k : SSet.{u + 1}) ⟶ (groundAlgebras k : SSet.{u + 1})}
    {H : (algebraFamily k : SSet.{u + 1}) ⊗ Δ[1] ⟶ (algebraFamily k : SSet.{u + 1})}
    (h₀ : ι₀ ≫ H = U ≫ (groundAlgebras k).ι) (h₁ : ι₁ ≫ H = 𝟙 _)
    (hH : ∀ B, SSet.IsCartesianEdge (algebraFamilyProj k) (homotopyTrace H B))
    (hG : InfinityCat.IsFullyFaithful (unitAlgebras k ≫ U))
    {b : (groundAlgebras k : SSet.{u + 1}) _⦋0⦌} {B : (algebraFamily k : SSet.{u + 1}) _⦋0⦌}
    {c : Edge ((groundAlgebras k).ι.app _ b) B}
    (hc : IsCoCartesianEdge (algebraFamilyProj k) c.edge) {R Q : (DGAlgebra k) _⦋0⦌}
    (ι : Edge ((unitAlgebras k).app _ R) B)
    (hι : InfinityCat.IsInvertibleEdge (ι.map (algebraFamilyProj k)))
    (η : Edge B ((unitAlgebras k).app _ Q)) (hη : InfinityCat.IsInvertibleEdge (η.map U))
    (y : (DGAlgebra k) _⦋0⦌) :
    InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap U B ((unitAlgebras k).app _ y)) := by
  have := quasicategory_algebraFamily k
  have := quasicategory_groundAlgebras k
  have := innerFibration_algebraFamilyProj k
  have := quasicategory_dgAlgebra k
  let v := algebraVertex (k := k) (groundSemifree k)
  obtain ⟨w⟩ := (isStronglyInitial_groundSemifree k).nonempty_edge R
  have hsv : (algebraFamilyProj k).app _ ((unitAlgebras k).app _ v) = v :=
    congrArg (fun φ => φ.app _ v) (unitAlgebras_comp_proj k)
  exact isHomotopyEquivalence_mapSpaceMap_of_pushforward (unitAlgebras_comp_proj k) hG
    (v := v) (isStronglyInitial_groundSemifree k) hc
    ((congrArg (fun φ => φ.app _ b) (fibre_ι_comp _ _)).trans (SSet.const_app_vertex _ _))
    (isCoCartesianEdge_map_unitAlgebras k w) ι hι η hη
    (fun z => isHomotopyEquivalence_mapSpaceMap_groundAlgebras k h₀ h₁ hH b z)
    (fun z => isHomotopyEquivalence_mapSpaceMap_groundAlgebras k h₀ h₁ hH
      ⟨_, (Subcomplex.mem_ofSimplex_obj_iff _ _).2
        ⟨𝟙 _, by rw [op_id, Functor.map_id_apply]; exact hsv.symm⟩⟩ z) y

end LanglandsSpectral

end
