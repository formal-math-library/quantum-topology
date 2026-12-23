import Canon.Lemmas.DerivedGeometry.RanContractible.PullbackRestriction
import Canon.Lemmas.DerivedGeometry.SmoothDescent.Bridge
import Canon.Lemmas.LanglandsSpectral.SL.AlgebraFamilyFibration
import Canon.Lemmas.LanglandsSpectral.SL.ColourCouniversal
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.PullbackColours
import Canon.Lemmas.LanglandsSpectral.SL.StructureArrowsChange
import Canon.Lemmas.LanglandsSpectral.SL.StructureArrowsClasses
import Canon.Lemmas.LanglandsSpectral.SL.UnitAlgebrasForget

/-!
# The underlying sheaf of the pushforward of the algebra of functions

Let `r : Z ⟶ P` be a map of prestacks and `B` a family of algebras over the dg points of `P` with
a structure map of `r` whose composites at initial points of the commas are Cartesian.  The
underlying module of a Cartesian arrow of algebras is Cartesian, so the underlying sheaf of `B`
has a couniversal arrow from its pullback to the structure sheaf: it is the pushforward of the
structure sheaf (Lurie, *Higher algebra*, Corollary 4.2.3.3).

## Main results

* `LanglandsSpectral.exists_unitSheaf`: the structure sheaf is the unit.
* `LanglandsSpectral.nonempty_iso_pushforward_unit`: the statement.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
open DerivedGeometry DerivedGeometry.Prestack InfinityCat InfinityCat.Operators
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.sectionsAt

noncomputable section

namespace LanglandsSpectral

section Algebras

variable (k : Type u) [CommRing k]

/-- The underlying module lies over the algebra of scalars. -/
theorem algebraFamilyForget_comp :
    algebraFamilyForget k ≫ moduleFamilyProj k =
      algebraFamilyProj k ≫ lift (𝟙 (DGAlgebra k)) (SSet.const (NFin.pt.{u + 1} 1)) := by
  have h : (algebraFamily k).ι ≫ fst _ _ ≫ (ihom NFin.{u + 1}).map (moduleFamilyProj k) =
      algebraFamilyProj k ≫ constantBase k :=
    (Category.assoc _ _ _).symm.trans (algebraFamilyFunctor_comp k)
  have key : constantBase k ≫ evalVertex _ (NFin.pt.{u + 1} 1) =
      lift (𝟙 (DGAlgebra k)) (SSet.const (NFin.pt.{u + 1} 1)) := by
    rw [evalVertex, comp_lift_assoc, comp_const, Category.comp_id]
    have h' : lift (SSet.const (NFin.pt.{u + 1} 1)) (constantBase k) =
        lift (SSet.const (NFin.pt.{u + 1} 1)) (𝟙 (DGAlgebra k)) ≫
          NFin.{u + 1} ◁ constantBase k := by
      rw [lift_whiskerLeft, Category.id_comp]
    rw [h', Category.assoc, MonoidalClosed.whiskerLeft_curry_ihom_ev_app, lift_braiding_hom]
  rw [algebraFamilyForget, Category.assoc, Category.assoc, ← map_evalVertex, reassoc_of% h, key,
    Category.assoc]

end Algebras

variable {k : Type u} [Field k] [CharZero k]

omit [CharZero k] in
/-- The map of the dg points to the algebras and the pointed set with one point. -/
theorem sectionsAtBase_eq (Y : Prestack k) :
    sectionsAt.base (dgPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt 1) =
      dgPoints.algebra Y ≫ lift (𝟙 _) (SSet.const (NFin.pt.{u + 1} 1)) := by
  rw [sectionsAt.base, lift_whiskerRight, comp_lift, comp_const, Category.id_comp,
    Category.comp_id]

/-- **The structure sheaf is the unit.** -/
theorem exists_unitSheaf (Y : Prestack k) :
    ∃ N : (QCoh Y : SSet.{u + 1}) _⦋0⦌,
      value (moduleFamilyProj k) (dgPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt 1) N =
          sectionsAt.base (dgPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt 1) ≫ UnitPower.section_ k ∧
        Nonempty (colourAt (sheafTensor Y) N ≅ 𝟙_ (sheafColours Y)) := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFibration_moduleFamilyProj k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  obtain ⟨σ, hσ, hσN⟩ := exists_hom_coCartesianSections (q := moduleFamilyProj k)
    (g := dgPoints.algebra Y ▷ NFin.{u + 1})
    (dgPoints.algebra Y ▷ NFin.{u + 1} ≫ UnitPower.section_ k) (𝟙 NFin.{u + 1})
    (by rw [Category.assoc, UnitPower.section_comp_proj, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, Category.comp_id])
    (fun e y => UnitPower.isCoCartesianEdge_section _)
  rw [uncurry_eq_familiesMap] at hσ
  have hpt : (qcohProj Y).app _ (σ.app _ (NFin.pt.{u + 1} 1)) = NFin.pt.{u + 1} 1 :=
    congrArg (fun φ : NFin.{u + 1} ⟶ NFin.{u + 1} => φ.app _ (NFin.pt.{u + 1} 1)) hσN
  let N : (QCoh Y : SSet.{u + 1}) _⦋0⦌ :=
    ⟨σ.app _ (NFin.pt.{u + 1} 1), (vertex_mem_fibre_iff _ _ _).2 hpt⟩
  refine ⟨N, ?_, ?_⟩
  · simp only [sectionsAt.value, sectionsAt.family, lift_whiskerLeft_assoc]
    change lift (𝟙 _) (SSet.const (σ.app _ (NFin.pt.{u + 1} 1))) ≫
      familiesMap (moduleFamilyProj k) _ = _
    rw [← const_comp, ← lift_whiskerLeft_assoc, hσ, sectionsAt.base, Category.assoc]
  · let e : Edge (σ.app _ (NFin.pt.{u + 1} 0)) N.1 :=
      Edge.mk (σ.app _ (NFin.fold.{u + 1} 0).edge) ((NFin.fold.{u + 1} 0).map σ).src_eq
        ((NFin.fold.{u + 1} 0).map σ).tgt_eq
    refine nonempty_iso_tensorUnit_of_coCartesian (C := sheafTensor Y) e ?_ ?_
    · exact congrArg (fun φ : NFin.{u + 1} ⟶ NFin.{u + 1} => φ.app _ (NFin.fold 0).edge) hσN
    · refine hq.isCoCartesianEdge_familiesProj _ fun y => ?_
      have h := congrArg (fun φ : _ ⟶ moduleFamily k =>
        φ.app _ ((dgPoints Y : SSet.{u + 1}).σ 0 y, (NFin.fold.{u + 1} 0).edge)) hσ
      exact h.symm ▸ UnitPower.isCoCartesianEdge_section _

/-- **The underlying sheaf of the pushforward of the algebra of functions is the pushforward of
the structure sheaf.** -/
theorem nonempty_iso_pushforward_unit {P Z : Prestack k} (r : Z ⟶ P)
    {B : (dgPoints P : SSet.{u + 1}) ⟶ (algebraFamily k : SSet.{u + 1})}
    (hB : B ≫ algebraFamilyProj k = dgPoints.algebra P)
    (mB : (dgPoints Z : SSet.{u + 1}) ⟶
      sectionArrows (algebraFamilyProj k) B (dgPoints.algebra P ≫ unitAlgebras k))
    (hmB : mB ≫ sectionArrows.proj (algebraFamilyProj k) B
      (dgPoints.algebra P ≫ unitAlgebras k) = dgPointsMap r)
    (hy : ∀ y, ∃ u : (Δ[0] : SSet.{u + 1}) ⟶ underObjects (dgPointsMap r) y,
      IsStronglyInitial (SSet.yonedaEquiv u) ∧
        StructureArrows.HasCartesianComposites (u ≫ StructureArrows.structureUnder mB hmB y))
    (hcart : ∀ e, SSet.IsCartesianEdge (algebraFamilyProj k) e →
      SSet.IsCartesianEdge (moduleFamilyProj k) ((algebraFamilyForget k).app _ e))
    {R : sheafColours Z ⥤ sheafColours P} (adj : colourPullback r ⊣ R)
    (M : (QCoh P : SSet.{u + 1}) _⦋0⦌)
    (hM : value (moduleFamilyProj k) (dgPoints.algebra P ▷ NFin.{u + 1}) (NFin.pt 1) M =
      B ≫ algebraFamilyForget k) :
    Nonempty (colourAt (sheafTensor P) M ≅ R.obj (𝟙_ (sheafColours Z))) := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFibration_moduleFamilyProj k
  have := hq.1
  have := innerFibration_algebraFamilyProj k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) := quasicategory_tensorObj _ _
  have := quasicategory_dgPoints P
  have : Quasicategory (sectionsAt (moduleFamilyProj k) (dgPoints.algebra P ▷ NFin.{u + 1})
      (NFin.pt 1) : SSet.{u + 1}) := (underlyingQCat (sheafTensor P)).property
  have : Quasicategory (sectionsAt (moduleFamilyProj k) (dgPoints.algebra Z ▷ NFin.{u + 1})
      (NFin.pt 1) : SSet.{u + 1}) := (underlyingQCat (sheafTensor Z)).property
  obtain ⟨N, hN, ⟨iN⟩⟩ := exists_unitSheaf Z
  obtain ⟨mC, hmC, -, hu⟩ := StructureArrows.exists_change (p' := moduleFamilyProj k)
    (s' := UnitPower.section_ k) (φ := algebraFamilyForget k)
    (ψ := lift (𝟙 (DGAlgebra k)) (SSet.const (NFin.pt.{u + 1} 1)))
    (algebraFamilyForget_comp k) (unitAlgebras_comp_forget k) hB hM.symm
    (sectionsAtBase_eq P).symm hcart mB hmB
  have hF : (dgPoints Z : SSet.{u + 1}) ◁ underlyingPullback r ≫
      family (moduleFamilyProj k) (dgPoints.algebra Z ▷ NFin.{u + 1}) (NFin.pt 1) =
        dgPointsMap r ▷ _ ≫
          family (moduleFamilyProj k) (dgPoints.algebra P ▷ NFin.{u + 1}) (NFin.pt 1) :=
    RanContractible.whiskerLeft_underlyingPullback_family r
  have hNv : dgPointsMap r ≫ sectionsAt.base (dgPoints.algebra P ▷ NFin.{u + 1}) (NFin.pt 1) ≫
      UnitPower.section_ k =
        value (moduleFamilyProj k) (dgPoints.algebra Z ▷ NFin.{u + 1}) (NFin.pt 1) N := by
    rw [hN, sectionsAtBase_eq, sectionsAtBase_eq, ← Category.assoc, ← Category.assoc,
      dgPointsMap_algebra]
  obtain ⟨ε, hε⟩ : ∃ ε : Edge ((underlyingPullback r).app _ M) N,
      cylinder ε = (β_ (dgPoints Z : SSet.{u + 1}) Δ[1]).hom ≫ sectionArrows.arrow mC := by
    obtain ⟨m, hm, hma⟩ := sectionArrows.exists_lift (q := moduleFamilyProj k)
      (a := value (moduleFamilyProj k) (dgPoints.algebra Z ▷ NFin.{u + 1}) (NFin.pt 1)
        ((underlyingPullback r).app _ M))
      (b := value (moduleFamilyProj k) (dgPoints.algebra Z ▷ NFin.{u + 1}) (NFin.pt 1) N)
      (𝟙 _) (sectionArrows.arrow mC)
      (by
        rw [sectionArrows.endIncl_zero_arrow, reassoc_of% hmC, Category.id_comp]
        exact (value_app hF M).symm)
      (by
        rw [sectionArrows.endIncl_one_arrow, reassoc_of% hmC, Category.id_comp]
        exact hNv)
      (by
        rw [sectionArrows.arrow_comp_proj, reassoc_of% hmC, Category.id_comp]
        exact congrArg (snd _ _ ≫ ·) ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ moduleFamilyProj k) (value_app hF M).symm)))
    obtain ⟨e, he⟩ := sectionsAt.exists_edge m hm
    refine ⟨e, ?_⟩
    rw [← hma, he.2, SymmetricCategory.symmetry_assoc]
  have hbij := fun a => StructureArrows.bijective_map_comp hq (UnitPower.section_comp_proj k)
    hF a M ε hNv mC hmC hε fun y => ?_
  · obtain ⟨i⟩ := nonempty_iso_rightAdjoint_obj (isSymmetricMonoidalFunctor_pullback r) adj
      (b := Truncated.HomotopyCategory.mk M) (N := Truncated.HomotopyCategory.mk N)
      (Truncated.HomotopyCategory.homMk ε.toTruncated) fun a => by
        obtain ⟨a, rfl⟩ := Truncated.HomotopyCategory.mk_surjective a
        exact hbij a
    exact ⟨i ≪≫ R.mapIso iN⟩
  · obtain ⟨u, hu₁, hu₂⟩ := hy y
    exact ⟨u, hu₁, hu y u hu₂⟩

end LanglandsSpectral

end
