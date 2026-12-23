import Canon.Lemmas.DerivedGeometry.DGModule.DiscreteColimits
import Canon.Lemmas.DerivedGeometry.DGModule.TensorPolynomial
import Canon.Lemmas.DerivedGeometry.DGModule.UnitScalars
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.InfinityCat.Straightening.AssociatedUnique
import Canon.Lemmas.FurtherNotions.DModFamily.SectionValues

/-!
# A map of families of modules that is no equivalence

A family of modules over the algebra of an initial point extends to all points of a diagram of dg
algebras, with base change along its maps.  Over all dg algebras the zero endomorphism of the ground
ring extends to a map of such families, which is no equivalence.

## Main results

* `FurtherNotions.DModFamily.exists_family_of_initial`
* `FurtherNotions.DModFamily.exists_arrow_of_families`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
  DerivedGeometry DGModule

noncomputable section

namespace FurtherNotions.DModFamily

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The zero endomorphism of an algebra, as a module over itself, is no equivalence unless the
algebra is acyclic in degree zero. -/
theorem not_isInvertibleEdge_zero (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
    [Nontrivial R.1.zeroHomology] :
    ¬ IsInvertibleEdge (chainMapEdge (R := R) (P := SemifreeModule.unit R.1.obj)
      (Q := SemifreeModule.unit R.1.obj) 0) := fun h => by
  have := quasicategory_moduleCategory (R := R)
  obtain ⟨y, hy, -⟩ := (isInvertibleEdge_iff_isIso_class _).1 h
  obtain ⟨y, rfl⟩ := hoClass_bijective.2 y
  have h₀ := (hoClass_homComp y (homClass 0)).trans (hy.trans hoClass_homId.symm)
  have h₁ : homId (SemifreeModule.unit R.1.obj).toDGModule = 0 :=
    (hoClass_bijective.1 h₀).symm.trans (map_zero _)
  refine zero_ne_one (bijective_scalarEnd_unitObject (R := R).1 ?_)
  refine (scalarEnd_moduleObject 0).trans (Eq.trans ?_ (scalarEnd_moduleObject 1).symm)
  rw [h₁, smul_zero, smul_zero]

/-- A family of modules over the algebra of an initial point extends to all points, with base
change along the maps of points. -/
theorem exists_family_of_initial {P L : SSet.{u + 1}} (f : P ⟶ DGAlgebra k) {z : P _⦋0⦌}
    (hz : IsStronglyInitial z) (a : L ⟶ moduleFamily k)
    (ha : a ≫ moduleFamilyToAlgebra k = SSet.const (f.app _ z)) :
    ∃ E : P ⊗ L ⟶ moduleFamily k,
      E ≫ moduleFamilyProj k = lift (fst _ _ ≫ f) (snd _ _ ≫ a ≫ moduleFamilyToNFin k) ∧
        (∀ (e : P _⦋1⦌) (y : L _⦋0⦌),
          IsCoCartesianEdge (moduleFamilyProj k) (E.app _ (e, L.σ 0 y))) ∧
        lift (SSet.const z) (𝟙 L) ≫ E = a := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hg : lift (SSet.const z) (𝟙 NFin.{u + 1}) ≫ f ▷ NFin.{u + 1} =
      lift (SSet.const (f.app _ z)) (𝟙 _) := by
    rw [lift_whiskerRight, SSet.const_comp]
  obtain ⟨ev, hev, hev', h⟩ := hq.1.exists_evaluation_trivialFibration_of_isStronglyInitial hz
    (hg ▸ Prestack.isPullback_mod (f.app _ z))
  obtain ⟨s, hs⟩ := exists_section_of_trivialFibrations h
  let a' : L ⟶ (Mod (f.app _ z) : SSet.{u + 1}) := Subcomplex.lift a (range_le_fibre _ _ a ha)
  let b := a' ≫ s
  have ha' : a' ≫ (Mod (f.app _ z)).ι = a := Subcomplex.lift_ι _ _
  have hb : b ≫ ev = a' := by rw [Category.assoc, hs, Category.comp_id]
  refine ⟨MonoidalClosed.uncurry (b ≫ (coCartesianSections _ _).ι ≫ fst _ _), ?_,
    fun e y => isCoCartesianEdge_uncurry_coCartesianSections b e y, ?_⟩
  · rw [uncurry_coCartesianSections_comp, ← hev, ← Category.assoc b, hb, modProj,
      reassoc_of% ha']
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp
  · have h' : lift (SSet.const z) (𝟙 L) ≫
        MonoidalClosed.uncurry (b ≫ (coCartesianSections (moduleFamilyProj k)
          (f ▷ NFin.{u + 1})).ι ≫ fst _ _) =
        b ≫ lift (SSet.const z) (𝟙 _) ≫
          MonoidalClosed.uncurry ((coCartesianSections (moduleFamilyProj k)
            (f ▷ NFin.{u + 1})).ι ≫ fst _ _) := by
      rw [MonoidalClosed.uncurry_natural_left, lift_whiskerLeft_assoc, ← Category.assoc b,
        comp_lift, SSet.comp_const, Category.comp_id, Category.id_comp]
    rw [h', ← hev', ← Category.assoc, hb, ha']

/-- There is a map of families of modules over all dg algebras, respecting base change, that is no
equivalence at the ground ring. -/
theorem exists_arrow_of_families [Nontrivial k] :
    ∃ E : DGAlgebra k ⊗ Δ[1] ⟶ moduleFamily k,
      E ≫ moduleFamilyToAlgebra k = fst _ _ ∧
        E ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1) ∧
        (∀ (e : (DGAlgebra k) _⦋1⦌) (i : (Δ[1] : SSet.{u + 1}) _⦋0⦌),
          IsCoCartesianEdge (moduleFamilyProj k) (E.app _ (e, Δ[1].σ 0 i))) ∧
        ¬ IsCoCartesianEdge (moduleFamilyProj k)
          (E.app _ ((DGAlgebra k).σ 0 (algebraVertex (groundSemifree k)), yonedaEquiv (𝟙 _))) := by
  let R := groundSemifree k
  have : Nontrivial R.1.zeroHomology :=
    (bijective_algebraMap_zeroHomology_scalars (k := k)).1.nontrivial
  let ε := chainMapEdge (R := R) (P := SemifreeModule.unit R.1.obj)
    (Q := SemifreeModule.unit R.1.obj) 0
  have h₁ : moduleCategoryIncl R ≫ moduleFamilyToAlgebra k = SSet.const (algebraVertex R) :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (fibre_ι_comp (moduleFamilyToAlgebra k) _)).trans (SSet.comp_const _ _))
  have h₂ : moduleCategoryIncl R ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1) :=
    (Category.assoc _ _ _).trans (fibre_ι_comp (modProj (algebraVertex R)) _)
  obtain ⟨E, hE, hE', hE''⟩ := exists_family_of_initial (𝟙 (DGAlgebra k))
    (isStronglyInitial_groundSemifree k) (yonedaEquiv.symm ε.edge ≫ moduleCategoryIncl R)
    (by rw [Category.assoc, h₁, SSet.comp_const]; rfl)
  refine ⟨E, ?_, ?_, hE', fun h => not_isInvertibleEdge_zero R ?_⟩
  · simpa [moduleFamilyProj] using hE =≫ fst _ _
  · have h := hE =≫ snd _ _
    rw [moduleFamilyProj, Category.assoc, lift_snd, lift_snd, Category.assoc, h₂, SSet.comp_const,
      SSet.comp_const] at h
    exact h
  · have e : E.app _ ((DGAlgebra k).σ 0 (algebraVertex R), yonedaEquiv (𝟙 _)) =
        ((ε.edge.1 : (Mod (algebraVertex R) : SSet.{u + 1}) _⦋1⦌) : (moduleFamily k) _⦋1⦌) := by
      have h' := congrArg SSet.yonedaEquiv hE''
      rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply] at h'
      exact (congrArg (E.app _) (Prod.ext
        (const_app_one _ (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1})))).symm rfl)).trans h'
    rw [e] at h
    have hq := (isCoCartesianFamily_moduleFamilyProj k).1
    have sq := Prestack.isPullback_mod (algebraVertex R)
    exact isInvertibleEdge_of_edge_eq (f := Edge.mk' ε.edge) rfl
      (Straightening.isInvertibleEdge_fibre (hq.of_isPullback sq) _
        (IsCoCartesianEdge.of_isPullback sq h))

end FurtherNotions.DModFamily

end
