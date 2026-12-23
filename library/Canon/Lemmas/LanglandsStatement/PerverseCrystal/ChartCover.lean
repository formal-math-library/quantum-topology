import Canon.Lemmas.DerivedGeometry.FlatDescent.HomologyClasses
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedEtale
import Canon.Lemmas.DerivedGeometry.ReducedPoints.NilpotentImages
import Canon.Lemmas.DerivedGeometry.SmoothDescent.DetectedSections
import Canon.Lemmas.DerivedGeometry.SmoothDescent.DiscreteFibrePower
import Canon.Lemmas.DerivedGeometry.SmoothDescent.KoszulTowerSections
import Canon.Lemmas.InfinityCat.CoherentSliceCoproduct
import Canon.Lemmas.InfinityCat.DiscreteTargetEquivalence
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.SpacePoints

/-!
# The identity of affine space as a cover of the de Rham prestack

The algebras under the polynomial algebra `P` map to the dg points of the de Rham prestack of affine
space, the identity going to the identity of affine space.  This map is a left fibration that is
surjective on vertices.  Its fibre powers are the algebras under the polynomials in the coordinates
of `m + 1` points over which the differences of the coordinates are nilpotent.  Those are the
algebras under Koszul algebras which are flat over `P`, so the dg points to which all edges from the
identity of affine space are flat detect sections of left fibrations.

## Main results

* `DerivedGeometry.SpacePoints.exists_cover`: the cover;
* `DerivedGeometry.SpacePoints.hasContractibleSections_fibrePower`: its fibre powers;
* `DerivedGeometry.SpacePoints.detectsSections_flatPoints`: the flat dg points.
-/

universe u

open CategoryTheory Simplicial Opposite SSet CommDGAlgCat InfinityCat CoherentNerve
open SimplicialCategory (sHom homEquiv')

noncomputable section

namespace DerivedGeometry.SpacePoints

open DGExamples (polynomialDesc polynomial_hom_ext)

section Copies

variable {k : Type u} [CommRing k]

variable (k) in
/-- The polynomial algebra, as an object of the simplicial category of semifree algebras. -/
abbrev polynomialObject (n : ℕ) : (semifreeAlgebras k).Obj := polynomialDGAlgebra k n

variable (k) in
/-- The coordinates of one of `m + 1` points, as a morphism of semifree algebras. -/
abbrev copyHom (n m : ℕ) (a : Fin (m + 1)) :
    polynomialObject k n ⟶ polynomialObject k ((m + 1) * n) :=
  homOfMap (polynomialCopy k n m a)

/-- **Families of algebras under the polynomial algebra** with one projection are algebras under the
polynomials in the coordinates of several points. -/
theorem existsUnique_restrictSlice_copyHom {n m : ℕ} (d : SimplexCategoryᵒᵖ)
    (u : Fin (m + 1) → (underSlice (polynomialObject k n)).obj d)
    (hu : ∀ a, (altSlice.forget _).app d (u a) = (altSlice.forget _).app d (u 0)) :
    ∃! z : (underSlice (polynomialObject k ((m + 1) * n))).obj d,
      ∀ a, (restrictSlice (copyHom k n m a)).app d z = u a := by
  have hr (y : (semifreeAlgebras k).Obj) (d : SimplexCategoryᵒᵖ) :
      Subsingleton ((sHom (polynomialObject k 0) y).obj d) :=
    ⟨fun a b => (mapsUnderFormsEquiv _ y.1 d).injective (polynomial_hom_ext fun i => i.elim0)⟩
  have hp (y : (semifreeAlgebras k).Obj) (d : SimplexCategoryᵒᵖ) :
      Function.Bijective fun (x : (sHom (polynomialObject k ((m + 1) * n)) y).obj d) a =>
        sComp (constSimplex (copyHom k n m a) d) x := by
    let e := mapsUnderFormsEquiv (polynomialDGAlgebra k n).1 y.1 d
    have h := (bijective_polynomialCopy_comp k n m _).comp
      (mapsUnderFormsEquiv (polynomialDGAlgebra k ((m + 1) * n)).1 y.1 d).bijective
    refine (Function.Bijective.of_comp_iff' (Equiv.piCongrRight fun _ : Fin (m + 1) => e).bijective
      _).1 (Eq.mpr (congrArg Function.Bijective (funext fun x => funext fun a => ?_)) h)
    exact mapsUnderFormsEquiv_constSimplex_sComp (X := polynomialObject k n)
      (Y := polynomialObject k ((m + 1) * n)) (polynomialCopy k n m a) y d x
  obtain ⟨d⟩ := d
  obtain ⟨e, he, heu⟩ := existsUnique_lift_restrictSlice_coproduct
    (fun _ => homOfMap (X := polynomialObject k 0) (Y := polynomialObject k n)
      (polynomialDesc fun i => i.elim0)) hr (copyHom k n m) hp
    (v := yonedaEquiv.symm ((altSlice.forget _).app _ (u 0)))
    (fun a => yonedaEquiv.symm (u a)) fun a => yonedaEquiv.injective (by
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hu a])
  have key (e : Δ[d.len] ⟶ underSlice (polynomialObject k ((m + 1) * n))) (a : Fin (m + 1)) :
      e ≫ restrictSlice (copyHom k n m a) = yonedaEquiv.symm (u a) ↔
        (restrictSlice (copyHom k n m a)).app _ (yonedaEquiv e) = u a := by
    rw [Equiv.eq_symm_apply, yonedaEquiv_comp]
  refine ⟨yonedaEquiv e, fun a => (key e a).1 (he a), fun z hz => ?_⟩
  refine (yonedaEquiv.symm_apply_eq.1 (heu (yonedaEquiv.symm z) fun a => (key _ a).2 ?_))
  exact (congrArg _ (yonedaEquiv.apply_symm_apply z)).trans (hz a)

end Copies

variable {k : Type u} [Field k] [CharZero k] {n : ℕ}

variable (k n) in
/-- **The cover of the de Rham prestack by the identity of affine space.** -/
theorem exists_cover :
    ∃ φ : underSlice (polynomialObject k n) ⟶
        (Prestack.dgPoints (affineSpacePrestack k n).deRham : SSet.{u + 1}),
      φ ≫ Prestack.dgPoints.algebra _ = altSlice.forget _ ∧
        φ.app _ (sliceVertex (𝟙 (polynomialObject k n))) = affineSpaceChart k n := by
  have : ∀ X Y : (semifreeAlgebras k).Obj, SSet.KanComplex (sHom X Y) :=
    fun X Y => kanComplex_mapsUnderForms Y.1 X.2
  exact (Prestack.leftFibrations_dgPointsAlgebra _).exists_map_of_isStronglyInitial _
    (isStronglyInitial_sliceVertex_id (polynomialObject k n)) (affineSpaceChart k n)
    (forget_sliceVertex _).symm

variable {φ : underSlice (polynomialObject k n) ⟶
    (Prestack.dgPoints (affineSpacePrestack k n).deRham : SSet.{u + 1})}
  (hφ : φ ≫ Prestack.dgPoints.algebra _ = altSlice.forget _)

include hφ in
/-- The cover is a left fibration. -/
theorem leftFibrations_cover : SSet.leftFibrations φ :=
  have := quasicategory_dgAlgebra k
  isDiscreteLeftFibration_algebra.leftFibrations_of_comp hφ (altSlice.leftFibrations_forget _)

variable (hφ₀ : φ.app _ (sliceVertex (𝟙 (polynomialObject k n))) = affineSpaceChart k n)

omit [CharZero k] in
include hφ hφ₀ in
/-- The point of a map is the end of an edge over it. -/
theorem exists_edge_cover {Z : (semifreeAlgebras k).Obj} (g : (polynomialObject k n).1 ⟶ Z.1) :
    ∃ e : Edge (affineSpaceChart k n) (φ.app _ (sliceVertex (homOfMap g))),
      (Prestack.dgPoints.algebra _).app _ e.edge = (algebraEdge g).edge := by
  obtain ⟨e, he⟩ := exists_edge_sliceVertex (homOfMap (X := polynomialObject k n) (Y := Z) g)
  exact ⟨(e.map φ).ofEq hφ₀ rfl,
    (ConcreteCategory.congr_hom (NatTrans.congr_app hφ (op ⦋1⦌)) e.edge).trans he⟩

include hφ hφ₀ in
/-- The cover is surjective on vertices. -/
theorem surjective_cover : Function.Surjective (φ.app (op ⦋0⦌)) := fun y => by
  obtain ⟨S, hS⟩ := exists_algebraVertex_eq ((Prestack.dgPoints.algebra _).app _ y)
  obtain ⟨g, e, he⟩ := exists_edge hS.symm
  obtain ⟨e', he'⟩ := exists_edge_cover hφ hφ₀ g
  exact ⟨_, ((eq_iff e he e' he').2 fun i => by
    rw [sub_self, map_zero]
    exact IsNilpotent.zero).symm⟩

variable (φ) in
/-- The algebras under the polynomials in the coordinates of several points whose points agree. -/
abbrev agreeingPoints (m : SimplexCategory) :
    (underSlice (polynomialObject k ((m.len + 1) * n))).Subcomplex :=
  commonPart φ fun a : Fin (m.len + 1) => restrictSlice (copyHom k n m.len a)

include hφ hφ₀ in
/-- **The points of several maps agree where the differences of the coordinates are nilpotent.** -/
theorem sliceVertex_mem_commonImage_iff {m : SimplexCategory} {Z : (semifreeAlgebras k).Obj}
    (g : polynomialObject k ((m.len + 1) * n) ⟶ Z) :
    sliceVertex g ∈ commonImage φ (fun a => restrictSlice (copyHom k n m.len a)) ↔
      ∀ f ∈ List.ofFn (coordinateDifference k n m.len), IsNilpotent
        (ReducedPoints.mapsClass (S := Z.1) (homEquiv' _ Z g) (𝟙 _) f) := by
  obtain ⟨γ, rfl⟩ : ∃ γ, homOfMap γ = g := ⟨_, homOfMap_underlyingAlgMap g⟩
  have h (a : Fin (m.len + 1)) : (restrictSlice (copyHom k n m.len a)).app _
      (sliceVertex (homOfMap γ)) = sliceVertex (homOfMap (polynomialCopy k n m.len a ≫ γ)) :=
    (restrictSlice_sliceVertex _ _).trans (congrArg sliceVertex (homOfMap_comp _ _).symm)
  choose e he using fun a => exists_edge_cover hφ hφ₀ (polynomialCopy k n m.len a ≫ γ)
  have key (a : Fin (m.len + 1)) := eq_iff (e 0) (he 0) (e a) (he a)
  have hd (s : Fin (m.len * n)) :=
    isNilpotent_mapsClass_homOfMap_iff γ (coordinateDifference k n m.len s)
  rw [List.forall_mem_ofFn_iff, forall_congr' hd]
  change (∀ a, φ.app _ ((restrictSlice (copyHom k n m.len a)).app _ (sliceVertex (homOfMap γ))) =
    φ.app _ ((restrictSlice (copyHom k n m.len 0)).app _ (sliceVertex (homOfMap γ)))) ↔ _
  simp only [h]
  refine ⟨fun H s => ?_, fun H a => ?_⟩
  · refine (congrArg (fun z => IsNilpotent (CommDGAlgCat.toZeroHomology _ z)) ?_).mp
      ((key (finProdFinEquiv.symm s).1.succ).1 (H _).symm (finProdFinEquiv.symm s).2)
    exact (map_sub (zeroCyclesMap γ) _ _).symm
  · cases a using Fin.cases with
    | zero => rfl
    | succ a =>
      refine ((key a.succ).2 fun i => ?_).symm
      have := H (finProdFinEquiv (a, i))
      rw [coordinateDifference, Equiv.symm_apply_apply, map_sub] at this
      exact this

omit [CharZero k] in
include hφ in
/-- **Sections over the fibre powers of the cover.** -/
theorem hasContractibleSections_fibrePower {m : SimplexCategory}
    {W : Over (Prestack.dgPoints (affineSpacePrestack k n).deRham : SSet.{u + 1})}
    (hW : SSet.leftFibrations W.hom)
    (h : HasContractibleSections W
      ((agreeingPoints φ m).ι ≫ restrictSlice (copyHom k n m.len 0) ≫ φ)) :
    HasContractibleSections W (fibrePowerObj.image φ m) := by
  refine hasContractibleSections_of_commonImage isDiscreteLeftFibration_algebra
    (fun a => ?_) (fun d u hu => existsUnique_restrictSlice_copyHom d u fun a => ?_) hW h
  · exact (congrArg (_ ≫ ·) hφ).trans ((restrictSlice_forget _).trans
      ((congrArg (_ ≫ ·) hφ).trans (restrictSlice_forget _)).symm)
  · rw [← hφ]
    exact hu a

omit [CharZero k] in
/-- Edges out of the identity of affine space are maps from the polynomial algebra. -/
theorem exists_map_of_edge
    {y : (Prestack.dgPoints (affineSpacePrestack k n).deRham : SSet.{u + 1}) _⦋0⦌}
    (e : Edge (affineSpaceChart k n) y) :
    ∃ (S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (g : (polynomialDGAlgebra k n).1 ⟶ S.1),
      (Prestack.dgPoints.algebra _).app _ e.edge = (algebraEdge g).edge := by
  obtain ⟨S, hS⟩ := exists_algebraVertex_eq ((Prestack.dgPoints.algebra _).app _ y)
  obtain ⟨g, hg⟩ := exists_algebraEdge_eq ((e.map (Prestack.dgPoints.algebra _)).ofEq
    (rfl : _ = algebraVertex (polynomialDGAlgebra k n)) hS.symm)
  exact ⟨S, g, hg.symm⟩

variable (k n) in
/-- The dg points to which all edges from the identity of affine space are flat. -/
def flatPoints : Set ((Prestack.dgPoints (affineSpacePrestack k n).deRham : SSet.{u + 1}) _⦋0⦌) :=
  {y | ∀ e : Edge (affineSpaceChart k n) y,
    animatedAlgebras.IsFlat ((toAnimated k).app _ ((Prestack.dgPoints.algebra _).app _ e.edge))}

/-- Flat dg points, by maps from the polynomial algebra. -/
theorem mem_flatPoints
    {y : (Prestack.dgPoints (affineSpacePrestack k n).deRham : SSet.{u + 1}) _⦋0⦌}
    (h : ∀ (S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (g : (polynomialDGAlgebra k n).1 ⟶ S.1)
      (e : Edge (affineSpaceChart k n) y),
      (Prestack.dgPoints.algebra _).app _ e.edge = (algebraEdge g).edge → IsFlatMap g) :
    y ∈ flatPoints k n := fun e => by
  obtain ⟨S, g, hg⟩ := exists_map_of_edge e
  rw [hg, isFlat_toAnimated_iff]
  exact (simplexMap_algebraEdge g).symm ▸ h S g e hg

/-- **The flat dg points detect sections.** -/
theorem detectsSections_flatPoints : DetectsSections (flatPoints k n) := by
  intro W hW h
  have := quasicategory_dgAlgebra k
  have := (Prestack.leftFibrations_dgPointsAlgebra (affineSpacePrestack k n).deRham).innerFibration
  have := SSet.quasicategory_of_innerFibration
    (Prestack.dgPoints.algebra (affineSpacePrestack k n).deRham)
  obtain ⟨φ, hφ, hφ₀⟩ := exists_cover k n
  refine hasContractibleSections_of_fibrePower hW (leftFibrations_cover hφ)
    (surjective_cover hφ hφ₀) fun m => hasContractibleSections_fibrePower hφ hW
      (hasContractibleSections_nilpotentSlice (sliceVertex_mem_commonImage_iff hφ hφ₀) hW _
        fun N t ht => h _ (mem_flatPoints fun S g' e' he' => ?_))
  let l := List.ofFn (coordinateDifference k n m.len)
  let Z := (koszulPowers (polynomialObject k ((m.len + 1) * n)) l).obj (op N)
  let g : (polynomialDGAlgebra k n).1 ⟶ Z.1 :=
    polynomialCopy k n m.len 0 ≫ (koszulStage l).base.app (op N)
  have hv : (restrictSlice (copyHom k n m.len 0)).app _ t.1 = sliceVertex (homOfMap g) :=
    (congrArg _ ht).trans ((restrictSlice_sliceVertex _ _).trans
      (congrArg sliceVertex (homOfMap_comp _ _).symm))
  obtain ⟨e, he⟩ := exists_edge_cover hφ hφ₀ g
  let e₀ := e.ofEq rfl (congrArg _ hv).symm
  obtain rfl : Z = S :=
    congrArg algebraOf ((algebra_of_edge e₀ he).symm.trans (algebra_of_edge e' he'))
  exact isFlatMap_of_coordinates ((eq_iff e₀ he e' he').1 rfl)

variable (k n) in
/-- The identity of affine space is a flat dg point. -/
theorem affineSpaceChart_mem_flatPoints : affineSpaceChart k n ∈ flatPoints k n := by
  refine mem_flatPoints fun S g e he => ?_
  obtain rfl : polynomialDGAlgebra k n = S := congrArg algebraOf (algebra_of_edge e he)
  have hP : ∀ q ≠ 0, Subsingleton ((polynomialDGAlgebra k n).1.homologyModule q) :=
    fun _ h => subsingleton_homologyModule_ofAlgebra k _ h
  have := isReduced_zeroHomology_polynomialDGAlgebra k n
  have h : (zeroHomologyMap g).toRingHom = RingHom.id _ := RingHom.ext fun a => by
    have h := isNilpotent_zeroHomologyMap_sub (f := g) (g := 𝟙 _) (fun i =>
      LinePoints.pointAt_eq_iff.1 ((coordinatePoints_chart i).symm.trans
        (coordinatePoints_of_edge e he i))) a
    rw [zeroHomologyMap_id] at h
    exact sub_eq_zero.1 h.eq_zero
  exact isFlatMap_of_flat (h ▸ RingHom.Flat.id _) hP hP

end DerivedGeometry.SpacePoints
