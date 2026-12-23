import Canon.Bridge.Proofs.DerivedGeometry.CoherentStable
import Canon.Lemmas.LanglandsTheory.Kashiwara.Proofs.FibreValue
import Canon.Lemmas.LanglandsTheory.Kashiwara.Proofs.Locus
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.FieldBound

/-!
# The triangle of a cut-out locus

Let `S` and `O` be cut out in `W`.  A sheaf `M` on a prestack over `W_dR` sits in a distinguished
triangle `N ⟶ M ⟶ C` in which `N` is acyclic at the dg points over `O`, `C` is acyclic at those
over `S`, and the homology of `N`, resp. `C`, vanishes where that of `M` does at the points over
`S`, resp. `O`.  This is the step of a dévissage along a stratification.

## Main results

* `DerivedGeometry.Prestack.homologyVanishes_of_mem_zeroSections`: zero values have no homology;
* `LanglandsTheory.Kashiwara.CutOut.exists_triangle`: the triangle.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial Opposite
  MonoidalCategory CartesianMonoidalCategory SSet DerivedGeometry InfinityCat InfinityFoundations

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k}

/-- The value of a sheaf with zero values over a set has no homology at the points in it. -/
theorem homologyVanishes_of_mem_zeroSections {O : Set (Y.points _⦋0⦌)}
    {F : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (hF : (sectionsIso (isCoCartesianFibration_moduleFamilyProj k) Y).inv.app _ F ∈ zeroSections O)
    {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (hy : y ∈ dgPointsIn O) (n : ℤ) :
    ∀ a, ((valueTuple Y F y).obj a).toDGModule.HomologyVanishes n := by
  obtain ⟨s, w, hw, hwz⟩ := hF y hy
  let z := (moduleFibreIso ((dgPoints.algebra Y).app _ y)).inv.app _
    ((underlyingEvaluation Y y).app _ F)
  have hzz : w.1 = z.1 := hwz.trans (moduleFibreIso_inv_underlyingEvaluation F y).symm
  obtain rfl : s = (dgPoints.algebra Y).app _ y :=
    ((vertex_mem_fibre_iff _ _ _).1 w.2).symm.trans
      ((congrArg _ hzz).trans ((vertex_mem_fibre_iff _ _ _).1 z.2))
  obtain rfl : w = z := Subtype.ext hzz
  have h := isZeroVertex_app_iso (moduleFibreIso ((dgPoints.algebra Y).app _ y)) hw
  rw [Iso.inv_hom_id_app_apply] at h
  exact fun a => (homologyVanishes_and_isCoherent_of_isZeroVertex h).1 a n

variable {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  (hy : (dgPoints.algebra Y).app _ y = algebraVertex R)

include hy in
/-- Homology of the tuple of a value is that of its module. -/
theorem forall_homologyVanishes_iff_pointValue (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌) (n : ℤ) :
    (∀ a, ((valueTuple Y F y).obj a).toDGModule.HomologyVanishes n) ↔
      (moduleOf R ((pointValue hy).app _ F)).toDGModule.HomologyVanishes n := by
  rw [valueTuple_eq_pointValue hy F]
  exact ⟨fun h => h 0, fun h _ => h⟩

include hy in
/-- Isomorphic values have no homology in the same degrees. -/
theorem forall_homologyVanishes_iff_of_iso {M N : SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1})}
    (e : (SSet.hoFunctor.map (pointValue hy)).toFunctor.obj M ≅
      (SSet.hoFunctor.map (pointValue hy)).toFunctor.obj N) (n : ℤ) :
    (∀ a, ((valueTuple Y M.as.as y).obj a).toDGModule.HomologyVanishes n) ↔
      ∀ a, ((valueTuple Y N.as.as y).obj a).toDGModule.HomologyVanishes n :=
  (forall_homologyVanishes_iff_pointValue hy _ n).trans (Iff.trans
    ⟨homologyVanishes_moduleOf_of_iso e, homologyVanishes_moduleOf_of_iso e.symm⟩
    (forall_homologyVanishes_iff_pointValue hy _ n).symm)

variable [HasShift (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1})) ℤ]
  (φ : SuspensionIso (QCoh Y : SSet.{u + 1})
    (shiftFunctor (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1})) (1 : ℤ)))
  [HasZeroObject (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1}))]
  [Preadditive (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1}))]
  [∀ n : ℤ, (shiftFunctor (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1})) n).Additive]
  [Pretriangulated (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1}))]
  (hdist : ∀ T : Triangle (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1})),
    T ∈ distTriang (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1})) ↔ IsCofiberTriangle φ T)
  {T : Triangle (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1}))} (hT : T ∈ distTriang _)

include hy φ hdist hT in
/-- A point at which the first morphism of a triangle is invertible kills the third object; one
that kills the first object makes the second morphism invertible. -/
theorem pointValue_triangle :
    (IsIso ((SSet.hoFunctor.map (pointValue hy)).toFunctor.map T.mor₁) →
        IsZero ((SSet.hoFunctor.map (pointValue hy)).toFunctor.obj T.obj₃)) ∧
      (IsZero ((SSet.hoFunctor.map (pointValue hy)).toFunctor.obj T.obj₁) →
        IsIso ((SSet.hoFunctor.map (pointValue hy)).toFunctor.map T.mor₂)) := by
  have hC := isStableCategory_qcoh Y
  have := hC.quasicategory
  have := quasicategory_moduleCategory R
  have hS := isStableCategory_moduleCategory R
  let := hoPreadditive hS
  let := suspensionHasShift hS
  have := hasZeroObject_hoFunctor hS.exists_zero
  have := fun n => additive_shiftFunctor_hoFunctor hS n
  let ψ := suspensionShiftIso hS
  let := cofiberPretriangulated hS ψ
  obtain ⟨_, _⟩ := exists_isTriangulated_of_preservesSmallColimits
    (preservesSmallColimits_pointValue hy) hS.exists_zero φ ψ hC.exists_zero
    (hasColimitsOfShape_of_isCocomplete (isCocomplete_qcoh Y) fun _ => inferInstance) hdist
    (fun _ => Iff.rfl)
  have hT' := (SSet.hoFunctor.map (pointValue hy)).toFunctor.map_distinguished T hT
  exact ⟨fun h => Triangle.isZero₃_of_isIso₁ _ hT' h,
    fun h => (Triangle.isZero₁_iff_isIso₂ _ hT').1 h⟩

end DerivedGeometry.Prestack

namespace LanglandsTheory.Kashiwara

open DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {W : ClassicalPrestack k} {S O : Set W.obj}
  {U : Prestack k} (t : U ⟶ ClassicalPrestack.deRham W)

/-- **The part of a sheaf supported on a cut-out locus**: a sheaf with zero values over `O` that
maps to `M` invertibly at the points over `S`. -/
theorem CutOut.exists_supportedPart (h : CutOut W S O)
    (M : SSet.hoFunctor.obj (QCoh U : SSet.{u + 1})) :
    ∃ (N : SSet.hoFunctor.obj (QCoh U : SSet.{u + 1})) (f : N ⟶ M),
      ZeroValuesOn (isCoCartesianFibration_moduleFamilyProj k) (deRhamSet W O) t N ∧
      IsIso ((sheafPullback (subprestackMap _
        (subprestack.preimage_closed h.deRhamSet_closed t))).map f) ∧
      ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (y : (dgPoints U : SSet.{u + 1}) _⦋0⦌)
        (hy : (dgPoints.algebra U).app _ y = algebraVertex R),
        y ∈ dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamSet W S) →
          IsIso ((SSet.hoFunctor.map (pointValue hy)).toFunctor.map f) := by
  have hM := isCoCartesianFibration_moduleFamilyProj k
  obtain ⟨L, hL, hff, himg⟩ := h.exists_isLeftAdjoint_restriction t
  let hA := subprestack.preimage_closed h.deRhamSet_closed t
  let ι := subprestackMap _ hA
  obtain ⟨N, hN, ⟨e⟩⟩ := exists_zeroValuesOn_pullback_iso h.deRhamSet_closed hM _ t hL hff himg
    ((sheafPullback ι).obj M)
  obtain ⟨f, hf⟩ := (bijective_map_of_zeroValuesOn h.deRhamSet_closed hM _ t hL hff himg N hN M).2
    e.hom
  simp only at hf
  have hfi : IsIso ((sheafPullback ι).map f) := by rw [hf]; infer_instance
  refine ⟨N, f, hN, hfi, fun R y hR hy => ?_⟩
  let y' : (InfinityCat.fullSubcomplex (dgPoints U : SSet.{u + 1})
      (dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamSet W S)) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨y, (vertex_mem_fullSubcomplex_iff _).2 hy⟩
  let x := (subprestack.dgPointsIso hA).inv.app _ y'
  have hx : (dgPointsMap ι).app _ x = y := by
    rw [← subprestack.dgPointsIso_hom_ι hA]
    exact congrArg Subtype.val (Iso.inv_hom_id_app_apply (subprestack.dgPointsIso hA) _ y')
  have hxR : (dgPoints.algebra _).app _ x = algebraVertex R := by
    rw [← dgPointsMap_algebra ι]
    exact (congrArg _ hx).trans hR
  rw [← underlyingPullback_comp_pointValue ι hxR hx hR, Functor.map_comp]
  exact @Functor.map_isIso _ _ _ _ _ _ (SSet.hoFunctor.map (pointValue hxR)).toFunctor
    ((sheafPullback ι).map f) hfi

variable
  [HasShift (SSet.hoFunctor.obj (QCoh U : SSet.{u + 1})) ℤ]
  (φ : SuspensionIso (QCoh U : SSet.{u + 1})
    (shiftFunctor (SSet.hoFunctor.obj (QCoh U : SSet.{u + 1})) (1 : ℤ)))
  [HasZeroObject (SSet.hoFunctor.obj (QCoh U : SSet.{u + 1}))]
  [Preadditive (SSet.hoFunctor.obj (QCoh U : SSet.{u + 1}))]
  [∀ n : ℤ, (shiftFunctor (SSet.hoFunctor.obj (QCoh U : SSet.{u + 1})) n).Additive]
  [Pretriangulated (SSet.hoFunctor.obj (QCoh U : SSet.{u + 1}))]
  (hdist : ∀ T : Triangle (SSet.hoFunctor.obj (QCoh U : SSet.{u + 1})),
    T ∈ distTriang (SSet.hoFunctor.obj (QCoh U : SSet.{u + 1})) ↔ IsCofiberTriangle φ T)

include φ hdist in
/-- **The triangle of a cut-out locus**: `M` is an extension of a sheaf with the homology of `M`
over `O` and none over `S` by one with the homology of `M` over `S` and none over `O`. -/
theorem CutOut.exists_triangle (h : CutOut W S O)
    (M : SSet.hoFunctor.obj (QCoh U : SSet.{u + 1})) :
    ∃ T : Triangle (SSet.hoFunctor.obj (QCoh U : SSet.{u + 1})),
      T ∈ distTriang (SSet.hoFunctor.obj (QCoh U : SSet.{u + 1})) ∧ T.obj₂ = M ∧
      (∀ y ∈ dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamSet W O), ∀ n a,
        ((valueTuple U T.obj₁.as.as y).obj a).toDGModule.HomologyVanishes n) ∧
      (∀ y ∈ dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamSet W S), ∀ n a,
        ((valueTuple U T.obj₃.as.as y).obj a).toDGModule.HomologyVanishes n) ∧
      (∀ y ∈ dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamSet W S), ∀ n,
        (∀ a, ((valueTuple U T.obj₁.as.as y).obj a).toDGModule.HomologyVanishes n) ↔
          ∀ a, ((valueTuple U M.as.as y).obj a).toDGModule.HomologyVanishes n) ∧
      ∀ y ∈ dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamSet W O), ∀ n,
        (∀ a, ((valueTuple U T.obj₃.as.as y).obj a).toDGModule.HomologyVanishes n) ↔
          ∀ a, ((valueTuple U M.as.as y).obj a).toDGModule.HomologyVanishes n := by
  obtain ⟨N, f, hN, -, hiso'⟩ := h.exists_supportedPart t M
  obtain ⟨C, g, d, hT⟩ := Pretriangulated.distinguished_cocone_triangle
    (C := SSet.hoFunctor.obj (QCoh U : SSet.{u + 1})) f
  have hzero : ∀ y ∈ dgPointsIn ((Hom.points t).app _ ⁻¹' deRhamSet W O), ∀ n a,
      ((valueTuple U N.as.as y).obj a).toDGModule.HomologyVanishes n := fun y hy n =>
    homologyVanishes_of_mem_zeroSections hN hy n
  have hiso := fun y hy hR => hiso' (algebraOf ((dgPoints.algebra U).app _ y)) y hR hy
  refine ⟨Triangle.mk f g d, hT, rfl, hzero, fun y hy n => ?_, fun y hy n => ?_, fun y hy n => ?_⟩
  · have hR := CoherentNerve.eq_vertexOf_obj ((dgPoints.algebra U).app _ y)
    exact (forall_homologyVanishes_iff_pointValue hR _ n).2
      ((isZero_pointValue_iff hR C.as.as).1
        ((pointValue_triangle hR φ hdist hT).1 (hiso y hy hR)) n)
  · have hR := CoherentNerve.eq_vertexOf_obj ((dgPoints.algebra U).app _ y)
    exact forall_homologyVanishes_iff_of_iso hR
      (@asIso _ _ _ _ _ (hiso y hy hR)) n
  · have hR := CoherentNerve.eq_vertexOf_obj ((dgPoints.algebra U).app _ y)
    exact forall_homologyVanishes_iff_of_iso hR
      (@asIso _ _ _ _ _ ((pointValue_triangle hR φ hdist hT).2 ((isZero_pointValue_iff hR N.as.as).2
        fun m => (forall_homologyVanishes_iff_pointValue hR _ m).1 (hzero y hy m)))).symm n

end LanglandsTheory.Kashiwara

end
