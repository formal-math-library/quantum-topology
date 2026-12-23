import Canon.Bridge.Proofs.DerivedGeometry.AffineSheaves.DualisablePoint
import Canon.Lemmas.InfinityCat.CompactObjects.ShiftCompact
import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.Operators.TensorDualisable
import Canon.Lemmas.InfinityCat.Stable.ShiftObjects
import Canon.Lemmas.LanglandsStatement.InvertibleSheaf
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.CorepresentedLinear
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.UntwistExponential
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.UntwistField

/-!
# The untwisted sheaf pulled back along a map

Products of sheaves are products in the monoidal homotopy category, so an inverse for tensoring
is dualisable and has the unit as value wherever the sheaf has.  Pulled back along any map, the
inverse of the twist by the exponential crystal and the untwisted sheaf are therefore dualisable,
the second is a shift of the first, and the first has the unit as value at every dg point.

## Main results

* `LanglandsStatement.IsTensorWith.nonempty_objColour_iso`: products in the homotopy category;
* `LanglandsStatement.IsTensorWith.isDualisable_inverse`, `IsTensorWith.nonempty_iso_value_inverse`;
* `LanglandsStatement.isShift_of_isTensorWith`: the untwisted sheaf is a shift of the inverse;
* `LanglandsStatement.IsExponentialDModule.untwisted_pullback`: the clauses on an atlas.
-/

noncomputable section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
  InfinityCat.Operators DerivedGeometry

namespace LanglandsStatement

section Colours

variable {k : Type u} [CommRing k] [Algebra ℚ k] [Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k)) {Z : Prestack k}
  {x x' z : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}

/-- The product of two sheaves is their product in the monoidal homotopy category. -/
theorem IsTensorWith.nonempty_objColour_iso
    (h : IsTensorWith x' (SSet.const x : Δ[0] ⟶ Prestack.QCoh Z) (SSet.const z)) :
    Nonempty (objColour
        (C := ⟨_, Prestack.qcohProj Z, Prestack.isSymmetricMonoidal_qcohProj hq Z⟩) x
      ⊗ objColour x' ≅ objColour z) := by
  have hZ := Prestack.isSymmetricMonoidal_qcohProj hq Z
  have := hZ.isCoCartesianFibration.1
  have : Quasicategory (Prestack.QCoh Z : SSet.{u + 1}) :=
    quasicategory_fibre (Prestack.qcohProj Z) _
  let C : SymmetricMonoidalInfinityCategory.{u + 1} := ⟨_, Prestack.qcohProj Z, hZ⟩
  have : Quasicategory (underlying C.proj : SSet.{u + 1}) := ‹_›
  obtain ⟨T, hT⟩ := exists_tensorProduct C
  obtain ⟨F, G, hF, hG, hFT⟩ := id hT
  obtain ⟨W, h₀, h₁, hW⟩ := h.exists_family hZ hF (hG 0) (hG 1)
  obtain ⟨w, rfl⟩ := exists_eq_const W
  let pt : (Δ[0] : SSet.{u + 1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  obtain ⟨i₀⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent h₀ pt
  obtain ⟨i₁⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent h₁ pt
  obtain ⟨iz⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent hW pt
  obtain ⟨iF⟩ := nonempty_hoObj_iso_of_areNaturallyEquivalent hFT w
  obtain ⟨iT⟩ := nonempty_tensor_objColour_iso hT (G 0) (G 1) w
  let U := underlyingToColours C
  have hc : ∀ (v : (fibre C.proj (NFin.pt 2) : SSet.{u + 1}) _⦋0⦌)
      (P : (fibre C.proj (NFin.pt 2) : SSet.{u + 1}) ⟶ underlying C.proj),
      hoObj (((SSet.const v : Δ[0] ⟶ _) ≫ P).app _ pt) = hoObj (P.app _ v) := fun v P => by
    rw [NatTrans.comp_app_apply, const_app_zero]
  exact ⟨(U.mapIso (eqToIso (congrArg hoObj (const_app_zero x pt)).symm ≪≫ i₀.symm ≪≫
        eqToIso (hc w (G 0))) ⊗ᵢ
      U.mapIso (eqToIso (congrArg hoObj (const_app_zero x' pt)).symm ≪≫ i₁.symm ≪≫
        eqToIso (hc w (G 1)))) ≪≫ iT ≪≫ U.mapIso iF.symm ≪≫
      U.mapIso (eqToIso (hc w F).symm ≪≫ iz ≪≫ eqToIso (congrArg hoObj (const_app_zero z pt)))⟩

include hq in
/-- The product of dualisable sheaves is dualisable. -/
theorem IsTensorWith.isDualisable
    (h : IsTensorWith x' (SSet.const x : Δ[0] ⟶ Prestack.QCoh Z) (SSet.const z))
    (hx : IsDualisable (Prestack.qcohProj Z) x) (hx' : IsDualisable (Prestack.qcohProj Z) x') :
    IsDualisable (Prestack.qcohProj Z) z := by
  let C : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨_, Prestack.qcohProj Z, Prestack.isSymmetricMonoidal_qcohProj hq Z⟩
  obtain ⟨i⟩ := h.nonempty_objColour_iso hq
  obtain ⟨d, ⟨p⟩⟩ := (isDualisable_iff_exactPairing (C := C)).1 hx
  obtain ⟨d', ⟨p'⟩⟩ := (isDualisable_iff_exactPairing (C := C)).1 hx'
  exact (isDualisable_iff_exactPairing (C := C)).2 ⟨d' ⊗ d, ⟨exactPairingCongrLeft i.symm⟩⟩

include hq in
/-- An inverse for tensoring is dualisable. -/
theorem IsTensorWith.isDualisable_inverse
    (h : IsTensorWith x' (SSet.const x : Δ[0] ⟶ Prestack.QCoh Z)
      (SSet.const (Prestack.structureSheaf Z))) :
    IsDualisable (Prestack.qcohProj Z) x' := by
  let C : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨_, Prestack.qcohProj Z, Prestack.isSymmetricMonoidal_qcohProj hq Z⟩
  obtain ⟨i₀⟩ := nonempty_objColour_iso_unit (C := C)
    ((Prestack.isUnitVertex_structureSheaf Z).isUnitObject C.isSymmetricMonoidal)
  obtain ⟨i⟩ := h.nonempty_objColour_iso hq
  obtain ⟨p, -, -⟩ := ExactPairing.exists_of_tensorIso
    (((β_ (objColour (C := C) x') (objColour x)) ≪≫ i ≪≫ i₀).symm) (i ≪≫ i₀)
  exact (isDualisable_iff_exactPairing (C := C)).2 ⟨objColour (C := C) x, ⟨p⟩⟩

include hq in
/-- An inverse for tensoring has the unit as value where the sheaf has. -/
theorem IsTensorWith.nonempty_iso_value_inverse
    (hv : ∀ v : (DGAlgebra k) _⦋0⦌, IsSymmetricMonoidal (modProj v))
    (h : IsTensorWith x' (SSet.const x : Δ[0] ⟶ Prestack.QCoh Z)
      (SSet.const (Prestack.structureSheaf Z)))
    (y : (Prestack.dgPoints Z : SSet.{u + 1}) _⦋0⦌)
    (hy : Nonempty (hoObj ((InfinityCat.underlyingMap (Prestack.evaluation Z y)
        (Prestack.evaluation_proj Z y)).app _ x) ≅
      hoObj ((InfinityCat.underlyingMap (Prestack.evaluation Z y)
        (Prestack.evaluation_proj Z y)).app _ (Prestack.structureSheaf Z)))) :
    Nonempty (hoObj ((InfinityCat.underlyingMap (Prestack.evaluation Z y)
        (Prestack.evaluation_proj Z y)).app _ x') ≅
      hoObj ((InfinityCat.underlyingMap (Prestack.evaluation Z y)
        (Prestack.evaluation_proj Z y)).app _ (Prestack.structureSheaf Z))) := by
  let C : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨_, Prestack.qcohProj Z, Prestack.isSymmetricMonoidal_qcohProj hq Z⟩
  let D : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨_, modProj ((Prestack.dgPoints.algebra Z).app _ y), hv _⟩
  have hF := Prestack.isSymMonFunctor_evaluation hq Z y
  let G := homotopyColours (C := C) (D := D) hF
  let U := underlyingToColours D
  have := isEquivalence_underlyingToColours D
  obtain ⟨i₀⟩ := nonempty_objColour_iso_unit (C := C)
    ((Prestack.isUnitVertex_structureSheaf Z).isUnitObject C.isSymmetricMonoidal)
  obtain ⟨i⟩ := h.nonempty_objColour_iso hq
  obtain ⟨iy⟩ := hy
  let η := underlyingColoursIso (C := C) (D := D) hF
  let a : G.obj (objColour x) ≅ G.obj (objColour (Prestack.structureSheaf Z)) :=
    (η.app (hoObj x)).symm ≪≫ U.mapIso iy ≪≫ η.app (hoObj (Prestack.structureSheaf Z))
  let b : G.obj (objColour x') ≅ G.obj (objColour (Prestack.structureSheaf Z)) :=
    (λ_ _).symm ≪≫
      whiskerRightIso ((a ≪≫ G.mapIso i₀ ≪≫ (Functor.Monoidal.εIso G).symm).symm) _ ≪≫
      Functor.Monoidal.μIso G (objColour x) (objColour x') ≪≫ G.mapIso i
  exact ⟨U.preimageIso
    ((η.app (hoObj x')) ≪≫ b ≪≫ (η.app (hoObj (Prestack.structureSheaf Z))).symm)⟩

end Colours

variable {k : Type u} [Field k] [CharZero k] {Z : Prestack k}
  {x x' : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌} {n : ℤ}
  {w : (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) _⦋0⦌}
  (hw : IsShift (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) n
    (Prestack.structureSheaf (Prestack.point k)) w)
  {y : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}
  (hy : IsTensorWith x'
    (SSet.const ((Prestack.underlyingPullback (Prestack.toPoint Z)).app _ w) :
      Δ[0] ⟶ Prestack.QCoh Z) (SSet.const y))
  (hx : IsTensorWith x' (SSet.const x : Δ[0] ⟶ Prestack.QCoh Z)
    (SSet.const (Prestack.structureSheaf Z)))

include hw hy hx in
/-- The sheaf `π^* O[n] ⊗ x'` is the shift of `x'` by `n`. -/
theorem isShift_of_isTensorWith : IsShift (Prestack.QCoh Z : SSet.{u + 1}) n x' y := by
  have := quasicategory_dgAlgebra k
  have hM := isCoCartesianFamily_moduleFamilyProj k
  have hS := Prestack.isStableCategory_qcoh Z
  have := hS.quasicategory
  have := (Prestack.isStableCategory_qcoh (Prestack.point k)).quasicategory
  have : Quasicategory (Δ[0] : SSet.{u + 1}) := HomInitial.quasicategory_point
  have susp : ∀ {C D : SSet.{u + 1}} [Quasicategory C] [Quasicategory D] {F : C ⟶ D},
      SSet.PreservesSmallColimits.{u} F → (∃ v, IsZeroVertex D v) →
      ∀ a b, InfinityCat.IsSuspension C a b →
        InfinityCat.IsSuspension D (F.app _ a) (F.app _ b) := fun hF hD a b =>
    isSuspension_map ((preservesSmallColimits_iff _).1 hF _ fun m => by
      have : Finite ((Λ[2, 0] : SSet.{u + 1}).obj m) := Subtype.finite
      exact Countable.toSmall _)
      fun v hv => isZeroVertex_app_of_preservesSmallColimits hF hD hv
  let π := Prestack.underlyingPullback (Prestack.toPoint Z)
  have hπO : π.app _ (Prestack.structureSheaf (Prestack.point k)) = Prestack.structureSheaf Z :=
    Subtype.ext (Prestack.pullback_structureSheaf (Prestack.toPoint Z))
  have hπw := hw.map (F := π)
    (susp (Prestack.preservesSmallColimits_underlyingPullback_field _) hS.exists_zero)
  rw [hπO] at hπw
  have hZ := Prestack.isSymmetricMonoidal_qcohProj hM Z
  have he := Prestack.isUnitVertex_structureSheaf (k := k) Z
  obtain ⟨U, hU⟩ := exists_isTensorWith hZ x' (𝟙 _)
  have hUp := (isEquivalence_of_isTensorWith hZ he hx hU).preservesSmallColimits
  have hU₀ : ∀ v, IsTensorWith x' (SSet.const v : Δ[0] ⟶ Prestack.QCoh Z)
      (SSet.const (U.app _ v)) := fun v => by
    simpa only [Category.comp_id, const_comp] using hU.comp_left (SSet.const v)
  have i₁ : (Prestack.QCoh Z : SSet.{u + 1}).VertexIso
      (U.app _ (Prestack.structureSheaf Z)) x' := by
    have hk := vertexIso_app_of_areNaturallyEquivalent (((hU₀ _).comm hZ).unit hZ he)
      (stdSimplex.obj₀Equiv.symm 0)
    rwa [const_app_zero, const_app_zero] at hk
  have i₂ : (Prestack.QCoh Z : SSet.{u + 1}).VertexIso (U.app _ (π.app _ w)) y := by
    have hk := vertexIso_app_of_areNaturallyEquivalent
      ((hU₀ (π.app _ w)).unique hZ hy (areNaturallyEquivalent_refl _)
        (areNaturallyEquivalent_refl _)) (stdSimplex.obj₀Equiv.symm 0)
    rwa [const_app_zero, const_app_zero] at hk
  exact (hπw.map (susp hUp hS.exists_zero)).of_iso hS i₁.some i₂.some

include hw in
/-- The shifts of the ground ring are dualisable. -/
theorem isDualisable_shift_point : IsDualisable (Prestack.qcohProj (Prestack.point k)) w := by
  have := quasicategory_dgAlgebra k
  have hS := Prestack.isStableCategory_qcoh (Prestack.point k)
  have := hS.quasicategory
  have hp : HasColimitsOfShape (Λ[2, 0] : SSet.{u + 1})
      (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) :=
    hasColimitsOfShape_of_isCocomplete (Prestack.qcoh_stable_cocomplete
      (isCoCartesianFibration_moduleFamilyProj k) exists_isPresentable_moduleCategory
      (fun R => isStableCategory_moduleCategory R) exists_adjunction_baseChange _).2.1 fun m => by
      have : Finite ((Λ[2, 0] : SSet.{u + 1}).obj m) := Subtype.finite
      exact Countable.toSmall _
  exact Prestack.isDualisable_qcoh_point
    ((hw.isCardinalCompact_iff hS hp).1 Prestack.isCompactGenerator_structureSheaf_point.1)

/-- **The untwisted sheaf along a map.**  For the inverse `x'` of a pullback of the exponential
crystal and `y = π^* O[n] ⊗ x'`, along any map `f` the pullback of `y` is the shift of that of
`x'`, both are dualisable, and that of `x'` has the unit as value at every dg point. -/
theorem IsExponentialDModule.untwisted_pullback
    {e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}
    (he : IsExponentialDModule e) {Y : Prestack k} (f : Y ⟶ Z)
    (c : Z ⟶ (ClassicalPrestack.affineLine k).deRham)
    (hx : IsTensorWith x' (SSet.const ((Prestack.underlyingPullback c).app _ e) :
      Δ[0] ⟶ Prestack.QCoh Z) (SSet.const (Prestack.structureSheaf Z)))
    (hw : IsShift (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) n
      (Prestack.structureSheaf (Prestack.point k)) w)
    (hy : IsTensorWith x'
      (SSet.const ((Prestack.underlyingPullback (Prestack.toPoint Z)).app _ w) :
        Δ[0] ⟶ Prestack.QCoh Z) (SSet.const y)) :
    IsShift (Prestack.QCoh Y : SSet.{u + 1}) n ((Prestack.underlyingPullback f).app _ x')
        ((Prestack.underlyingPullback f).app _ y) ∧
      IsDualisable (Prestack.qcohProj Y) ((Prestack.underlyingPullback f).app _ x') ∧
      IsDualisable (Prestack.qcohProj Y) ((Prestack.underlyingPullback f).app _ y) ∧
      ∀ p : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌,
        Nonempty (hoObj ((InfinityCat.underlyingMap (Prestack.evaluation Y p)
            (Prestack.evaluation_proj Y p)).app _ ((Prestack.underlyingPullback f).app _ x')) ≅
          hoObj ((InfinityCat.underlyingMap (Prestack.evaluation Y p)
            (Prestack.evaluation_proj Y p)).app _ (Prestack.structureSheaf Y))) := by
  have := quasicategory_dgAlgebra k
  have hM := isCoCartesianFamily_moduleFamilyProj k
  have hv : ∀ v : (DGAlgebra k) _⦋0⦌, IsSymmetricMonoidal (modProj v) := fun v => by
    obtain ⟨R, rfl⟩ := exists_algebraVertex_eq v
    exact isSymmetricMonoidal_modProj R
  have hO : (Prestack.underlyingPullback f).app _ (Prestack.structureSheaf Z) =
      Prestack.structureSheaf Y := Subtype.ext (Prestack.pullback_structureSheaf f)
  have hxf := hx.pullback hM f
  rw [const_comp, const_comp, hO, ← NatTrans.comp_app_apply,
    ← Prestack.underlyingPullback_comp] at hxf
  have hyf := hy.pullback hM f
  rw [const_comp, const_comp, ← NatTrans.comp_app_apply,
    ← Prestack.underlyingPullback_comp] at hyf
  have hd := hxf.isDualisable_inverse hM
  have hπ : IsDualisable (Prestack.qcohProj Y)
      ((Prestack.underlyingPullback (f ≫ Prestack.toPoint Z)).app _ w) :=
    isDualisable_map (C := ⟨_, _, Prestack.isSymmetricMonoidal_qcohProj hM _⟩)
      (D := ⟨_, _, Prestack.isSymmetricMonoidal_qcohProj hM Y⟩)
      (Prestack.isSymMonFunctor_pullback hM _) (isDualisable_shift_point hw)
  have hS := Prestack.isStableCategory_qcoh Y
  have := (Prestack.isStableCategory_qcoh Z).quasicategory
  have := hS.quasicategory
  refine ⟨(isShift_of_isTensorWith hw hy hx).map fun a b => ?_, hd, hyf.isDualisable hM hπ hd,
    fun p => hxf.nonempty_iso_value_inverse hM hv p
      (Prestack.nonempty_iso_value_structureSheaf_of_isFrame p fun M hM' j =>
        he.exists_isFrame_pullback (f ≫ c) p M hM' j)⟩
  exact isSuspension_map ((preservesSmallColimits_iff _).1
    (Prestack.preservesSmallColimits_underlyingPullback_field f) _ fun m => by
      have : Finite ((Λ[2, 0] : SSet.{u + 1}).obj m) := Subtype.finite
      exact Countable.toSmall _)
    fun v hv => isZeroVertex_app_of_preservesSmallColimits
      (Prestack.preservesSmallColimits_underlyingPullback_field f) hS.exists_zero hv

end LanglandsStatement

end
