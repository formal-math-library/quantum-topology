import Canon.Bridge.Proofs.InfinityCat.LinearTransform.FreeUnitValue
import Canon.Lemmas.FoundationalLemmas.SiftedComplete.Binary
import Canon.Lemmas.InfinityCat.MonoidalProductOfSymmetric
import Canon.Lemmas.InfinityCat.Operators.AssociativeUnderlyingMap
import Canon.Lemmas.InfinityCat.Operators.TensorDualisable
import Canon.Lemmas.InfinityCat.UnitObjectVertex
import Canon.Lemmas.InfinityCat.UnitVertexUnique
import Canon.Lemmas.FurtherTheorems.IntegralTransforms.EquivalentValues
import Canon.Lemmas.FurtherTheorems.IntegralTransforms.Proofs.DiagonalKernel
import Canon.Lemmas.FurtherTheorems.IntegralTransforms.Proofs.LinearVertex
import Canon.Lemmas.FurtherTheorems.IntegralTransforms.Proofs.ProperGenerators

/-!
# Linear functors on smooth stacks and compact sheaves

The identity functor of the sheaves on a smooth perfect stack is compact among the linear functors
that preserve colimits: it is the transform of the direct image of the structure sheaf under the
diagonal, which is a perfect sheaf.  A linear functor out of the sheaves on the point is free on its
value at the unit, so it keeps compact objects if this value is compact.

## Main results

* `FurtherTheorems.IntegralTransforms.nonempty_iso_value_of_unit`: the values of a linear functor out
  of the unit module.
* `FurtherTheorems.IntegralTransforms.isCardinalCompact_value_of_unit`: linear functors out of the
  sheaves on the point and compact objects.
* `FurtherTheorems.IntegralTransforms.exists_isCardinalCompact_id_of_isSmoothProper`: the identity.
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators
open DerivedGeometry DerivedGeometry.Prestack IntegralKernel FurtherTheorems.PerfectStacks

namespace FurtherTheorems.IntegralTransforms

/-- Equivalent objects have equivalent values. -/
theorem nonempty_iso_app {X Y : SSet.{u}} (f : X ⟶ Y) {x x' : X _⦋0⦌} (i : hoObj x ≅ hoObj x') :
    Nonempty (hoObj (f.app _ x) ≅ hoObj (f.app _ x')) :=
  ⟨(hoFunctor.map f).toFunctor.mapIso i⟩

section Unit

open leftModuleOfFunctor

variable {A C : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {q : C ⟶ NDelta.{u} 1} {g : A ⟶ C}

/-- **A linear functor out of the unit module is free on its value at the unit**: it takes `a` to
`g a ⊗ c`. -/
theorem nonempty_iso_value_of_unit (hp : IsDeltaMonoidal 1 p) (hq : IsDeltaMonoidal 1 q)
    (hg : IsMonoidalFunctor p q g)
    {U : (fibre p (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) ⟶ (deltaUnderlying 1 p : SSet.{u})}
    {y : (fibre p (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) _⦋0⦌}
    {u₀ : (tensoredUnderlying p (toAlgebra p (𝟙 A)) : SSet.{u}) _⦋0⦌}
    (hU : IsAssociatedFunctor p (NDelta.edgeOf (SimplexCategory.σ 0)) U)
    (hu : (source p (𝟙 A)).app _ u₀.1 = (U.app _ y).1)
    {T : (deltaUnderlying 1 q : SSet.{u}) ⊗ (deltaUnderlying 1 q : SSet.{u}) ⟶
      (deltaUnderlying 1 q : SSet.{u})} (hT : IsMonoidalProduct q T)
    {F : leftModuleOfFunctor p (𝟙 A) ⟶ leftModuleOfFunctor q g}
    (hF : IsLinearFunctor p (toAlgebra p (𝟙 A)) (toAlgebra q g) F)
    (a : (tensoredUnderlying p (toAlgebra p (𝟙 A)) : SSet.{u}) _⦋0⦌) :
    Nonempty (hoObj ((fibreSource hg.1 0).app _ (hF.underlying.app _ a)) ≅
      hoObj ((lift (fibreSource (IsMonoidalFunctor.id p).1 0 ≫ fibreMap g hg.1 (NDelta.corolla 1))
        (SSet.const ((fibreSource hg.1 0).app _ (hF.underlying.app _ u₀))) ≫ T).app _ a)) := by
  have := quasicategory_nDelta_one.{u}
  have := hq.isCoCartesianFibration.1
  have : Quasicategory (deltaUnderlying 1 q : SSet.{u}) := quasicategory_fibre _ _
  have := (hg.isLeftTensored_module hp hq).isCoCartesianFibration.1
  have : Quasicategory (tensoredUnderlying p (toAlgebra q g) : SSet.{u}) := quasicategory_fibre _ _
  obtain ⟨P, hP, -, hPT⟩ := exists_freeFunctors hp hq hg
  have hc := hPT hT ((fibreSource hg.1 0).app _ (hF.underlying.app _ u₀))
  obtain ⟨e, he⟩ := hg.exists_invertibleEdge_free_unit hp hq hU hu hT (hP _) hc
  have := (SSet.isInvertibleEdge_iff_isIso_homMk _).1 ((isInvertibleEdge_iff_edge _).1 he)
  -- evaluations at objects take the linear functors to their values
  let ev := fun m => linearFunctorsUnderlying p (toAlgebra p (𝟙 A)) (toAlgebra q g)
    (fun _ => True) ≫ SSet.evalAt (tensoredUnderlying p (toAlgebra q g) : SSet.{u}) m
  have hev : ∀ {G} (hG : IsLinearFunctor p (toAlgebra p (𝟙 A)) (toAlgebra q g) G) m,
      (ev m).app _ (linearVertex (R := fun _ => True) hG trivial) = hG.underlying.app _ m :=
    fun hG m => evalAt_linearVertex hG trivial m
  obtain ⟨j⟩ := nonempty_iso_of_isEquivalence (f := ev u₀)
    (hg.isEquivalence_evalAt_unit hp hq hU hu)
    (x := linearVertex (R := fun _ => True) hF trivial)
    (x' := linearVertex (R := fun _ => True) (hP _) trivial)
    (eqToIso (congrArg hoObj (hev hF u₀)) ≪≫ (@asIso _ _ _ _ _ this).symm ≪≫
      eqToIso (congrArg hoObj (hev (hP _) u₀).symm))
  obtain ⟨j'⟩ := nonempty_iso_app (ev a) j
  rw [hev, hev] at j'
  obtain ⟨j''⟩ := nonempty_iso_app (fibreSource hg.1 0) j'
  exact (hc.nonempty_hoObj_iso a).map (j'' ≪≫ ·)

variable {A C : SymmetricMonoidalInfinityCategory.{u}} {f : A.total ⟶ C.total}
  {g : associativeMonoidalTotal A.proj ⟶ associativeMonoidalTotal C.proj}

/-- Tensor products of dualisable values are dualisable. -/
theorem isDualisable_app_lift [IsIso (associativeUnderlying C.proj)]
    {T : (underlying C.proj : SSet.{u}) ⊗ (underlying C.proj : SSet.{u}) ⟶
      (underlying C.proj : SSet.{u})} (hT : C.IsTensorProduct T) {M : SSet.{u}}
    (s t : M ⟶ (deltaUnderlying 1 (associativeMonoidal C.proj) : SSet.{u}))
    {a : M _⦋0⦌}
    (hs : IsDualisable C.proj ((associativeUnderlying C.proj).app _ (s.app _ a)))
    (ht : IsDualisable C.proj ((associativeUnderlying C.proj).app _ (t.app _ a))) :
    IsDualisable C.proj ((associativeUnderlying C.proj).app _ ((lift s t ≫
      (associativeUnderlying C.proj ⊗ₘ associativeUnderlying C.proj) ≫ T ≫
        inv (associativeUnderlying C.proj)).app _ a)) := by
  have e : (lift s t ≫ (associativeUnderlying C.proj ⊗ₘ associativeUnderlying C.proj) ≫ T ≫
      inv (associativeUnderlying C.proj)) ≫ associativeUnderlying C.proj =
        lift (s ≫ associativeUnderlying C.proj) (t ≫ associativeUnderlying C.proj) ≫ T := by
    rw [← lift_map_assoc, Category.assoc, Category.assoc, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id]
  exact (congrArg (fun φ : M ⟶ (underlying C.proj : SSet.{u}) =>
    IsDualisable C.proj (φ.app _ a)) e).mpr (isDualisable_app_lift_tensor hT _ _ a hs ht)

/-- **A linear functor out of the unit module keeps dualisable objects** if its value at the unit is
dualisable. -/
theorem isDualisable_value_of_unit (hf : IsSymmetricMonoidalFunctor A C f)
    (hg : IsMonoidalFunctor (associativeMonoidal A.proj) (associativeMonoidal C.proj) g)
    (hgf : g ≫ Limits.pullback.fst C.proj (NDelta.cut 1) =
      Limits.pullback.fst A.proj (NDelta.cut 1) ≫ f)
    {U : (fibre (associativeMonoidal A.proj) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) ⟶
      (deltaUnderlying 1 (associativeMonoidal A.proj) : SSet.{u})}
    {y : (fibre (associativeMonoidal A.proj) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) _⦋0⦌}
    {u₀ : (tensoredUnderlying (associativeMonoidal A.proj)
      (toAlgebra (associativeMonoidal A.proj) (𝟙 _)) : SSet.{u}) _⦋0⦌}
    (hU : IsAssociatedFunctor (associativeMonoidal A.proj)
      (NDelta.edgeOf (SimplexCategory.σ 0)) U)
    (hu : (source (associativeMonoidal A.proj) (𝟙 _)).app _ u₀.1 = (U.app _ y).1)
    {F : leftModuleOfFunctor (associativeMonoidal A.proj) (𝟙 _) ⟶
      leftModuleOfFunctor (associativeMonoidal C.proj) g}
    (hF : IsLinearFunctor (associativeMonoidal A.proj) (toAlgebra _ (𝟙 _)) (toAlgebra _ g) F)
    (hc : IsDualisable C.proj ((associativeUnderlying C.proj).app _
      ((fibreSource hg.1 0).app _ (hF.underlying.app _ u₀))))
    {a : (tensoredUnderlying (associativeMonoidal A.proj)
      (toAlgebra (associativeMonoidal A.proj) (𝟙 _)) : SSet.{u}) _⦋0⦌}
    (ha : IsDualisable A.proj ((associativeUnderlying A.proj).app _
      ((fibreSource (IsMonoidalFunctor.id _).1 0).app _ a))) :
    IsDualisable C.proj ((associativeUnderlying C.proj).app _
      ((fibreSource hg.1 0).app _ (hF.underlying.app _ a))) := by
  have := A.isSymmetricMonoidal
  have := C.isSymmetricMonoidal
  have := isIso_associativeUnderlying C.proj
  obtain ⟨T, hT⟩ := FoundationalLemmas.exists_isTensorProduct C
  obtain ⟨i⟩ := nonempty_iso_value_of_unit (isDeltaMonoidal_associativeMonoidal A.proj)
    (isDeltaMonoidal_associativeMonoidal C.proj) hg hU hu hT.isMonoidalProduct hF a
  obtain ⟨j⟩ := nonempty_iso_app (associativeUnderlying C.proj) i
  refine isDualisable_of_iso j (isDualisable_app_lift hT _ _ ?_ ?_)
  · exact (congrArg (fun φ : (deltaUnderlying 1 (associativeMonoidal A.proj) : SSet.{u}) ⟶
      (underlying C.proj : SSet.{u}) => IsDualisable C.proj (φ.app _ _))
        (fibreMap_associativeUnderlying hf hg.1 hgf)).mpr (isDualisable_map hf ha)
  · exact (congrArg (fun v : (deltaUnderlying 1 (associativeMonoidal C.proj) : SSet.{u}) _⦋0⦌ =>
      IsDualisable C.proj ((associativeUnderlying C.proj).app _ v))
        (InfinityCat.const_app_vertex _ a)).mpr hc

/-- Compact objects of the module along a monoidal functor, if compact sheaves are dualisable. -/
theorem isCardinalCompact_iff_isDualisable
    (hg : IsMonoidalFunctor (associativeMonoidal A.proj) (associativeMonoidal C.proj) g)
    (hC : ∀ x : (underlying C.proj : SSet.{u}) _⦋0⦌,
      SSet.IsCardinalCompact.{w} Cardinal.aleph0 x ↔ IsDualisable C.proj x)
    (m : (tensoredUnderlying (associativeMonoidal A.proj)
      (toAlgebra (associativeMonoidal C.proj) g) : SSet.{u}) _⦋0⦌) :
    SSet.IsCardinalCompact.{w} Cardinal.aleph0 m ↔ IsDualisable C.proj
      ((associativeUnderlying C.proj).app _ ((fibreSource hg.1 0).app _ m)) := by
  have := A.isSymmetricMonoidal
  have := C.isSymmetricMonoidal
  have := isIso_associativeUnderlying C.proj
  have hp := isDeltaMonoidal_associativeMonoidal A.proj
  have hq := isDeltaMonoidal_associativeMonoidal C.proj
  have := quasicategory_nDelta_one.{u}
  have := hq.isCoCartesianFibration.1
  have : Quasicategory (deltaUnderlying 1 (associativeMonoidal C.proj) : SSet.{u}) :=
    quasicategory_fibre _ _
  have : Quasicategory (underlying C.proj : SSet.{u}) := (underlyingQCat C).property
  have := (hg.isLeftTensored_module hp hq).isCoCartesianFibration.1
  have : Quasicategory (tensoredUnderlying (associativeMonoidal A.proj)
    (toAlgebra (associativeMonoidal C.proj) g) : SSet.{u}) := quasicategory_fibre _ _
  have hS : IsEquivalence (fibreSource hg.1 0 : (tensoredUnderlying (associativeMonoidal A.proj)
      (toAlgebra (associativeMonoidal C.proj) g) : SSet.{u}) ⟶
        (deltaUnderlying 1 (associativeMonoidal C.proj) : SSet.{u})) :=
    (isEquivalence_iff_isCategoricalEquivalence _).2
      (isCategoricalEquivalence_fibreSource_zero hp hq hg)
  exact ((hC _).symm.trans (((isEquivalence_of_isIso
    (associativeUnderlying C.proj)).isCardinalCompact_iff _ _).trans
      (hS.isCardinalCompact_iff _ m))).symm

end Unit

variable {k : Type u} [CommRing k]

open leftModuleOfFunctor in
/-- **Linear functors out of the sheaves on the point keep compact objects** if the value at the
unit is compact. -/
theorem isCardinalCompact_value_of_unit {X : Prestack k} (hX : IsPerfectQC X)
    {U : (fibre (associativeMonoidal (qcProj (point k))) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u + 1}) ⟶
      (deltaUnderlying 1 (associativeMonoidal (qcProj (point k))) : SSet.{u + 1})}
    {y : (fibre (associativeMonoidal (qcProj (point k)))
      (NDelta.pt fun _ => ⦋0⦌) : SSet.{u + 1}) _⦋0⦌}
    {u₀ : (tensoredUnderlying (associativeMonoidal (qcProj (point k)))
      (toAlgebra (associativeMonoidal (qcProj (point k))) (𝟙 _)) : SSet.{u + 1}) _⦋0⦌}
    (hU : IsAssociatedFunctor (associativeMonoidal (qcProj (point k)))
      (NDelta.edgeOf (SimplexCategory.σ 0)) U)
    (hu : (source (associativeMonoidal (qcProj (point k))) (𝟙 _)).app _ u₀.1 = (U.app _ y).1)
    {F : leftModuleOfFunctor (associativeMonoidal (qcProj (point k))) (𝟙 _) ⟶
      leftModuleOfFunctor (associativeMonoidal (qcProj X)) (qcMonoidalPullback (toPoint X))}
    (hF : IsLinearFunctor (associativeMonoidal (qcProj (point k))) (toAlgebra _ (𝟙 _))
      (toAlgebra _ (qcMonoidalPullback (toPoint X))) F)
    (hc : SSet.IsCardinalCompact.{u} Cardinal.aleph0 (hF.underlying.app _ u₀))
    {a : (tensoredUnderlying (associativeMonoidal (qcProj (point k)))
      (toAlgebra (associativeMonoidal (qcProj (point k))) (𝟙 _)) : SSet.{u + 1}) _⦋0⦌}
    (ha : SSet.IsCardinalCompact.{u} Cardinal.aleph0 a) :
    SSet.IsCardinalCompact.{u} Cardinal.aleph0 (hF.underlying.app _ a) := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have hg := isMonoidalFunctor_qcMonoidalPullback hq (toPoint X)
  have h₁ := isCardinalCompact_iff_isDualisable (A := qcMonoidal hq (point k))
    (C := qcMonoidal hq (point k)) (IsMonoidalFunctor.id _)
    (FurtherTheory.isPerfectQC_point k).compact.2
  have h₂ := isCardinalCompact_iff_isDualisable (A := qcMonoidal hq (point k))
    (C := qcMonoidal hq X) hg hX.compact.2
  exact (h₂ _).2 (isDualisable_value_of_unit (A := qcMonoidal hq (point k)) (C := qcMonoidal hq X)
    (isSymmetricMonoidalFunctor_qcPullback hq (toPoint X)) hg (Limits.pullback.lift_fst _ _ _) hU hu
    hF ((h₂ _).1 hc) ((h₁ a).1 ha))

/-- The unit of the underlying monoidal infinity-category is a unit object. -/
theorem isUnitObject_associativeUnderlying {C : SymmetricMonoidalInfinityCategory.{u}}
    {U : (fibre (associativeMonoidal C.proj) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) ⟶
      (deltaUnderlying 1 (associativeMonoidal C.proj) : SSet.{u})}
    (hU : IsAssociatedFunctor (associativeMonoidal C.proj)
      (NDelta.edgeOf (SimplexCategory.σ 0)) U)
    (y : (fibre (associativeMonoidal C.proj) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) _⦋0⦌) :
    C.IsUnitObject ((associativeUnderlying C.proj).app _ (U.app _ y)) := by
  have := C.isSymmetricMonoidal
  have := isIso_associativeUnderlying C.proj
  have sq := IsPullback.of_hasPullback C.proj (NDelta.cut.{u} 1)
  have hv₀ : (NDelta.cut.{u} 1).app _ (NDelta.pt fun _ : Fin 1 => ⦋0⦌) = NFin.pt 0 :=
    ComposableArrows.ext₀ rfl
  have hv₁ : (NDelta.cut.{u} 1).app _ (NDelta.corolla 1) = NFin.pt 1 := cut_corolla
  obtain ⟨e₀, he₀⟩ := exists_fibre_iso_of_isPullback sq hv₀
  let e₁ := asIso (associativeUnderlying C.proj)
  have he₁ : e₁.hom ≫ (underlying C.proj).ι =
      (deltaUnderlying 1 (associativeMonoidal C.proj)).ι ≫ Limits.pullback.fst _ _ :=
    Subcomplex.lift_ι _ (range_fst_le_underlying C.proj)
  have hf : (NDelta.cut.{u} 1).app _ (NDelta.edgeOf (SimplexCategory.σ (0 : Fin 1))).edge =
      (NFin.fold 0).edge := by
    refine (CategoryTheory.nerveMap_app_mk₁ _ _).trans (congrArg ComposableArrows.mk₁ ?_)
    funext i
    exact i.elim0
  have k₀ := exists_isAssociatedFunctor_app_of_isPullback sq
    C.isSymmetricMonoidal.isCoCartesianFibration _ (NFin.fold 0) hf e₀ he₀ e₁ he₁ hv₀ hv₁ hU
  refine ⟨e₀.inv ≫ U ≫ e₁.hom, e₀.hom.app _ y, k₀, ?_⟩
  change (e₀.hom ≫ e₀.inv ≫ U ≫ e₁.hom).app _ y = (U ≫ e₁.hom).app _ y
  rw [e₀.hom_inv_id_assoc]
  rfl

open leftModuleOfFunctor in
/-- **The identity functor of the sheaves on a smooth perfect stack is compact.** -/
theorem exists_isCardinalCompact_id_of_isSmoothProper {X : Prestack k}
    (hX : IsDerivedStack X.obj ∧ IsPerfectQC X) (hs : IsSmoothProper X) :
    ∃ hidc : SSet.PreservesSmallColimits.{u} (isLinearFunctor_id
        (associativeMonoidal (qcProj (point k)))
        (toAlgebra (associativeMonoidal (qcProj X)) (qcMonoidalPullback (toPoint X)))).underlying,
      SSet.IsCardinalCompact.{u} Cardinal.aleph0 (cocontinuousVertex (isLinearFunctor_id
        (associativeMonoidal (qcProj (point k)))
        (toAlgebra (associativeMonoidal (qcProj X)) (qcMonoidalPullback (toPoint X)))) hidc) := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have hmod := isCompatibleWithColimitsOfShape_familyFibreProj_simplicialModuleFamilyProj (k := k)
  have hpt := FurtherTheory.isPerfectQC_point k
  have hW := isPerfectQC_fibreProduct hX.2 hpt hX.2 (toPoint X) (toPoint X)
  obtain ⟨P, ⟨O, hO, hOP⟩, hP⟩ := hs.1
  obtain ⟨Gf, adjf, -, -⟩ := exists_qcPushforward hq hmod (diagonalOverGround X) hX.2 hW
  obtain ⟨i⟩ := nonempty_iso_of_isRightAdjointValueAt adjf hOP
  have := fun V : Prestack k => FurtherTheory.quasicategory_qc V
  have := fun V : Prestack k => isIso_associativeUnderlying (qcProj V)
  obtain ⟨G, hG, hGf⟩ := exists_rightAdjoint_square
    (C := ⟨(deltaUnderlying 1 (associativeMonoidal (qcProj
      (fibreProduct (toPoint X) (toPoint X)))) : SSet.{u + 1}), inferInstance⟩)
    (D := ⟨(deltaUnderlying 1 (associativeMonoidal (qcProj X)) : SSet.{u + 1}), inferInstance⟩)
    (ObjectProperty.homMk (kernelPullback (diagonalOverGround X))) adjf
    (ΦC := ObjectProperty.homMk (associativeUnderlying (qcProj _)))
    (ΦD := ObjectProperty.homMk (associativeUnderlying (qcProj _)))
    (isEquivalence_of_isIso (associativeUnderlying (qcProj _)))
    (isEquivalence_of_isIso (associativeUnderlying (qcProj _)))
    (fibreMap_associativeUnderlying (C := qcMonoidal hq _) (D := qcMonoidal hq X)
      (isSymmetricMonoidalFunctor_qcPullback hq (diagonalOverGround X))
      (isMonoidalFunctor_qcMonoidalPullback hq _).1 (Limits.pullback.lift_fst _ _ _) ▸
        areNaturallyEquivalent_refl _)
  obtain ⟨U, y, u₀, hU, hu⟩ := (FurtherTheory.isDeltaMonoidal_qc X).exists_unit_underlying
  obtain ⟨v, hv, hvc⟩ := exists_isCardinalCompact_id_qc hX ⟨_, _, hG⟩ hU y <| by
    refine ((isEquivalence_of_isIso (associativeUnderlying (qcProj _))).isCardinalCompact_iff _ _).1
      ((hW.compact.2 _).2 ?_)
    have := (underlyingQCat (qcMonoidal hq (fibreProduct (toPoint X) (toPoint X)))).property
    obtain ⟨j⟩ := hGf.nonempty_hoObj_iso (U.app _ y)
    obtain ⟨l⟩ := IsUnitVertex.nonempty_iso (isSymmetricMonoidal_qcProj hq X)
      (isUnitObject_associativeUnderlying (C := qcMonoidal hq X) hU y).isUnitVertex hO
    obtain ⟨l'⟩ := nonempty_iso_app Gf.hom l
    exact isDualisable_of_iso (C := qcMonoidal hq _) (j ≪≫ l' ≪≫ i) hP
  have hid : (isLinearFunctor_id (associativeMonoidal (qcProj (point k))) (toAlgebra
      (associativeMonoidal (qcProj X)) (qcMonoidalPullback (toPoint X)))).underlying = 𝟙 _ :=
    (cancel_mono (tensoredUnderlying _ _).ι).1 rfl
  have hidc : SSet.PreservesSmallColimits.{u} (isLinearFunctor_id
      (associativeMonoidal (qcProj (point k))) (toAlgebra (associativeMonoidal (qcProj X))
        (qcMonoidalPullback (toPoint X)))).underlying :=
    hid ▸ fun _ _ _ _ hc => SSet.mapsToColimit_of_isIso _ hc
  refine ⟨hidc, ?_⟩
  rwa [show cocontinuousVertex _ hidc = v from Subtype.ext hv.symm]

end FurtherTheorems.IntegralTransforms
