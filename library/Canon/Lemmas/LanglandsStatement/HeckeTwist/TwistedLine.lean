import Canon.LanglandsStatement.Hecke.Twist
import Canon.Lemmas.DerivedGeometry.DGModule.SemifreeDualPair
import Canon.Lemmas.DerivedGeometry.InvertibleSheaf
import Canon.Lemmas.DerivedGeometry.PerfectStacks.PerfectDualisable
import Canon.Lemmas.InfinityCat.Operators.ColourSquares
import Canon.Lemmas.InfinityCat.Operators.TensorIso
import Canon.Lemmas.LanglandsTheory.HalfTwist.NegatedSection

/-!
# Invertible half-twisted D-modules

A sheaf whose values are the algebras of the dg points has an inverse for the tensor product, and so
has one whose inverse image under an equivalence has one.  So for a trivialised line the free module
on which the sign acts by negation gives an invertible half-twisted D-module, also on the products
of the gerbe with another prestack and on the base-changed Hecke stack.

## Main results

* `InfinityCat.Operators.exists_tensor_iso_unit_of_isEquivalence`: inverses under equivalences.
* `DerivedGeometry.Prestack.exists_isTensorOf_structureSheaf`: sheaves with free values.
* `LanglandsStatement.exists_isTensorOf_mem_halfTwisted`,
  `LanglandsStatement.exists_isTensorOf_mem_halfTwistedProd`,
  `LanglandsStatement.exists_isTensorOf_mem_heckeTwisted`: the half-twisted D-modules.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  InfinityCat.Operators DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.ClassicalPrestack

noncomputable section

namespace InfinityCat.Operators

variable {C D : SymmetricMonoidalInfinityCategory.{u}} {F : C.total ⟶ D.total}

/-- **An object is invertible if its image under an equivalence is.** -/
theorem exists_tensor_iso_unit_of_isEquivalence (hF : IsSymMonFunctor C.proj D.proj F)
    (he : IsEquivalence (underlyingMap F hF.1)) {x : (underlying C.proj : SSet.{u}) _⦋0⦌}
    {y : (underlying D.proj : SSet.{u}) _⦋0⦌}
    (i : objColour ((underlyingMap F hF.1).app _ x) ⊗ objColour y ≅ 𝟙_ _) :
    ∃ z : (underlying C.proj : SSet.{u}) _⦋0⦌, Nonempty (objColour x ⊗ objColour z ≅ 𝟙_ _) := by
  let G := homotopyColours hF
  have : G.IsEquivalence := isEquivalence_colourMap hF he
  have := isEquivalence_underlyingToColours C
  obtain ⟨z, hz⟩ := Truncated.HomotopyCategory.mk_surjective
    (V := (truncation 2).obj (underlying C.proj : SSet.{u}))
    ((underlyingToColours C).objPreimage (G.objPreimage (objColour y)))
  let j : G.obj (objColour z) ≅ objColour y :=
    G.mapIso ((underlyingToColours C).mapIso (eqToIso hz) ≪≫
      (underlyingToColours C).objObjPreimageIso _) ≪≫ G.objObjPreimageIso _
  exact ⟨z, ⟨G.preimageIso ((Functor.Monoidal.μIso G _ _).symm ≪≫
    (((underlyingColoursIso hF).app (hoObj x)).symm ⊗ᵢ j) ≪≫ i ≪≫ Functor.Monoidal.εIso G)⟩⟩

end InfinityCat.Operators

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}

/-- **A sheaf whose values are the algebras of the dg points is invertible.** -/
theorem exists_isTensorOf_structureSheaf {x : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (h : ∀ y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌, (sectionMap Y x).app _ y =
      (unitSection k).app _ ((dgPoints.algebra Y).app _ y)) :
    ∃ x' : (QCoh Y : SSet.{u + 1}) _⦋0⦌,
      IsTensorOf (qcohProj Y) ![x.1, x'.1] (structureSheaf Y).1 := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_dgPoints Y
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have hv (v : (DGAlgebra k) _⦋0⦌) : IsSymmetricMonoidal (modProj v) := by
    obtain ⟨R, rfl⟩ := exists_algebraVertex_eq v
    exact isSymmetricMonoidal_modProj R
  have hd : IsDualisable (qcohProj Y) x := by
    refine familyOver.isDualisable_of_forall_value hq
      (D := fun y => ⟨_, modProj ((dgPoints.algebra Y).app _ y), hv _⟩)
      (t := fun y => (DerivedGeometry.Mod ((dgPoints.algebra Y).app _ y)).ι)
      (fun y => isPullback_mod _) x fun y w hw => ?_
    have key : ∀ {v : (DGAlgebra k) _⦋0⦌} (w : (underlying (modProj v) : SSet.{u + 1}) _⦋0⦌),
        w.1.1 = (unitSection k).app _ v → IsDualisable (modProj v) w := by
      intro v w hw
      obtain ⟨R, rfl⟩ := exists_algebraVertex_eq v
      obtain rfl : w = moduleObject R (SemifreeModule.unit R.1.obj) :=
        Subtype.ext (Subtype.ext (hw.trans ((CoherentNerve.eq_ofNerve_zero _).trans rfl)))
      have : Finite (SemifreeModule.unit R.1.obj).basis := inferInstanceAs (Finite PUnit.{u + 1})
      exact isDualisable_of_finite _
    exact key w (hw.trans ((InfinityCat.coCartesianSectionsEval_app_vertex _ _ y x.1).trans (h y)))
  obtain ⟨x', ⟨e⟩⟩ := exists_tensorInverse_of_forall hq hv hd fun y =>
    ⟨eqToIso (congrArg hoObj (Subtype.ext (Subtype.ext ((evaluation_eq_section Y y x.1).trans
      ((h y).trans (evaluation_structureSheaf Y y).symm)))))⟩
  exact ⟨x', (isTensorOf_pair_iff (C := ⟨_, qcohProj Y, isSymmetricMonoidal_qcohProj hq Y⟩)).2
    ⟨e.symm⟩⟩

/-- An inverse image of an invertible sheaf is invertible. -/
theorem isTensorOf_pullback {Z : Prestack k} (f : Z ⟶ Y) {x x' : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (h : IsTensorOf (qcohProj Y) ![x.1, x'.1] (structureSheaf Y).1) :
    IsTensorOf (qcohProj Z) ![((underlyingPullback f).app _ x).1,
      ((underlyingPullback f).app _ x').1] (structureSheaf Z).1 := by
  have := quasicategory_dgAlgebra k
  have h' := h.map (isSymMonFunctor_pullback (isCoCartesianFamily_moduleFamilyProj k) f)
  rw [pullback_structureSheaf] at h'
  refine (congrArg (fun z => IsTensorOf (qcohProj Z) z _) ?_).mp h'
  funext i
  fin_cases i <;> rfl

end DerivedGeometry.Prestack

namespace LanglandsStatement

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k} {L : StackLine X}

/-- **A trivialised line has an invertible half-twisted D-module.** -/
theorem exists_isTensorOf_mem_halfTwisted (e : StackLine.Iso (StackLine.trivial X) L) :
    ∃ F F' : (QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌,
      F ∈ (halfTwisted L).obj (op ⦋0⦌) ∧
        IsTensorOf (qcohProj _) ![F.1, F'.1] (structureSheaf (squareRootGerbe L).deRham).1 := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  let C (Y : Prestack k) : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨_, qcohProj Y, isSymmetricMonoidal_qcohProj hq Y⟩
  have hunit (Y : Prestack k) : Nonempty (objColour (C := C Y) (structureSheaf Y) ≅ 𝟙_ _) :=
    nonempty_objColour_iso_unit (C := C Y)
      ((isUnitVertex_structureSheaf Y).isUnitObject (isSymmetricMonoidal_qcohProj hq Y))
  obtain ⟨F, G, r, hF, hr, hG⟩ := LanglandsTheory.exists_halfTwisted_signedSection e
  obtain ⟨G', hG'⟩ := exists_isTensorOf_structureSheaf (x := G) fun y => by
    rw [hG]
    exact LanglandsTheory.SignTwist.twist_app_zero _ _ _ y
  obtain ⟨i⟩ := (isTensorOf_pair_iff (C := C _)).1 hG'
  obtain ⟨i₁⟩ := hunit (LanglandsTheory.signedPoints X).deRham
  obtain ⟨i₂⟩ := hunit (squareRootGerbe L).deRham
  let f := deRhamMap (LanglandsTheory.signedToGerbe e)
  have hf := isSymMonFunctor_pullback hq f
  have := quasicategory_qcoh (LanglandsTheory.signedPoints X).deRham
  have hr' := (isInvertibleEdge_iff_isIso_homMk r).1 hr
  obtain ⟨F', ⟨j⟩⟩ := exists_tensor_iso_unit_of_isEquivalence (C := C _) (D := C _) hf
    (LanglandsTheory.isEquivalence_pullback_signedToGerbe e) (x := F) (y := G')
    (((underlyingToColours (C _)).mapIso (@asIso _ _ _ _ _ hr') ⊗ᵢ Iso.refl _) ≪≫ i.symm ≪≫ i₁)
  exact ⟨F, F', hF, (isTensorOf_pair_iff (C := C _)).2 ⟨i₂ ≪≫ j.symm⟩⟩

/-- **On a product with a gerbe of square roots of a trivialised line there is an invertible
half-twisted D-module.** -/
theorem exists_isTensorOf_mem_halfTwistedProd (e : StackLine.Iso (StackLine.trivial X) L)
    (T : ClassicalPrestack k) :
    ∃ F F' : (QCoh ((squareRootGerbe L).prod T).deRham : SSet.{u + 1}) _⦋0⦌,
      F ∈ (halfTwistedProd L T).obj (op ⦋0⦌) ∧ IsTensorOf (qcohProj _) ![F.1, F'.1]
        (structureSheaf ((squareRootGerbe L).prod T).deRham).1 := by
  obtain ⟨F, F', hF, hF'⟩ := exists_isTensorOf_mem_halfTwisted e
  have hF : F ∈ (negatedSheaves _ (automorphismLoops fun P : (squareRootGerbe L).obj =>
      negHom P)).obj (op ⦋0⦌) := hF
  exact ⟨_, _, range_dmodPullback_negatedSheaves_le (fiberProductFst _ _)
    (fun _ => automorphismLoops_image _ fun _ => rfl) _ ⟨⟨F, hF⟩, rfl⟩, isTensorOf_pullback _ hF'⟩

variable {Y G : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} [GrpObj G]
  [AlgebraicGeometry.IsSeparated Y.hom] {ι : Type u} [Fintype ι]
  {M : StackLine (ClassicalLanglands.bunStack Y G)} {H : ClassicalPrestack k} {ρ : StackLine H}
  {r : (heckeStack Y G ι).toBasedCategory ⥤ᵇ H.toBasedCategory} {T : ClassicalPrestack k}
  (g : T.toBasedCategory ⥤ᵇ (pointsStack Y ι).toBasedCategory)

/-- **On the base-changed Hecke stack there is an invertible D-module twisted by two lines**, when
the line on bundles is trivialised. -/
theorem exists_isTensorOf_mem_heckeTwisted (e : StackLine.Iso (StackLine.trivial _) M)
    (φ : StackLine.Iso ((M.pullback (heckeSource Y G ι)).tensor (ρ.pullback r))
      (M.pullback (heckeModified Y G ι))) :
    ∃ F F' : (QCoh (heckeGerbe M ρ r g).deRham : SSet.{u + 1}) _⦋0⦌,
      F ∈ (heckeTwisted M ρ r g).obj (op ⦋0⦌) ∧
        IsTensorOf (qcohProj _) ![F.1, F'.1] (structureSheaf (heckeGerbe M ρ r g).deRham).1 := by
  obtain ⟨F, F', hF, hF'⟩ := exists_isTensorOf_mem_halfTwistedProd e T
  exact ⟨_, _, range_dmodPullback_heckeGerbeTarget_le M ρ r g φ _ ⟨⟨F, hF⟩, rfl⟩,
    isTensorOf_pullback _ hF'⟩

end LanglandsStatement

end
