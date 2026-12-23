import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohHomotopy
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ElementsPrestack
import Canon.Lemmas.DerivedGeometry.IndProper.AdjointablePoints
import Canon.Lemmas.DerivedGeometry.IndProper.StrictSquares
import Canon.Lemmas.DerivedGeometry.ReducedPoints.Algebra
import Canon.Lemmas.InfinityCat.Corepresenting

/-!
# Left adjoints for crystals along maps of prestacks in groupoids, slice by slice

The morphisms out of a point `v` of a prestack in groupoids `V` form a slice, whose de Rham
prestack has a left fibration to that of `V`; the pullback of `F : W ⟶ V` to it is the slice of
`W` under `v`.  Every affine point of `V_dR` lifts to a slice of a point that maps to the point
under it.  So `F_dR` is universally left adjointable when enough of its slices are.

## Main definitions

* `LanglandsSpectral.sliceTotal F v`, `LanglandsSpectral.sliceMap F v`: the slice of `F` at `v`.

## Main results

* `LanglandsSpectral.isUniversallyLeftAdjointable_deRhamMap_of_slices`: the criterion.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite InfinityCat DerivedGeometry

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {W V : ClassicalPrestack k}

/-- The morphisms out of a point `v`, as a prestack in groupoids. -/
abbrev sliceBase (v : V.obj) : ClassicalPrestack k :=
  ClassicalPrestack.elementsPrestack V (coyoneda.obj (op v))

/-- The points `w` of `W` with a morphism `v ⟶ F w`. -/
abbrev sliceTotal (F : W.toBasedCategory ⥤ᵇ V.toBasedCategory) (v : V.obj) : ClassicalPrestack k :=
  ClassicalPrestack.elementsPrestack W (F.toFunctor ⋙ coyoneda.obj (op v))

/-- The slice of `F` at `v`. -/
def sliceMap (F : W.toBasedCategory ⥤ᵇ V.toBasedCategory) (v : V.obj) :
    (sliceTotal F v).toBasedCategory ⥤ᵇ (sliceBase v).toBasedCategory where
  toFunctor := InfinityCat.elementsBaseMap F.toFunctor (coyoneda.obj (op v))
  w := by
    change InfinityCat.elementsBaseMap F.toFunctor (coyoneda.obj (op v)) ⋙
        CategoryOfElements.π (coyoneda.obj (op v)) ⋙ V.p =
      CategoryOfElements.π (F.toFunctor ⋙ coyoneda.obj (op v)) ⋙ W.p
    exact congrArg (CategoryOfElements.π (F.toFunctor ⋙ coyoneda.obj (op v)) ⋙ ·) F.w

/-- The square of the slice of `F` commutes on de Rham prestacks. -/
theorem deRhamMap_sliceMap_comp (F : W.toBasedCategory ⥤ᵇ V.toBasedCategory) (v : V.obj) :
    ClassicalPrestack.deRhamMap (sliceMap F v) ≫
        ClassicalPrestack.deRhamMap (ClassicalPrestack.elementsProj V (coyoneda.obj (op v))) =
      ClassicalPrestack.deRhamMap (ClassicalPrestack.elementsProj W _) ≫
        ClassicalPrestack.deRhamMap F :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext rfl)

/-- The slice of `F` is its strict pullback on points. -/
theorem isPullback_pointsMap_sliceMap (F : W.toBasedCategory ⥤ᵇ V.toBasedCategory) (v : V.obj) :
    IsPullback (ClassicalPrestack.pointsMap (sliceMap F v))
      (ClassicalPrestack.pointsMap (ClassicalPrestack.elementsProj W _))
      (ClassicalPrestack.pointsMap (ClassicalPrestack.elementsProj V (coyoneda.obj (op v))))
      (ClassicalPrestack.pointsMap F) :=
  (InfinityCat.isPullback_nerve_elementsBaseMap F.toFunctor (coyoneda.obj (op v))).flip

variable [Algebra ℚ k] [InnerFibration (moduleFamilyProj k)]
  [SSet.Quasicategory (moduleFamily k)]

/-- A strict pullback along a second map that is a left fibration on points maps to the fibre
product by paths by a pointwise equivalence. -/
theorem isPointwiseEquivalence_lift_right {X U T Y : Prestack k} {f : X ⟶ Y} {g : U ⟶ Y}
    {a : T ⟶ X} {b : T ⟶ U} (hg : SSet.leftFibrations g.hom.left)
    (h : IsPullback a.hom.left b.hom.left f.hom.left g.hom.left) (w : a ≫ f = b ≫ g) :
    Prestack.IsPointwiseEquivalence (Prestack.fibreProduct.lift a b w) := by
  obtain ⟨Q, p, q, s, hp, hq, hsp, hsq⟩ := InfinityCat.pathFibreProduct.exists_trivialSpan_right
    a.hom b.hom U.property Y.property hg h (congrArg InducedCategory.Hom.hom w)
  have hQ : SSet.leftFibrations Q.hom := by
    rw [← Over.w p]
    exact leftHornInclusions.rlp.comp_mem _ _
      (fun _ _ i hi => hp i (by
        cases hi; exact MorphismProperty.monomorphisms.infer_property _)) T.property
  let Q' : Prestack k := ⟨Q, hQ⟩
  let p' : Q' ⟶ T := ObjectProperty.homMk p
  let q' : Q' ⟶ Prestack.fibreProduct f g := ObjectProperty.homMk q
  let s' : T ⟶ Q' := ObjectProperty.homMk s
  rw [show Prestack.fibreProduct.lift a b w = s' ≫ q' from ObjectProperty.hom_ext _ hsq.symm]
  exact (Prestack.isPointwiseEquivalence_of_section (p := p')
    (ObjectProperty.hom_ext _ hsp) hp).comp
    (Prestack.isPointwiseEquivalence_of_rlp hq)

/-- **Universal left adjointability, slice by slice**: it suffices that every point of `V` over a
reduced algebra receives a morphism from a point whose slice of `F` has it. -/
theorem isUniversallyLeftAdjointable_deRhamMap_of_slices
    (F : W.toBasedCategory ⥤ᵇ V.toBasedCategory)
    (h : ∀ x : V.obj, IsReduced (V.p.obj x) → ∃ v : V.obj, Nonempty (v ⟶ x) ∧
      Prestack.IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap (sliceMap F v))) :
    Prestack.IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap F) := by
  rw [Prestack.isUniversallyLeftAdjointable_iff_forall]
  intro A t
  have := animatedAlgebras.quasicategory k
  obtain ⟨p, hp⟩ : ∃ p, (Prestack.Hom.points t).app (op ⦋0⦌) (Prestack.Spec.identityPoint A) = p :=
    ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, nerveEquiv ((ClassicalPrestack.deRhamPoints V).app (op ⦋0⦌) p) = x :=
    ⟨_, rfl⟩
  have hred : IsReduced (V.p.obj x) := by
    have h₀ := congrArg nerveEquiv p.2
    subst hx
    refine (show V.p.obj _ = _ from h₀).symm ▸ ?_
    exact ReducedPoints.isReduced_quotient_nilradical
  obtain ⟨v, ⟨m⟩, hv⟩ := h x hred
  let s := ClassicalPrestack.elementsProj V (coyoneda.obj (op v))
  have hs := ClassicalPrestack.leftFibrations_pointsMap_elementsProj V (coyoneda.obj (op v))
  obtain ⟨q, -, hq⟩ := Types.exists_of_isPullback
    ((ClassicalPrestack.isPullback_deRhamPoints s).map ((evaluation _ _).obj (op ⦋0⦌)))
    (show (sliceBase v).points _⦋0⦌ from
      nerveEquiv.symm (⟨x, m⟩ : (coyoneda.obj (op v)).Elements)) p
    (nerveEquiv.injective (show x = _ from hx.symm))
  obtain ⟨φ, hφ, -⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial
    (ClassicalPrestack.leftFibrations_points_deRhamMap s hs) (Prestack.Hom.points t)
    (HomInitial.isStronglyInitial_identity A) q (hq.trans hp.symm)
  let t₀ : Prestack.Spec A ⟶ (sliceBase v).deRham := ObjectProperty.homMk (Over.homMk φ
    ((congrArg (φ ≫ ·) (Prestack.Hom.points_proj (ClassicalPrestack.deRhamMap s)).symm).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ V.deRham.proj) hφ).trans (Prestack.Hom.points_proj t)))))
  rw [← (ObjectProperty.hom_ext _ (Over.OverMorphism.ext hφ) :
    t₀ ≫ ClassicalPrestack.deRhamMap s = t)]
  have hsq : IsPullback
      (Prestack.Hom.points (ClassicalPrestack.deRhamMap (ClassicalPrestack.elementsProj W
        (F.toFunctor ⋙ coyoneda.obj (op v)))))
      (Prestack.Hom.points (ClassicalPrestack.deRhamMap (sliceMap F v)))
      (Prestack.Hom.points (ClassicalPrestack.deRhamMap F))
      (Prestack.Hom.points (ClassicalPrestack.deRhamMap s)) :=
    ClassicalPrestack.isPullback_points_deRhamMap (isPullback_pointsMap_sliceMap F v).flip
      (deRhamMap_sliceMap_comp F v).symm
  have hκ := isPointwiseEquivalence_lift_right
    (ClassicalPrestack.leftFibrations_points_deRhamMap s hs) hsq (deRhamMap_sliceMap_comp F v).symm
  refine Prestack.HasKeptUniversalArrows.of_snd ((Prestack.hasKeptUniversalArrows_comp_iff
    hκ _ t₀).1 ?_)
  rw [Prestack.fibreProduct.lift_snd]
  exact Prestack.isUniversallyLeftAdjointable_iff_forall.1 hv A t₀

end LanglandsSpectral
