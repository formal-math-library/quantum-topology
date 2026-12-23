import Canon.Bridge.Proofs.DerivedGeometry.IndProper.ProjectiveLineAdjointable
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.DeRhamEquivalence
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ToFunctor
import Canon.Lemmas.LanglandsSpectral.HK.Proofs.SliceCriterion
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-!
# Prestacks in groupoids with an initial point on reduced algebras

Let a point `z` of a prestack in groupoids `Z` have exactly one morphism to every point over a
reduced algebra.  Then `Z_dR` is the de Rham prestack of the spectrum of the algebra of `z`.  So a
morphism from `Z` to the slice of a point over a reduced algebra of finite type `R` has universally
left adjointable de Rham map when the algebra of `z` is finite over `R`.

## Main definitions

* `LanglandsSpectral.pointsTo z`: the morphism from the points of the algebra of `z`.
* `LanglandsSpectral.sliceToPoints v`: the algebra map under a morphism out of `v`.

## Main results

* `LanglandsSpectral.isPointwiseEquivalence_deRhamMap_pointsTo`
* `LanglandsSpectral.isUniversallyLeftAdjointable_deRhamMap_of_initial_finite`
* `LanglandsSpectral.isUniversallyLeftAdjointable_deRhamMap_sliceMap_of_finite`
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite InfinityCat AlgebraicGeometry DerivedGeometry

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {Z V W : ClassicalPrestack k} (z : Z.obj)

/-- The chosen pushforward of `z` along a map out of its algebra. -/
def pointLift (a : (coyoneda.obj (op (Z.p.obj z))).Elements) : Z.obj :=
  (Z.exists_lift z a.2).choose

/-- The morphism to the chosen pushforward of `z`. -/
def pointLiftHom (a : (coyoneda.obj (op (Z.p.obj z))).Elements) : z ⟶ pointLift z a :=
  (Z.exists_lift z a.2).choose_spec.choose

theorem obj_pointLift (a : (coyoneda.obj (op (Z.p.obj z))).Elements) :
    Z.p.obj (pointLift z a) = a.1 :=
  @IsHomLift.codomain_eq _ _ _ _ Z.p _ _ _ _ a.2 _ (Z.exists_lift z a.2).choose_spec.choose_spec

theorem map_pointLiftHom (a : (coyoneda.obj (op (Z.p.obj z))).Elements) :
    Z.p.map (pointLiftHom z a) = a.2 ≫ eqToHom (obj_pointLift z a).symm :=
  (@IsHomLift.fac' _ _ _ _ Z.p _ _ _ _ a.2 _
    (Z.exists_lift z a.2).choose_spec.choose_spec).trans (Category.id_comp _)

theorem existsUnique_pointLiftMap {a b : (coyoneda.obj (op (Z.p.obj z))).Elements} (φ : a ⟶ b) :
    ∃! χ : pointLift z a ⟶ pointLift z b,
      Z.p.map χ = eqToHom (obj_pointLift z a) ≫ φ.1 ≫ eqToHom (obj_pointLift z b).symm ∧
        pointLiftHom z a ≫ χ = pointLiftHom z b := by
  refine ClassicalPrestack.existsUnique_factor Z _ _ _ ?_
  have h : a.2 ≫ φ.1 = b.2 := φ.2
  rw [map_pointLiftHom, map_pointLiftHom, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, reassoc_of% h]

/-- The morphism to `Z` from the points of the algebra of `z`. -/
def pointsTo : (ClassicalPrestack.ofFunctor (coyoneda.obj (op (Z.p.obj z)))).toBasedCategory ⥤ᵇ
    Z.toBasedCategory where
  obj := pointLift z
  map φ := (existsUnique_pointLiftMap z φ).choose
  map_id a := ((existsUnique_pointLiftMap z (𝟙 a)).choose_spec.2 _
    ⟨by simp [show (𝟙 a : a ⟶ a).1 = 𝟙 a.1 from rfl], Category.comp_id _⟩).symm
  map_comp {a b c} φ ψ := ((existsUnique_pointLiftMap z (φ ≫ ψ)).choose_spec.2 _ ⟨by
      rw [Z.p.map_comp, (existsUnique_pointLiftMap z φ).choose_spec.1.1,
        (existsUnique_pointLiftMap z ψ).choose_spec.1.1]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      exact congrArg (_ ≫ ·) (Category.assoc _ _ _).symm, by
      rw [reassoc_of% (existsUnique_pointLiftMap z φ).choose_spec.1.2,
        (existsUnique_pointLiftMap z ψ).choose_spec.1.2]⟩).symm
  w := CategoryTheory.Functor.ext (obj_pointLift z)
    fun _ _ φ => (existsUnique_pointLiftMap z φ).choose_spec.1.1

/-- A morphism over the identity of an algebra comes from a vertical one. -/
theorem isHomLift_id_of_map_eq {R : CommAlgCat.{u} k} {x y : Z.obj} (χ : x ⟶ y)
    (hx : Z.p.obj x = R) (hy : Z.p.obj y = R) (h : Z.p.map χ = eqToHom (hx.trans hy.symm)) :
    Z.p.IsHomLift (𝟙 R) χ :=
  IsHomLift.of_fac' Z.p (𝟙 R) χ hx hy (by rw [h, Category.id_comp, eqToHom_trans])

/-- **An initial point on reduced algebras represents the points over them.** -/
theorem isEquivalence_inducedFunctor_pointsTo
    (hz : ∀ y : Z.obj, IsReduced (Z.p.obj y) → Nonempty (z ⟶ y) ∧ Subsingleton (z ⟶ y))
    (R : CommAlgCat.{u} k) (hR : IsReduced R) :
    (Functor.Fiber.inducedFunctor
      (ClassicalPrestack.fiberInclusion_comp_eq (pointsTo z) R)).IsEquivalence := by
  set Φ := Functor.Fiber.inducedFunctor
    (ClassicalPrestack.fiberInclusion_comp_eq (pointsTo z) R)
  have huniq : ∀ {a b : (ClassicalPrestack.ofFunctor (coyoneda.obj (op (Z.p.obj z)))).p.Fiber R}
      (f g : a ⟶ b), f = g := fun {a b} f g => by
    refine Functor.Fiber.hom_ext (CategoryOfElements.ext _ _ _ ?_)
    have hf := f.2
    have hg := g.2
    exact (@IsHomLift.fac' _ _ _ _ _ _ _ _ _ (𝟙 R) _ hf).trans
      (@IsHomLift.fac' _ _ _ _ _ _ _ _ _ (𝟙 R) _ hg).symm
  have : Φ.Faithful := ⟨fun _ => huniq _ _⟩
  have hkey : ∀ (a b : (coyoneda.obj (op (Z.p.obj z))).Elements) (ha : a.1 = R) (hb : b.1 = R)
      (χ : pointLift z a ⟶ pointLift z b), Z.p.IsHomLift (𝟙 R) χ →
        a = b ∧ ∀ (h : a = b), χ = eqToHom (congrArg (pointLift z) h) := by
    intro a b ha hb χ hχ
    obtain ⟨A, f⟩ := a
    obtain ⟨B, g⟩ := b
    obtain rfl : A = R := ha
    obtain rfl : B = A := hb
    have hred : ∀ c : (coyoneda.obj (op (Z.p.obj z))).obj B,
        IsReduced (Z.p.obj (pointLift z ⟨B, c⟩)) :=
      fun c => (obj_pointLift z ⟨B, c⟩).symm ▸ hR
    have e : pointLiftHom z ⟨B, f⟩ ≫ χ = pointLiftHom z ⟨B, g⟩ := (hz _ (hred g)).2.elim _ _
    have hm : Z.p.map χ = eqToHom ((obj_pointLift z ⟨B, f⟩).trans
        (obj_pointLift z ⟨B, g⟩).symm) :=
      (@IsHomLift.fac' _ _ _ _ Z.p _ _ _ _ (𝟙 B) _ hχ).trans (by simp)
    have h := (Z.p.map_comp _ _).symm.trans (congrArg Z.p.map e)
    have h' := ((congrArg₂ (· ≫ ·) (map_pointLiftHom z ⟨B, f⟩) hm).symm.trans h).trans
      (map_pointLiftHom z ⟨B, g⟩)
    simp only [Category.assoc, eqToHom_trans] at h'
    have hfg : f = g := (cancel_mono _).1 h'
    subst hfg
    refine ⟨rfl, fun _ => ?_⟩
    exact (ClassicalPrestack.existsUnique_factor Z (pointLiftHom z ⟨B, f⟩) (pointLiftHom z ⟨B, f⟩)
      (𝟙 _) (Category.comp_id _)).unique ⟨hm.trans (eqToHom_refl _ _), e⟩
        ⟨Z.p.map_id _, Category.comp_id _⟩
  have : Φ.Full := ⟨fun {a b} χ => by
    obtain ⟨h, hχ⟩ := hkey a.1 b.1 a.2 b.2 χ.1 χ.2
    obtain rfl : a = b := Subtype.ext h
    exact ⟨𝟙 a, Functor.Fiber.hom_ext
      ((congrArg Functor.Fiber.fiberInclusion.map (Φ.map_id a)).trans (hχ rfl).symm)⟩⟩
  have : Φ.EssSurj := ⟨fun y => by
    obtain ⟨y, hy⟩ := y
    subst hy
    obtain ⟨m⟩ := (hz y hR).1
    let a : (coyoneda.obj (op (Z.p.obj z))).Elements := ⟨Z.p.obj y, Z.p.map m⟩
    obtain ⟨χ, ⟨hχ, -⟩, -⟩ := ClassicalPrestack.existsUnique_factor Z (pointLiftHom z a) m
      (eqToHom (obj_pointLift z a)) (by
        rw [map_pointLiftHom, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id])
    have : IsIso (Z.p.map χ) := hχ ▸ inferInstance
    have := Z.isStronglyCocartesian χ
    have : IsIso χ := Functor.IsStronglyCocartesian.isIso_of_base_isIso Z.p (Z.p.map χ) χ
    have hl : Z.p.IsHomLift (𝟙 (Z.p.obj y)) χ :=
      isHomLift_id_of_map_eq χ (obj_pointLift z a) rfl hχ
    exact ⟨⟨a, rfl⟩, ⟨{
      hom := ⟨χ, hl⟩
      inv := ⟨(asIso χ).inv, @IsHomLift.lift_id_inv _ _ _ _ Z.p _ _ _ (asIso χ) hl⟩
      hom_inv_id := Functor.Fiber.hom_ext (asIso χ).hom_inv_id
      inv_hom_id := Functor.Fiber.hom_ext (asIso χ).inv_hom_id }⟩⟩⟩
  exact { }

/-- The de Rham map from the points of the algebra of an initial point is a pointwise
equivalence. -/
theorem isPointwiseEquivalence_deRhamMap_pointsTo
    (hz : ∀ y : Z.obj, IsReduced (Z.p.obj y) → Nonempty (z ⟶ y) ∧ Subsingleton (z ⟶ y)) :
    Prestack.IsPointwiseEquivalence (ClassicalPrestack.deRhamMap (pointsTo z)) :=
  ClassicalPrestack.isWeakEquivalence_fibre_deRhamMap (pointsTo z)
    (isEquivalence_inducedFunctor_pointsTo z hz)

/-- Composites of `pointsTo z` into points of an algebra come from a map of algebras. -/
theorem pointsTo_comp_eq {R : CommAlgCat.{u} k}
    (H : Z.toBasedCategory ⥤ᵇ (ClassicalPrestack.ofFunctor (coyoneda.obj (op R))).toBasedCategory) :
    (pointsTo z).comp H = ClassicalPrestack.ofFunctorMap
      (coyoneda.map (ClassicalPrestack.valueAt H z : R ⟶ Z.p.obj z).op) := by
  refine ClassicalPrestack.ext_of_valueAt fun a => ?_
  rw [ClassicalPrestack.valueAt_comp]
  have h : (ClassicalPrestack.valueAt H z : R ⟶ Z.p.obj z) ≫ Z.p.map (pointLiftHom z a) =
      ClassicalPrestack.valueAt H (pointLift z a) :=
    ClassicalPrestack.valueAt_naturality H (pointLiftHom z a)
  change (ClassicalPrestack.valueAt H (pointLift z a) : R ⟶ _) ≫ eqToHom _ =
    ((ClassicalPrestack.valueAt H z : R ⟶ Z.p.obj z) ≫ a.2) ≫ eqToHom _
  refine (congrArg (· ≫ eqToHom _) (h.symm.trans
    (congrArg (_ ≫ ·) (map_pointLiftHom z a)))).trans ?_
  exact (congrArg (· ≫ eqToHom _) rfl).trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_trans _ _)))).trans
      (Category.assoc _ _ _).symm))

/-- A morphism out of `v` goes to its map of algebras. -/
def sliceToPoints (v : V.obj) : (sliceBase v).toBasedCategory ⥤ᵇ
    (ClassicalPrestack.ofFunctor (coyoneda.obj (op (V.p.obj v)))).toBasedCategory :=
  ClassicalPrestack.toFunctor (W := sliceBase v) (F := coyoneda.obj (op (V.p.obj v)))
    (fun s => V.p.map s.2)
    fun {s _} φ => (V.p.map_comp s.2 φ.1).symm.trans (congrArg V.p.map φ.2)

/-- The value of `sliceToPoints v`. -/
theorem valueAt_sliceToPoints (v : V.obj) (s : (sliceBase v).obj) :
    ClassicalPrestack.valueAt (sliceToPoints v) s = V.p.map s.2 :=
  Functor.map_id_apply _ _ _

/-- The slice under a point is the points of its algebra on de Rham prestacks. -/
theorem isPointwiseEquivalence_deRhamMap_sliceToPoints (v : V.obj) :
    Prestack.IsPointwiseEquivalence (ClassicalPrestack.deRhamMap (sliceToPoints v)) := by
  let s : (sliceBase v).obj := (⟨v, 𝟙 v⟩ : (coyoneda.obj (op v)).Elements)
  have hs : ∀ t : (sliceBase v).obj, Nonempty (s ⟶ t) ∧ Subsingleton (s ⟶ t) := fun t =>
    ⟨⟨CategoryOfElements.homMk _ _ t.2 (Category.id_comp _)⟩, ⟨fun f g =>
      CategoryOfElements.ext _ _ _ (((Category.id_comp _).symm.trans f.2).trans
        (g.2.symm.trans (Category.id_comp _)))⟩⟩
  refine (isPointwiseEquivalence_deRhamMap_pointsTo (Z := sliceBase v) s
    fun t _ => hs t).of_comp_left ?_
  change Prestack.IsPointwiseEquivalence
    (ClassicalPrestack.deRhamMap ((pointsTo (Z := sliceBase v) s).comp (sliceToPoints v)))
  rw [pointsTo_comp_eq]
  have e : (ClassicalPrestack.valueAt (sliceToPoints v) s : V.p.obj v ⟶ V.p.obj v) = 𝟙 _ :=
    (valueAt_sliceToPoints v s).trans (V.p.map_id v)
  change Prestack.IsPointwiseEquivalence ((functorDeRham k).map (coyoneda.map _))
  refine (congrArg (fun g => Prestack.IsPointwiseEquivalence ((functorDeRham k).map g))
    ((congrArg (fun g : V.p.obj v ⟶ V.p.obj v => coyoneda.map g.op) e).trans
      (coyoneda.map_id _))).mpr ?_
  exact (congrArg Prestack.IsPointwiseEquivalence ((functorDeRham k).map_id _)).mpr
    (Prestack.isPointwiseEquivalence_id _)

/-- The points of an algebra are those of its spectrum. -/
def coyonedaIsoSchemePoints (R : CommAlgCat.{u} k) :
    coyoneda.obj (op R) ≅
      (Scheme.schemePoints (CommRingCat.of k)).obj ((algSpec (CommRingCat.of k)).obj (op R)) :=
  NatIso.ofComponents (fun S =>
    ((opEquiv (op S) (op R)).symm.trans
      ((algSpec.fullyFaithful (R := CommRingCat.of k)).homEquiv (X := op S) (Y := op R))).toIso)
    fun g => ConcreteCategory.hom_ext _ _ fun f =>
      (algSpec (CommRingCat.of k)).map_comp g.op (f : R ⟶ _).op

/-- The comparison of points commutes with maps of algebras. -/
theorem coyonedaIsoSchemePoints_naturality {R R' : CommAlgCat.{u} k} (θ : R ⟶ R') :
    coyoneda.map θ.op ≫ (coyonedaIsoSchemePoints R).hom =
      (coyonedaIsoSchemePoints R').hom ≫ (Scheme.schemePoints (CommRingCat.of k)).map
        ((algSpec (CommRingCat.of k)).map θ.op) :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun f =>
    (algSpec (CommRingCat.of k)).map_comp (f : R' ⟶ _).op θ.op)

variable {L : Type u} [Field L] [CharZero L]

/-- **Proper maps** to reduced affine schemes of finite type give universally left adjointable
maps on de Rham prestacks of points. -/
theorem isUniversallyLeftAdjointable_functorDeRham_of_isProper
    (R : (reducedFiniteType L).FullSubcategory)
    (X : Over (AlgebraicGeometry.Spec (CommRingCat.of L)))
    (q : X ⟶ (algSpec (CommRingCat.of L)).obj (op R.obj)) (hq : IsProper q.left) :
    Prestack.IsUniversallyLeftAdjointable
      ((functorDeRham L).map ((Scheme.schemePoints (CommRingCat.of L)).map q)) := by
  have := quasicategory_dgAlgebra L
  have : InnerFibration (moduleFamilyProj L) := (isCoCartesianFamily_moduleFamilyProj L).1.1
  have : Quasicategory (moduleFamily L) := quasicategory_moduleFamily L
  obtain ⟨_, _, _, _, _, _, _, _, _, _, -⟩ := Prestack.exists_triangulated_qcohHo (k := L)
  exact Prestack.isUniversallyLeftAdjointable_of_isProper_algSpec
    (fun φ hY' _ => ClosedSupport.isUniversallyLeftAdjointable_schemeDeRham_of_isClosedImmersion φ
      hY') Prestack.isUniversallyLeftAdjointable_projectiveLine
    (fun φ hφ g => hφ.isLeftAdjointableAt_field g)
    (fun {X} hX {ι} _ Y g hg {U} m A t M hM => by
      have := hX.2.1
      have : LocallyOfFinitePresentation X.hom := inferInstance
      exact Prestack.isZero_of_pullback_mapLeft_schemeDeRham g hg m t
        (fun T => Prestack.isStableCategory_qcoh T)
        (fun T => (Prestack.qcoh_stable_cocomplete (isCoCartesianFibration_moduleFamilyProj L)
          exists_isPresentable_moduleCategory (fun R => isStableCategory_moduleCategory R)
          exists_adjunction_baseChange T).2.2) M hM)
    R X q hq

omit [CharZero L] in
/-- The points of an algebra and those of its spectrum agree on de Rham prestacks. -/
theorem isPointwiseEquivalence_functorDeRham_coyonedaIsoSchemePoints (S : CommAlgCat.{u} L) :
    Prestack.IsPointwiseEquivalence
      ((functorDeRham L).map (coyonedaIsoSchemePoints S).hom) :=
  Prestack.isPointwiseEquivalence_of_rlp (by
    have : IsIso (Prestack.Hom.points ((functorDeRham L).map (coyonedaIsoSchemePoints S).hom)) :=
      inferInstanceAs (IsIso ((ObjectProperty.ι _ ⋙ Over.forget _).map
        ((functorDeRham L).map (coyonedaIsoSchemePoints S).hom)))
    exact MorphismProperty.rlp_of_isIso _ _)

/-- **Finite algebras** give universally left adjointable maps on de Rham prestacks of points over
a reduced algebra of finite type. -/
theorem isUniversallyLeftAdjointable_deRhamMap_coyoneda {R R' : CommAlgCat.{u} L}
    (hR : Algebra.FiniteType L R) (hR' : IsReduced R) (θ : R ⟶ R')
    (hθ : θ.hom.toRingHom.Finite) :
    Prestack.IsUniversallyLeftAdjointable ((functorDeRham L).map (coyoneda.map θ.op)) := by
  have hq : IsProper ((algSpec (CommRingCat.of L)).map θ.op).left := by
    change IsProper (AlgebraicGeometry.Spec.map (CommRingCat.ofHom θ.hom.toRingHom))
    have : IsFinite (AlgebraicGeometry.Spec.map (CommRingCat.ofHom θ.hom.toRingHom)) :=
      (IsFinite.SpecMap_iff _).mpr hθ
    infer_instance
  have H := isUniversallyLeftAdjointable_functorDeRham_of_isProper ⟨R, hR, hR'⟩ _
    ((algSpec (CommRingCat.of L)).map θ.op) hq
  have := quasicategory_dgAlgebra L
  have : InnerFibration (moduleFamilyProj L) := (isCoCartesianFamily_moduleFamilyProj L).1.1
  have : Quasicategory (moduleFamily L) := quasicategory_moduleFamily L
  exact H.of_square (isPointwiseEquivalence_functorDeRham_coyonedaIsoSchemePoints R')
    (isPointwiseEquivalence_functorDeRham_coyonedaIsoSchemePoints R) (by
      rw [← Functor.map_comp, ← Functor.map_comp, coyonedaIsoSchemePoints_naturality])

/-- **An initial point finite over the base**: if `Z` has an initial point on reduced algebras
whose algebra is finite over `R` and `S_dR` is that of the points of `R`, reduced of finite type,
then morphisms `Z ⟶ S` have universally left adjointable de Rham maps. -/
theorem isUniversallyLeftAdjointable_deRhamMap_of_initial_finite {Z S : ClassicalPrestack L}
    {R : CommAlgCat.{u} L} (hR : Algebra.FiniteType L R) (hR' : IsReduced R)
    (F : Z.toBasedCategory ⥤ᵇ S.toBasedCategory)
    (q : S.toBasedCategory ⥤ᵇ (ClassicalPrestack.ofFunctor (coyoneda.obj (op R))).toBasedCategory)
    (hq : Prestack.IsPointwiseEquivalence (ClassicalPrestack.deRhamMap q)) (z : Z.obj)
    (hz : ∀ y : Z.obj, IsReduced (Z.p.obj y) → Nonempty (z ⟶ y) ∧ Subsingleton (z ⟶ y))
    (hfin : (ClassicalPrestack.valueAt (F.comp q) z : R ⟶ Z.p.obj z).hom.toRingHom.Finite) :
    Prestack.IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap F) := by
  have := quasicategory_dgAlgebra L
  have : InnerFibration (moduleFamilyProj L) := (isCoCartesianFamily_moduleFamilyProj L).1.1
  have : Quasicategory (moduleFamily L) := quasicategory_moduleFamily L
  have H := isUniversallyLeftAdjointable_deRhamMap_coyoneda hR hR' _ hfin
  change Prestack.IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap
    (ClassicalPrestack.ofFunctorMap _)) at H
  rw [← pointsTo_comp_eq z (F.comp q)] at H
  have H' : Prestack.IsUniversallyLeftAdjointable
      (ClassicalPrestack.deRhamMap (F.comp q)) :=
    Prestack.isUniversallyLeftAdjointable_iff_forall.2 fun A t =>
      (Prestack.hasKeptUniversalArrows_comp_iff
        (isPointwiseEquivalence_deRhamMap_pointsTo z hz) _ t).1
        (Prestack.isUniversallyLeftAdjointable_iff_forall.1 H A t)
  exact H'.of_square (Prestack.isPointwiseEquivalence_id _) hq (Category.id_comp _)

/-- **A finite slice**: when the slice of `F` at a point `v` over a reduced algebra of finite type
has an initial point on reduced algebras whose algebra is finite over that of `v`, its de Rham
map is universally left adjointable. -/
theorem isUniversallyLeftAdjointable_deRhamMap_sliceMap_of_finite {W V : ClassicalPrestack L}
    (F : W.toBasedCategory ⥤ᵇ V.toBasedCategory) (v : V.obj)
    (hv : Algebra.FiniteType L (V.p.obj v)) (hv' : IsReduced (V.p.obj v))
    (z : (sliceTotal F v).obj)
    (hz : ∀ y : (sliceTotal F v).obj, IsReduced ((sliceTotal F v).p.obj y) →
      Nonempty (z ⟶ y) ∧ Subsingleton (z ⟶ y))
    (hfin : (V.p.map z.2).hom.toRingHom.Finite) :
    Prestack.IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap (sliceMap F v)) := by
  refine isUniversallyLeftAdjointable_deRhamMap_of_initial_finite hv hv' (sliceMap F v)
    (sliceToPoints v) (isPointwiseEquivalence_deRhamMap_sliceToPoints v) z hz ?_
  rw [ClassicalPrestack.valueAt_comp,
    valueAt_sliceToPoints]
  exact RingHom.Finite.comp
    (RingHom.Finite.of_surjective _
      (ConcreteCategory.bijective_of_isIso (eqToHom ((sliceMap F v).w_obj z))).2) hfin

end LanglandsSpectral
