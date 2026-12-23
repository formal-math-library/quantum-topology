import Canon.ClassicalLanglands.DModule.GermRing
import Canon.Lemmas.LanglandsSatake.DiscreteImage.Forms

/-!
# The inverse image of the operators along a map of discrete sets of rational points

For a map `f : ∐_A Spec k ⟶ ∐_B Spec k` a germ of an operator at an image point is a scalar, so
`f⁻¹D` is the sheaf of operators of the source.

## Main definitions

* `LanglandsSatake.DiscreteImage.discreteGermsIso`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace DerivedGeometry
  ClassicalLanglands

namespace LanglandsSatake.DiscreteImage

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {A B : Type u} (f : discretePoints k A ⟶ discretePoints k B)

/-- The germ of a constant operator. -/
def constantGerm {Y : Type u} (z : (discretePoints k Y).left) :
    k →+* TopCat.Presheaf.stalk (C := RingCat.{u})
      (differentialOperatorSheaf (discretePoints k Y)).obj z :=
  (germHom (differentialOperatorSheaf (discretePoints k Y)).obj (V := ⊤) z trivial).comp
    (algebraMap k (differentialOperatorsOn (discretePoints k Y) ⊤))

/-- The germ of a constant operator on any open. -/
theorem germHom_algebraMap {Y : Type u} {V : (discretePoints k Y).left.Opens}
    (z : (discretePoints k Y).left) (hz : z ∈ V) (c : k) :
    germHom (differentialOperatorSheaf (discretePoints k Y)).obj (V := V) z hz
        (algebraMap k (differentialOperatorsOn (discretePoints k Y) V) c) =
      constantGerm z c := by
  refine Eq.trans (congrArg _ ((restrictOperators (discretePoints k Y)
    (le_top : V ≤ ⊤)).commutes c).symm) ?_
  exact TopCat.Presheaf.germ_res_apply (differentialOperatorSheaf (discretePoints k Y)).obj
    (homOfLE le_top) z hz (algebraMap k (differentialOperatorsOn (discretePoints k Y) ⊤) c)

/-- The germ of an operator at a point is its scalar there. -/
theorem germHom_eq_constantGerm {Y : Type u} {V : (discretePoints k Y).left.Opens} {y : Y}
    (hy : component k y ≤ V) (P : differentialOperatorsOn (discretePoints k Y) V) :
    germHom (differentialOperatorSheaf (discretePoints k Y)).obj (V := V) (pointAt y)
        (component_le_iff_mem.1 hy) P =
      constantGerm (pointAt y) (scalarsOn k V P ⟨y, hy⟩) := by
  refine Eq.trans ?_ (germHom_algebraMap (V := component k y) (pointAt y) (pointAt_mem y) _)
  refine (TopCat.Presheaf.germ_res_apply (differentialOperatorSheaf (discretePoints k Y)).obj
    (homOfLE hy) (pointAt y) (pointAt_mem y) P).symm.trans ?_
  exact congrArg _ (restrictOperators_eq_algebraMap P ⟨y, hy⟩)

/-- Constant operators have different germs. -/
theorem constantGerm_injective {Y : Type u} (z : (discretePoints k Y).left) :
    Function.Injective (constantGerm (k := k) z) := by
  obtain ⟨y, rfl⟩ := exists_eq_pointAt z
  intro c d h
  obtain ⟨W, hW, i, i', he⟩ := TopCat.Presheaf.germ_eq
    (differentialOperatorSheaf (discretePoints k Y)).obj (U := ⊤) (V := ⊤) (pointAt y)
    trivial trivial _ _ h
  have hle : component k y ≤ W := component_le_iff_mem.2 hW
  have he' := congrArg (fun P => scalarsOn k W P ⟨y, hle⟩) he
  change scalarsOn k W (restrictOperators _ i.le (algebraMap k _ c)) ⟨y, hle⟩ =
    scalarsOn k W (restrictOperators _ i'.le (algebraMap k _ d)) ⟨y, hle⟩ at he'
  rw [AlgHom.commutes, AlgHom.commutes] at he'
  change operatorValue k y (restrictOperators _ hle (algebraMap k _ c)) =
    operatorValue k y (restrictOperators _ hle (algebraMap k _ d)) at he'
  rwa [AlgHom.commutes, AlgHom.commutes, operatorValue_algebraMap, operatorValue_algebraMap]
    at he'

/-- The point of the index set of a point of an open. -/
def pointOf {U : (discretePoints k A).left.Opens} (x : U) : PointsIn k U :=
  (exists_pointsIn x.2).choose

theorem eq_pointAt_pointOf {U : (discretePoints k A).left.Opens} (x : U) :
    x.1 = pointAt (pointOf x).1 :=
  (exists_pointsIn x.2).choose_spec

theorem pointOf_eq {U : (discretePoints k A).left.Opens} {x : U} {a : PointsIn k U}
    (h : x.1 = pointAt a.1) : pointOf x = a :=
  Subtype.ext (pointAt_injective ((eq_pointAt_pointOf x).symm.trans h))

/-- The germs at the image points of an operator, the constants of its scalars. -/
def discreteGerms (U : (discretePoints k A).left.Opens) :
    differentialOperatorsOn (discretePoints k A) U →+*
      germSubring f.left.base (differentialOperatorSheaf (discretePoints k B)).obj U :=
  RingHom.codRestrict
    (RingHom.pi fun x : U => (constantGerm (f.left.base x.1)).comp
      ((Pi.evalRingHom (fun _ : PointsIn k U => k) (pointOf x)).comp (scalarsOn k U))) _
    fun P x hx => by
      have hmem : x ∈ component k (pointOf ⟨x, hx⟩).1 := by
        have h : x = pointAt (pointOf ⟨x, hx⟩).1 := eq_pointAt_pointOf ⟨x, hx⟩
        generalize (pointOf ⟨x, hx⟩).1 = a at h ⊢
        subst h
        exact pointAt_mem a
      refine ⟨component k (pointOf ⟨x, hx⟩).1, ⊤, algebraMap k
        (differentialOperatorsOn (discretePoints k B) ⊤) (scalarsOn k U P (pointOf ⟨x, hx⟩)),
        hmem, (pointOf ⟨x, hx⟩).2, fun _ _ => trivial, fun y hy => ?_⟩
      obtain ⟨a, ha⟩ := exists_pointsIn hy
      have : pointOf (⟨y, (pointOf ⟨x, hx⟩).2 hy⟩ : U) = pointOf ⟨x, hx⟩ :=
        pointOf_eq (ha.trans (congrArg pointAt ((component_le_component_iff k).1 a.2)))
      change constantGerm (f.left.base y) (scalarsOn k U P (pointOf _)) = _
      rw [this]
      rfl

theorem discreteGerms_apply {U : (discretePoints k A).left.Opens}
    (P : differentialOperatorsOn (discretePoints k A) U) (x : U) :
    (discreteGerms f U P).1 x = constantGerm (f.left.base x.1) (scalarsOn k U P (pointOf x)) :=
  rfl

theorem discreteGerms_restrict {U U' : (discretePoints k A).left.Opens} (h : U' ≤ U)
    (P : differentialOperatorsOn (discretePoints k A) U) :
    discreteGerms f U' (restrictOperators _ h P) =
      germRestrict f.left.base (differentialOperatorSheaf (discretePoints k B)).obj h
        (discreteGerms f U P) := by
  refine Subtype.ext (funext fun x => ?_)
  change constantGerm _ (scalarsOn k U P ⟨(pointOf x).1, (pointOf x).2.trans h⟩) =
    constantGerm _ (scalarsOn k U P (pointOf ⟨x.1, h x.2⟩))
  rw [pointOf_eq (x := (⟨x.1, h x.2⟩ : U)) (a := ⟨(pointOf x).1, (pointOf x).2.trans h⟩)
    (eq_pointAt_pointOf x)]

theorem discreteGerms_bijective (U : (discretePoints k A).left.Opens) :
    Function.Bijective (discreteGerms f U) := by
  refine ⟨fun P Q h => (scalarsOn_bijective U).1 (funext fun a => ?_), fun s => ?_⟩
  · have h' := congrArg (fun t : germSubring f.left.base
      (differentialOperatorSheaf (discretePoints k B)).obj U =>
        t.1 ⟨pointAt a.1, component_le_iff_mem.1 a.2⟩) h
    change constantGerm _ (scalarsOn k U P (pointOf _)) =
      constantGerm _ (scalarsOn k U Q (pointOf _)) at h'
    rw [pointOf_eq (x := (⟨pointAt a.1, component_le_iff_mem.1 a.2⟩ : U)) (a := a) rfl] at h'
    exact constantGerm_injective _ h'
  · have hs : ∀ a : PointsIn k U, ∃ c, s.1 ⟨pointAt a.1, component_le_iff_mem.1 a.2⟩ =
        constantGerm (f.left.base (pointAt a.1)) c := fun a => by
      obtain ⟨W, V, r, hW, hU, hV, he⟩ := s.2 _ (component_le_iff_mem.1 a.2)
      have hb : component k (pointMap f a.1) ≤ V :=
        component_pointMap_le f (component_le_iff_mem.2 (hV hW))
      refine ⟨scalarsOn k V r ⟨pointMap f a.1, hb⟩, (he _ hW).trans ?_⟩
      have key : ∀ (z : (discretePoints k B).left) (hz : z ∈ V), z = pointAt (pointMap f a.1) →
          germHom (differentialOperatorSheaf (discretePoints k B)).obj (V := V) z hz r =
            constantGerm z (scalarsOn k V r ⟨pointMap f a.1, hb⟩) := by
        rintro z hz rfl
        exact germHom_eq_constantGerm hb r
      exact key _ _ (base_pointAt f a.1)
    choose c hc using hs
    obtain ⟨P, hP⟩ := (scalarsOn_bijective U).2 c
    refine ⟨P, Subtype.ext (funext fun x => ?_)⟩
    rw [discreteGerms_apply, hP]
    obtain ⟨a, ha⟩ := exists_pointsIn x.2
    rw [pointOf_eq ha, show x = ⟨pointAt a.1, component_le_iff_mem.1 a.2⟩ from Subtype.ext ha]
    exact (hc a).symm

/-- The map of sheaves of rings from the operators of the source. -/
def discreteGermsHom : differentialOperatorSheaf (discretePoints k A) ⟶
    ((Opens.map (𝟙 (discretePoints k A).left.toTopCat)).sheafPushforwardContinuous RingCat.{u}
      (Opens.grothendieckTopology (discretePoints k A).left.toTopCat)
      (Opens.grothendieckTopology (discretePoints k A).left.toTopCat)).obj
      (inverseImageRing f.left.base (differentialOperatorSheaf (discretePoints k B)).obj) :=
  ⟨{ app := fun U => RingCat.ofHom (discreteGerms f U.unop)
     naturality := fun _ _ i =>
       RingCat.hom_ext (RingHom.ext fun P => discreteGerms_restrict f i.unop.le P) }⟩

/-- **The inverse image of the operators is the sheaf of operators of the source.** -/
def discreteGermsIso : differentialOperatorSheaf (discretePoints k A) ≅
    inverseImageRing f.left.base (differentialOperatorSheaf (discretePoints k B)).obj :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso <| NatIso.ofComponents
    (fun U => (RingEquiv.ofBijective (discreteGerms f U.unop)
      (discreteGerms_bijective f U.unop)).toRingCatIso)
    fun i => RingCat.hom_ext (RingHom.ext fun P => discreteGerms_restrict f i.unop.le P)

end LanglandsSatake.DiscreteImage
