/-
The simple summands of the units in a cone of base changes with a universal character.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Points.Coefficients
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Points.Numbered
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Points.Value

/-!
# The simple summands of the units in a cone

Let `π : E ⥤ F` be a dominant functor of symmetric multifusion categories, with a universal
character of an algebra `A` of `E`.  A cone of base changes consists of a multifusion 2-category
with centre `E` and a family of multifusion 2-categories with centre `sVect` over a model of
`Spec E`.  If `A` has a universal character along the central functor of the source of the cone,
then the simple summands of the units in the family are the points of `Spec F`.

## Main definitions

* `FurtherProofs.MultifusionClassification.pointCharacter`: the character of a point of `Spec F`.
* `FurtherProofs.MultifusionClassification.BaseChangeCone.pushLeg`: the images of morphisms to the
  unit in the family.
* `FurtherProofs.MultifusionClassification.BaseChangeCone.Corresponds`: universal characters of
  the source and numberings of the simple summands that correspond.

## Main results

* `FurtherProofs.MultifusionClassification.BaseChangeCone.exists_numbering`: every universal
  character corresponds to a numbering.
-/

universe w u v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory HigherFusion TensorCat

open scoped MonObj Obj

namespace FurtherProofs.MultifusionClassification

/-! ### Restriction of central functors -/

section

variable {k : Type w} [Field k] {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [BraidedCategory E] {E' : Type u₂} [Category.{v₂} E'] [Preadditive E']
  [Linear k E'] [MonoidalCategory E'] [BraidedCategory E'] {t t' : E ⥤ E'} [t.Braided] [t.Additive]
  [t.Linear k] [t'.Braided] [t'.Additive] [t'.Linear k] {X Y : CentralCat.{w, u} k (Fin 1) E'}
  {a : E}

/-- The image of a morphism to the unit does not change under restriction. -/
theorem pushCentral_restrictOver (Φ : X ⟶ Y)
    (f : (X.central.fn 0).obj (t.obj a) ⟶ 𝟙_ (X.toGrayCat.EndUnit 0)) :
    pushCentral (a := a) ((restrictOver t).map Φ) f = pushCentral Φ f := by
  refine (cancel_epi ((Φ.compat.iso 0).hom.app (t.obj a))).1 ?_
  refine Eq.trans ?_ (hom_comp_push (Φ.functor.endMap 0) (Φ.compat.iso 0) f).symm
  refine Eq.trans ?_ (hom_comp_push (Φ.functor.endMap 0) (restrictIso t Φ 0) f)
  exact congrArg (· ≫ _) (restrictIso_app t Φ 0 a).symm

/-- The image of a morphism to the unit under a change of the functor. -/
theorem map_comp_pushCentral_restrictOverMap (u : t ≅ t') [NatTrans.IsMonoidal u.hom]
    (f : (X.central.fn 0).obj (t.obj a) ⟶ 𝟙_ (X.toGrayCat.EndUnit 0)) :
    (X.central.fn 0).map (u.hom.app a) ≫
      pushCentral (X := restricted t X) (a := a) ((restrictOverMap u).app X) f = f := by
  refine (congrArg (· ≫ _) (changeIso_app u X 0 a).symm).trans ?_
  refine (hom_comp_push (LinearGrayCat.Functor.endMap (𝟙 X.toGrayCat) 0) (changeIso u X 0)
    f).trans ?_
  exact Category.comp_id f

end

variable {k : Type u} [Field k] {E F : Type (u + 1)} [Category.{u} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [SymmetricCategory E] [Category.{u} F] [Preadditive F] [Linear k F]
  [MonoidalCategory F] [SymmetricCategory F]

/-! ### The characters of the points -/

section

variable {π : E ⥤ F} [π.Braided] [π.Additive] [π.Linear k] {A : E} [MonObj A]
  (e : UniversalCharacter π A) {t t' : SuperFiberFunctor k E}

/-- The character of a point of `Spec F`. -/
def pointCharacter (x : CostructuredArrow (SuperFiberFunctor.restrict (k := k) π) t) :
    t.functor.obj A ⟶ 𝟙_ (SuperVec k).1 :=
  push (J := π) x.left.functor x.hom.iso e.hom

theorem one_comp_pointCharacter
    (x : CostructuredArrow (SuperFiberFunctor.restrict (k := k) π) t) :
    η[t.functor.obj A] ≫ pointCharacter e x = 𝟙 _ :=
  (Category.assoc _ _ _).trans (push_one _ _ x.hom.isMonoidal e.one)

theorem mul_comp_pointCharacter
    (x : CostructuredArrow (SuperFiberFunctor.restrict (k := k) π) t) :
    μ[t.functor.obj A] ≫ pointCharacter e x =
      (pointCharacter e x ⊗ₘ pointCharacter e x) ≫ (λ_ _).hom :=
  (Category.assoc _ _ _).trans (push_mul _ _ x.hom.isMonoidal e.mul)

/-- The characters are natural. -/
theorem pointCharacter_map (f : t ⟶ t')
    {x : CostructuredArrow (SuperFiberFunctor.restrict (k := k) π) t}
    {y : CostructuredArrow (SuperFiberFunctor.restrict (k := k) π) t'}
    (g : (CostructuredArrow.map f).obj x ⟶ y) :
    f.iso.hom.app A ≫ pointCharacter e y = pointCharacter e x := by
  have h1 : g.left.iso.hom.app (π.obj A) ≫ y.hom.iso.hom.app A =
      x.hom.iso.hom.app A ≫ f.iso.hom.app A :=
    congrArg (fun t : SuperFiberFunctor.Hom _ _ => t.iso.hom.app A) (CostructuredArrow.w g)
  have h2 : x.left.functor.map e.hom ≫ g.left.iso.hom.app (𝟙_ F) =
    g.left.iso.hom.app (π.obj A) ≫ y.left.functor.map e.hom := g.left.iso.hom.naturality e.hom
  have h3 : g.left.iso.hom.app (𝟙_ F) ≫ Functor.OplaxMonoidal.η y.left.functor =
      Functor.OplaxMonoidal.η x.left.functor := isMonoidal_comp_η _ g.left.isMonoidal
  refine (cancel_epi (x.hom.iso.hom.app A)).1 ?_
  refine Eq.trans ?_ (hom_comp_push (J := π) x.left.functor x.hom.iso e.hom).symm
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ pointCharacter e y) h1.symm)).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (g.left.iso.hom.app (π.obj A) ≫ ·)
    (hom_comp_push (J := π) y.left.functor y.hom.iso e.hom)).trans ?_)
  rw [← h3, reassoc_of% h2]

/-- Isomorphic points have the same character. -/
theorem pointCharacter_eq_of_hom
    {x y : CostructuredArrow (SuperFiberFunctor.restrict (k := k) π) t} (g : x ⟶ y) :
    pointCharacter e x = pointCharacter e y := by
  have h := pointCharacter_map e (𝟙 t) (x := x) (y := y) (CostructuredArrow.homMk g.left (by simp))
  exact h.symm.trans (Category.id_comp _)

end

/-! ### Morphisms to the unit in a cone -/

namespace BaseChangeCone

variable {P : FreeModel k E} (X : BaseChangeCone P)

/-- The central functor of the source. -/
abbrev base := X.source.toCentralCat.central.fn 0

/-- The image in the family of a morphism to the unit of the source. -/
def pushLeg {a : E} (f : X.base.obj a ⟶ 𝟙_ (X.source.toCentralCat.toGrayCat.EndUnit 0))
    (p : P.Obj) : (X.target.obj p).central.obj ((P.fiber.obj p).functor.obj a) ⟶
      𝟙_ ((X.target.obj p).toCentralCat.toGrayCat.EndUnit 0) :=
  pushCentral (Y := (restrictFamily P X.target).obj p) (a := a) (X.leg p) f

theorem map_comp_pushLeg {a b : E} (g : a ⟶ b)
    (f : X.base.obj b ⟶ 𝟙_ (X.source.toCentralCat.toGrayCat.EndUnit 0)) (p : P.Obj) :
    (X.target.obj p).central.map ((P.fiber.obj p).functor.map g) ≫ X.pushLeg f p =
      X.pushLeg (X.base.map g ≫ f) p :=
  map_comp_push ((X.leg p).functor.endMap 0) ((X.leg p).compat.iso 0) g f

/-- The images are natural. -/
theorem map_pushLeg {a : E} (f : X.base.obj a ⟶ 𝟙_ (X.source.toCentralCat.toGrayCat.EndUnit 0))
    {p q : P.Obj} (g : p ⟶ q) :
    (X.target.obj q).central.map ((P.fiber.map g).iso.hom.app a) ≫ X.pushLeg f q =
      pushCentral (X.target.map g).1 (X.pushLeg f p) := by
  have h : X.pushLeg f q = pushCentral (X := restricted _ (X.target.obj q).toCentralCat) (a := a)
      ((restrictOverMap (P.fiber.map g).iso).app (X.target.obj q).toCentralCat)
        (pushCentral (a := a) ((restrictOver (P.fiber.obj p).functor).map (X.target.map g).1)
          (pushCentral (X.leg p) f)) := by
    refine (congrArg (fun t => pushCentral t f) (X.leg_map g).symm).trans ?_
    exact (pushCentral_comp (X.leg p) _ f).trans (pushCentral_comp _ _ _)
  rw [h]
  exact (map_comp_pushCentral_restrictOverMap _ _).trans (pushCentral_restrictOver _ _)

/-- The values are natural. -/
theorem unitMap_unitValue {a : E}
    (f : X.base.obj a ⟶ 𝟙_ (X.source.toCentralCat.toGrayCat.EndUnit 0))
    {p q : P.Obj} (g : p ⟶ q) (b : 𝟙_ (SuperVec k).1 ⟶ (P.fiber.obj p).functor.obj a) :
    SuperMultifusion.unitMap (X.target.map g) (unitValue _ (X.pushLeg f p) b) =
      unitValue (X.target.obj q).central (X.pushLeg f q) (b ≫ (P.fiber.map g).iso.hom.app a) := by
  rw [SuperMultifusion.unitMap_unitValue, ← X.map_pushLeg, unitValue_comp]

section

variable {A : E} [MonObj A]
  {χ : X.base.obj A ⟶ 𝟙_ (X.source.toCentralCat.toGrayCat.EndUnit 0)}

/-- The image of a unital morphism in the family is unital. -/
theorem one_pushLeg (h : Functor.LaxMonoidal.ε X.base ≫ X.base.map η[A] ≫ χ = 𝟙 _) (p : P.Obj) :
    Functor.LaxMonoidal.ε (X.target.obj p).central ≫ (X.target.obj p).central.map
      η[(P.fiber.obj p).functor.obj A] ≫ X.pushLeg χ p = 𝟙 _ := by
  refine Eq.trans ?_ (push_one ((X.leg p).functor.endMap 0) ((X.leg p).compat.iso 0)
    ((X.leg p).compat.isMonoidal 0) h)
  rw [Functor.obj.η_def, Functor.map_comp_assoc]
  exact (Category.assoc _ _ _).symm

/-- The image of a multiplicative morphism in the family is multiplicative. -/
theorem mul_pushLeg
    (h : Functor.LaxMonoidal.μ X.base A A ≫ X.base.map μ[A] ≫ χ = (χ ⊗ₘ χ) ≫ (λ_ _).hom)
    (p : P.Obj) : Functor.LaxMonoidal.μ (X.target.obj p).central _ _ ≫
      (X.target.obj p).central.map μ[(P.fiber.obj p).functor.obj A] ≫ X.pushLeg χ p =
        (X.pushLeg χ p ⊗ₘ X.pushLeg χ p) ≫ (λ_ _).hom := by
  refine Eq.trans ?_ (push_mul ((X.leg p).functor.endMap 0) ((X.leg p).compat.iso 0)
    ((X.leg p).compat.isMonoidal 0) h)
  rw [Functor.obj.μ_def, Functor.map_comp_assoc]
  exact (Category.assoc _ _ _).symm

end

variable [IsAlgClosed k] [IsMultifusion k E]

section

variable {A : E} {χ : X.base.obj A ⟶ 𝟙_ (X.source.toCentralCat.toGrayCat.EndUnit 0)}
  (hχ : ∀ Y : E, Function.Bijective fun g : Y ⟶ A => X.base.map g ≫ χ) (p : P.Obj)

include hχ

/-- **The morphisms to the unit in the family**, from values of the central functors. -/
theorem bijective_pushLeg (Y : E) : Function.Bijective
    fun g : (P.fiber.obj p).functor.obj Y ⟶ (P.fiber.obj p).functor.obj A =>
      (X.target.obj p).central.map g ≫ X.pushLeg χ p := by
  obtain ⟨_⟩ := IsMultitensor.rigid (k := k) (C := E)
  obtain ⟨R, _, _, ρ, hρ, -⟩ := exists_unit_algebra k (P.fiber.obj p).functor
  exact (X.isBaseChange p).bijective_pushCentral (A' := Aᘁ) (R' := ᘁR) hχ hρ Y

/-- The elements of the fibre of the algebra are the endomorphisms of the identity of the unit. -/
theorem bijective_unitValue : Function.Bijective (unitValue (X.target.obj p).central
    (R := (P.fiber.obj p).functor.obj A) (X.pushLeg χ p)) := by
  let t := (P.fiber.obj p).functor
  let K := (X.target.obj p).central
  have h1 : unitValue K (R := t.obj A) (X.pushLeg χ p) =
      (Functor.Monoidal.εIso (t ⋙ K)).symm.homFromEquiv ∘
        (fun g : t.obj (𝟙_ E) ⟶ t.obj A => K.map g ≫ X.pushLeg χ p) ∘
          (Functor.Monoidal.εIso t).homFromEquiv := by
    funext a
    simp [unitValue]
  rw [h1]
  exact (Equiv.bijective _).comp ((X.bijective_pushLeg hχ p (𝟙_ E)).comp (Equiv.bijective _))

end

variable {π : E ⥤ F} [π.Braided] [π.Additive] [π.Linear k] {A : E} [MonObj A]
  (e : UniversalCharacter π A) {N : Numbering π P}

/-- A universal character of the source and a numbering of the simple summands of the units in the
family *correspond* if the values at the simple summands are those of the characters of the
points. -/
def Corresponds (χ : UniversalCharacter X.base A) (σ : PointNumbering N X.target) : Prop :=
  ∀ p i (a : 𝟙_ _ ⟶ (P.fiber.obj p).functor.obj A),
    (σ.equiv p i).toFun (unitValue (X.target.obj p).central (X.pushLeg χ.hom p) a) =
      unitScalar k (SuperVec k).1 (a ≫ pointCharacter e (N.point i))

variable {X}

omit [IsMultifusion k E] in
/-- Corresponding universal characters and numberings are moved along morphisms of cones. -/
theorem Corresponds.map {Y : BaseChangeCone P} (f : X ⟶ Y) {χ : UniversalCharacter X.base A}
    {σ : PointNumbering N X.target} (h : X.Corresponds e χ σ) :
    Y.Corresponds e ((characters k A).map f.source χ) (σ.map f.target) := fun p i a => by
  refine Eq.trans ?_ (h p i a)
  have h1 : Y.pushLeg (UniversalCharacter.hom ((characters k A).map f.source χ)) p =
      pushCentral (f.target.app p).1 (X.pushLeg χ.hom p) := by
    refine (pushCentral_comp f.source.1 (Y.leg p) χ.hom).symm.trans ?_
    refine (congrArg (fun t => pushCentral t χ.hom) (f.leg_comp p).symm).trans ?_
    exact (pushCentral_comp _ _ _).trans (pushCentral_restrictOver _ _)
  rw [h1, ← SuperMultifusion.unitMap_unitValue]
  exact σ.map_toFun f.target p i _

/-- The numbering that corresponds to a universal character is unique. -/
theorem Corresponds.eq_numbering {χ : UniversalCharacter X.base A} {σ τ : PointNumbering N X.target}
    (h : X.Corresponds e χ σ) (h' : X.Corresponds e χ τ) : σ = τ :=
  PointNumbering.ext_toFun fun p i a => by
    obtain ⟨a, rfl⟩ := (X.bijective_unitValue χ.bijective p).2 a
    rw [h, h']

variable (X) [IsCommMonObj A] [CharZero k] [IsMultifusion k F]

/-- **The simple summands of the units in a cone with a universal character** are the points of
`Spec F`. -/
theorem exists_numbering (hπ : IsDominant π) (N : Numbering π P)
    (χ : UniversalCharacter X.base A) :
    ∃ σ : PointNumbering N X.target, X.Corresponds e χ σ := by
  have hb (p : P.Obj) := X.bijective_unitValue χ.bijective p
  choose c hc using fun (p : P.Obj) (i : Fin ((N.sheets.obj p).last + 1)) =>
    (X.target.obj p).exists_point (X.one_pushLeg χ.one p) (X.mul_pushLeg χ.mul p) (hb p)
      (one_comp_pointCharacter e (N.point i)) (mul_comp_pointCharacter e (N.point i))
  have hc' (p : P.Obj) : Function.Bijective (c p) := by
    refine ⟨fun i j hij => ?_, fun χ' => ?_⟩
    · have h1 : pointCharacter e (N.point i) = pointCharacter e (N.point j) :=
        hom_ext_of_simple k fun a => (unitScalar k (SuperVec k).1).injective
          ((hc p i a).symm.trans ((congrArg (fun t : (X.target.obj p).Point => t.toFun _) hij).trans
            (hc p j a)))
      obtain ⟨f⟩ := nonempty_iso_of_evaluation k π hπ e.bijective h1
      exact N.eq_of_hom f.hom
    · obtain ⟨ξ, hξ₁, hξ₂, hξ⟩ := (X.target.obj p).exists_character_of_point
        (X.one_pushLeg χ.one p) (X.mul_pushLeg χ.mul p) two_ne_zero χ'
      have hE : ∀ X : E, ∃ Y : E, Nonempty (ExactPairing X Y) := fun X => by
        obtain ⟨_⟩ := IsMultitensor.rigid (k := k) (C := E)
        exact ⟨Xᘁ, ⟨inferInstance⟩⟩
      have := IsMultitensor.monoidalPreadditiveB (k := k) (C := E)
      have := IsMultitensor.monoidalLinear (k := k) (C := E)
      have := IsMultitensor.monoidalPreadditiveB (k := k) (C := F)
      have := IsMultitensor.monoidalPreadditiveB (k := k) (C := (SuperVec k).1)
      have : Limits.HasFiniteBiproducts (SuperVec k).1 := IsLocallyFinite.hasFiniteBiproducts k _
      have : IsIdempotentComplete (SuperVec k).1 :=
        SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite (k := k)
      have := (P.fiber.obj p).linear.1
      have := (P.fiber.obj p).linear.2
      obtain ⟨G, _, hGa, hGl, -, i, hi, hi'⟩ := exists_extension_of_character (k := k) π
        (P.fiber.obj p).functor hE (generates_of_isDominant k hπ) e.hom e.bijective e.one e.mul ξ
        ((Category.assoc _ _ _).symm.trans hξ₁) ((Category.assoc _ _ _).symm.trans hξ₂)
      let G' : SuperFiberFunctor k F := { functor := G, linear := ⟨hGa, hGl⟩ }
      let x : CostructuredArrow (SuperFiberFunctor.restrict (k := k) π) (P.fiber.obj p) :=
        CostructuredArrow.mk (Y := G') { iso := i, isMonoidal := hi }
      have hx : pointCharacter e x = ξ :=
        (congrArg (i.inv.app A ≫ ·) hi'.symm).trans (i.inv_hom_id_app_assoc A ξ)
      obtain ⟨j, ⟨f⟩⟩ := N.exists_hom x
      refine ⟨j, SuperMultifusion.Point.ext_toFun fun a => ?_⟩
      obtain ⟨a, rfl⟩ := (hb p).2 a
      rw [hc, hξ, ← pointCharacter_eq_of_hom e f, hx]
  refine ⟨{
    equiv := fun p => Equiv.ofBijective _ (hc' p)
    equiv_map := fun {p q} f i a => ?_ }, hc⟩
  obtain ⟨a, rfl⟩ := (hb p).2 a
  rw [X.unitMap_unitValue]
  refine (hc q _ _).trans (Eq.trans ?_ (hc p i a).symm)
  rw [Category.assoc, pointCharacter_map e (P.fiber.map f) (N.nonempty_map f i).some]

end BaseChangeCone

end FurtherProofs.MultifusionClassification
