import Canon.ClassicalLanglands.DModule.Linear
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# D-modules along isomorphisms of schemes

An isomorphism of schemes over `k` conjugates differential operators into differential operators.
So it pushes sheaves of left D-modules forward by a `k`-linear equivalence, which carries the
structure sheaf to the structure sheaf.

## Main definitions

* `DerivedGeometry.transportOperators`: conjugation of operators.
* `DerivedGeometry.transportEquivalence`: the equivalence on sheaves of left D-modules.
* `DerivedGeometry.transportStructureModuleIso`: it keeps `O`.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace DerivedGeometry

/-- The order of a differential operator is invariant under isomorphisms of algebras. -/
theorem IsDifferentialOperatorLE.conj {k A B : Type*} [CommRing k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (e : A ≃ₐ[k] B) {n : ℕ} {P : Module.End k B}
    (h : IsDifferentialOperatorLE B n P) :
    IsDifferentialOperatorLE A n (e.symm.toLinearEquiv.conj P) := by
  induction n generalizing P with
  | zero =>
    intro a m
    change e.symm (P (e (a * m))) = a * e.symm (P (e m))
    rw [map_mul, show P (e a * e m) = e a * P (e m) from h (e a) (e m), map_mul,
      AlgEquiv.symm_apply_apply]
  | succ n ih =>
    intro a
    refine (?_ : scalarCommutator (e.symm.toLinearEquiv.conj P) a =
      e.symm.toLinearEquiv.conj (scalarCommutator P (e a))) ▸ ih (h (e a))
    ext m
    change e.symm (P (e (a * m))) - a * e.symm (P (e m)) =
      e.symm (P (e a * e m) - e a * P (e m))
    simp only [map_sub, map_mul, AlgEquiv.symm_apply_apply]

/-- Pushforwards along mutually inverse maps of sheaves of rings over an equivalence of sites,
the two identities given open by open. -/
def pushforwardEquivalenceOfApp {C D : Type u} [Category.{u} C] [Category.{u} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} (eqv : C ≌ D)
    {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}}
    [Functor.IsContinuous eqv.functor J K] [Functor.IsContinuous eqv.inverse K J]
    (φ : S ⟶ (eqv.functor.sheafPushforwardContinuous RingCat.{u} J K).obj R)
    (ψ : R ⟶ (eqv.inverse.sheafPushforwardContinuous RingCat.{u} K J).obj S)
    (h₁ : ∀ U : Dᵒᵖ, R.obj.map (eqv.counit.app U.unop).op =
      ψ.hom.app U ≫ φ.hom.app (op (eqv.inverse.obj U.unop)))
    (h₂ : ∀ U : Cᵒᵖ, φ.hom.app U ≫ ψ.hom.app (op (eqv.functor.obj U.unop)) ≫
      S.obj.map (eqv.unit.app U.unop).op = 𝟙 (S.obj.obj U)) :
    SheafOfModules.{u} R ≌ SheafOfModules.{u} S :=
  SheafOfModules.pushforwardPushforwardEquivalence eqv φ ψ (NatTrans.ext (funext h₁))
    (NatTrans.ext (funext h₂))

/-- A map of subalgebras as a map of rings. -/
def subalgebraRingHom {k A B : Type u} [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    {S : Subalgebra k A} {T : Subalgebra k B} (f : S →ₐ[k] T) : RingCat.of S ⟶ RingCat.of T :=
  RingCat.ofHom f.toRingHom

variable {k : Type u} [CommRing k] {X Y : Over (Spec (CommRingCat.of k))}

attribute [local instance] sectionsAlgebra

/-- The functions on an open and on its preimage under an isomorphism are the same. -/
def sectionsPullback (f : Y ⟶ X) [IsIso f.left] (V : X.left.Opens) :
    Γ(X.left, V) ≃ₐ[k] Γ(Y.left, f.left ⁻¹ᵁ V) :=
  AlgEquiv.ofBijective
    { __ := (f.left.app V).hom
      commutes' := fun c => by
        change (((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
            X.hom.appLE ⊤ V (le_top.trans_eq X.hom.preimage_top.symm)) ≫ f.left.app V).hom c =
          ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ Y.hom.appLE ⊤ (f.left ⁻¹ᵁ V)
            (le_top.trans_eq Y.hom.preimage_top.symm)).hom c
        rw [Category.assoc, f.left.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
        simp only [Over.w f] }
    (ConcreteCategory.bijective_of_isIso (f.left.app V))

theorem sectionsPullback_apply (f : Y ⟶ X) [IsIso f.left] (V : X.left.Opens)
    (s : Γ(X.left, V)) : sectionsPullback f V s = f.left.app V s :=
  rfl

/-- Pullback of functions commutes with restriction. -/
theorem sectionsPullback_restrictSections (f : Y ⟶ X) [IsIso f.left] {V W : X.left.Opens}
    (h : W ≤ V) (s : Γ(X.left, V)) :
    sectionsPullback f W (restrictSections X h s) =
      restrictSections Y (f.left.preimage_mono h) (sectionsPullback f V s) :=
  ConcreteCategory.congr_hom (f.left.naturality (homOfLE h).op) s

/-- Pulling functions back along an isomorphism and its inverse is restriction. -/
theorem sectionsPullback_sectionsPullback {f : Y ⟶ X} {g : X ⟶ Y} [IsIso f.left] [IsIso g.left]
    (hfg : f ≫ g = 𝟙 Y) (V : Y.left.Opens) (s : Γ(Y.left, V)) :
    sectionsPullback f _ (sectionsPullback g V s) =
      restrictSections Y (show f.left ⁻¹ᵁ (g.left ⁻¹ᵁ V) ≤ V by
        rw [← Scheme.Hom.comp_preimage, ← Over.comp_left, hfg]; rfl) s := by
  have h : f.left ≫ g.left = 𝟙 Y.left := by rw [← Over.comp_left, hfg]; rfl
  have e := Scheme.Hom.congr_app h V
  rw [Scheme.Hom.comp_app, Scheme.Hom.id_app] at e
  refine (ConcreteCategory.congr_hom e s).trans ?_
  exact congrArg (fun i => Y.left.presheaf.map i s) (Subsingleton.elim _ _)

/-- Conjugation by an isomorphism, from the operators on an open containing the preimage of `U`
to the operators on `U`. -/
def transportOperators (f : Y ⟶ X) [IsIso f.left] {T : Y.left.Opens} {U : X.left.Opens}
    (h : f.left ⁻¹ᵁ U ≤ T) : differentialOperatorsOn Y T →ₐ[k] differentialOperatorsOn X U :=
  AlgHom.codRestrict
    ((AlgHom.pi fun V : {V : X.left.Opens // V ≤ U} =>
      ((sectionsPullback f V.1).symm.toLinearEquiv.conjAlgEquiv k).toAlgHom.comp
        (Pi.evalAlgHom k (fun W : {W : Y.left.Opens // W ≤ T} => Module.End k Γ(Y.left, W.1))
          ⟨f.left ⁻¹ᵁ V.1, (f.left.preimage_mono V.2).trans h⟩)).comp
      (differentialOperatorsOn Y T).val)
    _ fun P => ⟨fun V W hWV s => by
      change restrictSections X hWV ((sectionsPullback f V.1).symm
          (P.1 ⟨f.left ⁻¹ᵁ V.1, (f.left.preimage_mono V.2).trans h⟩ (sectionsPullback f V.1 s))) =
        (sectionsPullback f W.1).symm (P.1 ⟨f.left ⁻¹ᵁ W.1, (f.left.preimage_mono W.2).trans h⟩
          (sectionsPullback f W.1 (restrictSections X hWV s)))
      refine (sectionsPullback f W.1).injective ?_
      rw [AlgEquiv.apply_symm_apply, sectionsPullback_restrictSections, AlgEquiv.apply_symm_apply,
        sectionsPullback_restrictSections]
      exact P.2.1 ⟨f.left ⁻¹ᵁ V.1, _⟩ ⟨f.left ⁻¹ᵁ W.1, _⟩ (f.left.preimage_mono hWV) _,
    fun x hx => by
      obtain ⟨y, rfl⟩ := f.left.homeomorph.surjective x
      obtain ⟨W, hW, n, hn⟩ := P.2.2 y (h hx)
      refine ⟨f.left ''ᵁ W, ⟨y, hW, rfl⟩, n, fun V hV => ?_⟩
      exact (hn ⟨_, (f.left.preimage_mono V.2).trans h⟩
        ((f.left.preimage_mono hV).trans (f.left.preimage_image_eq W).le)).conj _⟩

theorem transportOperators_apply (f : Y ⟶ X) [IsIso f.left] {T : Y.left.Opens}
    {U : X.left.Opens} (h : f.left ⁻¹ᵁ U ≤ T) (P : differentialOperatorsOn Y T)
    (V : {V : X.left.Opens // V ≤ U}) (s : Γ(X.left, V.1)) :
    sectionsPullback f V.1 ((transportOperators f h P).1 V s) =
      P.1 ⟨f.left ⁻¹ᵁ V.1, (f.left.preimage_mono V.2).trans h⟩ (sectionsPullback f V.1 s) :=
  (sectionsPullback f V.1).apply_symm_apply _

/-- A conjugated operator on a pulled back function is the operator, pulled back. -/
theorem transportOperators_sectionsPullback {f : Y ⟶ X} {g : X ⟶ Y} [IsIso f.left]
    [IsIso g.left] (hfg : f ≫ g = 𝟙 Y) {T : Y.left.Opens} {U : X.left.Opens}
    (h : f.left ⁻¹ᵁ U ≤ T) (P : differentialOperatorsOn Y T) (W : Y.left.Opens) (hW : W ≤ T)
    (hWU : g.left ⁻¹ᵁ W ≤ U) (s : Γ(Y.left, W)) :
    (transportOperators f h P).1 ⟨g.left ⁻¹ᵁ W, hWU⟩ (sectionsPullback g W s) =
      sectionsPullback g W (P.1 ⟨W, hW⟩ s) := by
  refine (sectionsPullback f _).injective ?_
  rw [transportOperators_apply, sectionsPullback_sectionsPullback hfg,
    sectionsPullback_sectionsPullback hfg]
  exact (P.2.1 ⟨W, hW⟩ ⟨_, _⟩ _ s).symm

/-- Conjugating by an isomorphism and then by its inverse is restriction. -/
theorem transportOperators_transportOperators {f : Y ⟶ X} {g : X ⟶ Y} [IsIso f.left]
    [IsIso g.left] (hfg : f ≫ g = 𝟙 Y) {T U' : Y.left.Opens} {U : X.left.Opens}
    (h : f.left ⁻¹ᵁ U ≤ T) (h' : g.left ⁻¹ᵁ U' ≤ U) (hU : U' ≤ T)
    (P : differentialOperatorsOn Y T) :
    transportOperators g h' (transportOperators f h P) = restrictOperators Y hU P := by
  refine Subtype.ext (funext fun V => LinearMap.ext fun s => ?_)
  refine (sectionsPullback g V.1).injective ?_
  rw [transportOperators_apply, transportOperators_sectionsPullback hfg]
  rfl

variable (e : X ≅ Y)

/-- An isomorphism over `k` is one of schemes. -/
instance isIso_left_hom : IsIso e.hom.left :=
  ((Over.forget _).mapIso e).isIso_hom

/-- The inverse of an isomorphism over `k` is one of schemes. -/
instance isIso_left_inv : IsIso e.inv.left :=
  ((Over.forget _).mapIso e).isIso_inv

/-- The homeomorphism of the underlying spaces, on opens. -/
def transportOpens : Opens Y.left ≌ Opens X.left :=
  Opens.mapMapIso (Scheme.forgetToTop.mapIso ((Over.forget _).mapIso e))

instance : Functor.IsContinuous (transportOpens e).functor (Opens.grothendieckTopology Y.left)
    (Opens.grothendieckTopology X.left) :=
  inferInstanceAs (Functor.IsContinuous (Opens.map e.hom.left.base) _ _)

instance : Functor.IsContinuous (transportOpens e).inverse (Opens.grothendieckTopology X.left)
    (Opens.grothendieckTopology Y.left) :=
  inferInstanceAs (Functor.IsContinuous (Opens.map e.inv.left.base) _ _)

/-- The opens transported forth and back are themselves. -/
theorem inv_preimage_hom_preimage (U : Y.left.Opens) :
    e.inv.left ⁻¹ᵁ (e.hom.left ⁻¹ᵁ U) = U := by
  rw [← Scheme.Hom.comp_preimage, ← Over.comp_left, e.inv_hom_id]
  rfl

/-- Conjugation by `e`, as a map of sheaves of rings from `D_Y` to the direct image of `D_X`. -/
def transportOperatorsMap : differentialOperatorSheaf Y ⟶
    ((transportOpens e).functor.sheafPushforwardContinuous RingCat.{u}
      (Opens.grothendieckTopology Y.left) (Opens.grothendieckTopology X.left)).obj
        (differentialOperatorSheaf X) :=
  ⟨{ app := fun U => subalgebraRingHom
      (transportOperators e.inv (inv_preimage_hom_preimage e U.unop).le)
     naturality := fun _ _ _ =>
      RingCat.hom_ext (RingHom.ext fun _ => Subtype.ext (funext fun _ => rfl)) }⟩

/-- The inverse conjugation. -/
def transportOperatorsMapInv : differentialOperatorSheaf X ⟶
    ((transportOpens e).inverse.sheafPushforwardContinuous RingCat.{u}
      (Opens.grothendieckTopology X.left) (Opens.grothendieckTopology Y.left)).obj
        (differentialOperatorSheaf Y) :=
  transportOperatorsMap e.symm

/-- Pushing sheaves of left D-modules forward along an isomorphism of schemes over `k`: an
equivalence. -/
def transportEquivalence : SheafOfModules.{u} (differentialOperatorSheaf X) ≌
    SheafOfModules.{u} (differentialOperatorSheaf Y) :=
  pushforwardEquivalenceOfApp (transportOpens e) (transportOperatorsMap e)
    (transportOperatorsMapInv e)
    (fun U => RingCat.hom_ext (RingHom.ext fun P =>
      (transportOperators_transportOperators e.hom_inv_id
        (inv_preimage_hom_preimage e.symm U.unop).le
        (inv_preimage_hom_preimage e (e.inv.left ⁻¹ᵁ U.unop)).le
        (inv_preimage_hom_preimage e.symm U.unop).le P).symm))
    fun U => RingCat.hom_ext (RingHom.ext fun P =>
      (congrArg (restrictOperators Y (inv_preimage_hom_preimage e U.unop).ge)
        (transportOperators_transportOperators e.inv_hom_id
          (inv_preimage_hom_preimage e U.unop).le
          (inv_preimage_hom_preimage e.symm (e.hom.left ⁻¹ᵁ U.unop)).le
          (inv_preimage_hom_preimage e U.unop).le P)).trans (Subtype.ext rfl))

/-- Pushing sheaves of left D-modules forward along an isomorphism. -/
abbrev transportModules : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf Y) :=
  SheafOfModules.pushforward (transportOperatorsMap e)

instance : (transportModules e).IsEquivalence :=
  (transportEquivalence e).isEquivalence_functor

instance : (transportModules e).Additive where
  map_add := rfl

instance : Functor.Linear k (transportModules e) where
  map_smul {M N} f c := by
    ext U s
    refine (congrArg (fun P : differentialOperatorsOn X (e.hom.left ⁻¹ᵁ U.unop) =>
      HSMul.hSMul (α := (differentialOperatorSheaf X).obj.obj (op (e.hom.left ⁻¹ᵁ U.unop))) P
        (f.val.app (op (e.hom.left ⁻¹ᵁ U.unop)) s))
      ((transportOperators e.inv (inv_preimage_hom_preimage e U.unop).le).commutes c)).symm

/-- Pushing forward carries `O` to `O`. -/
def transportStructureModuleIso :
    (transportModules e).obj (structureModule X) ≅ structureModule Y :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    { hom := PresheafOfModules.homMk
        { app := fun U => AddCommGrpCat.ofHom
            (sectionsPullback e.hom U.unop).symm.toAddEquiv.toAddMonoidHom
          naturality := fun U V i => by
            ext s
            refine (sectionsPullback e.hom V.unop).injective ?_
            refine ((sectionsPullback e.hom V.unop).apply_symm_apply _).trans ?_
            exact (congrArg (restrictSections X (e.hom.left.preimage_mono i.unop.le))
              ((sectionsPullback e.hom U.unop).apply_symm_apply s)).symm.trans
                (sectionsPullback_restrictSections e.hom i.unop.le _).symm }
        fun U P s => by
          refine (sectionsPullback e.hom U.unop).injective ?_
          refine ((sectionsPullback e.hom U.unop).apply_symm_apply _).trans ?_
          exact (congrArg ((transportOperators e.inv (inv_preimage_hom_preimage e U.unop).le P).1
            ⟨e.hom.left ⁻¹ᵁ U.unop, le_rfl⟩) ((sectionsPullback e.hom U.unop).apply_symm_apply
              s)).symm.trans (transportOperators_sectionsPullback e.inv_hom_id
                (inv_preimage_hom_preimage e U.unop).le P U.unop le_rfl le_rfl _)
      inv := PresheafOfModules.homMk
        { app := fun U => AddCommGrpCat.ofHom
            (sectionsPullback e.hom U.unop).toAddEquiv.toAddMonoidHom
          naturality := fun U V i => by
            ext s
            exact sectionsPullback_restrictSections e.hom i.unop.le s }
        fun U P s => (transportOperators_sectionsPullback e.inv_hom_id
          (inv_preimage_hom_preimage e U.unop).le P U.unop le_rfl le_rfl s).symm
      hom_inv_id := by ext U s; exact (sectionsPullback e.hom U.unop).apply_symm_apply s
      inv_hom_id := by ext U s; exact (sectionsPullback e.hom U.unop).symm_apply_apply s }

end DerivedGeometry
