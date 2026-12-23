import Canon.ClassicalLanglands.Picard.Maps
import Canon.Lemmas.ClassicalLanglands.Connection.InvertibleTensor
import Canon.Lemmas.ClassicalLanglands.SquareRoot.PullbackComparisons

/-!
# The tensor product map of the Picard stack

A pair of line bundles is first moved to one algebra, by the cocartesian lift of the second along
the equality of the algebras, then multiplied. Morphisms are multiplied through the comparison of
the inverse image of a tensor product, whose compatibility with composites makes this a functor.

## Main results

* `AlgebraicGeometry.LineBundleTensor.tensorFiberHom_comp`: tensor products of morphisms compose.
* `AlgebraicGeometry.LineBundleTensor.exists_tensorPrestackMap`: the tensor product as a map of
  prestacks.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite DerivedGeometry
open AlgebraicGeometry.Scheme.Modules (tensorPullback tensorMap pullbackCompCongrIso)
open scoped CategoryTheory.Bicategory

/-- A morphism equal to another one up to an equality of sources is its composite with the
identification of the sources. -/
theorem CategoryTheory.exists_eq_eqToHom_comp {V : Type*} [Category V] {A A' B : V} (h : A = A')
    {α : A ⟶ B} {β : A' ⟶ B} (hαβ : α ≍ β) : ∃ h : A = A', α = eqToHom h ≫ β := by
  subst h
  exact ⟨rfl, by simpa using hαβ⟩

namespace CategoryTheory.Pseudofunctor

/-- The coherence of the composite of a functor and a pseudofunctor. -/
theorem toPseudofunctor_comp_mapComp {D E : Type (u + 1)} [Category.{u} D] [Category.{u} E]
    (H : D ⥤ E) (Φ : LocallyDiscrete E ⥤ᵖ Cat.{u, u + 1}) {R S T : D} (f : R ⟶ S) (g : S ⟶ T)
    (h : (H.map (f ≫ g)).toLoc = (H.map f).toLoc ≫ (H.map g).toLoc)
    (x : Φ.obj ⟨H.obj R⟩) :
    ((H.toPseudofunctor.comp Φ).mapComp f.toLoc g.toLoc).hom.toNatTrans.app x =
      eqToHom (congrArg (fun p => (Φ.map p).toFunctor.obj x) h) ≫
        (Φ.mapComp (H.map f).toLoc (H.map g).toLoc).hom.toNatTrans.app x := by
  refine Eq.trans ?_ (congrArg (· ≫ _) (map₂_app_eq_eqToHom Φ (eqToHom h) x))
  rfl

/-- The coherence of the composite of a functor and a pseudofunctor is that of the pseudofunctor,
up to the identification of its source. -/
theorem toPseudofunctor_comp_mapComp_heq {D E : Type (u + 1)} [Category.{u} D] [Category.{u} E]
    (H : D ⥤ E) (Φ : LocallyDiscrete E ⥤ᵖ Cat.{u, u + 1}) {a b c : LocallyDiscrete D}
    (p : a ⟶ b) (q : b ⟶ c) (x : Φ.obj ⟨H.obj a.as⟩) :
    ((H.toPseudofunctor.comp Φ).mapComp p q).hom.toNatTrans.app x ≍
      (Φ.mapComp (H.map p.as).toLoc (H.map q.as).toLoc).hom.toNatTrans.app x := by
  have e : (H.map (p.as ≫ q.as)).toLoc = (H.map p.as).toLoc ≫ (H.map q.as).toLoc := by
    rw [H.map_comp]
    rfl
  exact (heq_of_eq (toPseudofunctor_comp_mapComp H Φ p.as q.as e x)).trans
    (eqToHom_comp_heq _ _)

/-- The coherence of the composite of a functor and a pseudofunctor, read through a function of the
morphisms of a fibre. -/
theorem apply_toPseudofunctor_comp_mapComp {D E : Type (u + 1)} [Category.{u} D] [Category.{u} E]
    (H : D ⥤ E) (Φ : LocallyDiscrete E ⥤ᵖ Cat.{u, u + 1}) {R S T : D} (f : R ⟶ S) (g : S ⟶ T)
    (h : (H.map (f ≫ g)).toLoc = (H.map f).toLoc ≫ (H.map g).toLoc) (x : Φ.obj ⟨H.obj R⟩)
    {W : Φ.obj ⟨H.obj T⟩ → Φ.obj ⟨H.obj T⟩ → Type u}
    (m : ∀ {y z : Φ.obj ⟨H.obj T⟩}, (y ⟶ z) → W y z) :
    m (((H.toPseudofunctor.comp Φ).mapComp f.toLoc g.toLoc).hom.toNatTrans.app x) =
      m (eqToHom (congrArg (fun p => (Φ.map p).toFunctor.obj x) h) ≫
        (Φ.mapComp (H.map f).toLoc (H.map g).toLoc).hom.toNatTrans.app x) :=
  congrArg m (toPseudofunctor_comp_mapComp H Φ f g h x)

/-- The coherence of the groupoids of objects with a property is that of all objects. -/
theorem fullsubcategory_coreLocallyDiscrete_mapComp {E : Type (u + 1)} [Category.{u} E]
    {Φ : LocallyDiscrete E ⥤ᵖ Cat.{u, u + 1}} (P : Φ.ObjectProperty) [P.IsClosedUnderMapObj]
    {a b c : LocallyDiscrete E} (p : a ⟶ b) (q : b ⟶ c)
    (x : P.fullsubcategory.coreLocallyDiscrete.obj a) :
    ((P.fullsubcategory.coreLocallyDiscrete.mapComp p q).hom.toNatTrans.app x).iso.hom.hom =
      (Φ.mapComp p q).hom.toNatTrans.app x.of.obj :=
  rfl

/-- The coherence of the groupoids of objects with a property along an equal composite. -/
theorem fullsubcategory_coreLocallyDiscrete_mapComp_heq {E : Type (u + 1)} [Category.{u} E]
    {Φ : LocallyDiscrete E ⥤ᵖ Cat.{u, u + 1}} (P : Φ.ObjectProperty) [P.IsClosedUnderMapObj]
    {a b c : LocallyDiscrete E} {p : a ⟶ b} {q : b ⟶ c} {r : a ⟶ c} (h : r = p ≫ q)
    (x : P.fullsubcategory.coreLocallyDiscrete.obj a) :
    (eqToHom (congrArg
        (fun p => (P.fullsubcategory.coreLocallyDiscrete.map p).toFunctor.obj x) h) ≫
      (P.fullsubcategory.coreLocallyDiscrete.mapComp p q).hom.toNatTrans.app x).iso.hom.hom ≍
      (Φ.mapComp p q).hom.toNatTrans.app x.of.obj := by
  subst h
  rw [eqToHom_refl, Category.id_comp]
  rfl

/-- A product of morphisms of fibres gives one of morphisms of the Grothendieck construction over
one map. -/
def productArrow {D : Type (u + 1)} [Category.{u} D] {Φ : LocallyDiscrete D ⥤ᵖ Cat.{u, u + 1}}
    {t : ∀ {R : D}, Φ.obj ⟨R⟩ → Φ.obj ⟨R⟩ → Φ.obj ⟨R⟩}
    (th : ∀ {R S : D} (f : R ⟶ S) {x y : Φ.obj ⟨R⟩} {x' y' : Φ.obj ⟨S⟩},
      ((Φ.map f.toLoc).toFunctor.obj x ⟶ x') → ((Φ.map f.toLoc).toFunctor.obj y ⟶ y') →
        ((Φ.map f.toLoc).toFunctor.obj (t x y) ⟶ t x' y'))
    {a a' : Grothendieck Φ} {s : Φ.obj ⟨a.base⟩} {s' : Φ.obj ⟨a'.base⟩} (x : a ⟶ a')
    (y : (⟨a.base, s⟩ : Grothendieck Φ) ⟶ ⟨a'.base, s'⟩) (h : y.base = x.base) :
    (⟨a.base, t a.fiber s⟩ : Grothendieck Φ) ⟶ ⟨a'.base, t a'.fiber s'⟩ where
  base := x.base
  fiber := th x.base x.fiber (eqToHom (by rw [h]) ≫ y.fiber)

/-- Products of morphisms compose when the products in the fibres do. -/
theorem productArrow_comp {D : Type (u + 1)} [Category.{u} D]
    {Φ : LocallyDiscrete D ⥤ᵖ Cat.{u, u + 1}}
    {t : ∀ {R : D}, Φ.obj ⟨R⟩ → Φ.obj ⟨R⟩ → Φ.obj ⟨R⟩}
    {th : ∀ {R S : D} (f : R ⟶ S) {x y : Φ.obj ⟨R⟩} {x' y' : Φ.obj ⟨S⟩},
      ((Φ.map f.toLoc).toFunctor.obj x ⟶ x') → ((Φ.map f.toLoc).toFunctor.obj y ⟶ y') →
        ((Φ.map f.toLoc).toFunctor.obj (t x y) ⟶ t x' y')}
    (hth : ∀ {R S T : D} (f : R ⟶ S) (g : S ⟶ T) {x y : Φ.obj ⟨R⟩} {x' y' : Φ.obj ⟨S⟩}
      {x'' y'' : Φ.obj ⟨T⟩} (u : (Φ.map f.toLoc).toFunctor.obj x ⟶ x')
      (v : (Φ.map f.toLoc).toFunctor.obj y ⟶ y') (u' : (Φ.map g.toLoc).toFunctor.obj x' ⟶ x'')
      (v' : (Φ.map g.toLoc).toFunctor.obj y' ⟶ y''),
      th (f ≫ g)
          ((Φ.mapComp f.toLoc g.toLoc).hom.toNatTrans.app x ≫
            (Φ.map g.toLoc).toFunctor.map u ≫ u')
          ((Φ.mapComp f.toLoc g.toLoc).hom.toNatTrans.app y ≫
            (Φ.map g.toLoc).toFunctor.map v ≫ v') =
        (Φ.mapComp f.toLoc g.toLoc).hom.toNatTrans.app (t x y) ≫
          (Φ.map g.toLoc).toFunctor.map (th f u v) ≫ th g u' v')
    {a a' a'' : Grothendieck Φ} {s : Φ.obj ⟨a.base⟩} {s' : Φ.obj ⟨a'.base⟩}
    {s'' : Φ.obj ⟨a''.base⟩} (x : a ⟶ a') (x' : a' ⟶ a'')
    (y : (⟨a.base, s⟩ : Grothendieck Φ) ⟶ ⟨a'.base, s'⟩)
    (y' : (⟨a'.base, s'⟩ : Grothendieck Φ) ⟶ ⟨a''.base, s''⟩)
    (h : y.base = x.base) (h' : y'.base = x'.base) (h'' : (y ≫ y').base = (x ≫ x').base) :
    productArrow th (x ≫ x') (y ≫ y') h'' =
      productArrow th x y h ≫ productArrow th x' y' h' := by
  obtain ⟨f, v⟩ := y
  obtain ⟨g, v'⟩ := y'
  obtain rfl : f = x.base := h
  obtain rfl : g = x'.base := h'
  refine Grothendieck.Hom.ext _ _ rfl ?_
  simp only [productArrow, eqToHom_refl, Category.id_comp, Grothendieck.categoryStruct_comp_fiber]
  exact (Category.id_comp _).trans
    ((congrArg (th _ _) (Category.id_comp _)).trans (hth _ _ _ _ _ _))

end CategoryTheory.Pseudofunctor

namespace DerivedGeometry.ClassicalPrestack

/-- Products in the fibres of a pseudofunctor in groupoids give a map from the square of its
prestack: the product of the first point and the second moved to the algebra of the first. -/
theorem exists_productMap {k : Type u} [CommRing k]
    {Φ : LocallyDiscrete (CommAlgCat.{u} k) ⥤ᵖ Cat.{u, u + 1}} (hΦ : ∀ R, IsGroupoid (Φ.obj R))
    {t : ∀ {R : CommAlgCat.{u} k}, Φ.obj ⟨R⟩ → Φ.obj ⟨R⟩ → Φ.obj ⟨R⟩}
    {th : ∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S) {x y : Φ.obj ⟨R⟩} {x' y' : Φ.obj ⟨S⟩},
      ((Φ.map f.toLoc).toFunctor.obj x ⟶ x') → ((Φ.map f.toLoc).toFunctor.obj y ⟶ y') →
        ((Φ.map f.toLoc).toFunctor.obj (t x y) ⟶ t x' y')}
    (hth : ∀ {R S T : CommAlgCat.{u} k} (f : R ⟶ S) (g : S ⟶ T) {x y : Φ.obj ⟨R⟩}
      {x' y' : Φ.obj ⟨S⟩} {x'' y'' : Φ.obj ⟨T⟩} (u : (Φ.map f.toLoc).toFunctor.obj x ⟶ x')
      (v : (Φ.map f.toLoc).toFunctor.obj y ⟶ y') (u' : (Φ.map g.toLoc).toFunctor.obj x' ⟶ x'')
      (v' : (Φ.map g.toLoc).toFunctor.obj y' ⟶ y''),
      th (f ≫ g)
          ((Φ.mapComp f.toLoc g.toLoc).hom.toNatTrans.app x ≫
            (Φ.map g.toLoc).toFunctor.map u ≫ u')
          ((Φ.mapComp f.toLoc g.toLoc).hom.toNatTrans.app y ≫
            (Φ.map g.toLoc).toFunctor.map v ≫ v') =
        (Φ.mapComp f.toLoc g.toLoc).hom.toNatTrans.app (t x y) ≫
          (Φ.map g.toLoc).toFunctor.map (th f u v) ≫ th g u' v') :
    ∃ m : ((ofPseudofunctor Φ hΦ).prod (ofPseudofunctor Φ hΦ)).toBasedCategory ⥤ᵇ
        (ofPseudofunctor Φ hΦ).toBasedCategory,
      ∀ P : FiberProductPoint (ofPseudofunctor Φ hΦ).toFinal (ofPseudofunctor Φ hΦ).toFinal,
        ∃ h : (P.snd : Pseudofunctor.Grothendieck Φ).base =
            (P.fst : Pseudofunctor.Grothendieck Φ).base,
          (m.obj P : Pseudofunctor.Grothendieck Φ) =
            ⟨(P.fst : Pseudofunctor.Grothendieck Φ).base,
              t (P.fst : Pseudofunctor.Grothendieck Φ).fiber
                ((Φ.map (eqToHom h).toLoc).toFunctor.obj
                  (P.snd : Pseudofunctor.Grothendieck Φ).fiber)⟩ := by
  let Z := ofPseudofunctor Φ hΦ
  let W := FiberProductPoint Z.toFinal Z.toFinal
  let G := Pseudofunctor.Grothendieck Φ
  let a (P : W) : G := P.fst
  let b (P : W) : G := P.snd
  have hb (P : W) : (b P).base = (a P).base := P.base_eq
  let moved (P : W) : Φ.obj ⟨(a P).base⟩ :=
    (Φ.map (eqToHom (hb P)).toLoc).toFunctor.obj (b P).fiber
  let φ (P : W) : b P ⟶ (⟨(a P).base, moved P⟩ : G) :=
    { base := eqToHom (hb P), fiber := 𝟙 _ }
  have hiso {c d : G} (ψ : c ⟶ d) (hψ : IsIso ψ.base) : IsIso ψ :=
    have : IsIso (Z.p.map ψ) := hψ
    have := Z.isStronglyCocartesian ψ
    Functor.IsStronglyCocartesian.isIso_of_base_isIso Z.p (Z.p.map ψ) ψ
  have (P : W) : IsIso (φ P) := hiso _ (inferInstanceAs (IsIso (eqToHom (hb P))))
  let ψ {P Q : W} (μ : P ⟶ Q) : (⟨(a P).base, moved P⟩ : G) ⟶ ⟨(a Q).base, moved Q⟩ :=
    inv (φ P) ≫ μ.snd ≫ φ Q
  have hψ {P Q : W} (μ : P ⟶ Q) :
      (ψ μ).base = Pseudofunctor.Grothendieck.Hom.base (μ.fst : a P ⟶ a Q) := by
    have hbase : φ P ≫ ψ μ = μ.snd ≫ φ Q := IsIso.hom_inv_id_assoc _ _
    have h₂ : Pseudofunctor.Grothendieck.Hom.base (μ.snd : b P ⟶ b Q) =
        eqToHom (hb P) ≫ Pseudofunctor.Grothendieck.Hom.base (μ.fst : a P ⟶ a Q) ≫
          eqToHom (hb Q).symm :=
      Functor.congr_hom (fiberProductSnd Z.toFinal Z.toFinal).w μ
    refine (cancel_epi (eqToHom (hb P))).1 ?_
    refine (congrArg Pseudofunctor.Grothendieck.Hom.base hbase).trans ?_
    change Pseudofunctor.Grothendieck.Hom.base (μ.snd : b P ⟶ b Q) ≫ eqToHom (hb Q) =
      eqToHom (hb P) ≫ Pseudofunctor.Grothendieck.Hom.base (μ.fst : a P ⟶ a Q)
    rw [h₂]
    simp
  let map {P Q : W} (μ : P ⟶ Q) :
      (⟨(a P).base, t (a P).fiber (moved P)⟩ : G) ⟶ ⟨(a Q).base, t (a Q).fiber (moved Q)⟩ :=
    Pseudofunctor.productArrow th (μ.fst : a P ⟶ a Q) (ψ μ) (hψ μ)
  have map_comp {P Q R : W} (μ : P ⟶ Q) (ν : Q ⟶ R) : map (μ ≫ ν) = map μ ≫ map ν := by
    have e : ψ (μ ≫ ν) = ψ μ ≫ ψ ν := by
      change inv (φ P) ≫ ((μ.snd : b P ⟶ b Q) ≫ (ν.snd : b Q ⟶ b R)) ≫ φ R =
        (inv (φ P) ≫ (μ.snd : b P ⟶ b Q) ≫ φ Q) ≫ inv (φ Q) ≫ (ν.snd : b Q ⟶ b R) ≫ φ R
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine (congrArg (inv (φ P) ≫ ·) (Category.assoc _ _ _)).trans ?_
      refine Eq.trans ?_ (congrArg (inv (φ P) ≫ ·) (Category.assoc _ _ _)).symm
      exact congrArg (fun p => inv (φ P) ≫ (μ.snd : b P ⟶ b Q) ≫ p)
        (IsIso.hom_inv_id_assoc (φ Q) ((ν.snd : b Q ⟶ b R) ≫ φ R)).symm
    dsimp only [map]
    rw [← Pseudofunctor.productArrow_comp hth _ _ _ _ (hψ μ) (hψ ν)
      (by rw [← e, hψ]; rfl)]
    congr 1
  have map_id (P : W) : map (𝟙 P) = 𝟙 _ := by
    have : IsIso (map (𝟙 P)) := hiso _ (inferInstanceAs (IsIso (Z.p.map (𝟙 P.fst))))
    rw [← cancel_mono (map (𝟙 P)), ← map_comp, Category.id_comp, Category.id_comp]
  exact ⟨{
    obj := fun P => (⟨(a P).base, t (a P).fiber (moved P)⟩ : G)
    map := fun μ => map μ
    map_id := map_id
    map_comp := map_comp
    w := rfl }, fun P => ⟨hb P, rfl⟩⟩

end DerivedGeometry.ClassicalPrestack

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y Z : Scheme.{u}}

/-- The product of maps out of inverse images, along a composite and along the factors in turn. -/
theorem tensorPullback_comp_tensorMap {g₁ : X ⟶ Y} {g₂ : Y ⟶ Z} {g₃ : X ⟶ Z}
    (e : g₁ ≫ g₂ = g₃) {L M : Z.Modules} {L' M' : Y.Modules} {L'' M'' : X.Modules}
    (u : (pullback g₂).obj L ⟶ L') (v : (pullback g₂).obj M ⟶ M')
    (u' : (pullback g₁).obj L' ⟶ L'') (v' : (pullback g₁).obj M' ⟶ M'') :
    tensorPullback g₃ L M ≫ tensorMap
        ((pullbackCompCongrIso e L).inv ≫ (pullback g₁).map u ≫ u')
        ((pullbackCompCongrIso e M).inv ≫ (pullback g₁).map v ≫ v') =
      (pullbackCompCongrIso e (Scheme.Modules.tensorObj L M)).inv ≫
        (pullback g₁).map (tensorPullback g₂ L M ≫ tensorMap u v) ≫
          tensorPullback g₁ L' M' ≫ tensorMap u' v' := by
  rw [Functor.map_comp, Category.assoc, ← Category.assoc ((pullback g₁).map (tensorMap u v)),
    tensorPullback_natural, Category.assoc, ← tensorMap_comp, Iso.eq_inv_comp,
    ← Category.assoc, ← tensorPullback_comp g₁ g₂ e L M, Category.assoc, Category.assoc,
    ← tensorMap_comp, Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc]

/-- The same with the identifications along the composite given up to equality. -/
theorem tensorPullback_comp_tensorMap_of_eq {g₁ : X ⟶ Y} {g₂ : Y ⟶ Z} {g₃ : X ⟶ Z}
    (e : g₁ ≫ g₂ = g₃) {L M : Z.Modules} {L' M' : Y.Modules} {L'' M'' : X.Modules}
    (u : (pullback g₂).obj L ⟶ L') (v : (pullback g₂).obj M ⟶ M')
    (u' : (pullback g₁).obj L' ⟶ L'') (v' : (pullback g₁).obj M' ⟶ M'')
    {p : (pullback g₃).obj L ⟶ (pullback g₁).obj ((pullback g₂).obj L)}
    (hp : p = (pullbackCompCongrIso e L).inv)
    {q : (pullback g₃).obj M ⟶ (pullback g₁).obj ((pullback g₂).obj M)}
    (hq : q = (pullbackCompCongrIso e M).inv)
    {r : (pullback g₃).obj (Scheme.Modules.tensorObj L M) ⟶
      (pullback g₁).obj ((pullback g₂).obj (Scheme.Modules.tensorObj L M))}
    (hr : r = (pullbackCompCongrIso e (Scheme.Modules.tensorObj L M)).inv) :
    tensorPullback g₃ L M ≫
        tensorMap (p ≫ (pullback g₁).map u ≫ u') (q ≫ (pullback g₁).map v ≫ v') =
      r ≫ (pullback g₁).map (tensorPullback g₂ L M ≫ tensorMap u v) ≫
        tensorPullback g₁ L' M' ≫ tensorMap u' v' := by
  subst hp hq hr
  exact tensorPullback_comp_tensorMap e u v u' v'

/-- The inverse of the identification along an equal composite. -/
theorem pullbackCompCongrIso_inv {g₁ : X ⟶ Y} {g₂ : Y ⟶ Z} {g₃ : X ⟶ Z} (e : g₁ ≫ g₂ = g₃)
    (M : Z.Modules) :
    (pullbackCompCongrIso e M).inv = eqToHom (by rw [e]) ≫ (pullbackComp g₁ g₂).inv.app M := by
  subst e
  simp [pullbackCompCongrIso, pullbackCongr]

/-- The inverse of the identification along an equal composite is that along the composite. -/
theorem pullbackCompCongrIso_inv_heq {g₁ : X ⟶ Y} {g₂ : Y ⟶ Z} {g₃ : X ⟶ Z} (e : g₁ ≫ g₂ = g₃)
    (M : Z.Modules) : (pullbackCompCongrIso e M).inv ≍ (pullbackComp g₁ g₂).inv.app M := by
  rw [pullbackCompCongrIso_inv]
  exact eqToHom_comp_heq _ _

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.LineBundleTensor

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C : Type (u + 1)} [Category.{u} C] {D : Type (u + 1)} [Category.{u} D]
  (F : C ⥤ Scheme.{u}) (H : D ⥤ Cᵒᵖ)

/-- The stack of line bundles along `F`, read on `D`. -/
abbrev points : LocallyDiscrete D ⥤ᵖ Cat.{u, u + 1} :=
  H.toPseudofunctor.comp (lineBundleStack F)

variable {F H}

/-- The map of schemes of a map in `D`. -/
abbrev baseMap {R S : D} (f : R ⟶ S) : F.obj (H.obj S).unop ⟶ F.obj (H.obj R).unop :=
  F.map (H.map f).unop

/-- The map of modules under a morphism of line bundles. -/
abbrev moduleHom {R : D} {x y : (points F H).obj ⟨R⟩} (φ : x ⟶ y) : x.of.obj ⟶ y.of.obj :=
  φ.iso.hom.hom

/-- The maps of schemes of maps in `D` compose. -/
theorem baseMap_comp {R S T : D} (f : R ⟶ S) (g : S ⟶ T) :
    baseMap (F := F) (H := H) g ≫ baseMap f = baseMap (f ≫ g) := by
  simp [baseMap]

variable (F) in
/-- The coherence of inverse images of modules along `F`. -/
theorem moduleInverseImage_mapComp {a b c : LocallyDiscrete Cᵒᵖ} (p : a ⟶ b) (q : b ⟶ c)
    (M : (F.obj a.as.unop).Modules) :
    ∃ h, (((F.op.toPseudofunctor.comp moduleInverseImage).mapComp p q).hom.toNatTrans.app M) =
      eqToHom h ≫ (Scheme.Modules.pullbackComp (F.map q.as.unop) (F.map p.as.unop)).inv.app M := by
  have e : F.map (p.as ≫ q.as).unop = F.map q.as.unop ≫ F.map p.as.unop := by simp
  refine CategoryTheory.exists_eq_eqToHom_comp ?_ ?_
  · exact congrArg (fun φ => (Scheme.Modules.pullback φ).obj M) e
  · exact CategoryTheory.Pseudofunctor.toPseudofunctor_comp_mapComp_heq F.op moduleInverseImage p q
      M

variable (F) in
/-- The coherence of the stack of line bundles. -/
theorem lineBundleStack_mapComp {a b c : LocallyDiscrete Cᵒᵖ} (p : a ⟶ b) (q : b ⟶ c)
    (x : (lineBundleStack F).obj a) :
    (((lineBundleStack F).mapComp p q).hom.toNatTrans.app x).iso.hom.hom =
      ((F.op.toPseudofunctor.comp moduleInverseImage).mapComp p q).hom.toNatTrans.app x.of.obj :=
  CategoryTheory.Pseudofunctor.fullsubcategory_coreLocallyDiscrete_mapComp (invertibleProperty F) p
    q x

variable (F) in
/-- The coherence of the stack of line bundles along an equal composite. -/
theorem lineBundleStack_mapComp_eq {a b c : LocallyDiscrete Cᵒᵖ} {p : a ⟶ b} {q : b ⟶ c}
    {r : a ⟶ c} (h : r = p ≫ q) (e : F.map q.as.unop ≫ F.map p.as.unop = F.map r.as.unop)
    (x : (lineBundleStack F).obj a) :
    (eqToHom (congrArg (fun p => ((lineBundleStack F).map p).toFunctor.obj x) h) ≫
      ((lineBundleStack F).mapComp p q).hom.toNatTrans.app x).iso.hom.hom =
      (pullbackCompCongrIso e x.of.obj).inv := by
  refine eq_of_heq (HEq.trans ?_ (Scheme.Modules.pullbackCompCongrIso_inv_heq e x.of.obj).symm)
  refine (CategoryTheory.Pseudofunctor.fullsubcategory_coreLocallyDiscrete_mapComp_heq
    (invertibleProperty F) h
    x).trans ?_
  exact CategoryTheory.Pseudofunctor.toPseudofunctor_comp_mapComp_heq F.op moduleInverseImage p q
    x.of.obj

/-- The coherence of the stack is the comparison of inverse images along a composite. -/
theorem moduleHom_mapComp {R S T : D} (f : R ⟶ S) (g : S ⟶ T) (x : (points F H).obj ⟨R⟩) :
    moduleHom (((points F H).mapComp f.toLoc g.toLoc).hom.toNatTrans.app x) =
      (pullbackCompCongrIso (baseMap_comp f g) x.of.obj).inv := by
  have e : (H.map (f ≫ g)).toLoc = (H.map f).toLoc ≫ (H.map g).toLoc := by
    rw [H.map_comp]
    rfl
  exact (CategoryTheory.Pseudofunctor.apply_toPseudofunctor_comp_mapComp H (lineBundleStack F) f g e
    x
    (W := fun y z => y.of.obj ⟶ z.of.obj) fun φ => φ.iso.hom.hom).trans
      (lineBundleStack_mapComp_eq F e (baseMap_comp f g) x)

/-- Morphisms of line bundles agree if their maps of modules do. -/
theorem hom_ext_moduleHom {R : D} {x y : (points F H).obj ⟨R⟩} {φ ψ : x ⟶ y}
    (h : moduleHom φ = moduleHom ψ) : φ = ψ :=
  Core.hom_ext (ObjectProperty.hom_ext _ h)

/-- The map of modules of a composite. -/
theorem moduleHom_comp {R : D} {x y z : (points F H).obj ⟨R⟩} (φ : x ⟶ y) (ψ : y ⟶ z) :
    moduleHom (φ ≫ ψ) = moduleHom φ ≫ moduleHom ψ :=
  rfl

/-- The map of modules of an inverse image. -/
theorem moduleHom_map {R S : D} (f : R ⟶ S) {x y : (points F H).obj ⟨R⟩} (φ : x ⟶ y) :
    moduleHom (((points F H).map f.toLoc).toFunctor.map φ) =
      (Scheme.Modules.pullback (baseMap f)).map (moduleHom φ) :=
  rfl

/-- The tensor product of two line bundles over one object. -/
def tensorFiber {R : D} (x y : (points F H).obj ⟨R⟩) :
    (points F H).obj ⟨R⟩ :=
  ⟨⟨Scheme.Modules.tensorObj x.of.obj y.of.obj, x.of.property.tensorObj y.of.property⟩⟩

/-- The tensor product of two morphisms over one map. -/
def tensorFiberHom {R S : D} (f : R ⟶ S) {x y : (points F H).obj ⟨R⟩}
    {x' y' : (points F H).obj ⟨S⟩} (u : ((points F H).map f.toLoc).toFunctor.obj x ⟶ x')
    (v : ((points F H).map f.toLoc).toFunctor.obj y ⟶ y') :
    ((points F H).map f.toLoc).toFunctor.obj (tensorFiber x y) ⟶ tensorFiber x' y' :=
  have := (Scheme.Modules.IsInvertible.isVectorBundle x.of.property).isIso_tensorPullback
    (baseMap f) (Scheme.Modules.IsInvertible.isVectorBundle y.of.property)
  ⟨ObjectProperty.isoMk _ (asIso (tensorPullback (baseMap f) x.of.obj y.of.obj) ≪≫
    Scheme.Modules.tensorMapIso ((ObjectProperty.ι _).mapIso u.iso)
      ((ObjectProperty.ι _).mapIso v.iso))⟩

/-- The map of modules under a product of morphisms. -/
theorem moduleHom_tensorFiberHom {R S : D} (f : R ⟶ S)
    {x y : (points F H).obj ⟨R⟩} {x' y' : (points F H).obj ⟨S⟩}
    (u : ((points F H).map f.toLoc).toFunctor.obj x ⟶ x')
    (v : ((points F H).map f.toLoc).toFunctor.obj y ⟶ y') :
    moduleHom (tensorFiberHom f u v) =
      tensorPullback (baseMap f) x.of.obj y.of.obj ≫ tensorMap (moduleHom u) (moduleHom v) :=
  congrArg (tensorPullback (baseMap f) x.of.obj y.of.obj ≫ ·)
    (Scheme.Modules.tensorMapIso_hom _ _)

/-- Tensor products of morphisms compose. -/
theorem tensorFiberHom_comp {R S T : D} (f : R ⟶ S) (g : S ⟶ T)
    {x y : (points F H).obj ⟨R⟩} {x' y' : (points F H).obj ⟨S⟩}
    {x'' y'' : (points F H).obj ⟨T⟩}
    (u : ((points F H).map f.toLoc).toFunctor.obj x ⟶ x')
    (v : ((points F H).map f.toLoc).toFunctor.obj y ⟶ y')
    (u' : ((points F H).map g.toLoc).toFunctor.obj x' ⟶ x'')
    (v' : ((points F H).map g.toLoc).toFunctor.obj y' ⟶ y'') :
    tensorFiberHom (f ≫ g)
        (((points F H).mapComp f.toLoc g.toLoc).hom.toNatTrans.app x ≫
          ((points F H).map g.toLoc).toFunctor.map u ≫ u')
        (((points F H).mapComp f.toLoc g.toLoc).hom.toNatTrans.app y ≫
          ((points F H).map g.toLoc).toFunctor.map v ≫ v') =
      ((points F H).mapComp f.toLoc g.toLoc).hom.toNatTrans.app (tensorFiber x y) ≫
        ((points F H).map g.toLoc).toFunctor.map (tensorFiberHom f u v) ≫
          tensorFiberHom g u' v' := by
  refine hom_ext_moduleHom ?_
  rw [moduleHom_comp, moduleHom_comp, moduleHom_map, moduleHom_tensorFiberHom,
    moduleHom_tensorFiberHom, moduleHom_tensorFiberHom, moduleHom_comp, moduleHom_comp,
    moduleHom_map, moduleHom_comp, moduleHom_comp, moduleHom_map]
  exact Scheme.Modules.tensorPullback_comp_tensorMap_of_eq (baseMap_comp f g) (L := x.of.obj)
    (M := y.of.obj) (L' := x'.of.obj) (M' := y'.of.obj) (L'' := x''.of.obj) (M'' := y''.of.obj)
    (moduleHom u) (moduleHom v) (moduleHom u') (moduleHom v') (moduleHom_mapComp f g x)
    (moduleHom_mapComp f g y) (moduleHom_mapComp f g (tensorFiber x y))

/-- The tensor product as a map from the square of the prestack of line bundles along `F`, read on
algebras. -/
theorem exists_tensorPrestackMap {k : Type u} [CommRing k] (F : C ⥤ Scheme.{u})
    (H : CommAlgCat.{u} k ⥤ Cᵒᵖ) (hΦ : ∀ R, IsGroupoid ((points F H).obj R)) :
    ∃ m : ((ClassicalPrestack.ofPseudofunctor (points F H) hΦ).prod
          (ClassicalPrestack.ofPseudofunctor (points F H) hΦ)).toBasedCategory ⥤ᵇ
        (ClassicalPrestack.ofPseudofunctor (points F H) hΦ).toBasedCategory,
      ∀ P : ClassicalPrestack.FiberProductPoint
          (ClassicalPrestack.ofPseudofunctor (points F H) hΦ).toFinal
          (ClassicalPrestack.ofPseudofunctor (points F H) hΦ).toFinal,
        ∃ h : (P.snd : Pseudofunctor.Grothendieck (points F H)).base =
            (P.fst : Pseudofunctor.Grothendieck (points F H)).base,
          (m.obj P : Pseudofunctor.Grothendieck (points F H)) =
            ⟨(P.fst : Pseudofunctor.Grothendieck (points F H)).base,
              tensorFiber (P.fst : Pseudofunctor.Grothendieck (points F H)).fiber
                (((points F H).map (eqToHom h).toLoc).toFunctor.obj
                  (P.snd : Pseudofunctor.Grothendieck (points F H)).fiber)⟩ :=
  ClassicalPrestack.exists_productMap hΦ (th := fun {_ _} f {_ _ _ _} => tensorFiberHom f)
    tensorFiberHom_comp

end AlgebraicGeometry.LineBundleTensor

end
