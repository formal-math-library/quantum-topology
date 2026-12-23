import Canon.Lemmas.InfinityCat.NerveLeftFibration
import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.TorsorDiagrams
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.FibreSections

/-!
# Diagrams of torsors along a diagram of algebras

For a diagram `q` of algebras with small index the diagrams of torsors over the products `R ⊗ q`,
up to an isomorphism of the diagrams of algebras, form a category over the algebras `R` in which
every arrow makes its target the base change of its source.  Pushed to the products they are
strictly over them, and over each algebra they are all the sections of torsors along the products.

## Main definitions

* `LanglandsSpectral.DiagramPoint`: the diagrams of torsors, with `DiagramPoint.algebra`.
* `LanglandsSpectral.DiagramPoint.values`: their torsors, strictly over the products.
* `LanglandsSpectral.DiagramPoint.restrict`: restriction along a functor of indices.

## Main results

* `LanglandsSpectral.DiagramPoint.leftFibrations_algebra`
* `LanglandsSpectral.DiagramPoint.isEquivalence_curried_values`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory DerivedGeometry
open LanglandsSpectral.LocallyTrivialTorsor (hom_ext_of_comp exists_hom_comp_eq isIso_of_isIso_base)

namespace LanglandsSpectral

variable {k : Type u} [Field k] {J : Type (u + 1)} [Category.{u} J]

/-- A diagram of torsors over the products of an algebra with a diagram of algebras. -/
structure DiagramPoint (H : Type u) [CommRing H] [HopfAlgebra k H] (q : J ⥤ CommAlgCat.{u} k) :
    Type (u + 1) where
  /-- The algebra. -/
  base : CommAlgCat.{u} k
  /-- The torsors. -/
  torsors : J ⥤ LocallyTrivialTorsor k H
  /-- Their algebras are the products. -/
  iso : torsors ⋙ LocallyTrivialTorsor.forget k H ≅ valuesAt q base

namespace DiagramPoint

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {q : J ⥤ CommAlgCat.{u} k}

/-- The algebra of a torsor of a diagram as the product. -/
def toProduct (a : DiagramPoint H q) (j : J) :
    (a.torsors.obj j).base ⟶ (valuesAt q a.base).obj j :=
  a.iso.hom.app j

instance isIso_toProduct (a : DiagramPoint H q) (j : J) : IsIso (a.toProduct j) :=
  (a.iso.app j).isIso_hom

/-- The algebras of the torsors are the products, naturally. -/
theorem toProduct_naturality (a : DiagramPoint H q) {i j : J} (f : i ⟶ j) :
    (a.torsors.map f).base ≫ a.toProduct j = a.toProduct i ≫ (valuesAt q a.base).map f :=
  a.iso.hom.naturality f

/-- A map of diagrams of torsors: a map of algebras and maps of torsors over it. -/
structure Map (a b : DiagramPoint H q) : Type (u + 1) where
  /-- The map of algebras. -/
  base : a.base ⟶ b.base
  /-- The maps of torsors. -/
  app : a.torsors ⟶ b.torsors
  /-- They lie over the map of algebras. -/
  app_base : ∀ j, (app.app j).base ≫ b.toProduct j =
    a.toProduct j ≫ (tensor (CommAlgCat.{u} k)).map
      ((base, 𝟙 (q.obj j)) : (a.base, q.obj j) ⟶ (b.base, q.obj j))

/-- Maps are equal when their parts are. -/
theorem Map.ext' {a b : DiagramPoint H q} {φ ψ : Map a b} (h : φ.base = ψ.base)
    (h' : φ.app = ψ.app) : φ = ψ := by
  cases φ
  cases ψ
  cases h
  cases h'
  rfl

instance [Small.{u} J] (a b : DiagramPoint H q) : Small.{u} (Map a b) :=
  small_of_injective (f := fun φ => (φ.base, φ.app.app)) fun _ _ h =>
    Map.ext' (congrArg Prod.fst h) (NatTrans.ext (congrArg Prod.snd h))

variable [Small.{u} J]

instance category : Category.{u} (DiagramPoint H q) where
  Hom a b := Shrink.{u} (Map a b)
  id a := equivShrink _
    { base := 𝟙 a.base
      app := 𝟙 a.torsors
      app_base := fun j => ((Category.id_comp _).trans (Category.comp_id _).symm).trans
        (congrArg (_ ≫ ·) ((tensor (CommAlgCat.{u} k)).map_id (a.base, q.obj j)).symm) }
  comp {a b c} φ ψ := equivShrink _
    { base := ((equivShrink _).symm φ).base ≫ ((equivShrink _).symm ψ).base
      app := ((equivShrink _).symm φ).app ≫ ((equivShrink _).symm ψ).app
      app_base := fun j => by
        refine (Category.assoc _ _ _).trans ?_
        refine (congrArg (_ ≫ ·) (((equivShrink _).symm ψ).app_base j)).trans ?_
        refine (Category.assoc _ _ _).symm.trans ?_
        refine (congrArg (· ≫ _) (((equivShrink _).symm φ).app_base j)).trans ?_
        refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
        rw [← Functor.map_comp]
        exact congrArg (tensor (CommAlgCat.{u} k)).map (Prod.ext rfl (Category.id_comp _)) }
  id_comp φ := (equivShrink _).symm.injective
    (Map.ext' (by simp) (by simp))
  comp_id φ := (equivShrink _).symm.injective
    (Map.ext' (by simp) (by simp))
  assoc φ ψ χ := (equivShrink _).symm.injective
    (Map.ext' (by simp) (by simp))

/-- A map of diagrams as an arrow. -/
def homMk {a b : DiagramPoint H q} (φ : Map a b) : a ⟶ b :=
  equivShrink _ φ

/-- An arrow as a map of diagrams. -/
def toMap {a b : DiagramPoint H q} (f : a ⟶ b) : Map a b :=
  (equivShrink _).symm f

/-- The map of an arrow made from one is that map. -/
theorem toMap_homMk {a b : DiagramPoint H q} (φ : Map a b) : toMap (homMk φ) = φ :=
  (equivShrink _).symm_apply_apply φ

/-- Arrows are equal when their parts are. -/
theorem hom_ext {a b : DiagramPoint H q} {f g : a ⟶ b} (h : (toMap f).base = (toMap g).base)
    (h' : (toMap f).app = (toMap g).app) : f = g :=
  (equivShrink _).symm.injective (Map.ext' h h')

/-- The parts of the identity. -/
theorem toMap_id (a : DiagramPoint H q) :
    (toMap (𝟙 a)).base = 𝟙 a.base ∧ (toMap (𝟙 a)).app = 𝟙 a.torsors :=
  ⟨congrArg Map.base (toMap_homMk _), congrArg Map.app (toMap_homMk _)⟩

/-- The parts of a composite. -/
theorem toMap_comp {a b c : DiagramPoint H q} (f : a ⟶ b) (g : b ⟶ c) :
    (toMap (f ≫ g)).base = (toMap f).base ≫ (toMap g).base ∧
      (toMap (f ≫ g)).app = (toMap f).app ≫ (toMap g).app :=
  ⟨congrArg Map.base (toMap_homMk _), congrArg Map.app (toMap_homMk _)⟩

variable (H q)

/-- The algebra of a diagram of torsors. -/
def algebra : DiagramPoint H q ⥤ CommAlgCat.{u} k where
  obj a := a.base
  map f := (toMap f).base
  map_id a := (toMap_id a).1
  map_comp f g := (toMap_comp f g).1

/-- The diagrams, as a functor. -/
def diagrams : DiagramPoint H q ⥤ J ⥤ LocallyTrivialTorsor k H where
  obj a := a.torsors
  map f := (toMap f).app
  map_id a := (toMap_id a).2
  map_comp f g := (toMap_comp f g).2

/-- The maps to the products, in both variables. -/
def algebrasToValues : Functor.uncurry.obj (diagrams H q) ⋙ LocallyTrivialTorsor.forget k H ⟶
    (algebra H q).prod q ⋙ tensor (CommAlgCat.{u} k) where
  app x := x.1.toProduct x.2
  naturality := fun ⟨a, j⟩ ⟨b, j'⟩ ⟨f, g⟩ => by
    change (((toMap f).app.app j).base ≫ (b.torsors.map g).base) ≫ b.toProduct j' = _
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) (b.toProduct_naturality g)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) ((toMap f).app_base j)).trans ?_
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    exact ((tensor (CommAlgCat.{u} k)).map_comp _ _).symm.trans
      (congrArg (tensor (CommAlgCat.{u} k)).map
        (Prod.ext (Category.comp_id _) (Category.id_comp _)))

/-- **The torsors of the diagrams, strictly over the products.** -/
def values : DiagramPoint H q × J ⥤ LocallyTrivialTorsor k H :=
  LocallyTrivialTorsor.pushDiagram _ (algebrasToValues H q)

/-- They lie over the products. -/
theorem values_forget :
    values H q ⋙ LocallyTrivialTorsor.forget k H =
      (algebra H q).prod q ⋙ tensor (CommAlgCat.{u} k) :=
  rfl

/-- The torsors map to those over the products. -/
def toValues : Functor.uncurry.obj (diagrams H q) ⟶ values H q :=
  LocallyTrivialTorsor.toPushDiagram _ _

variable {H q}

instance isIso_toValues_app (x : DiagramPoint H q × J) : IsIso ((toValues H q).app x) := by
  have : IsIso ((toValues H q).app x).base := (x.1.iso.app x.2).isIso_hom
  exact isIso_of_isIso_base _

variable (a : DiagramPoint H q) (j : J) in
/-- The map of a torsor of a diagram to that over the product. -/
def toValue : a.torsors.obj j ⟶ (values H q).obj (a, j) :=
  (toValues H q).app (a, j)

instance isIso_toValue (a : DiagramPoint H q) (j : J) : IsIso (a.toValue j) :=
  isIso_toValues_app (a, j)

/-- **Every map of algebras has a base change.** -/
theorem exists_push (a : DiagramPoint H q) {R : CommAlgCat.{u} k} (χ : a.base ⟶ R) :
    ∃ (b : DiagramPoint H q) (e : b.base = R) (φ : a ⟶ b), (toMap φ).base = χ ≫ eqToHom e.symm := by
  let β : a.torsors ⋙ LocallyTrivialTorsor.forget k H ⟶ valuesAt q R :=
    a.iso.hom ≫ Functor.whiskerRight
      (NatTrans.prod' ((Functor.const J).map χ) (𝟙 q)) (tensor (CommAlgCat.{u} k))
  refine ⟨⟨R, LocallyTrivialTorsor.pushDiagram a.torsors β, Iso.refl _⟩, rfl, homMk
    ⟨χ, LocallyTrivialTorsor.toPushDiagram a.torsors β, fun j => Category.comp_id _⟩, ?_⟩
  rw [toMap_homMk]
  exact (Category.comp_id χ).symm

/-- **Maps out of a base change extend uniquely.** -/
theorem existsUnique_factor {a b c : DiagramPoint H q} (φ : a ⟶ b) (ψ : a ⟶ c)
    (g : b.base ⟶ c.base) (h : (toMap φ).base ≫ g = (toMap ψ).base) :
    ∃! χ : b ⟶ c, (toMap χ).base = g ∧ φ ≫ χ = ψ := by
  obtain ⟨γ, hγc⟩ : ∃ γ : ∀ j, (b.torsors.obj j).base ⟶ (c.torsors.obj j).base,
      ∀ j, γ j ≫ c.toProduct j = b.toProduct j ≫ (tensor (CommAlgCat.{u} k)).map
        ((g, 𝟙 (q.obj j)) : (b.base, q.obj j) ⟶ (c.base, q.obj j)) :=
    ⟨fun j => b.toProduct j ≫ (tensor (CommAlgCat.{u} k)).map
      ((g, 𝟙 (q.obj j)) : (b.base, q.obj j) ⟶ (c.base, q.obj j)) ≫ inv (c.toProduct j),
      fun j => by simp⟩
  have hγ : ∀ j, ((toMap φ).app.app j).base ≫ γ j = ((toMap ψ).app.app j).base := fun j => by
    refine (cancel_mono (c.toProduct j)).1 ?_
    rw [Category.assoc, hγc, reassoc_of% ((toMap φ).app_base j), (toMap ψ).app_base j,
      ← Functor.map_comp, ← h]
    exact congrArg (a.toProduct j ≫ ·)
      (congrArg (tensor (CommAlgCat.{u} k)).map (Prod.ext rfl (Category.id_comp _)))
  choose e heb hec using fun j =>
    exists_hom_comp_eq ((toMap φ).app.app j) ((toMap ψ).app.app j) (γ j) (hγ j)
  have hγn : ∀ {i j : J} (f : i ⟶ j), (b.torsors.map f).base ≫ γ j =
      γ i ≫ (c.torsors.map f).base := fun {i j} f => by
    refine (cancel_mono (c.toProduct j)).1 ?_
    rw [Category.assoc, Category.assoc, hγc, toProduct_naturality, reassoc_of% (hγc i),
      reassoc_of% (b.toProduct_naturality f)]
    refine congrArg (b.toProduct i ≫ ·) ?_
    exact ((tensor (CommAlgCat.{u} k)).map_comp _ _).symm.trans
      ((congrArg (tensor (CommAlgCat.{u} k)).map
        (Prod.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
          ((Category.comp_id _).trans (Category.id_comp _).symm))).trans
        ((tensor (CommAlgCat.{u} k)).map_comp _ _))
  let θ : b.torsors ⟶ c.torsors :=
    { app := e
      naturality := fun i j f => by
        refine hom_ext_of_comp ((toMap φ).app.app i) ?_ ?_
        · change (b.torsors.map f).base ≫ (e j).base = (e i).base ≫ (c.torsors.map f).base
          rw [heb, heb]
          exact hγn f
        · rw [reassoc_of% (hec i), ← reassoc_of% ((toMap φ).app.naturality f), hec]
          exact (toMap ψ).app.naturality f }
  refine ⟨homMk ⟨g, θ, fun j => ?_⟩, ⟨?_, hom_ext ?_ ?_⟩, ?_⟩
  · change (e j).base ≫ _ = _
    rw [heb]
    exact hγc j
  · rw [toMap_homMk]
  · rw [(toMap_comp _ _).1, toMap_homMk, h]
  · rw [(toMap_comp _ _).2, toMap_homMk]
    exact NatTrans.ext (funext hec)
  · rintro χ ⟨hχ, hc⟩
    refine hom_ext ?_ ?_
    · rw [toMap_homMk, hχ]
    · rw [toMap_homMk]
      refine NatTrans.ext (funext fun j => hom_ext_of_comp ((toMap φ).app.app j) ?_ ?_)
      · change ((toMap χ).app.app j).base = (e j).base
        rw [heb, ← cancel_mono (c.toProduct j), (toMap χ).app_base j, hχ, hγc]
      · refine Eq.trans ?_ (hec j).symm
        rw [← congr_app (congrArg (fun t => (toMap t).app) hc) j, (toMap_comp φ χ).2]
        rfl

/-- **The diagrams of torsors are cofibred in groupoids over the algebras.** -/
theorem leftFibrations_algebra : SSet.leftFibrations (nerveMap (algebra H q)) := by
  refine InfinityCat.leftFibrations_nerveMap_of_existsUnique _
    (fun a S g => ?_) fun {a b} φ c g w h => ?_
  · obtain ⟨b, rfl, φ, hφ⟩ := exists_push a g
    have : (algebra H q).map φ = g := hφ.trans (Category.comp_id g)
    exact ⟨b, φ, this ▸ IsHomLift.map (algebra H q) φ⟩
  · exact existsUnique_factor φ g w h

/-- The maps to the torsors over the products commute with the maps of diagrams. -/
theorem toValues_naturality {a b : DiagramPoint H q} (f : a ⟶ b) {i j : J} (g : i ⟶ j) :
    ((toMap f).app.app i ≫ b.torsors.map g) ≫ b.toValue j =
      a.toValue i ≫ (values H q).map ((f, g) : (a, i) ⟶ (b, j)) :=
  (toValues H q).naturality ((f, g) : (a, i) ⟶ (b, j))

/-- The maps to the torsors over the products commute with those of one diagram. -/
theorem toValues_naturality_id (a : DiagramPoint H q) {i j : J} (g : i ⟶ j) :
    a.torsors.map g ≫ a.toValue j =
      a.toValue i ≫ (values H q).map ((𝟙 a, g) : (a, i) ⟶ (a, j)) := by
  refine Eq.trans ?_ (toValues_naturality (𝟙 a) g)
  rw [(toMap_id a).2]
  exact congrArg (· ≫ a.toValue j) (Category.id_comp (a.torsors.map g)).symm

/-- The maps to the torsors over the products commute with the maps of diagrams at a vertex. -/
theorem toMap_app_toValues {a b : DiagramPoint H q} (f : a ⟶ b) (j : J) :
    (toMap f).app.app j ≫ b.toValue j =
      a.toValue j ≫ (values H q).map ((f, 𝟙 j) : (a, j) ⟶ (b, j)) :=
  (congrArg (· ≫ _) ((congrArg (_ ≫ ·) (b.torsors.map_id j)).trans
    (Category.comp_id _)).symm).trans (toValues_naturality f (𝟙 j))

/-- A transformation of the torsors over the products comes from one map of diagrams. -/
theorem exists_map_values {a b : DiagramPoint H q} (χ : a.base ⟶ b.base)
    (θ : ∀ j, (values H q).obj (a, j) ⟶ (values H q).obj (b, j))
    (hθ : ∀ {i j : J} (f : i ⟶ j), (values H q).map ((𝟙 a, f) : (a, i) ⟶ (a, j)) ≫ θ j =
      θ i ≫ (values H q).map ((𝟙 b, f) : (b, i) ⟶ (b, j)))
    (hb : ∀ j, (θ j).base = (tensor (CommAlgCat.{u} k)).map
      ((χ, 𝟙 (q.obj j)) : (a.base, q.obj j) ⟶ (b.base, q.obj j))) :
    ∃ f : a ⟶ b, (toMap f).base = χ ∧ ∀ j, (values H q).map ((f, 𝟙 j) : (a, j) ⟶ (b, j)) = θ j := by
  obtain ⟨η, hη⟩ : ∃ η : a.torsors ⟶ b.torsors,
      ∀ j, η.app j ≫ b.toValue j = a.toValue j ≫ θ j := by
    refine ⟨⟨fun j => a.toValue j ≫ θ j ≫ CategoryTheory.inv (b.toValue j), fun i j f => ?_⟩,
      fun j => by simp⟩
    refine (cancel_mono (b.toValue j)).1 ?_
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, toValues_naturality_id,
      reassoc_of% (toValues_naturality_id a f), IsIso.inv_hom_id_assoc]
    exact congrArg (_ ≫ ·) (hθ f)
  have hbase : ∀ j, (η.app j).base ≫ b.toProduct j = a.toProduct j ≫
      (tensor (CommAlgCat.{u} k)).map
        ((χ, 𝟙 (q.obj j)) : (a.base, q.obj j) ⟶ (b.base, q.obj j)) := fun j =>
    (congrArg LocallyTrivialTorsor.Hom.base (hη j)).trans (congrArg (a.toProduct j ≫ ·) (hb j))
  obtain ⟨f, hf⟩ : ∃ f : a ⟶ b, toMap f = ⟨χ, η, hbase⟩ := ⟨homMk _, toMap_homMk _⟩
  refine ⟨f, congrArg Map.base hf, fun j => (cancel_epi (a.toValue j)).1 ?_⟩
  rw [← toMap_app_toValues f j, ← hη j, hf]

open TorsorValues in
/-- **The diagrams of torsors over an algebra are the sections of torsors along the products.** -/
theorem isEquivalence_curried_values [CharZero k] (R : CommAlgCat.{u} k) :
    (curried (torsorsAt_forget (algebra H q) q (values_forget H q) R
      (Functor.Fiber.fiberInclusion (p := algebra H q) (S := R))
      Functor.Fiber.fiberInclusion_comp_eq_const)).IsEquivalence := by
  refine TorsorValues.isEquivalence_curried _ (fun {c c'} g g' h => ?_) (fun {c c'} θ hθ => ?_)
    fun S hS => ?_
  · let a : DiagramPoint H q := c.1
    let b : DiagramPoint H q := c'.1
    let φ : a ⟶ b := g.1
    let φ' : a ⟶ b := g'.1
    have e : ∀ f : c ⟶ c', (algebra H q).map (f.1 : a ⟶ b) = eqToHom (c.2.trans c'.2.symm) :=
      fun f => by
        have := f.2
        exact (IsHomLift.fac' (algebra H q) (𝟙 R) f.1).trans (by simp)
    refine Functor.Fiber.hom_ext (show φ = φ' from hom_ext ((e g).trans (e g').symm)
      (NatTrans.ext (funext fun j => ?_)))
    refine (cancel_mono (b.toValue j)).1 ?_
    exact (toMap_app_toValues φ j).trans
      ((congrArg (_ ≫ ·) (h j)).trans (toMap_app_toValues φ' j).symm)
  · let a : DiagramPoint H q := c.1
    let b : DiagramPoint H q := c'.1
    obtain ⟨f, hf, hfθ⟩ := exists_map_values (a := a) (b := b) (eqToHom (c.2.trans c'.2.symm))
      θ.app (fun f => θ.naturality f) fun j =>
        (hθ j).trans (LanglandsStatement.eqToHom_tensor_right (c.2.trans c'.2.symm) _ _)
    have hlift : Functor.IsHomLift (algebra H q) (𝟙 R) f :=
      IsHomLift.of_fac' _ _ _ c.2 c'.2 (hf.trans (by simp; rfl))
    exact ⟨⟨f, hlift⟩, NatTrans.ext (funext hfθ)⟩
  · let a : DiagramPoint H q := ⟨R, S, eqToIso hS⟩
    refine ⟨Functor.Fiber.mk (p := algebra H q) (a := a) rfl,
      NatIso.ofComponents (fun j => (asIso (a.toValue j)).symm) (fun {i j} f => ?_),
      fun j => ?_⟩
    · change (values H q).map _ ≫ CategoryTheory.inv (a.toValue j) =
        CategoryTheory.inv (a.toValue i) ≫ a.torsors.map f
      rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
      exact (toValues_naturality_id a f).symm
    · have h : (CategoryTheory.inv (a.toValue j)).base ≫ a.toProduct j = 𝟙 _ :=
        congrArg LocallyTrivialTorsor.Hom.base (IsIso.inv_hom_id (a.toValue j))
      have h' : a.toProduct j = eqToHom (Functor.congr_obj hS j) := eqToHom_app hS j
      rw [h'] at h
      exact ((comp_eqToHom_iff _ _ _).1 h).trans (Category.id_comp _)

variable {J' : Type (u + 1)} [Category.{u} J'] [Small.{u} J'] (G : J' ⥤ J)

/-- A restricted diagram. -/
def restrictObj (a : DiagramPoint H q) : DiagramPoint H (G ⋙ q) :=
  ⟨a.base, G ⋙ a.torsors, Functor.isoWhiskerLeft G a.iso⟩

/-- A restricted map of diagrams. -/
def restrictMap {a b : DiagramPoint H q} (f : a ⟶ b) : Map (a.restrictObj G) (b.restrictObj G) :=
  ⟨(toMap f).base, Functor.whiskerLeft G (toMap f).app, fun j => (toMap f).app_base (G.obj j)⟩

variable (H q) in
/-- Restriction of diagrams of torsors along a functor of indices. -/
def restrict : DiagramPoint H q ⥤ DiagramPoint H (G ⋙ q) where
  obj a := a.restrictObj G
  map f := homMk (restrictMap G f)
  map_id a := hom_ext
    (((congrArg Map.base (toMap_homMk (restrictMap G (𝟙 a)))).trans (toMap_id a).1).trans
      (toMap_id (a.restrictObj G)).1.symm)
    ((congrArg Map.app (toMap_homMk _)).trans
      ((congrArg (Functor.whiskerLeft G) (toMap_id a).2).trans
        ((Functor.whiskerLeft_id' _).trans (toMap_id (a.restrictObj G)).2.symm)))
  map_comp f g := hom_ext
    (((congrArg Map.base (toMap_homMk (restrictMap G (f ≫ g)))).trans (toMap_comp f g).1).trans
      ((congrArg₂ (· ≫ ·) (congrArg Map.base (toMap_homMk (restrictMap G f)).symm)
        (congrArg Map.base (toMap_homMk (restrictMap G g)).symm)).trans
          (toMap_comp (homMk (restrictMap G f)) (homMk (restrictMap G g))).1.symm))
    ((congrArg Map.app (toMap_homMk (restrictMap G (f ≫ g)))).trans
      ((congrArg (Functor.whiskerLeft G) (toMap_comp f g).2).trans
        ((Functor.whiskerLeft_comp _ _ _).trans
          ((congrArg₂ (· ≫ ·) (congrArg Map.app (toMap_homMk (restrictMap G f)).symm)
            (congrArg Map.app (toMap_homMk (restrictMap G g)).symm)).trans
              (toMap_comp (homMk (restrictMap G f)) (homMk (restrictMap G g))).2.symm))))

variable (H q) in
/-- Restriction lies over the algebras. -/
theorem restrict_algebra : restrict H q G ⋙ algebra H (G ⋙ q) = algebra H q :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f =>
    (congrArg Map.base (toMap_homMk (restrictMap G f))).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm

variable (H q) in
/-- The torsors of a restricted diagram are those of the diagram. -/
theorem values_restrict :
    (restrict H q G).prod (𝟭 J') ⋙ values H (G ⋙ q) =
      (𝟭 (DiagramPoint H q)).prod G ⋙ values H q := by
  refine CategoryTheory.Functor.ext (by intro x; rfl) fun ⟨a, i⟩ ⟨b, j⟩ ⟨f, g⟩ => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine hom_ext_of_comp (a.toValue (G.obj i)) ?_ ?_
  · change (tensor (CommAlgCat.{u} k)).map _ = (tensor (CommAlgCat.{u} k)).map _
    exact congrArg (tensor (CommAlgCat.{u} k)).map
      (Prod.ext (congrArg Map.base (toMap_homMk _)) rfl)
  · refine (toValues_naturality ((restrict H q G).map f) g).symm.trans
      (Eq.trans ?_ (toValues_naturality f (G.map g)))
    have e₁ : (toMap ((restrict H q G).map f)).app.app i = (toMap f).app.app (G.obj i) :=
      congr_app (congrArg Map.app (toMap_homMk (restrictMap G f))) i
    have e₂ : (b.restrictObj G).toValue j = b.toValue (G.obj j) := rfl
    exact congrArg₂ (· ≫ ·)
      (congrArg (· ≫ (b.restrictObj G).torsors.map g) e₁) e₂

end DiagramPoint

end LanglandsSpectral
