import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.DeRhamEquivalence
import Canon.Lemmas.LanglandsSpectral.HK.Family.OperationFibre

/-!
# The square of transports of a commuting square of operations

In a category cofibred in groupoids over operations and algebras the two transports along a
commuting square of operations differ by a unique isomorphism over the algebras, so the objects
over the first operation map to the 2-fibre product of those over the two middle ones.  When over
reduced algebras the square is a pullback of objects, namely compatible objects over the two
sides come from one over the first operation and compatible morphisms into those of such an
object come from a unique morphism into it, this map is an equivalence over reduced algebras.

## Main definitions and results

* `LanglandsTheory.Hecke.squareHom`: the isomorphism between the two transports.
* `LanglandsTheory.Hecke.squareFunctor`: the map to the 2-fibre product.
* `LanglandsTheory.Hecke.isEquivalence_fiber_squareFunctor`: the criterion.
-/

universe u v

open CategoryTheory LanglandsSpectral DerivedGeometry
open DerivedGeometry.ClassicalPrestack (fiberProduct fiberInclusion_comp_eq)

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.Hecke

variable {k : Type u} [CommRing k] {B : Type (u + 1)} [Category.{v} B]
  {C : Type (u + 1)} [Category.{u} C] {p : C ⥤ B × CommAlgCat.{u} k}
  (hlift : ∀ (a : C) {d : B × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)

/-- The objects over an operation. -/
abbrev OperationObjects (p : C ⥤ B × CommAlgCat.{u} k) (ρ : B) :=
  (p ⋙ CategoryTheory.Prod.fst _ _).Fiber ρ

include hfac in
/-- Morphisms out of the end of a morphism are determined by their images and composites. -/
theorem factor_ext {a b c : C} (φ : a ⟶ b) {χ χ' : b ⟶ c} (hp : p.map χ = p.map χ')
    (h : φ ≫ χ = φ ≫ χ') : χ = χ' :=
  (hfac φ (φ ≫ χ) (p.map χ) (p.map_comp φ χ).symm).unique ⟨rfl, rfl⟩ ⟨hp.symm, h.symm⟩

/-- Morphisms of objects over an operation have equal images when their maps of algebras do. -/
theorem map_ext_of_snd {ρ : B} {a b : OperationObjects p ρ} {α β : a ⟶ b}
    (h : (p.map α.1).2 = (p.map β.1).2) : p.map α.1 = p.map β.1 :=
  Prod.ext ((fiber_map_fst p α).trans (fiber_map_fst p β).symm) h

/-- The map of algebras under a transported morphism. -/
theorem transport_map_snd {ρ σ : B} (f : ρ ⟶ σ) {a b : OperationObjects p ρ} (φ : a ⟶ b) :
    (p.map ((operationTransport p hlift hfac f).map φ).1).2 =
      eqToHom (transportObj_snd p hlift f a).symm ≫ (p.map φ.1).2 ≫
        eqToHom (transportObj_snd p hlift f b) :=
  congrArg Prod.snd (existsUnique_transportMap p hlift hfac f φ).choose_spec.1.1

/-- Transport is natural. -/
theorem transportHom_map {ρ σ : B} (f : ρ ⟶ σ) {a b : OperationObjects p ρ} (φ : a ⟶ b) :
    φ.1 ≫ transportHom p hlift f b =
      transportHom p hlift f a ≫ ((operationTransport p hlift hfac f).map φ).1 :=
  (transportTransformation p hlift hfac f).naturality φ

/-- The map to the image lifts the map of operations at the algebra of the object. -/
theorem isHomLift_transportHom {ρ σ : B} (f : ρ ⟶ σ) (a : OperationObjects p ρ)
    {R : CommAlgCat.{u} k} (hR : (p.obj a.1).2 = R) :
    p.IsHomLift (Prod.mkHom f (𝟙 R)) (transportHom p hlift f a) := by
  refine IsHomLift.of_fac' p _ _ (Prod.ext a.2 hR)
    (Prod.ext (transportObj p hlift f a).2 ((transportObj_snd p hlift f a).symm.trans hR)) ?_
  rw [map_transportHom]
  refine Prod.ext ?_ ?_ <;> simp

variable {x y u' v' : B} {e : x ⟶ y} {f : x ⟶ u'} {e' : u' ⟶ v'} {f' : y ⟶ v'}
  (hsq : f ≫ e' = e ≫ f')

include hfac hsq in
/-- The two transports along a commuting square differ by a unique morphism over the algebras. -/
theorem existsUnique_squareHom (a : OperationObjects p x) :
    ∃! θ : (transportObj p hlift e' (transportObj p hlift f a)).1 ⟶
        (transportObj p hlift f' (transportObj p hlift e a)).1,
      p.map θ = Prod.mkHom
        (eqToHom ((transportObj p hlift e' (transportObj p hlift f a)).2.trans
          (transportObj p hlift f' (transportObj p hlift e a)).2.symm))
        (eqToHom (((transportObj_snd p hlift f a).trans (transportObj_snd p hlift e' _)).symm.trans
          ((transportObj_snd p hlift e a).trans (transportObj_snd p hlift f' _)))) ∧
      (transportHom p hlift f a ≫ transportHom p hlift e' (transportObj p hlift f a)) ≫ θ =
        transportHom p hlift e a ≫ transportHom p hlift f' (transportObj p hlift e a) := by
  refine hfac _ _ _ ?_
  rw [p.map_comp, p.map_comp, map_transportHom, map_transportHom, map_transportHom,
    map_transportHom]
  refine Prod.ext ?_ ?_
  · simp [reassoc_of% hsq]
  · simp

/-- **The morphism between the two transports** along a commuting square, among the objects over
the last operation. -/
def squareHom (a : OperationObjects p x) :
    (operationTransport p hlift hfac e').obj ((operationTransport p hlift hfac f).obj a) ⟶
      (operationTransport p hlift hfac f').obj ((operationTransport p hlift hfac e).obj a) :=
  ⟨(existsUnique_squareHom hlift hfac hsq a).choose,
    IsHomLift.of_fac' _ _ _ (transportObj p hlift e' (transportObj p hlift f a)).2
      (transportObj p hlift f' (transportObj p hlift e a)).2
      ((congrArg Prod.fst (existsUnique_squareHom hlift hfac hsq a).choose_spec.1.1).trans
        (by simp))⟩

/-- It is compatible with the maps to the images. -/
theorem transportHom_squareHom (a : OperationObjects p x) :
    (transportHom p hlift f a ≫ transportHom p hlift e' (transportObj p hlift f a)) ≫
        (squareHom hlift hfac hsq a).1 =
      transportHom p hlift e a ≫ transportHom p hlift f' (transportObj p hlift e a) :=
  (existsUnique_squareHom hlift hfac hsq a).choose_spec.1.2

/-- It is determined by this among the morphisms with the same map of algebras. -/
theorem eq_squareHom (a : OperationObjects p x)
    {θ : (transportObj p hlift e' (transportObj p hlift f a)).1 ⟶
      (transportObj p hlift f' (transportObj p hlift e a)).1}
    (hp : p.map θ = p.map (squareHom hlift hfac hsq a).1)
    (h : (transportHom p hlift f a ≫ transportHom p hlift e' (transportObj p hlift f a)) ≫ θ =
      transportHom p hlift e a ≫ transportHom p hlift f' (transportObj p hlift e a)) :
    θ = (squareHom hlift hfac hsq a).1 :=
  factor_ext hfac _ hp (h.trans (transportHom_squareHom hlift hfac hsq a).symm)

/-- It lies over the identity of the algebra of the transport along the first side. -/
theorem isHomLift_squareHom (a : OperationObjects p x) :
    (operationFibre p hlift hfac v').p.IsHomLift
      (𝟙 ((operationFibre p hlift hfac u').p.obj ((operationTransport p hlift hfac f).obj a)))
      (squareHom hlift hfac hsq a) :=
  IsHomLift.of_fac' _ _ _ (transportObj_snd p hlift e' _).symm
    (((transportObj_snd p hlift e a).trans (transportObj_snd p hlift f' _)).symm.trans
      (transportObj_snd p hlift f a))
    ((congrArg Prod.snd (existsUnique_squareHom hlift hfac hsq a).choose_spec.1.1).trans
      (by simp))

/-- It is invertible. -/
theorem isIso_squareHom (a : OperationObjects p x) : IsIso (squareHom hlift hfac hsq a) := by
  have := isHomLift_squareHom hlift hfac hsq a
  let R := (operationFibre p hlift hfac u').p.obj ((operationTransport p hlift hfac f).obj a)
  have := (operationFibre p hlift hfac v').isStronglyCocartesian_of_isHomLift (𝟙 R)
    (squareHom hlift hfac hsq a)
  exact Functor.IsStronglyCocartesian.isIso_of_base_isIso (operationFibre p hlift hfac v').p
    (𝟙 R) (squareHom hlift hfac hsq a)

/-- It is natural. -/
theorem squareHom_naturality {a b : OperationObjects p x} (φ : a ⟶ b) :
    (operationTransport p hlift hfac e').map ((operationTransport p hlift hfac f).map φ) ≫
        squareHom hlift hfac hsq b =
      squareHom hlift hfac hsq a ≫
        (operationTransport p hlift hfac f').map ((operationTransport p hlift hfac e).map φ) := by
  refine Subtype.ext (factor_ext hfac
    (transportHom p hlift f a ≫ transportHom p hlift e' (transportObj p hlift f a))
    (map_ext_of_snd ?_) ?_)
  · have hs : ∀ c, (p.map (squareHom hlift hfac hsq c).1).2 = eqToHom
        (((transportObj_snd p hlift f c).trans (transportObj_snd p hlift e' _)).symm.trans
          ((transportObj_snd p hlift e c).trans (transportObj_snd p hlift f' _))) := fun c =>
      congrArg Prod.snd (existsUnique_squareHom hlift hfac hsq c).choose_spec.1.1
    change (p.map (_ ≫ (squareHom hlift hfac hsq b).1)).2 =
      (p.map ((squareHom hlift hfac hsq a).1 ≫ _)).2
    rw [p.map_comp, p.map_comp]
    change (p.map _).2 ≫ (p.map _).2 = (p.map _).2 ≫ (p.map _).2
    rw [transport_map_snd, transport_map_snd, transport_map_snd, transport_map_snd, hs, hs]
    simp
  · simp only [Category.assoc]
    change transportHom p hlift f a ≫ transportHom p hlift e' (transportObj p hlift f a) ≫
        ((operationTransport p hlift hfac e').map ((operationTransport p hlift hfac f).map φ)).1 ≫
          (squareHom hlift hfac hsq b).1 =
      transportHom p hlift f a ≫ transportHom p hlift e' (transportObj p hlift f a) ≫
        (squareHom hlift hfac hsq a).1 ≫
          ((operationTransport p hlift hfac f').map ((operationTransport p hlift hfac e).map φ)).1
    calc _ = transportHom p hlift f a ≫ ((operationTransport p hlift hfac f).map φ).1 ≫
          transportHom p hlift e' (transportObj p hlift f b) ≫ (squareHom hlift hfac hsq b).1 :=
        congrArg (transportHom p hlift f a ≫ ·) ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) (transportHom_map hlift hfac e'
            ((operationTransport p hlift hfac f).map φ)).symm).trans (Category.assoc _ _ _)))
      _ = φ.1 ≫ transportHom p hlift f b ≫
          transportHom p hlift e' (transportObj p hlift f b) ≫ (squareHom hlift hfac hsq b).1 :=
        (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
          (transportHom_map hlift hfac f φ).symm).trans (Category.assoc _ _ _))
      _ = φ.1 ≫ transportHom p hlift e b ≫ transportHom p hlift f' (transportObj p hlift e b) :=
        congrArg (φ.1 ≫ ·) ((Category.assoc _ _ _).symm.trans
          (transportHom_squareHom hlift hfac hsq b))
      _ = transportHom p hlift e a ≫ ((operationTransport p hlift hfac e).map φ).1 ≫
          transportHom p hlift f' (transportObj p hlift e b) :=
        (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
          (transportHom_map hlift hfac e φ)).trans (Category.assoc _ _ _))
      _ = transportHom p hlift e a ≫ transportHom p hlift f' (transportObj p hlift e a) ≫
          ((operationTransport p hlift hfac f').map
            ((operationTransport p hlift hfac e).map φ)).1 :=
        congrArg (transportHom p hlift e a ≫ ·)
          (transportHom_map hlift hfac f' ((operationTransport p hlift hfac e).map φ))
      _ = _ := by
        refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
          (transportHom_squareHom hlift hfac hsq a).symm).trans ?_)
        simp only [Category.assoc]

/-- **The objects over the first operation map to the 2-fibre product** of those over the middle
ones. -/
def squareFunctor : (operationFibre p hlift hfac x).toBasedCategory ⥤ᵇ
    (fiberProduct (operationTransport p hlift hfac e')
      (operationTransport p hlift hfac f')).toBasedCategory where
  obj a :=
    { fst := (operationTransport p hlift hfac f).obj a
      snd := (operationTransport p hlift hfac e).obj a
      iso := @asIso _ _ _ _ (squareHom hlift hfac hsq a) (isIso_squareHom hlift hfac hsq a)
      isHomLift := isHomLift_squareHom hlift hfac hsq a }
  map φ :=
    { fst := (operationTransport p hlift hfac f).map φ
      snd := (operationTransport p hlift hfac e).map φ
      w := squareHom_naturality hlift hfac hsq φ }
  map_id a := ClassicalPrestack.FiberProductPoint.Hom.ext
    ((operationTransport p hlift hfac f).map_id a) ((operationTransport p hlift hfac e).map_id a)
  map_comp φ ψ := ClassicalPrestack.FiberProductPoint.Hom.ext
    ((operationTransport p hlift hfac f).map_comp φ ψ)
    ((operationTransport p hlift hfac e).map_comp φ ψ)
  w := (operationTransport p hlift hfac f).w

include hfac in
/-- A morphism over an operation from the source of a transport factors through it by a morphism
of the objects over the target that is constant in the algebra. -/
theorem exists_transport_factor {ρ σ : B} (g : ρ ⟶ σ) {R : CommAlgCat.{u} k}
    (a : OperationObjects p ρ) (ha : (p.obj a.1).2 = R) (b : OperationObjects p σ)
    (hb : (p.obj b.1).2 = R) (φ : a.1 ⟶ b.1) [p.IsHomLift (Prod.mkHom g (𝟙 R)) φ] :
    ∃ α : (operationTransport p hlift hfac g).obj a ⟶ b,
      (operationFibre p hlift hfac σ).p.IsHomLift (𝟙 R) α ∧
        transportHom p hlift g a ≫ α.1 = φ := by
  have hm : p.map φ = Prod.mkHom (eqToHom a.2 ≫ g ≫ eqToHom b.2.symm)
      (eqToHom (ha.trans hb.symm)) := by
    refine (IsHomLift.fac' p (Prod.mkHom g (𝟙 R)) φ).trans (Prod.ext ?_ ?_) <;> simp
  obtain ⟨χ, ⟨hχ, hc⟩, -⟩ := hfac (transportHom p hlift g a) φ
    (Prod.mkHom (eqToHom ((transportObj p hlift g a).2.trans b.2.symm))
      (eqToHom ((transportObj_snd p hlift g a).symm.trans (ha.trans hb.symm)))) (by
      rw [map_transportHom, hm]
      refine Prod.ext ?_ ?_ <;> simp)
  refine ⟨⟨χ, IsHomLift.of_fac' _ _ _ (transportObj p hlift g a).2 b.2
    ((congrArg Prod.fst hχ).trans (by simp))⟩, ?_, hc⟩
  exact IsHomLift.of_fac' _ _ _ ((transportObj_snd p hlift g a).symm.trans ha) hb
    ((congrArg Prod.snd hχ).trans (by simp))

/-- A morphism of objects over an operation that is constant in the algebra lifts the identity. -/
theorem isHomLift_of_fibre {ρ : B} {R : CommAlgCat.{u} k} {a b : OperationObjects p ρ}
    (α : a ⟶ b) [(operationFibre p hlift hfac ρ).p.IsHomLift (𝟙 R) α] :
    p.IsHomLift (Prod.mkHom (𝟙 ρ) (𝟙 R)) α.1 := by
  refine IsHomLift.of_fac' p _ _
    (Prod.ext a.2 (IsHomLift.domain_eq (operationFibre p hlift hfac ρ).p (𝟙 R) α))
    (Prod.ext b.2 (IsHomLift.codomain_eq (operationFibre p hlift hfac ρ).p (𝟙 R) α)) ?_
  refine Prod.ext ((fiber_map_fst p α).trans (by simp)) ?_
  exact (IsHomLift.fac' (operationFibre p hlift hfac ρ).p (𝟙 R) α).trans (by simp)

/-- Composites of morphisms over composable maps of operations, constant in the algebra. -/
theorem isHomLift_comp_mkHom {ρ σ τ : B} {g : ρ ⟶ σ} {g' : σ ⟶ τ} {R : CommAlgCat.{u} k}
    {a b c : C} (φ : a ⟶ b) (ψ : b ⟶ c) (h : p.IsHomLift (Prod.mkHom g (𝟙 R)) φ)
    (h' : p.IsHomLift (Prod.mkHom g' (𝟙 R)) ψ) :
    p.IsHomLift (Prod.mkHom (g ≫ g') (𝟙 R)) (φ ≫ ψ) := by
  have e : Prod.mkHom g (𝟙 R) ≫ Prod.mkHom g' (𝟙 R) = Prod.mkHom (g ≫ g') (𝟙 R) :=
    Prod.ext rfl (Category.id_comp _)
  rw [← e]
  infer_instance

/-- **The square is a pullback of objects over reduced algebras**: compatible objects over the two
sides come from one over the first operation, and compatible morphisms into the two images of
such an object come from a unique morphism into it. -/
structure IsObjectPullback (p : C ⥤ B × CommAlgCat.{u} k) (e : x ⟶ y) (f : x ⟶ u')
    (e' : u' ⟶ v') (f' : y ⟶ v') : Prop where
  /-- Compatible objects glue. -/
  exists_obj : ∀ {R : CommAlgCat.{u} k}, IsReduced R → ∀ {U Y V : C} (ψu : U ⟶ V) (ψy : Y ⟶ V),
    p.IsHomLift (Prod.mkHom e' (𝟙 R)) ψu → p.IsHomLift (Prod.mkHom f' (𝟙 R)) ψy →
    ∃ (X : C) (φu : X ⟶ U) (φy : X ⟶ Y), p.IsHomLift (Prod.mkHom f (𝟙 R)) φu ∧
      p.IsHomLift (Prod.mkHom e (𝟙 R)) φy ∧ φu ≫ ψu = φy ≫ ψy
  /-- Compatible morphisms glue uniquely. -/
  existsUnique_hom : ∀ {R : CommAlgCat.{u} k}, IsReduced R → ∀ {X X' U Y V : C} (φu : X' ⟶ U)
    (φy : X' ⟶ Y) (ψu : U ⟶ V) (ψy : Y ⟶ V) (m : X ⟶ U) (n : X ⟶ Y),
    p.IsHomLift (Prod.mkHom f (𝟙 R)) φu → p.IsHomLift (Prod.mkHom e (𝟙 R)) φy →
    p.IsHomLift (Prod.mkHom e' (𝟙 R)) ψu → p.IsHomLift (Prod.mkHom f' (𝟙 R)) ψy →
    φu ≫ ψu = φy ≫ ψy →
    p.IsHomLift (Prod.mkHom f (𝟙 R)) m → p.IsHomLift (Prod.mkHom e (𝟙 R)) n →
    m ≫ ψu = n ≫ ψy →
    ∃! χ : X ⟶ X', p.IsHomLift (Prod.mkHom (𝟙 x) (𝟙 R)) χ ∧ χ ≫ φu = m ∧ χ ≫ φy = n

/-- The composite of the transports along the second side of the square, seen from the first. -/
theorem transportHom_comp_squareHom (a : OperationObjects p x) :
    transportHom p hlift f a ≫ transportHom p hlift e' (transportObj p hlift f a) ≫
        (squareHom hlift hfac hsq a).1 =
      transportHom p hlift e a ≫ transportHom p hlift f' (transportObj p hlift e a) :=
  (Category.assoc _ _ _).symm.trans (transportHom_squareHom hlift hfac hsq a)

/-- The map to the image along the last map, followed by a morphism over the algebras, lifts that
map. -/
theorem isHomLift_transportHom_comp {ρ σ : B} (g : ρ ⟶ σ) {R : CommAlgCat.{u} k}
    (a : OperationObjects p ρ) (ha : (p.obj a.1).2 = R) {b : OperationObjects p σ}
    (α : (operationTransport p hlift hfac g).obj a ⟶ b)
    [(operationFibre p hlift hfac σ).p.IsHomLift (𝟙 R) α] :
    p.IsHomLift (Prod.mkHom g (𝟙 R)) (transportHom p hlift g a ≫ α.1) := by
  have := isHomLift_comp_mkHom (transportHom p hlift g a) α.1 (isHomLift_transportHom hlift g a ha)
    (isHomLift_of_fibre hlift hfac α)
  rwa [Category.comp_id] at this

/-- **The criterion**: when the square is a pullback of objects over reduced algebras, the map to
the 2-fibre product is an equivalence over each reduced algebra. -/
theorem isEquivalence_fiber_squareFunctor (H : IsObjectPullback p e f e' f')
    (R : CommAlgCat.{u} k) (hR : IsReduced R) :
    (Functor.Fiber.inducedFunctor
      (fiberInclusion_comp_eq (squareFunctor hlift hfac hsq) R)).IsEquivalence := by
  let E := Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq (squareFunctor hlift hfac hsq) R)
  let Fx := operationFibre p hlift hfac x
  have hx : ∀ a : Fx.p.Fiber R, (p.obj a.1.1).2 = R := fun a => a.2
  have hu : ∀ a : Fx.p.Fiber R, (p.obj (transportObj p hlift f a.1).1).2 = R := fun a =>
    (transportObj_snd p hlift f a.1).symm.trans (hx a)
  have hy : ∀ a : Fx.p.Fiber R, (p.obj (transportObj p hlift e a.1).1).2 = R := fun a =>
    (transportObj_snd p hlift e a.1).symm.trans (hx a)
  have hθ : ∀ a : Fx.p.Fiber R,
      (operationFibre p hlift hfac v').p.IsHomLift (𝟙 R) (squareHom hlift hfac hsq a.1) :=
    fun a => by
      have := isHomLift_squareHom hlift hfac hsq a.1
      have e₀ : (operationFibre p hlift hfac u').p.obj
        ((operationTransport p hlift hfac f).obj a.1) = R := hu a
      rwa [e₀] at this
  have hψu : ∀ a : Fx.p.Fiber R, p.IsHomLift (Prod.mkHom e' (𝟙 R))
      (transportHom p hlift e' (transportObj p hlift f a.1) ≫
        (squareHom hlift hfac hsq a.1).1) := fun a => by
    have := hθ a
    exact isHomLift_transportHom_comp hlift hfac e' _ (hu a) (squareHom hlift hfac hsq a.1)
  have hψy : ∀ a : Fx.p.Fiber R, p.IsHomLift (Prod.mkHom f' (𝟙 R))
      (transportHom p hlift f' (transportObj p hlift e a.1)) := fun a =>
    isHomLift_transportHom hlift f' _ (hy a)
  -- compatible morphisms of the images come from a unique morphism
  have key : ∀ (a b : Fx.p.Fiber R) (α : transportObj p hlift f a.1 ⟶ transportObj p hlift f b.1)
      (β : transportObj p hlift e a.1 ⟶ transportObj p hlift e b.1),
      (operationFibre p hlift hfac u').p.IsHomLift (𝟙 R) α →
      (operationFibre p hlift hfac y).p.IsHomLift (𝟙 R) β →
      (operationTransport p hlift hfac e').map α ≫ squareHom hlift hfac hsq b.1 =
        squareHom hlift hfac hsq a.1 ≫ (operationTransport p hlift hfac f').map β →
      ∃! χ : a.1.1 ⟶ b.1.1, p.IsHomLift (Prod.mkHom (𝟙 x) (𝟙 R)) χ ∧
        χ ≫ transportHom p hlift f b.1 = transportHom p hlift f a.1 ≫ α.1 ∧
        χ ≫ transportHom p hlift e b.1 = transportHom p hlift e a.1 ≫ β.1 :=
      fun a b α β hα hβ w => by
    refine H.existsUnique_hom hR _ _ _ _ _ _
      (isHomLift_transportHom hlift f b.1 (hx b)) (isHomLift_transportHom hlift e b.1 (hx b))
      (hψu b) (hψy b) (transportHom_comp_squareHom hlift hfac hsq b.1)
      (isHomLift_transportHom_comp hlift hfac f a.1 (hx a) α)
      (isHomLift_transportHom_comp hlift hfac e a.1 (hx a) β) ?_
    have w' : ((operationTransport p hlift hfac e').map α).1 ≫
        (squareHom hlift hfac hsq b.1).1 = (squareHom hlift hfac hsq a.1).1 ≫
          ((operationTransport p hlift hfac f').map β).1 := congrArg Subtype.val w
    simp only [Category.assoc]
    rw [reassoc_of% (transportHom_map hlift hfac e' α), w',
      reassoc_of% (transportHom_comp_squareHom hlift hfac hsq a.1),
      ← transportHom_map hlift hfac f' β]
  -- the morphism of the transports of a morphism
  have hsol : ∀ {a b : Fx.p.Fiber R} (φ : a ⟶ b), p.IsHomLift (Prod.mkHom (𝟙 x) (𝟙 R)) φ.1.1 :=
    fun φ => by
      have := φ.2
      exact isHomLift_of_fibre hlift hfac φ.1
  have : E.Faithful := ⟨fun {a b φ ψ} h => by
    have hp : (squareFunctor hlift hfac hsq).map φ.1 = (squareFunctor hlift hfac hsq).map ψ.1 :=
      congrArg Subtype.val h
    have hf₁ : (operationTransport p hlift hfac f).map φ.1 =
        (operationTransport p hlift hfac f).map ψ.1 :=
      congrArg ClassicalPrestack.FiberProductPoint.Hom.fst hp
    have hf₂ : (operationTransport p hlift hfac e).map φ.1 =
        (operationTransport p hlift hfac e).map ψ.1 :=
      congrArg ClassicalPrestack.FiberProductPoint.Hom.snd hp
    have := φ.2
    refine Subtype.ext (Subtype.ext ((key a b ((operationTransport p hlift hfac f).map φ.1)
      ((operationTransport p hlift hfac e).map φ.1) inferInstance inferInstance
      (squareHom_naturality hlift hfac hsq φ.1)).unique
      ⟨hsol φ, transportHom_map hlift hfac f φ.1, transportHom_map hlift hfac e φ.1⟩
      ⟨hsol ψ, (transportHom_map hlift hfac f ψ.1).trans (by rw [hf₁]),
        (transportHom_map hlift hfac e ψ.1).trans (by rw [hf₂])⟩))⟩
  have : E.Full := ⟨fun {a b} φ => by
    let α : transportObj p hlift f a.1 ⟶ transportObj p hlift f b.1 := φ.1.fst
    let β : transportObj p hlift e a.1 ⟶ transportObj p hlift e b.1 := φ.1.snd
    have hs : (operationFibre p hlift hfac u').p.IsHomLift (𝟙 R) α := by
      have := φ.2
      exact IsHomLift.of_fac' _ _ _ (hu a) (hu b)
        (IsHomLift.fac' (fiberProduct (operationTransport p hlift hfac e')
          (operationTransport p hlift hfac f')).p (𝟙 R) φ.1)
    have hα : (p.map α.1).2 = eqToHom ((hu a).trans (hu b).symm) :=
      (IsHomLift.fac' (operationFibre p hlift hfac u').p (𝟙 R) α).trans (by simp)
    have hy' : (operationFibre p hlift hfac y).p.IsHomLift (𝟙 R) β := by
      have e₁ : (operationFibre p hlift hfac u').p.map α = _ := hα
      have h₂ := ClassicalPrestack.FiberProductPoint.isHomLift_snd φ.1
      exact IsHomLift.of_fac' _ _ _ (hy a) (hy b)
        ((@IsHomLift.fac' _ _ _ _ (operationFibre p hlift hfac y).p _ _ _ _ _ _ h₂).trans
          ((congrArg (fun m => eqToHom _ ≫ m ≫ eqToHom _) e₁).trans (by simp)))
    obtain ⟨χ, ⟨hχ, h₁, h₂⟩, -⟩ := key a b α β hs hy' φ.1.w
    have := hχ
    have hχm : p.map χ = Prod.mkHom (eqToHom (a.1.2.trans b.1.2.symm))
        (eqToHom ((hx a).trans (hx b).symm)) :=
      (IsHomLift.fac' p (Prod.mkHom (𝟙 x) (𝟙 R)) χ).trans (Prod.ext (by simp) (by simp))
    let χ' : a.1 ⟶ b.1 := ⟨χ, IsHomLift.of_fac' _ _ _ a.1.2 b.1.2
      ((congrArg Prod.fst hχm).trans (by simp))⟩
    have hlift' : Fx.p.IsHomLift (𝟙 R) χ' :=
      IsHomLift.of_fac' _ _ _ (hx a) (hx b) ((congrArg Prod.snd hχm).trans (by simp))
    refine ⟨⟨χ', hlift'⟩, Subtype.ext (ClassicalPrestack.FiberProductPoint.Hom.ext ?_ ?_)⟩
    · refine Subtype.ext (factor_ext hfac (transportHom p hlift f a.1) (map_ext_of_snd ?_)
        ((transportHom_map hlift hfac f χ').symm.trans h₁))
      refine (transport_map_snd hlift hfac f χ').trans
        ((congrArg (fun m => eqToHom _ ≫ m ≫ eqToHom _) (congrArg Prod.snd hχm)).trans
          (Eq.trans ?_ hα.symm))
      simp
    · refine Subtype.ext (factor_ext hfac (transportHom p hlift e a.1) (map_ext_of_snd ?_)
        ((transportHom_map hlift hfac e χ').symm.trans h₂))
      refine (transport_map_snd hlift hfac e χ').trans
        ((congrArg (fun m => eqToHom _ ≫ m ≫ eqToHom _) (congrArg Prod.snd hχm)).trans
          (Eq.trans ?_ (IsHomLift.fac' (operationFibre p hlift hfac y).p (𝟙 R) β).symm))
      simp⟩
  have : E.EssSurj := ⟨fun Q => by
    let P : ClassicalPrestack.FiberProductPoint (operationTransport p hlift hfac e')
      (operationTransport p hlift hfac f') := Q.1
    let U : OperationObjects p u' := P.fst
    let Y : OperationObjects p y := P.snd
    have hU : (p.obj U.1).2 = R := Q.2
    have hY : (p.obj Y.1).2 = R := P.base_eq.trans hU
    have hi : (operationFibre p hlift hfac v').p.IsHomLift (𝟙 R) P.iso.hom := by
      have := P.isHomLift
      rwa [show (operationFibre p hlift hfac u').p.obj P.fst = R from hU] at this
    obtain ⟨X, φu, φy, hφu, hφy, hc⟩ := H.exists_obj hR
      (transportHom p hlift e' U ≫ P.iso.hom.1) (transportHom p hlift f' Y)
      (isHomLift_transportHom_comp hlift hfac e' U hU P.iso.hom)
      (isHomLift_transportHom hlift f' Y hY)
    have hX : p.obj X = (x, R) := IsHomLift.domain_eq p (Prod.mkHom f (𝟙 R)) φu
    let a : Fx.p.Fiber R := ⟨⟨X, congrArg Prod.fst hX⟩, congrArg Prod.snd hX⟩
    obtain ⟨α, hα, hα'⟩ := exists_transport_factor hlift hfac f a.1 (hx a) U hU φu
    obtain ⟨β, hβ, hβ'⟩ := exists_transport_factor hlift hfac e a.1 (hx a) Y hY φy
    have hw : (operationTransport p hlift hfac e').map α ≫ P.iso.hom =
        squareHom hlift hfac hsq a.1 ≫ (operationTransport p hlift hfac f').map β := by
      refine Subtype.ext (factor_ext hfac
        (transportHom p hlift f a.1 ≫ transportHom p hlift e' (transportObj p hlift f a.1))
        (map_ext_of_snd ?_) ?_)
      · have l₁ : (operationFibre p hlift hfac v').p.IsHomLift (𝟙 R)
            ((operationTransport p hlift hfac e').map α ≫ P.iso.hom) := inferInstance
        have := hθ a
        have l₂ : (operationFibre p hlift hfac v').p.IsHomLift (𝟙 R)
            (squareHom hlift hfac hsq a.1 ≫ (operationTransport p hlift hfac f').map β) :=
          inferInstance
        exact (@IsHomLift.fac' _ _ _ _ (operationFibre p hlift hfac v').p _ _ _ _ (𝟙 R) _
          l₁).trans (@IsHomLift.fac' _ _ _ _ (operationFibre p hlift hfac v').p _ _ _ _ (𝟙 R) _
          l₂).symm
      · refine (Category.assoc _ _ _).trans ?_
        change transportHom p hlift f a.1 ≫ transportHom p hlift e' (transportObj p hlift f a.1) ≫
            ((operationTransport p hlift hfac e').map α).1 ≫ P.iso.hom.1 =
          (transportHom p hlift f a.1 ≫ transportHom p hlift e' (transportObj p hlift f a.1)) ≫
            (squareHom hlift hfac hsq a.1).1 ≫ ((operationTransport p hlift hfac f').map β).1
        calc _ = transportHom p hlift f a.1 ≫ α.1 ≫ transportHom p hlift e' U ≫ P.iso.hom.1 :=
            congrArg (transportHom p hlift f a.1 ≫ ·) ((Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ _) (transportHom_map hlift hfac e' α).symm).trans
                (Category.assoc _ _ _)))
          _ = φu ≫ transportHom p hlift e' U ≫ P.iso.hom.1 :=
            (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hα')
          _ = φy ≫ transportHom p hlift f' Y := hc
          _ = transportHom p hlift e a.1 ≫ transportHom p hlift f' (transportObj p hlift e a.1) ≫
              ((operationTransport p hlift hfac f').map β).1 :=
            ((congrArg (· ≫ _) hβ'.symm).trans (Category.assoc _ _ _)).trans
              (congrArg (transportHom p hlift e a.1 ≫ ·) (transportHom_map hlift hfac f' β))
          _ = _ := (Category.assoc _ _ _).symm.trans (((congrArg (· ≫ _)
              (transportHom_squareHom hlift hfac hsq a.1).symm).trans (Category.assoc _ _ _)))
    let m : (squareFunctor hlift hfac hsq).obj a.1 ⟶ P := ⟨α, β, hw⟩
    let FP := fiberProduct (operationTransport p hlift hfac e')
      (operationTransport p hlift hfac f')
    have hm : FP.p.IsHomLift (𝟙 R) m :=
      IsHomLift.of_fac' FP.p _ _ (hu a) Q.2
        (IsHomLift.fac' (operationFibre p hlift hfac u').p (𝟙 R) α)
    have := FP.isStronglyCocartesian_of_isHomLift (𝟙 R) m
    have : IsIso m := Functor.IsStronglyCocartesian.isIso_of_base_isIso FP.p (𝟙 R) m
    have : FP.p.IsHomLift (𝟙 R) (asIso m).hom := hm
    have hinv : FP.p.IsHomLift (𝟙 R) (asIso m).inv :=
      IsHomLift.lift_id_inv FP.p R (asIso m)
    exact ⟨a, ⟨⟨⟨m, hm⟩, ⟨(asIso m).inv, hinv⟩, Subtype.ext (asIso m).hom_inv_id,
      Subtype.ext (asIso m).inv_hom_id⟩⟩⟩⟩
  exact { }

end LanglandsTheory.Hecke

end
