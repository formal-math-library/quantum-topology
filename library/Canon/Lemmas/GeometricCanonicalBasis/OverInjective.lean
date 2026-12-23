import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pushforward
import Mathlib.Algebra.DirectSum.Module
import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-!
# Injective presheaves of modules over an object

Let `X` be an object of a category `C`. The restriction of presheaves of modules on `C` to the
objects over `X` has an exact left adjoint: its value at `E` is the direct sum of the values at all
morphisms `E ⟶ X`. So the restriction preserves injective presheaves.

## Main results

* `injective_pushforward₀_forget`: the restriction of an injective presheaf of modules to the
  objects over `X` is injective.
-/

universe w v u u'

open CategoryTheory Opposite DirectSum

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

namespace OverSum

variable {C : Type u} [Category.{v} C] {R : Cᵒᵖ ⥤ RingCat.{u'}} {X : C}
  (A B : PresheafOfModules.{w} ((Over.forget X).op ⋙ R)) {E E' : C}

/-- The value of a presheaf over `X` at a morphism `E ⟶ X`, as a module over the ring at `E`. -/
@[instance_reducible]
def module (f : E ⟶ X) : Module (R.obj (op E)) (A.obj (op (Over.mk f))) :=
  inferInstanceAs (Module (((Over.forget X).op ⋙ R).obj (op (Over.mk f))) _)

attribute [local instance] module

/-- The direct sum of the values of a presheaf over `X` at all morphisms to `X`. -/
abbrev Obj (E : C) : Type (max v w) := ⨁ f : E ⟶ X, A.obj (op (Over.mk f))

open scoped Classical in
/-- The inclusion of the value at a morphism to `X`. -/
def of (f : E ⟶ X) : A.obj (op (Over.mk f)) →ₗ[R.obj (op E)] Obj A E :=
  DirectSum.lof (R.obj (op E)) _ (fun f : E ⟶ X ↦ A.obj (op (Over.mk f))) f

section

variable {A} {M : Type*} [AddCommGroup M]

/-- Additive maps from the direct sum agree if they agree on the summands. -/
theorem hom_ext {φ ψ : Obj A E →+ M} (h : ∀ f x, φ (of A f x) = ψ (of A f x)) : φ = ψ := by
  classical
  exact DirectSum.addHom_ext h

open scoped Classical in
/-- The additive map with given values at all morphisms to `X`. -/
def lift (φ : ∀ f : E ⟶ X, A.obj (op (Over.mk f)) →+ M) : Obj A E →+ M :=
  DirectSum.toAddMonoid φ

open scoped Classical in
/-- The additive map with given values has these values. -/
theorem lift_of (φ : ∀ f : E ⟶ X, A.obj (op (Over.mk f)) →+ M) (f : E ⟶ X) (x) :
    lift φ (of A f x) = φ f x :=
  DirectSum.toAddMonoid_of φ f x

end

/-- The restriction along a morphism. -/
def map (g : E' ⟶ E) : Obj A E →+ Obj A E' :=
  lift fun f ↦ (of A (g ≫ f)).toAddMonoidHom.comp
    (A.restrictₛₗ (Over.homMk g : Over.mk (g ≫ f) ⟶ Over.mk f).op).toAddMonoidHom

/-- The restriction of an element of a summand. -/
theorem map_of (g : E' ⟶ E) {f : E ⟶ X} {f' : E' ⟶ X} (h : g ≫ f = f')
    (x : A.obj (op (Over.mk f))) : map A g (of A f x) =
      of A f' (A.restrictₛₗ (Over.homMk g h : Over.mk f' ⟶ Over.mk f).op x) := by
  subst h
  exact lift_of _ f x

/-- Restriction is semilinear. -/
theorem map_smul (g : E' ⟶ E) (r : R.obj (op E)) (x : Obj A E) :
    map A g (r • x) = R.map g.op r • map A g x := by
  suffices h : (map A g).comp (DistribSMul.toAddMonoidHom _ r) =
      (DistribSMul.toAddMonoidHom _ (R.map g.op r)).comp (map A g) from DFunLike.congr_fun h x
  refine hom_ext fun f x ↦ ?_
  change map A g (r • of A f x) = R.map g.op r • map A g (of A f x)
  rw [← LinearMap.map_smul, map_of A g rfl, map_of A g rfl]
  exact (congrArg (of A (g ≫ f)) (A.map_smul
    (Over.homMk g : Over.mk (g ≫ f) ⟶ Over.mk f).op r x)).trans (LinearMap.map_smul _ _ _)

/-- The presheaf of the direct sums, as a presheaf of abelian groups. -/
def abPresheaf : Cᵒᵖ ⥤ Ab.{max v w} where
  obj E := .of (Obj A E.unop)
  map g := AddCommGrpCat.ofHom (map A g.unop)
  map_id E := by
    refine AddCommGrpCat.hom_ext (hom_ext fun f x ↦
      (map_of A _ (Category.id_comp f) x).trans (congrArg (of A f) ?_))
    have h : (Over.homMk (𝟙 E.unop) (Category.id_comp f) : Over.mk f ⟶ Over.mk f).op = 𝟙 _ := rfl
    refine (A.congr_map_apply h x).trans ?_
    rw [A.map_id]
    rfl
  map_comp {E E' E''} g g' := by
    refine AddCommGrpCat.hom_ext (hom_ext fun f x ↦ ?_)
    refine (map_of A _ (f' := g'.unop ≫ g.unop ≫ f) (Category.assoc _ _ _) x).trans ?_
    refine Eq.trans ?_ (congrArg (map A g'.unop) (map_of A g.unop rfl x)).symm
    rw [map_of A g'.unop rfl]
    exact congrArg (of A _) (A.map_comp_apply
      (Over.homMk g.unop : Over.mk (g.unop ≫ f) ⟶ Over.mk f).op
      (Over.homMk g'.unop : Over.mk (g'.unop ≫ g.unop ≫ f) ⟶ Over.mk (g.unop ≫ f)).op x)

instance (E : Cᵒᵖ) : Module (R.obj E) ((abPresheaf A).obj E) :=
  inferInstanceAs (Module (R.obj (op E.unop)) (Obj A E.unop))

/-- The presheaf of the direct sums. -/
def presheaf : PresheafOfModules.{max v w} R :=
  .ofPresheaf (abPresheaf A) fun _ _ g r x ↦ map_smul A g.unop r x

variable {A B}

/-- The value of a morphism of presheaves over `X` at a morphism to `X`. -/
def appHom (i : A ⟶ B) (f : E ⟶ X) :
    A.obj (op (Over.mk f)) →ₗ[R.obj (op E)] B.obj (op (Over.mk f)) :=
  (i.app (op (Over.mk f))).hom

/-- The values of a morphism of presheaves are compatible with restriction. -/
theorem appHom_restrict (i : A ⟶ B) {U V : Over X} (g : V ⟶ U) (x : A.obj (op U)) :
    appHom i V.hom (A.restrictₛₗ g.op x) = B.restrictₛₗ g.op (appHom i U.hom x) :=
  PresheafOfModules.naturality_apply i g.op x

/-- The direct sums of a morphism of presheaves over `X`. -/
def sumHom (i : A ⟶ B) (E : C) : Obj A E →ₗ[R.obj (op E)] Obj B E :=
  DirectSum.lmap (appHom i)

/-- The direct sum of a morphism on a summand. -/
theorem sumHom_of (i : A ⟶ B) (f : E ⟶ X) (x) : sumHom i E (of A f x) = of B f (appHom i f x) := by
  classical
  exact DirectSum.lmap_lof (appHom i) f x

/-- The direct sums of a morphism of presheaves over `X`, as a morphism of presheaves. -/
def mapPresheaf (i : A ⟶ B) : presheaf A ⟶ presheaf B :=
  PresheafOfModules.homMk
    { app E := AddCommGrpCat.ofHom (sumHom i E.unop).toAddMonoidHom
      naturality E E' g := by
        refine AddCommGrpCat.hom_ext (hom_ext fun f x ↦ ?_)
        change sumHom i _ (map A g.unop (of A f x)) = map B g.unop (sumHom i _ (of A f x))
        rw [map_of A g.unop rfl, sumHom_of, sumHom_of, map_of B g.unop rfl]
        exact congrArg _ (appHom_restrict i (Over.homMk g.unop :
          Over.mk (g.unop ≫ f) ⟶ Over.mk f) x) }
    fun E r x ↦ (sumHom i E.unop).map_smul r x

instance (i : A ⟶ B) [Mono i] : Mono (mapPresheaf i) :=
  PresheafOfModules.mono_of_injective fun E ↦
    (DirectSum.lmap_injective (appHom (E := E.unop) i)).2 fun _ ↦
      PresheafOfModules.injective_of_mono i _

end OverSum

section

attribute [local instance] OverSum.module

variable {C : Type u} [Category.{v} C] {R : Cᵒᵖ ⥤ RingCat.{u'}} {X : C}
  {A B : PresheafOfModules.{max v w} ((Over.forget X).op ⋙ R)}
  {I : PresheafOfModules.{max v w} R}

namespace OverSum

variable (φ : A ⟶ (PresheafOfModules.pushforward₀ (Over.forget X) R).obj I)

/-- The value of a morphism to the restriction of a presheaf at a morphism to `X`. -/
def homApp {E : C} (f : E ⟶ X) : A.obj (op (Over.mk f)) →ₗ[R.obj (op E)] I.obj (op E) :=
  (φ.app (op (Over.mk f))).hom

/-- The values of a morphism to the restriction of a presheaf are compatible with restriction. -/
theorem homApp_restrict {U V : Over X} (g : V ⟶ U) (x : A.obj (op U)) :
    homApp φ V.hom (A.restrictₛₗ g.op x) = I.restrictₛₗ g.left.op (homApp φ U.hom x) :=
  PresheafOfModules.naturality_apply φ g.op x

/-- The morphism from the direct sums that a morphism to the restriction of a presheaf gives. -/
def sumDesc (E : C) : Obj A E →+ I.obj (op E) :=
  lift fun f ↦ (homApp φ f).toAddMonoidHom

/-- The morphism from the direct sums on a summand. -/
theorem sumDesc_of {E : C} (f : E ⟶ X) (x) : sumDesc φ E (of A f x) = homApp φ f x :=
  lift_of _ f x

/-- The morphism from the direct sums is linear. -/
theorem sumDesc_smul {E : C} (r : R.obj (op E)) (x : Obj A E) :
    sumDesc φ E (r • x) = r • sumDesc φ E x := by
  suffices h : (sumDesc φ E).comp (DistribSMul.toAddMonoidHom _ r) =
      (DistribSMul.toAddMonoidHom _ r).comp (sumDesc φ E) from DFunLike.congr_fun h x
  refine hom_ext fun f x ↦ ?_
  change sumDesc φ E (r • of A f x) = r • sumDesc φ E (of A f x)
  rw [← LinearMap.map_smul, sumDesc_of, sumDesc_of, LinearMap.map_smul]

/-- The morphism from the direct sums that a morphism to the restriction of a presheaf gives. -/
def descPresheaf : presheaf A ⟶ I :=
  PresheafOfModules.homMk
    { app E := AddCommGrpCat.ofHom (sumDesc φ E.unop)
      naturality E E' g := by
        refine AddCommGrpCat.hom_ext (hom_ext fun f x ↦ ?_)
        change sumDesc φ _ (map A g.unop (of A f x)) = I.restrictₛₗ g (sumDesc φ _ (of A f x))
        rw [map_of A g.unop rfl, sumDesc_of, sumDesc_of]
        exact homApp_restrict φ (Over.homMk g.unop : Over.mk (g.unop ≫ f) ⟶ Over.mk f) x }
    fun E r x ↦ sumDesc_smul φ r x

end OverSum

open OverSum

/-- The restriction of an injective presheaf of modules to the objects over `X` is injective. -/
theorem injective_pushforward₀_forget [Injective I] :
    Injective ((PresheafOfModules.pushforward₀ (Over.forget X) R).obj I) where
  factors {A B} φ i _ := by
    let ψ : presheaf B ⟶ I := Injective.factorThru (descPresheaf φ) (mapPresheaf i)
    have hψ : mapPresheaf i ≫ ψ = descPresheaf φ := Injective.comp_factorThru _ _
    let p (U : Over X) : B.obj (op (Over.mk U.hom)) →ₗ[R.obj (op U.left)] I.obj (op U.left) :=
      (ψ.app (op U.left)).hom ∘ₗ of B U.hom
    have hp {U V : Over X} (g : V ⟶ U) (x : B.obj (op U)) :
        p V (B.restrictₛₗ g.op x) = I.restrictₛₗ g.left.op (p U x) := by
      have h := PresheafOfModules.naturality_apply ψ g.left.op (of B U.hom x)
      exact (congrArg (ψ.app (op V.left)) (map_of B g.left (Over.w g) x).symm).trans h
    refine ⟨PresheafOfModules.homMk
      { app U := AddCommGrpCat.ofHom (p U.unop).toAddMonoidHom
        naturality U V g := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x ↦ hp g.unop x) }
      fun U r x ↦ (p U.unop).map_smul r x, ?_⟩
    refine PresheafOfModules.hom_ext fun U ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    have h := congr(($hψ).app (op U.unop.left) (of A U.unop.hom x))
    refine (congrArg (ψ.app (op U.unop.left)) (sumHom_of i U.unop.hom x).symm).trans (h.trans ?_)
    exact sumDesc_of φ U.unop.hom x

end

end ComparisonTheorems.GeometricCanonicalBasis
