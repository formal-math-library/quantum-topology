import Canon.LanglandsStatement.DetLine
import Canon.Lemmas.ClassicalLanglands.Coherent.Approximation.ModuleModel
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.BundleLine
import Canon.Lemmas.ClassicalLanglands.SquareRoot.StackConst
import Canon.Lemmas.FurtherNotions.StackSections.Restriction

/-!
# Lines on the stack of bundles by global sections

A line bundle on the families of bundles gives, by global sections over affine test schemes, a line
on the stack of bundles on algebras: the sections of an invertible module on an affine scheme are
an invertible module and those of an inverse image are spanned by pulled back sections.

## Main results

* `AlgebraicGeometry.StackModule.IsLineBundle.map_pullbackSec_id`, `map_pullbackSec_comp`.
* `LanglandsStatement.sectionsLine`: the line.
* `LanglandsStatement.exists_isDetLine_of_isLineBundle`: the determinant line.
-/

noncomputable section

universe u v w

open CategoryTheory Opposite TensorProduct

namespace AlgebraicGeometry.StackModule

open Scheme.Modules hiding pullback
open FurtherNotions.StackSections (map_comp_pullbackSec map_id_pullbackSec)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {π : Y ⥤ Over B} {L : StackModule π}

/-- Each module of a line bundle on a stack is invertible. -/
theorem IsLineBundle.isInvertible (hL : L.IsLineBundle) (y : Y) : (L.obj y).IsInvertible :=
  isInvertible_of_isGenerator fun x => by
    obtain ⟨U, hx, e, he⟩ :=
      ClassicalLanglands.CurveBridge.exists_frame_fin (hL.isLocallyFree y) x
    refine ⟨U, hx, e 0, isGenerator_iff_isFrame.2 ?_⟩
    rwa [show (fun _ : Fin 1 => e 0) = e from funext fun i => congrArg e (Subsingleton.elim 0 i)]

/-- The comparison map of an identity fixes sections. -/
theorem IsLineBundle.map_pullbackSec_id (_ : L.IsLineBundle) {a : Y} (g : a ⟶ a) (hg : g = 𝟙 a)
    (x : Γ(L.obj a, ⊤)) :
    (L.map g).app ⊤ (pullbackSec (π.map g).left (L.obj a) ⊤ x) = x := by
  subst hg
  exact map_id_pullbackSec L a x

/-- The comparison map of a composite on sections is the composite. -/
theorem IsLineBundle.map_pullbackSec_comp (_ : L.IsLineBundle) {a b c : Y} (f : a ⟶ b)
    (g : b ⟶ c) (h : a ⟶ c) (e : h = f ≫ g) (x : Γ(L.obj c, ⊤)) :
    (L.map h).app ⊤ (pullbackSec (π.map h).left (L.obj c) ⊤ x) =
      (L.map f).app ⊤ (pullbackSec (π.map f).left (L.obj b) ⊤
        ((L.map g).app ⊤ (pullbackSec (π.map g).left (L.obj c) ⊤ x))) := by
  subst e
  exact map_comp_pullbackSec L f g x

/-- On affine test schemes the images of sections span. -/
theorem IsLineBundle.span_range_map (hL : L.IsLineBundle) {a b : Y} (f : a ⟶ b)
    [IsAffine (π.obj a).left] [IsAffine (π.obj b).left] :
    Submodule.span Γ((π.obj a).left, ⊤) (Set.range fun x : Γ(L.obj b, ⊤) =>
      (L.map f).app ⊤ (pullbackSec (π.map f).left (L.obj b) ⊤ x)) = ⊤ := by
  have := (hL.isLocallyFree b).isVectorBundle.isQuasicoherent
  let g := (π.map f).left
  let l : Γ((Scheme.Modules.pullback g).obj (L.obj b), ⊤) →ₗ[Γ((π.obj a).left, ⊤)]
      Γ(L.obj a, ⊤) :=
    { toFun := fun s => (L.map f).app ⊤ s
      map_add' := fun s t => map_add ((L.map f).app ⊤).hom s t
      map_smul' := fun r s => Hom.app_smul (L.map f) r s }
  have hl : Function.Surjective l := fun t => by
    refine ⟨(inv (L.map f)).app ⊤ t, ?_⟩
    exact congr(($(IsIso.inv_hom_id (L.map f))).app ⊤ t)
  have hspan := span_range_pullbackSection g (L.obj b) (isAffineOpen_top _) (isAffineOpen_top _)
    (le_top : (⊤ : (π.obj a).left.Opens) ≤ g ⁻¹ᵁ ⊤)
  have hrange : (Set.range fun x : Γ(L.obj b, ⊤) =>
      (L.map f).app ⊤ (pullbackSec g (L.obj b) ⊤ x)) =
      l '' Set.range (pullbackSectionHom g (L.obj b) (U := ⊤) (V := ⊤) le_top) := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun x => congrArg ((L.map f).app ⊤) (res_self _).symm)
  rw [hrange, Submodule.span_image, hspan, Submodule.map_top, LinearMap.range_eq_top.2 hl]

end AlgebraicGeometry.StackModule

namespace LanglandsStatement

open MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands

/-- An invertible module stays invertible along a bijective map of rings. -/
theorem invertible_compHom {R S : Type u} [CommRing R] [CommRing S] {M : Type u} [AddCommGroup M]
    [Module S M] [Module.Invertible S M] (e : R →+* S) (he : Function.Bijective e) :
    letI := Module.compHom M e
    Module.Invertible R M := by
  let := Module.compHom M e
  let := (RingEquiv.ofBijective e he).symm.toRingHom.toAlgebra
  have : IsScalarTower S R M := ⟨fun s r m => by
    show e ((RingEquiv.ofBijective e he).symm s * r) • m = s • e r • m
    rw [map_mul, mul_smul]
    exact congrArg (· • e r • m) ((RingEquiv.ofBijective e he).apply_symm_apply s)⟩
  refine Module.Invertible.congr (LinearEquiv.ofBijective
    (LinearMap.liftBaseChange R (LinearMap.id : M →ₗ[S] M)) ⟨?_, fun m => ⟨1 ⊗ₜ m, by simp⟩⟩)
  refine Function.LeftInverse.injective (g := fun m => (1 : R) ⊗ₜ[S] m) fun t => ?_
  induction t with
  | zero => simp
  | tmul r m =>
    have hr : r = algebraMap S R (e r) * 1 := by
      rw [mul_one]
      exact ((RingEquiv.ofBijective e he).symm_apply_apply r).symm
    simp only [LinearMap.liftBaseChange_tmul, LinearMap.id_apply]
    change (1 : R) ⊗ₜ[S] (e r • m) = r ⊗ₜ[S] m
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, ← hr]
  | add x y hx hy =>
    simp only [map_add, TensorProduct.tmul_add] at hx hy ⊢
    rw [hx, hy]

/-- A spanning set spans along a surjective map of rings. -/
theorem span_compHom {R S : Type u} [CommRing R] [CommRing S] {M : Type u} [AddCommGroup M]
    [Module S M] (e : R →+* S) (he : Function.Surjective e) (t : Set M)
    (ht : Submodule.span S t = ⊤) :
    letI := Module.compHom M e
    Submodule.span R t = ⊤ := by
  let := Module.compHom M e
  refine Submodule.eq_top_iff'.2 fun y => ?_
  have hy : y ∈ Submodule.span S t := ht.ge Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem z hz => exact Submodule.subset_span hz
  | zero => exact zero_mem _
  | add z z' _ _ hz hz' => exact add_mem hz hz'
  | smul r z _ hz =>
    obtain ⟨s, rfl⟩ := he r
    exact Submodule.smul_mem _ s hz

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {C : Over (Spec (CommRingCat.of k))}

/-- An identity of points gives the identity of families. -/
theorem bunFamilyMap_id (a : BunPoint C
      ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) :
    bunFamilyMap (𝟙 a) = 𝟙 (bunFamily a) := by
  have h₁ : Bun.Hom.base (bunFamilyMap (𝟙 a)) = Bun.Hom.base (𝟙 (bunFamily a)) :=
    (algSpec (CommRingCat.of k)).map_id (op a.algebra)
  have h₂ : (bunFamilyMap (𝟙 a)).map.hom = (Bun.Hom.map (𝟙 (bunFamily a))).hom := by
    rw [Bun.id_hom]
    rfl
  exact Bun.Hom.ext' h₁ h₂

/-- A composite of points gives the composite of families. -/
theorem bunFamilyMap_comp {a b c : BunPoint C
      ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}
    (φ : a ⟶ b) (ψ : b ⟶ c) :
    bunFamilyMap (φ ≫ ψ) = bunFamilyMap ψ ≫ bunFamilyMap φ := by
  have h₁ : Bun.Hom.base (bunFamilyMap (φ ≫ ψ)) = (bunFamilyMap ψ).base ≫ (bunFamilyMap φ).base :=
    (algSpec (CommRingCat.of k)).map_comp ψ.map.op φ.map.op
  have h₂ : (bunFamilyMap (φ ≫ ψ)).map.hom =
      (bunFamilyMap ψ).map.hom ≫ (bunFamilyMap φ).map.hom := rfl
  exact Bun.Hom.ext' h₁ h₂
/-- The functions on the spectrum of the algebra of a point. -/
abbrev pointFunctions (a : BunPoint C
      ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) :
    a.algebra →+* Γ((Bun.toBase.obj (bunFamily a)).left, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of a.algebra)).inv.hom

/-- They are all the functions. -/
theorem pointFunctions_bijective (a : BunPoint C
      ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) :
    Function.Bijective (pointFunctions a) :=
  ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of a.algebra)).inv

/-- They are natural. -/
theorem app_pointFunctions {a b : BunPoint C
      ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))} (φ : a ⟶ b) (r : a.algebra) :
    (Bun.toBase.map (bunFamilyMap φ)).left.app ⊤ (pointFunctions a r) =
      pointFunctions b (φ.map.hom r) :=
  (ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ.map.hom.toRingHom)) r).symm

variable (M : StackModule
  (Bun.toBase (C := C) (G := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))))

/-- The global sections at a point over an algebra, as a module over the algebra. -/
abbrev pointSections (a : BunPoint C
      ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) : ModuleCat.{u} a.algebra :=
  letI := Module.compHom Γ(M.obj (bunFamily a), ⊤) (pointFunctions a)
  ModuleCat.of a.algebra Γ(M.obj (bunFamily a), ⊤)

/-- The map of global sections along a morphism of points. -/
abbrev pointSectionsMap {a b : BunPoint C
      ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))} (φ : a ⟶ b) :
    pointSections M a →+ pointSections M b :=
  ((M.map (bunFamilyMap φ)).app ⊤).hom.comp
    (Scheme.Modules.pullbackSec (Bun.toBase.map (bunFamilyMap φ)).left (M.obj (bunFamily a)) ⊤)

/-- The map of global sections is semilinear. -/
theorem pointSectionsMap_smul {a b : BunPoint C
      ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))} (φ : a ⟶ b) (r : a.algebra)
    (x : Γ(M.obj (bunFamily a), ⊤)) :
    (M.map (bunFamilyMap φ)).app ⊤ (Scheme.Modules.pullbackSec
        (Bun.toBase.map (bunFamilyMap φ)).left (M.obj (bunFamily a)) ⊤ (pointFunctions a r • x)) =
      pointFunctions b (φ.map.hom r) • (M.map (bunFamilyMap φ)).app ⊤ (Scheme.Modules.pullbackSec
        (Bun.toBase.map (bunFamilyMap φ)).left (M.obj (bunFamily a)) ⊤ x) := by
  refine (congrArg _ (Scheme.Modules.pullbackSec_smul _ _ _ _ _)).trans ?_
  refine (Scheme.Modules.Hom.app_smul (M.map (bunFamilyMap φ)) _ _).trans ?_
  exact congrArg (· • _) (app_pointFunctions φ r)

/-- The base of the family of a point is affine. -/
theorem isAffine_bunFamily (a : BunPoint C
      ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) :
    IsAffine (Bun.toBase.obj (bunFamily a)).left :=
  inferInstanceAs (IsAffine (Spec _))

variable {M}

/-- The sections at a point are invertible. -/
theorem invertible_pointSections (hM : M.IsLineBundle) (a : BunPoint C
      ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) :
    letI := Module.compHom Γ(M.obj (bunFamily a), ⊤) (pointFunctions a)
    Module.Invertible a.algebra Γ(M.obj (bunFamily a), ⊤) :=
  have := isAffine_bunFamily a
  have : Module.Invertible Γ((Bun.toBase.obj (bunFamily a)).left, ⊤) Γ(M.obj (bunFamily a), ⊤) :=
    (hM.isInvertible (bunFamily a)).invertible_sections (isAffineOpen_top _)
  invertible_compHom (pointFunctions a) (pointFunctions_bijective a)

/-- The images of sections span. -/
theorem span_range_pointSectionsMap (hM : M.IsLineBundle) {a b : BunPoint C
      ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))} (φ : a ⟶ b) :
    letI := Module.compHom Γ(M.obj (bunFamily b), ⊤) (pointFunctions b)
    Submodule.span b.algebra (Set.range fun x : Γ(M.obj (bunFamily a), ⊤) =>
      (M.map (bunFamilyMap φ)).app ⊤ (Scheme.Modules.pullbackSec
        (Bun.toBase.map (bunFamilyMap φ)).left (M.obj (bunFamily a)) ⊤ x)) = ⊤ :=
  have := isAffine_bunFamily a
  have := isAffine_bunFamily b
  span_compHom (pointFunctions b) (pointFunctions_bijective b).2 _
    (hM.span_range_map (bunFamilyMap φ))

/-- The map of an identity fixes sections. -/
theorem pointSectionsMap_id (hM : M.IsLineBundle) (a : BunPoint C
      ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) (x : pointSections M a) :
    pointSectionsMap M (𝟙 a) x = x :=
  hM.map_pullbackSec_id (bunFamilyMap (𝟙 a))
    (bunFamilyMap_id a) x

/-- The map of a composite is the composite. -/
theorem pointSectionsMap_comp (hM : M.IsLineBundle) {a b c : BunPoint C
      ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))} (φ : a ⟶ b)
    (ψ : b ⟶ c) (x : pointSections M a) :
    pointSectionsMap M (φ ≫ ψ) x = pointSectionsMap M ψ (pointSectionsMap M φ x) :=
  hM.map_pullbackSec_comp (bunFamilyMap ψ) (bunFamilyMap φ) (bunFamilyMap (φ ≫ ψ))
    (bunFamilyMap_comp φ ψ) x

/-- The line of global sections of a line bundle on the families of bundles. -/
def sectionsLine (hM : M.IsLineBundle) : StackLine (bunStack C
      ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) where
  module a := pointSections M a
  invertible a := invertible_pointSections hM a
  map φ := pointSectionsMap M φ
  map_smul φ r x := pointSectionsMap_smul M φ r x
  span_range_map φ := span_range_pointSectionsMap hM φ
  map_id a x := pointSectionsMap_id hM a x
  map_comp φ ψ x := pointSectionsMap_comp hM φ ψ x

/-- If the determinant bundle is a line bundle then some line is the determinant line. -/
theorem exists_isDetLine_of_isLineBundle [Algebra.FiniteType k H]
    (h : (Bun.detAdjoint H C).IsLineBundle) :
    ∃ L : StackLine (bunStack C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))),
      IsDetLine L :=
  ⟨sectionsLine h, fun _ => AddMonoidHom.id _, fun _ => Function.bijective_id, fun _ _ _ => rfl,
    fun _ _ => rfl⟩

end LanglandsStatement

end
