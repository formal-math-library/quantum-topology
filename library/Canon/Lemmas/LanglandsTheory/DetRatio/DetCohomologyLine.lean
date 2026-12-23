import Canon.LanglandsStatement.DetRatio
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunRepFamily
import Canon.Lemmas.LanglandsStatement.DetLine.GlobalSections

/-!
# The determinant line as sections of the determinants of cohomology

The determinant line is the line `P ↦ D(g_P)` divided by a constant line from the ground field.
The latter is trivial, so the determinant line is isomorphic to the sections of `P ↦ D(g_P)`.

## Main results

* `LanglandsTheory.DetRatioTransfer.exists_tensorConst_generator`: tensoring with the constant module
  of a line from one point is bijective on global sections, compatibly with the comparison maps.
* `LanglandsTheory.DetRatioTransfer.nonempty_iso_detCohomologyLine`
-/

noncomputable section

universe u v w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite

namespace LanglandsTheory.DetRatioTransfer

open AlgebraicGeometry ClassicalLanglands.CurveBridge

section Sheaves

open Scheme.Modules

variable {S : Scheme.{u}}

/-- On a scheme with one point a module that is locally free of rank one has a global frame. -/
theorem exists_frame_one [Subsingleton S] [Nonempty S] {M : S.Modules}
    (hM : IsLocallyFreeOfRank 1 M) : ∃ e : Γ(M, ⊤), IsFrame M fun _ : Fin 1 => e := by
  obtain ⟨U, hx, e, he⟩ := exists_frame_fin hM (Classical.arbitrary S)
  have hU : (⊤ : S.Opens) ≤ U := fun y _ => Subsingleton.elim (Classical.arbitrary S) y ▸ hx
  refine ⟨sectionRes M hU (e 0), ?_⟩
  convert! isFrame_res he hU using 1
  funext i
  rw [Subsingleton.elim i 0]

/-- A map out of an inverse image takes the inverse image of one global section to another. -/
def TakesSection {X : Scheme.{u}} (φ : X ⟶ S) {M : S.Modules} {N : X.Modules}
    (l : (pullback φ).obj M ⟶ N) (x : Γ(M, ⊤)) (y : Γ(N, ⊤)) : Prop :=
  l.app (φ ⁻¹ᵁ ⊤) (pullbackSec φ M ⊤ x) = y

/-- The identification along a composite takes the inverse images of a global section in turn to
its inverse image along the composite. -/
theorem takesSection_pullbackCompCongrIso {X Z : Scheme.{u}} {φ : X ⟶ S} {q : S ⟶ Z} {q' : X ⟶ Z}
    (w : φ ≫ q = q') (M : Z.Modules) (e : Γ(M, ⊤)) :
    TakesSection φ (pullbackCompCongrIso w M).hom (pullbackSec q M ⊤ e) (pullbackSec q' M ⊤ e) := by
  subst w
  rw [pullbackCompCongrIso_rfl]
  exact pullbackComp_pullbackSec φ q M e

/-- Products with a frame of one member, as a map into the tensor product. -/
def tensorFrameHom (M : S.Modules) {N : S.Modules} (t : Γ(N, ⊤)) : M ⟶ tensorObj M N :=
  ⟨{ app := fun U => ModuleCat.ofHom (X := M.val.obj U)
      (Y := (Scheme.Modules.tensorObj M N).val.obj U)
      { toFun := fun m : Γ(M, U.unop) => tmul m (sectionRes N le_top t)
        map_add' := fun m m' => add_tmul_left m m' _
        map_smul' := fun r m => smul_tmul_left r m _ }
     naturality := fun {U V} i => ModuleCat.hom_ext <| LinearMap.ext fun (m : Γ(M, U.unop)) => by
      refine Eq.trans ?_ (res_tmul (M := M) (N := N) i.unop.le m (sectionRes N le_top t)).symm
      exact congrArg (tmul (M := M) _) (sectionRes_sectionRes N le_top i.unop.le t).symm }⟩

/-- On all of the scheme the map is the product with the frame. -/
theorem tensorFrameHom_app_top (M : S.Modules) {N : S.Modules} (t : Γ(N, ⊤)) (m : Γ(M, ⊤)) :
    (tensorFrameHom M t).app ⊤ m = tmul m t :=
  congrArg (tmul (M := M) m) (res_self t)

/-- Products with a frame of one member are bijective on global sections. -/
theorem bijective_tmul_frame {M : S.Modules} (hM : IsLocallyFreeOfRank 1 M) {N : S.Modules}
    {t : Γ(N, ⊤)} (ht : IsFrame N fun _ : Fin 1 => t) :
    Function.Bijective fun m : Γ(M, ⊤) => tmul m t := by
  have : IsIso (tensorFrameHom M t) := by
    refine isIso_of_locally_bijective _ fun x => ?_
    obtain ⟨U, hx, e, he⟩ := exists_frame_fin hM x
    refine ⟨U, hx, fun V h => bijective_app_of_isFrame _ he ?_ h⟩
    exact (he.tmul (isFrame_res ht (le_top : U ≤ ⊤))).reindex
      (Equiv.prodUnique (Fin 1) (Fin 1)).symm
  have hb : Function.Bijective ((tensorFrameHom M t).app ⊤) :=
    have : IsIso ((tensorFrameHom M t).app ⊤) :=
      Scheme.Modules.Hom.isIso_iff_isIso_app.1 inferInstance ⊤
    ConcreteCategory.bijective_of_isIso _
  convert! hb using 1
  exact funext fun m => (tensorFrameHom_app_top M t m).symm

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {π : Y ⥤ Over B} {D : StackModule π}

/-- **A constant line from one point is invisible**: a global generator of `N` gives bijections
between the sections of `D` and of `D ⊗ N`, linear and natural in the points. -/
theorem exists_tensorConst_generator [Subsingleton B] [Nonempty B] (hD : D.IsLineBundle)
    {N : B.Modules} [N.IsQuasicoherent] (hN : IsLocallyFreeOfRank 1 N) :
    ∃ μ : ∀ y : Y, Γ(D.obj y, ⊤) →+ Γ((D.tensor (StackModule.const π N)).obj y, ⊤),
      (∀ y, Function.Bijective (μ y)) ∧
      (∀ y (r : Γ((π.obj y).left, ⊤)) (x : Γ(D.obj y, ⊤)), μ y (r • x) = r • μ y x) ∧
      ∀ {a b : Y} (f : a ⟶ b) (x : Γ(D.obj b, ⊤)),
        μ a ((D.map f).app ⊤ (pullbackSec (π.map f).left (D.obj b) ⊤ x)) =
          ((D.tensor (StackModule.const π N)).map f).app ⊤
            (pullbackSec (π.map f).left _ ⊤ (μ b x)) := by
  obtain ⟨e, he⟩ := exists_frame_one hN
  let t : ∀ y, Γ((StackModule.const π N).obj y, ⊤) := fun y => pullbackSec (π.obj y).hom N ⊤ e
  have ht : ∀ y, IsFrame ((StackModule.const π N).obj y) fun _ : Fin 1 => t y := fun y => by
    convert! IsFrame.pullback (π.obj y).hom he using 1
    funext i
    exact unit_app_eq_pullbackSection (π.obj y).hom N ⊤ e
  refine ⟨fun y => AddMonoidHom.mk' (fun x => tmul x (t y)) fun x x' => add_tmul_left x x' _,
    fun y => bijective_tmul_frame (hD.isLocallyFree y) (ht y),
    fun y r x => smul_tmul_left r x _, fun {a b} f x => ?_⟩
  have h : TakesSection (π.map f).left ((StackModule.const π N).map f) (t b) (t a) := by
    rw [StackModule.const_map]
    exact takesSection_pullbackCompCongrIso _ N e
  exact ((StackModule.tensor_map_pullbackSec D (StackModule.const π N) f (U := ⊤) x (t b)).trans
    (congrArg (tmul (M := D.obj a) (N := (StackModule.const π N).obj a) (U := ⊤) _) h)).symm

end Sheaves

section Lines

open LanglandsStatement ClassicalLanglands

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {C : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve C.hom]

omit [IsAlgClosed k] [IsSmoothProjectiveCurve C.hom] in
/-- The structure sheaf of the curve is a vector bundle. -/
theorem isVectorBundle_structureModule :
    (Scheme.Modules.structureModule C.left).IsVectorBundle :=
  Scheme.Modules.isVectorBundle_of_frames fun _ =>
    ⟨⊤, trivial, 1, _, Scheme.Modules.isFrame_structureModule (X := C.left) ⊤⟩

variable (H C) in
/-- The determinants of cohomology of the adjoint bundles, `P ↦ D(g_P)`, form a line bundle. -/
theorem isLineBundle_detCohomology_adjoint :
    (Bun.detCohomologyModule (C := C) (HopfAlgebra.adjointComodule k H)
      (Scheme.Modules.structureModule C.left)).IsLineBundle := by
  rw [Bun.detCohomologyModule_eq _ isVectorBundle_structureModule]
  exact (Bun.repFamily _ isVectorBundle_structureModule).isLineBundle_detModule _

variable (H C) in
/-- The line of the sections of `P ↦ D(g_P)` on bundles over algebras. -/
def detCohomologyLine : StackLine (bunStack C (hopfGroup k H)) :=
  sectionsLine (isLineBundle_detCohomology_adjoint H C)

variable (H C) in
/-- The fixed line of the determinant line is a line bundle on the point. -/
theorem isLocallyFreeOfRank_trivialDet_adjoint :
    Scheme.Modules.IsLocallyFreeOfRank 1 (Bun.trivialDet C (HopfAlgebra.adjointComodule k H)
      (Bun.perfectTwist (Scheme.Modules.structureModule C.left))) := by
  rw [(Bun.isPerfectTwist_curve isVectorBundle_structureModule).perfectTwist_eq]
  have hfree : ∀ (Y : Scheme.{u}) (n : ℕ),
      (Scheme.Modules.freeModule Y (ULift.{u} (Fin n))).IsVectorBundle := fun Y n =>
    (show Scheme.Modules.IsLocallyFreeOfRank n _ from
      ⟨(SheafOfModules.free.generatingSections (ULift.{u} (Fin n))).localGeneratorsData,
        inferInstance, fun _ => ⟨Equiv.ulift⟩⟩).isVectorBundle
  exact (DetCohomology.detBaseChangeData C.hom).isLocallyFree
    ((hfree _ _).tensorObj (isVectorBundle_structureModule.pullback _))

/-- **Every determinant line is isomorphic to the sections of `P ↦ D(g_P)`.** -/
theorem nonempty_iso_detCohomologyLine {L : StackLine (bunStack C (hopfGroup k H))}
    (hL : IsDetLine L) : Nonempty (StackLine.Iso L (detCohomologyLine H C)) := by
  obtain ⟨τ, hτ, hτs, hτn⟩ := hL
  have : Subsingleton ↥(Spec (CommRingCat.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  have : Nonempty ↥(Spec (CommRingCat.of k)) := inferInstanceAs (Nonempty (PrimeSpectrum k))
  obtain ⟨μ, hμ, hμs, hμn⟩ := exists_tensorConst_generator
    (isLineBundle_detCohomology_adjoint H C)
    (Scheme.Modules.isLocallyFreeOfRank_one_dual (isLocallyFreeOfRank_trivialDet_adjoint H C))
  let g : ∀ a : (bunStack C (hopfGroup k H)).obj,
      L.module a → (detCohomologyLine H C).module a := fun a x =>
    Function.surjInv (hμ (bunFamily a)).2 (τ a x)
  have hg : ∀ a x, μ (bunFamily a) (g a x) = τ a x := fun a x =>
    Function.surjInv_eq (hμ (bunFamily a)).2 (τ a x)
  let l : ∀ a, L.module a →ₗ[_] (detCohomologyLine H C).module a := fun a =>
    { toFun := g a
      map_add' := fun x y => (hμ (bunFamily a)).1 ((hg a (x + y)).trans ((map_add (τ a) x y).trans
        ((congrArg₂ (· + ·) (hg a x).symm (hg a y).symm).trans
          (map_add (μ (bunFamily a)) (g a x) (g a y)).symm)))
      map_smul' := fun r x => (hμ (bunFamily a)).1 ((hg a (r • x)).trans ((hτs a r x).trans
        ((congrArg (_ • ·) (hg a x).symm).trans (hμs (bunFamily a) _ (g a x)).symm))) }
  have hl : ∀ a, Function.Bijective (l a) := fun a => ⟨fun x y hxy => (hτ a).1
      ((hg a x).symm.trans ((congrArg (μ (bunFamily a)) hxy).trans (hg a y))), fun y => by
    obtain ⟨x, hx⟩ := (hτ a).2 (μ (bunFamily a) y)
    exact ⟨x, (hμ (bunFamily a)).1 ((hg a x).trans hx)⟩⟩
  refine ⟨{ app := fun a => LinearEquiv.ofBijective (l a) (hl a), naturality := ?_ }⟩
  intro a b φ x
  refine (hμ (bunFamily b)).1 ((hg b _).trans ((hτn φ x).trans ?_))
  exact (congrArg (fun z => ((Bun.detAdjoint H C).map (bunFamilyMap φ)).app ⊤
    (Scheme.Modules.pullbackSec _ ((Bun.detAdjoint H C).obj (bunFamily a)) ⊤ z))
      (hg a x).symm).trans (hμn (bunFamilyMap φ) (g a x)).symm

end Lines

end LanglandsTheory.DetRatioTransfer

end
