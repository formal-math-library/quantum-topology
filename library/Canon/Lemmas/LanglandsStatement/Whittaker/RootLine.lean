import Canon.ClassicalLanglands.SquareRootDet
import Canon.ClassicalLanglands.TorsorMap
import Canon.LanglandsStatement.BunUnipotent
import Canon.LanglandsStatement.DetLine
import Canon.LanglandsStatement.RootSection
import Canon.Lemmas.ClassicalLanglands.CurveBridge.OperationFrames
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.BundleLine
import Canon.Lemmas.ClassicalLanglands.SquareRoot.PullbackComparisons
import Canon.Lemmas.ClassicalLanglands.SquareRoot.StackConst

/-!
# The square root of the determinant line on bundles with fixed torus bundle

A point of `Bun_{N,F}` over an algebra gives an object of the fibre `BunFibreInduced P F` over its
spectrum.  If the determinant bundle pulls back to that fibre as the square of the constant module
with value a line `R` on `Spec k`, the determinant line pulls back to `Bun_{N,F}` as the square of
the constant line with value the sections of `R`.

## Main definitions

* `LanglandsStatement.BunUnipotentPoint.fibreObj`, `fibreMap`: the object of `BunFibreInduced`.

## Main results

* `LanglandsStatement.StackLine.nonempty_iso_constant_tensor_constant`: a line with compatible
  generators is the square of any trivial constant line.
* `LanglandsStatement.exists_constant_root_detLine`: the root of the determinant line.
-/

noncomputable section

universe u v w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite TensorProduct

namespace AlgebraicGeometry

namespace Scheme.Modules

open ClassicalLanglands.CurveBridge

variable {X Y : Scheme.{u}}

/-- On a scheme with one point a module that is locally free of rank one has a global frame. -/
theorem exists_isFrame_top [Subsingleton X] [Nonempty X] {M : X.Modules}
    (hM : IsLocallyFreeOfRank 1 M) : ∃ e : Γ(M, ⊤), IsFrame M fun _ : Fin 1 => e := by
  obtain ⟨U, hx, e, he⟩ := exists_frame_fin hM (Classical.arbitrary X)
  have hU : (⊤ : X.Opens) ≤ U := fun y _ => Subsingleton.elim (Classical.arbitrary X) y ▸ hx
  refine ⟨sectionRes M hU (e 0), ?_⟩
  convert! isFrame_res he hU using 1
  funext i
  rw [Subsingleton.elim i 0]

/-- The square of the inverse image of a frame of one member is one. -/
theorem isFrame_tmul_pullbackSec (g : X ⟶ Y) {M : Y.Modules} [M.IsQuasicoherent] {e : Γ(M, ⊤)}
    (he : IsFrame M fun _ : Fin 1 => e) :
    IsFrame (tensorObj ((pullback g).obj M) ((pullback g).obj M)) (U := (⊤ : X.Opens))
      fun _ : Fin 1 => tmul (pullbackSec g M ⊤ e) (pullbackSec g M ⊤ e) := by
  have h₁ : IsFrame ((pullback g).obj M) (U := g ⁻¹ᵁ ⊤)
      fun _ : Fin 1 => pullbackSec g M ⊤ e := by
    convert! IsFrame.pullback g he using 1
    funext i
    exact unit_app_eq_pullbackSection g M ⊤ e
  exact (h₁.tmul h₁).reindex (Equiv.prodUnique (Fin 1) (Fin 1)).symm

/-- The identifications along a composite, as one map. -/
def comparisonMap {Z : Scheme.{u}} (φ : X ⟶ Y) (q : Y ⟶ Z) {q' : X ⟶ Z} (w : φ ≫ q = q')
    (M : Z.Modules) : (pullback φ).obj ((pullback q).obj M) ⟶ (pullback q').obj M :=
  (pullbackComp φ q).hom.app M ≫ (pullbackCongr w).hom.app M

/-- The identifications along a composite take the inverse images of a global section in turn to
its inverse image along the composite; modules, maps and sections are given up to equality. -/
theorem app_pullbackSec_of_heq {Z : Scheme.{u}} {φ : X ⟶ Y} {q : Y ⟶ Z} {q' : X ⟶ Z}
    (w : φ ≫ q = q') {M : Z.Modules} {e : Γ(M, ⊤)} {N : Y.Modules} (hN : N = (pullback q).obj M)
    {N' : X.Modules} (hN' : N' = (pullback q').obj M) {α : (pullback φ).obj N ⟶ N'}
    (hα : HEq α (comparisonMap φ q w M)) {s : Γ(N, ⊤)} (hs : HEq s (pullbackSec q M ⊤ e))
    {V : X.Opens} (hV : φ ⁻¹ᵁ ⊤ = V) {r : Γ((pullback φ).obj N, V)}
    (hr : HEq r (pullbackSec φ N ⊤ s)) {t : Γ(N', V)} (ht : HEq t (pullbackSec q' M ⊤ e)) :
    α.app V r = t := by
  subst hN hN' w hV
  obtain rfl := eq_of_heq hα
  obtain rfl := eq_of_heq hs
  obtain rfl := eq_of_heq hr
  obtain rfl := eq_of_heq ht
  exact pullbackComp_pullbackSec φ q M e

/-- The multiples of the image of a global frame of one member under an isomorphism are the
global sections, each once. -/
theorem bijective_smul_app_of_isFrame {M N : X.Modules} (φ : M ≅ N) {e : Γ(M, ⊤)}
    (he : IsFrame M fun _ : Fin 1 => e) :
    Function.Bijective fun r : Γ(X, ⊤) => r • φ.hom.app ⊤ e := by
  have h : Function.Bijective fun r : Γ(X, ⊤) => r • e := by
    convert! isGenerator_iff_isFrame.2 he ⊤ le_rfl using 1
    funext r
    exact congrArg (r • ·) (res_self e).symm
  have hb : Function.Bijective (φ.hom.app ⊤) :=
    ConcreteCategory.bijective_of_isIso (φ.hom.app ⊤)
  convert! hb.comp h using 1
  funext r
  exact (Hom.app_smul φ.hom r e).symm

end Scheme.Modules

namespace StackModule

open Scheme.Modules hiding pullback

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] (π : Y ⥤ Over B)

/-- The comparison maps of a constant module are the identifications along composites. -/
theorem const_map_eq (M : B.Modules) [M.IsQuasicoherent] {a b : Y} (f : a ⟶ b) :
    (StackModule.const π M).map f =
      comparisonMap (π.map f).left (π.obj b).hom (Over.w (π.map f)) M :=
  (show ∃ w, (StackModule.const π M).map f = comparisonMap (π.map f).left (π.obj b).hom w M from
    ⟨_, rfl⟩).2

/-- The comparison maps of a constant module take inverse images of a global section to inverse
images of it. -/
theorem const_map_pullbackSec (M : B.Modules) [M.IsQuasicoherent] {a b : Y} (f : a ⟶ b)
    (e : Γ(M, ⊤)) :
    ((StackModule.const π M).map f).app ⊤
        (pullbackSec (π.map f).left _ ⊤ (pullbackSec (π.obj b).hom M ⊤ e)) =
      pullbackSec (π.obj a).hom M ⊤ e :=
  app_pullbackSec_of_heq (N := (StackModule.const π M).obj b) (N' := (StackModule.const π M).obj a)
    (s := pullbackSec (π.obj b).hom M ⊤ e) (V := ⊤) (t := pullbackSec (π.obj a).hom M ⊤ e)
    (Over.w (π.map f)) rfl rfl (heq_of_eq (const_map_eq π M f)) HEq.rfl rfl HEq.rfl HEq.rfl

/-- The comparison maps of a tensor product take the inverse image of a product of global sections
to the product of what the comparison maps of the factors make of the inverse images; inverse
images are given up to equality. -/
theorem tensor_map_pullbackSec_of_heq {L M : StackModule π} {a b : Y} {f : a ⟶ b}
    {l : Γ(L.obj b, ⊤)} {m : Γ(M.obj b, ⊤)} {V : (π.obj a).left.Opens}
    (hV : (π.map f).left ⁻¹ᵁ ⊤ = V)
    {s : Γ((Scheme.Modules.pullback (π.map f).left).obj ((L.tensor M).obj b), V)}
    (hs : HEq s (pullbackSec (π.map f).left ((L.tensor M).obj b) ⊤ (tmul l m)))
    {l' : Γ(L.obj a, V)}
    (hl : ∀ r, HEq r (pullbackSec (π.map f).left (L.obj b) ⊤ l) → (L.map f).app V r = l')
    {m' : Γ(M.obj a, V)}
    (hm : ∀ r, HEq r (pullbackSec (π.map f).left (M.obj b) ⊤ m) → (M.map f).app V r = m') :
    ((L.tensor M).map f).app V s = tmul l' m' := by
  subst hV
  obtain rfl := eq_of_heq hs
  obtain rfl := hl _ HEq.rfl
  obtain rfl := hm _ HEq.rfl
  exact tensor_map_pullbackSec L M f l m

/-- The comparison maps of the square of a constant module take the squares of inverse images of a
global section to those squares. -/
theorem const_tensor_const_map_pullbackSec (M : B.Modules) [M.IsQuasicoherent] {a b : Y}
    (f : a ⟶ b) (e : Γ(M, ⊤)) :
    (((StackModule.const π M).tensor (StackModule.const π M)).map f).app ⊤
        (pullbackSec (π.map f).left _ ⊤
          (tmul (pullbackSec (π.obj b).hom M ⊤ e) (pullbackSec (π.obj b).hom M ⊤ e))) =
      tmul (pullbackSec (π.obj a).hom M ⊤ e) (pullbackSec (π.obj a).hom M ⊤ e) :=
  have h := fun r hr => app_pullbackSec_of_heq (e := e) (N := (StackModule.const π M).obj b)
    (N' := (StackModule.const π M).obj a) (s := pullbackSec (π.obj b).hom M ⊤ e) (V := ⊤) (r := r)
    (t := pullbackSec (π.obj a).hom M ⊤ e) (Over.w (π.map f)) rfl rfl
    (heq_of_eq (const_map_eq π M f)) HEq.rfl rfl hr HEq.rfl
  tensor_map_pullbackSec_of_heq π (V := ⊤) rfl HEq.rfl h h

end StackModule

end AlgebraicGeometry

open AlgebraicGeometry ClassicalLanglands HopfAlgebra HopfAlgebra.BorelTorus

namespace LanglandsStatement

section Line

open DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A line with generators at all points that its maps preserve is the square of a constant line
whose value is trivialised. -/
theorem StackLine.nonempty_iso_constant_tensor_constant {Z : ClassicalPrestack k}
    (V : ModuleCat.{u} k) [Module.Invertible k V] (c : V ≃ₗ[k] k) (M : StackLine Z)
    (g : ∀ a, M.module a)
    (hg : ∀ a, Function.Bijective fun r : Z.p.obj a => r • g a)
    (hmap : ∀ {a b : Z.obj} (φ : a ⟶ b), M.map φ (g a) = g b) :
    Nonempty (StackLine.Iso ((StackLine.constant Z V).tensor (StackLine.constant Z V)) M) := by
  let one : ∀ a, (Z.p.obj a ⊗[k] V) ≃ₗ[Z.p.obj a] Z.p.obj a := fun a =>
    (AlgebraTensorModule.congr (LinearEquiv.refl (Z.p.obj a) (Z.p.obj a)) c) ≪≫ₗ
      AlgebraTensorModule.rid k (Z.p.obj a) (Z.p.obj a)
  have one_tmul : ∀ a (r : Z.p.obj a) (v : V), one a (r ⊗ₜ[k] v) = c v • r := fun a r v => rfl
  let app : ∀ a, ((StackLine.constant Z V).tensor (StackLine.constant Z V)).module a
      ≃ₗ[Z.p.obj a] M.module a := fun a =>
    TensorProduct.congr (one a) (one a) ≪≫ₗ TensorProduct.lid (Z.p.obj a) (Z.p.obj a) ≪≫ₗ
      LinearEquiv.ofBijective (LinearMap.toSpanSingleton _ _ (g a)) (hg a)
  refine ⟨⟨app, fun {a b} φ x => ?_⟩⟩
  let G₁ : (Z.p.obj a ⊗[k] V) ⊗[Z.p.obj a] (Z.p.obj a ⊗[k] V) →+ M.module b :=
    (app b).toAddEquiv.toAddMonoidHom.comp
      (((StackLine.constant Z V).tensor (StackLine.constant Z V)).map φ)
  let G₂ : (Z.p.obj a ⊗[k] V) ⊗[Z.p.obj a] (Z.p.obj a ⊗[k] V) →+ M.module b :=
    (M.map φ).comp (app a).toAddEquiv.toAddMonoidHom
  revert x
  change ∀ x : (Z.p.obj a ⊗[k] V) ⊗[Z.p.obj a] (Z.p.obj a ⊗[k] V), G₁ x = G₂ x
  intro x
  induction x using TensorProduct.induction_on with
  | zero => exact (map_zero G₁).trans (map_zero G₂).symm
  | add x y hx hy =>
    exact (map_add G₁ x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add G₂ x y).symm)
  | tmul x y =>
    induction x using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.zero_tmul, map_zero]
    | add x x' hx hx' => simp only [TensorProduct.add_tmul, map_add, hx, hx']
    | tmul r v =>
      induction y using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.tmul_zero, map_zero]
      | add y y' hy hy' => simp only [TensorProduct.tmul_add, map_add, hy, hy']
      | tmul s w =>
        change (one b ((Z.p.map φ).hom r ⊗ₜ[k] v) * one b ((Z.p.map φ).hom s ⊗ₜ[k] w)) • g b =
          M.map φ ((one a (r ⊗ₜ[k] v) * one a (s ⊗ₜ[k] w)) • g a)
        rw [M.map_smul, hmap, map_mul, one_tmul, one_tmul, one_tmul, one_tmul, _root_.map_smul,
          _root_.map_smul]

end Line

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X}
  {C : Over (Spec (CommRingCat.of k))} {F : SchemeTorsor P.torusGroup C}

section Pullback

variable {Y Y' Y'' : Over (Spec (CommRingCat.of k))} {q : Y' ⟶ Y} {q'' : Y'' ⟶ Y}
  {E : SchemeTorsor P.borelGroup Y'} {E'' : SchemeTorsor P.borelGroup Y''}
  {T : SchemeTorsor P.torusGroup Y} {v : E.tot ⟶ T.tot} {v'' : E''.tot ⟶ T.tot}

/-- A map to a torus torsor over `q` as a map to its inverse image along `q`. -/
def torusPullbackLift (hv : InducesTorusTorsor q E T v) : E.tot ⟶ (T.pullback q).tot :=
  (T.isPullback_pullbackFst q).lift v E.proj hv.comp_proj

theorem torusPullbackLift_fst (hv : InducesTorusTorsor q E T v) :
    torusPullbackLift hv ≫ T.pullbackFst q = v :=
  IsPullback.lift_fst _ _ _ _

theorem torusPullbackLift_proj (hv : InducesTorusTorsor q E T v) :
    torusPullbackLift hv ≫ (T.pullback q).proj = E.proj :=
  IsPullback.lift_snd _ _ _ _

/-- The inverse image of an induced torus torsor is the induced torsor on the same base. -/
theorem inducesTorusTorsor_torusPullbackLift (hv : InducesTorusTorsor q E T v) :
    InducesTorusTorsor (𝟙 _) E (T.pullback q) (torusPullbackLift hv) where
  comp_proj := (torusPullbackLift_proj hv).trans (Category.comp_id _).symm
  torus_equivariant := by
    refine (T.isPullback_pullbackFst q).hom_ext ?_ ?_
    · simp only [Category.assoc, torusPullbackLift_fst, SchemeTorsor.act_pullbackFst]
      rw [hv.torus_equivariant, comp_lift_assoc, lift_fst_assoc, lift_snd, Category.assoc,
        torusPullbackLift_fst]
    · simp only [Category.assoc, torusPullbackLift_proj, SchemeTorsor.act_proj, lift_fst_assoc]
  radical_invariant := by
    refine (T.isPullback_pullbackFst q).hom_ext ?_ ?_
    · simp only [Category.assoc, torusPullbackLift_fst]
      exact hv.radical_invariant
    · simp only [Category.assoc, torusPullbackLift_proj, SchemeTorsor.act_proj, lift_fst_assoc]

variable (T) in
/-- The map of the inverse images of a torsor along a map over its base. -/
def pullbackMapOver (g : Y'' ⟶ Y') (w : g ≫ q = q'') :
    SchemeTorsor.MapOver g (T.pullback q'') (T.pullback q) :=
  (SchemeTorsor.MapOver.ofPullback T q).lift (SchemeTorsor.MapOver.ofPullback T q'') g w

/-- The maps to the inverse images commute with maps of bundles that commute with the maps to
the torsor. -/
theorem torusPullbackLift_comp (hv : InducesTorusTorsor q E T v)
    (hv'' : InducesTorusTorsor q'' E'' T v'') (g : Y'' ⟶ Y') (w : g ≫ q = q'')
    (e : SchemeTorsor.MapOver g E'' E) (he : e.hom ≫ v = v'') :
    e.hom ≫ torusPullbackLift hv = torusPullbackLift hv'' ≫ (pullbackMapOver T g w).hom := by
  have h : (pullbackMapOver T g w).hom ≫ T.pullbackFst q = T.pullbackFst q'' :=
    SchemeTorsor.MapOver.lift_hom_fst _ _ _ _
  refine (T.isPullback_pullbackFst q).hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, torusPullbackLift_fst, he, h, torusPullbackLift_fst]
  · rw [Category.assoc, Category.assoc, torusPullbackLift_proj, e.isPullback.w,
      (pullbackMapOver T g w).isPullback.w, ← Category.assoc, torusPullbackLift_proj]

end Pullback

namespace BunUnipotentPoint

variable (A : BunUnipotentPoint P C F)

/-- A point as an object of `Bun_{N,F}` with its induced torsors. -/
def fibreObj : BunFibreInduced P F where
  fst :=
    { bundle := ⟨(algSpec (CommRingCat.of k)).obj (op A.borel.algebra), A.borel.torsor⟩
      torusTorsor := F.pullback (fst C _)
      toTorus := torusPullbackLift A.fixed
      inducesTorus := inducesTorusTorsor_torusPullbackLift A.fixed
      groupTorsor := A.group
      toGroup := A.toGroup
      inducesGroup := A.inducesGroup }
  snd := ⟨⟨(algSpec (CommRingCat.of k)).obj (op A.borel.algebra), A.borel.torsor⟩, A.toFixed,
    A.fixed⟩
  iso := CategoryTheory.Iso.refl _

variable {A} {A' : BunUnipotentPoint P C F} (m : A ⟶ A')

/-- The map of test schemes of a morphism of points, read on the group bundles. -/
theorem algSpec_map_group :
    (algSpec (CommRingCat.of k)).map m.group.map.op =
      (algSpec (CommRingCat.of k)).map m.borel.map.op :=
  congrArg (fun f : A.borel.algebra ⟶ A'.borel.algebra =>
    (algSpec (CommRingCat.of k)).map f.op) m.group_map

/-- The map of `B`-bundles over test schemes of a morphism of points. -/
abbrev borelFamilyMap :
    (⟨(algSpec (CommRingCat.of k)).obj (op A'.borel.algebra), A'.borel.torsor⟩ :
        Bun C P.borelGroup) ⟶
      ⟨(algSpec (CommRingCat.of k)).obj (op A.borel.algebra), A.borel.torsor⟩ :=
  ⟨(algSpec (CommRingCat.of k)).map m.borel.map.op, m.borel.torsor⟩

/-- A morphism of points as a morphism of these objects, in the other direction. -/
def fibreMap : fibreObj A' ⟶ fibreObj A where
  fst :=
    { bundle := borelFamilyMap m
      torus := ⟨(algSpec (CommRingCat.of k)).map m.borel.map.op,
        pullbackMapOver F _ (whiskerLeft_fst _ _)⟩
      group := bunFamilyMap m.group
      torus_base := rfl
      group_base := algSpec_map_group m
      hom_toTorus := eq_of_heq (((heq_comp rfl rfl rfl HEq.rfl HEq.rfl).trans
        (heq_of_eq (torusPullbackLift_comp A.fixed A'.fixed _ (whiskerLeft_fst _ _)
          m.borel.torsor m.hom_toFixed))).trans (heq_comp rfl rfl rfl HEq.rfl HEq.rfl))
      hom_toGroup := m.hom_toGroup }
  snd := ⟨borelFamilyMap m, m.hom_toFixed⟩
  w := (Category.comp_id (borelFamilyMap m)).trans (Category.id_comp (borelFamilyMap m)).symm

end BunUnipotentPoint

section Fibre

variable {D : StackModule (Bun.toBase (C := C) (G := P.ambientGroup))}
  {R : (Spec (CommRingCat.of k)).Modules} [R.IsQuasicoherent]
  (i : D.pullback (BunFibreInduced.toBunGroup P F) ≅
    (StackModule.const _ R).tensor (StackModule.const _ R))
  (e : Γ(R, ⊤))

/-- The section at a point that an isomorphism with the square of a constant module gives from the
square of a global section. -/
def rootFibreSection (A : BunUnipotentPoint P C F) : Γ(D.obj (bunFamily A.groupPoint), ⊤) :=
  (i.inv.app A.fibreObj).app ⊤ (Scheme.Modules.tmul
    (Scheme.Modules.pullbackSec
      ((BunFibreInduced.toBunGroup P F ⋙ Bun.toBase).obj A.fibreObj).hom R ⊤ e)
    (Scheme.Modules.pullbackSec
      ((BunFibreInduced.toBunGroup P F ⋙ Bun.toBase).obj A.fibreObj).hom R ⊤ e))

/-- These sections are compatible with the comparison maps. -/
theorem rootFibreSection_map {A A' : BunUnipotentPoint P C F} (m : A ⟶ A') :
    (D.map (bunFamilyMap m.group)).app ⊤ (Scheme.Modules.pullbackSec
        ((algSpec (CommRingCat.of k)).map m.group.map.op).left (D.obj (bunFamily A.groupPoint)) ⊤
        (rootFibreSection i e A)) =
      rootFibreSection i e A' :=
  (StackModule.naturality_pullbackSec i.inv (BunUnipotentPoint.fibreMap m) (U := ⊤)
    (Scheme.Modules.tmul
      (Scheme.Modules.pullbackSec
        ((BunFibreInduced.toBunGroup P F ⋙ Bun.toBase).obj A.fibreObj).hom R ⊤ e)
      (Scheme.Modules.pullbackSec
        ((BunFibreInduced.toBunGroup P F ⋙ Bun.toBase).obj A.fibreObj).hom R ⊤ e))).trans
    (congrArg ((i.inv.app A'.fibreObj).app ⊤)
      (StackModule.const_tensor_const_map_pullbackSec _ R (BunUnipotentPoint.fibreMap m) e))

/-- The sections given by a frame are generators. -/
theorem bijective_smul_rootFibreSection
    (he : CurveBridge.IsFrame R fun _ : Fin 1 => e) (A : BunUnipotentPoint P C F) :
    Function.Bijective fun r : Γ((Bun.toBase.obj (bunFamily A.groupPoint)).left, ⊤) =>
      r • rootFibreSection i e A :=
  Scheme.Modules.bijective_smul_app_of_isFrame (StackModule.isoApp i.symm A.fibreObj)
    (Scheme.Modules.isFrame_tmul_pullbackSec _ he)

/-- If a module on the stack of bundles pulls back to `Bun_{N,F}` as the square of the constant
module with value a line `R`, a line that has its sections as modules pulls back as the square of
the constant line with value the sections of `R`. -/
theorem exists_constant_root {L : StackLine (bunStack C P.ambientGroup)}
    (τ : ∀ a : BunPoint C P.ambientGroup, L.module a →+ Γ(D.obj (bunFamily a), ⊤))
    (hτ : ∀ a, Function.Bijective (τ a))
    (hτs : ∀ a (r : (bunStack C P.ambientGroup).p.obj a) (x : L.module a),
      τ a (r • x) = (show Γ((Bun.toBase.obj (bunFamily a)).left, ⊤) from
        (Scheme.ΓSpecIso (CommRingCat.of a.algebra)).inv.hom (show a.algebra from r)) • τ a x)
    (hτn : ∀ {a b : BunPoint C P.ambientGroup} (φ : a ⟶ b) (x : L.module a),
      τ b (L.map φ x) = (D.map (bunFamilyMap φ)).app ⊤
        (Scheme.Modules.pullbackSec ((algSpec (CommRingCat.of k)).map φ.map.op).left
          (D.obj (bunFamily a)) ⊤ (τ a x)))
    (hR : Scheme.Modules.IsLocallyFreeOfRank 1 R)
    (i : D.pullback (BunFibreInduced.toBunGroup P F) ≅
      (StackModule.const _ R).tensor (StackModule.const _ R)) :
    ∃ (V : ModuleCat.{u} k) (_ : Module.Invertible k V),
      (∃ τ : V ≃+ Γ(R, ⊤), ∀ (r : k) (v : V),
        τ (r • v) = ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom r) • τ v) ∧
      Nonempty (StackLine.Iso ((StackLine.constant (bunUnipotentStack P C F) V).tensor
        (StackLine.constant (bunUnipotentStack P C F) V))
          (L.pullback (bunUnipotentToBunGroup P C F))) := by
  obtain ⟨e, he⟩ := Scheme.Modules.exists_isFrame_top hR
  let _ : Module k Γ(R, ⊤) := Module.compHom _ (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
  let V : ModuleCat.{u} k := ModuleCat.of k Γ(R, ⊤)
  have hk : Function.Bijective (LinearMap.toSpanSingleton k V e) :=
    (Scheme.Modules.bijective_smul_app_of_isFrame (CategoryTheory.Iso.refl R) he).comp
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv)
  let c : k ≃ₗ[k] V := LinearEquiv.ofBijective _ hk
  have hV : Module.Invertible k V := Module.Invertible.congr c
  refine ⟨V, hV, ⟨AddEquiv.refl _, fun r v => rfl⟩, ?_⟩
  choose g hg using fun A : BunUnipotentPoint P C F =>
    (hτ A.groupPoint).2 (rootFibreSection i e A)
  refine StackLine.nonempty_iso_constant_tensor_constant V c.symm _ g (fun A => ?_)
    fun {A A'} m => ?_
  · refine (Function.Bijective.of_comp_iff' (hτ A.groupPoint) _).1 ?_
    convert! (bijective_smul_rootFibreSection i e he A).comp
      (ConcreteCategory.bijective_of_isIso
        (Scheme.ΓSpecIso (CommRingCat.of A.borel.algebra)).inv) using 1
    funext r
    exact (hτs A.groupPoint r (g A)).trans (congrArg (_ • ·) (hg A))
  · refine (hτ A'.groupPoint).1 ((hτn m.group (g A)).trans ?_)
    exact ((congrArg (fun z => (D.map (bunFamilyMap m.group)).app ⊤
      (Scheme.Modules.pullbackSec ((algSpec (CommRingCat.of k)).map m.group.map.op).left _ ⊤ z))
      (hg A)).trans (rootFibreSection_map i e m)).trans (hg A').symm

end Fibre

/-- If the determinant bundle pulls back to `Bun_{N,F}` as the square of the constant module with
value a line `R`, the determinant line pulls back as the square of the constant line with value
the sections of `R`. -/
theorem exists_constant_root_detLine [Algebra.FiniteType k H]
    {L : StackLine (bunStack C P.ambientGroup)} (hL : IsDetLine L)
    {R : (Spec (CommRingCat.of k)).Modules} [R.IsQuasicoherent]
    (hR : Scheme.Modules.IsLocallyFreeOfRank 1 R)
    (h : Nonempty ((Bun.detAdjoint H C).pullback (BunFibreInduced.toBunGroup P F) ≅
      (StackModule.const _ R).tensor (StackModule.const _ R))) :
    ∃ (V : ModuleCat.{u} k) (_ : Module.Invertible k V),
      (∃ τ : V ≃+ Γ(R, ⊤), ∀ (r : k) (v : V),
        τ (r • v) = ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom r) • τ v) ∧
      Nonempty (StackLine.Iso ((StackLine.constant (bunUnipotentStack P C F) V).tensor
        (StackLine.constant (bunUnipotentStack P C F) V))
          (L.pullback (bunUnipotentToBunGroup P C F))) := by
  obtain ⟨i⟩ := h
  obtain ⟨τ, hτ, hτs, hτn⟩ := hL
  exact exists_constant_root τ hτ hτs hτn hR i

end LanglandsStatement

end
