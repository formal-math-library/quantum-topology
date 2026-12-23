/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.BasicLineBundle.TensorPowClass
import Canon.Lemmas.ClassicalLanglands.Connection.GlobalGenerator
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Instance.Scalar
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Sheaf.Twist
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunLine
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunTrivialClass
import Canon.Lemmas.ClassicalLanglands.SquareRoot.StackTwist
import Canon.Lemmas.LanglandsSpectral.HK.BundleVolume
import Canon.Lemmas.FurtherProofs.BasicBundle.Theta.VolumeForm
import Canon.Lemmas.StatementNotions.RankOne

/-!
# Twists of determinants of cohomology

For a representation of determinant one the twist by a line bundle on the curve does not change the
class of the determinant of cohomology on the stack of bundles.

## Main results

* `LanglandsSpectral.isIso_volumeForm_toHom`: the volume trivialises the determinant of the bundle.
* `ClassicalLanglands.Bun.repClass_twist_of_det_eq_one`
* `ClassicalLanglands.Bun.nonempty_iso_normalisedDet_iff`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry TensorProduct
  DetCohomology AlgebraicGeometry.SchemeTorsor

namespace LanglandsSpectral

open ClassicalLanglands hiding associatedBundle
open ClassicalLanglands.SquareRoot (toTotal)

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Y : Over (Spec (CommRingCat.of k))}
  (P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y)
  {V : FDComod.{u, u} k H} {n : ℕ} (b : Module.Basis (Fin n) k V)
  (hdet : (Matrix.of (FDComod.coeff V b)).det = 1)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Volumes commute with restriction. -/
theorem bundleVolume_res {U U' : Y.left.Opens} (i : U' ⟶ U)
    (s : Fin n → Γ(P.associatedBundle V, U)) :
    bundleVolume P b hdet U' (fun l ↦ (P.associatedBundle V).presheaf.map i.op (s l)) =
      Y.left.presheaf.map i.op (bundleVolume P b hdet U s) := by
  classical
  refine toTotal_injective P ?_
  let φ := totalRes Y.hom P.proj.left i.le
  have hcoord (j : Fin n) (x : Γ(P.associatedBundle V, U)) :
      sectionCoord P b j ((P.associatedBundle V).presheaf.map i.op x) = φ (sectionCoord P b j x) :=
    coords_rTensor V b φ.toLinearMap _ j
  have hbase (r : Γ(Y.left, U)) : φ (toTotal Y.hom P.proj.left U r) =
      toTotal Y.hom P.proj.left U' (Y.left.presheaf.map i.op r) :=
    totalRes_app Y.hom P.proj.left i.le r
  rw [toTotal_bundleVolume, ← hbase, toTotal_bundleVolume, AlgHom.map_det]
  exact congrArg Matrix.det (Matrix.ext fun l j ↦ hcoord j (s l))

/-- The volume form of an associated bundle of determinant one. -/
def volumeForm : (P.associatedBundle V).VolumeForm n where
  form := bundleVolume P b hdet
  form_res i m := bundleVolume_res P b hdet i m

/-- The volume trivialises the determinant. -/
theorem isIso_volumeForm_toHom : IsIso (volumeForm P b hdet).toHom := by
  have hn : n = Module.finrank k V := by simpa using (Module.finrank_eq_card_basis b).symm
  subst hn
  refine (volumeForm P b hdet).isIso_toHom fun x ↦ ?_
  obtain ⟨W, e, hx, he⟩ := P.exists_spanning V x
  obtain ⟨U, hU, hxU, hUW⟩ := exists_isAffineOpen_mem_and_subset hx
  have hf := P.isFrame_of_span (he.res hUW)
  refine ⟨U, _, hxU, hf, ?_⟩
  rw [← Ideal.span_singleton_eq_top, ← top_le_iff, ← volumeIdeal_bundleVolume_eq_top P b hdet hU]
  refine Ideal.span_le.2 ?_
  rintro _ ⟨v, -, rfl⟩
  choose c hc using fun l ↦ (hf U le_rfl).2 (v l)
  refine Ideal.mem_span_singleton'.2 ⟨(Matrix.of c).det, ?_⟩
  refine (apply_linearCombination (bundleVolume P b hdet U) _ c).symm.trans ?_
  refine congrArg _ (funext fun l ↦ ?_)
  rw [← hc l]
  exact Finset.sum_congr rfl fun i _ ↦
    congrArg (c l i • ·) (Scheme.Modules.sectionRes_self _ _).symm

end LanglandsSpectral

namespace ClassicalLanglands.Bun

open Scheme.Modules (tensorPullback tensorMap unitPullback structureModule detMap detIso)
open LanglandsSpectral (volumeForm isIso_volumeForm_toHom bundleVolume_comparisonHom)

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {C : Over (Spec (CommRingCat.of k))}
  {a b : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}
  {V : FDComod.{u, u} k H} {n : ℕ} (e : Module.Basis (Fin n) k V)
  (hV : (Matrix.of (FDComod.coeff V e)).det = 1)

/-- The volume commutes with the comparison maps of families. -/
theorem volumeForm_natural (φ : a ⟶ b) :
    (Scheme.Modules.pullback (totalMap C.hom φ.base)).map (volumeForm b.torsor e hV).toHom ≫
        unitPullback (totalMap C.hom φ.base) =
      Scheme.Modules.detPullback (totalMap C.hom φ.base) _ _ ≫
        detMap (associatedBundleMap V φ) _ ≫ (volumeForm a.torsor e hV).toHom := by
  let c := ((Scheme.Modules.pullbackPushforwardAdjunction (C ◁ φ.base).left).homEquiv _ _).symm
      ((associatedBundleComparison (C ⊗ b.base).hom (C ⊗ a.base).hom b.torsor.proj.left
        a.torsor.proj.left b.torsor.schemeAct b.torsor.schemeAct_proj a.torsor.schemeAct
        a.torsor.schemeAct_proj (C ◁ φ.base).left (Over.w _) φ.map.hom.left
        (congrArg CommaMorphism.left φ.map.isPullback.w) (schemeAct_comp_hom φ)).app V)
  have key : ∀ {q : (C ⊗ a.base).left ⟶ (C ⊗ b.base).left} (h : (C ◁ φ.base).left = q),
      (Scheme.Modules.pullback q).map (volumeForm b.torsor e hV).toHom ≫ unitPullback q =
        Scheme.Modules.detPullback q _ _ ≫
          detMap ((Scheme.Modules.pullbackCongr h).inv.app _ ≫ c) _ ≫
            (volumeForm a.torsor e hV).toHom := by
    rintro q rfl
    simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_inv, NatTrans.id_app]
    erw [Category.id_comp]
    refine Scheme.Modules.VolumeForm.pullback_map_toHom _ _ _ _ fun U m ↦ ?_
    refine Eq.trans (congrArg _ (funext fun l ↦ ?_))
      ((bundleVolume_comparisonHom b.torsor e hV φ.map (U := U) le_rfl m).trans ?_)
    · exact (Scheme.Modules.sectionRes_self _ _).symm
    · rw [Scheme.Hom.appLE_eq_app]
      rfl
  exact key (whiskerLeft_left_eq_totalMap φ.base)

/-- The volume trivialises the determinant of the bundle of `V` twisted by the structure sheaf. -/
def detUnitIso (a : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) :
    Scheme.Modules.det (twistedBundle V (structureModule C.left) a) n ≅
      structureModule (Total C.hom a.base) :=
  detIso (twistUnitIso V a) _ ≪≫
    @asIso _ _ _ _ (volumeForm a.torsor e hV).toHom (isIso_volumeForm_toHom a.torsor e hV)

/-- The trivialisation of the determinant commutes with the comparison maps of families. -/
theorem detUnitIso_natural (φ : a ⟶ b) :
    (Scheme.Modules.pullback (totalMap C.hom φ.base)).map (detUnitIso e hV b).hom ≫
        unitPullback (totalMap C.hom φ.base) =
      Scheme.Modules.detPullback (totalMap C.hom φ.base) _ _ ≫
        detMap (twistedBundleComparison V (structureModule C.left) φ) _ ≫
          (detUnitIso e hV a).hom := by
  simp -implicitDefEqProofs only [detUnitIso, Iso.trans_hom, Scheme.Modules.detIso_hom]
  rw [Functor.map_comp, Category.assoc]
  refine (congrArg (_ ≫ ·) (volumeForm_natural e hV φ)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (Scheme.Modules.detPullback_natural _ _ _)).trans ?_)
  rw [Category.assoc, ← Category.assoc (detMap _ _), ← Scheme.Modules.detMap_comp,
    twistUnitIso_natural, Scheme.Modules.detMap_comp, Category.assoc]
  rfl

/-- The determinant goes to the twisted trivial line, compatibly with the comparisons. -/
theorem detUnitIso_lineUnitIso_natural (φ : a ⟶ b) :
    (Scheme.Modules.pullback (totalMap C.hom φ.base)).map
          (detUnitIso e hV b ≪≫ lineUnitIso b).hom ≫
        twistedBundleComparison (trivialLineRep k H) (structureModule C.left) φ =
      Scheme.Modules.detPullback (totalMap C.hom φ.base) _ _ ≫
        detMap (twistedBundleComparison V (structureModule C.left) φ) _ ≫
          (detUnitIso e hV a ≪≫ lineUnitIso a).hom := by
  rw [Iso.trans_hom, Iso.trans_hom, Functor.map_comp, Category.assoc, lineUnitIso_natural,
    ← Category.assoc, detUnitIso_natural, Category.assoc, Category.assoc]

/-- The determinant drops out of the tensor product with a line, compatibly with the
comparisons. -/
theorem detUnitIso_tensor_natural (θ : C.left.Modules) (φ : a ⟶ b) :
    (Scheme.Modules.pullback (totalMap C.hom φ.base)).map
          (Scheme.Modules.tensorTrivLeftIso (detUnitIso e hV b)
            (twistedBundle (trivialLineRep k H) θ b)).hom ≫
        twistedBundleComparison (trivialLineRep k H) θ φ =
      tensorPullback (totalMap C.hom φ.base) _ _ ≫
        tensorMap (Scheme.Modules.detPullback (totalMap C.hom φ.base) _ _ ≫
          detMap (twistedBundleComparison V (structureModule C.left) φ) _)
          (twistedBundleComparison (trivialLineRep k H) θ φ) ≫
          (Scheme.Modules.tensorTrivLeftIso (detUnitIso e hV a)
            (twistedBundle (trivialLineRep k H) θ a)).hom :=
  Scheme.Modules.map_tensorTrivLeftIso _ _ _ _ _
    ((detUnitIso_natural e hV φ).trans (Category.assoc _ _ _).symm)

variable [IsAlgClosed k] [IsSmoothProjectiveCurve C.hom]

omit [IsAlgClosed k] in
include hV in
/-- The twist formula for the classes of a representation of determinant one and the trivial
line. -/
theorem repClass_twist_of_det_eq_one {θ : C.left.Modules}
    (hO : (structureModule C.left).IsVectorBundle) (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ) {τ}
    (hτ : IsNaturalTwist C.hom τ) :
    repClass C hθ.isVectorBundle V * repClass C hO (FDComod.trivialRep (k := k) H k) ^ n =
      repClass C hO V * repClass C hθ.isVectorBundle (FDComod.trivialRep (k := k) H k) ^ n := by
  have hn : Module.finrank k V = n := by simpa using Module.finrank_eq_card_basis e
  let E := repFamily V (C := C) hO
  let L := repFamily (trivialLineRep k H) (C := C) hθ.isVectorBundle
  have hline : ∀ y : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))),
      ((Scheme.Modules.pullback (X := Total C.hom y.base)
        (Limits.pullback.fst C.hom y.base.hom)).obj θ).IsInvertible := fun y ↦ by
    refine Scheme.Modules.IsInvertible.pullback
      (Scheme.Modules.isInvertible_of_frames fun x ↦ ?_) _
    obtain ⟨U, hx, e, he⟩ := CurveBridge.exists_frame_fin hθ x
    exact ⟨U, hx, e 0, by convert he using 1; funext i; rw [Subsingleton.elim i 0]⟩
  have hrank : ∀ y, Scheme.Modules.IsLocallyFreeOfRank n (E.obj y) := fun y ↦
    ((congrArg (fun n ↦ Scheme.Modules.IsLocallyFreeOfRank n _) hn).mp
      (isLocallyFreeOfRank_associatedBundle y V)).of_iso (twistUnitIso V y).symm
  have hP := StackFamily.detClass_mul_of_isNaturalTwist (detBaseChangeData C.hom) hτ
    (fun φ _ hE _ hβ ↦ eq_detBaseChangeData_map φ hE hβ) n E L
    (repFamily V (C := C) hθ.isVectorBundle) (repFamily (trivialLineRep k H) (C := C) hO) L
    (repFamily (trivialLineRep k H) (C := C) hO) hrank
    (fun {a b} g ↦ (hrank a).of_iso (E.map g).symm)
    (fun y ↦ (hline y).of_iso (lineTwistIso θ y).symm)
    (fun y ↦ (E.prop y).tensorObj (L.prop y))
    (fun y ↦ (hrank y).isInvertible_det.isVectorBundle)
    (fun y ↦ (hrank y).isInvertible_det.isVectorBundle.tensorObj (L.prop y))
    (fun y ↦ Scheme.Modules.isVectorBundle_of_frames fun _ ↦
      ⟨⊤, trivial, 1, _, Scheme.Modules.isFrame_structureModule ⊤⟩)
    (fun y ↦ Scheme.Modules.tensorMapIso (twistUnitIso V y) (lineTwistIso θ y))
    (fun y ↦ detUnitIso e hV y ≪≫ lineUnitIso y)
    (fun y ↦ Scheme.Modules.tensorTrivLeftIso (detUnitIso e hV y) _)
    lineUnitIso (fun g ↦ tensorTwistIso_natural V θ g)
    (fun g ↦ detUnitIso_lineUnitIso_natural e hV g)
    (fun g ↦ detUnitIso_tensor_natural e hV θ g) (fun g ↦ lineUnitIso_natural g)
  refine hP.trans ?_
  simp -implicitDefEqProofs [repClass, E, L]

omit [IsAlgClosed k] [IsSmoothProjectiveCurve C.hom] in
/-- Constant line bundles on a stack over a point are trivial. -/
theorem constClass_eq_one {M : (Spec (CommRingCat.of k)).Modules}
    (hM : Scheme.Modules.IsLocallyFreeOfRank 1 M) :
    StackModule.constClass (Bun.toBase (C := C)
      (G := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) hM = 1 := by
  have : Subsingleton (Spec (CommRingCat.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  obtain ⟨x⟩ : Nonempty (Spec (CommRingCat.of k)) := inferInstanceAs (Nonempty (PrimeSpectrum k))
  obtain ⟨U, hx, z, hz⟩ := (StatementNotions.isInvertible_of_rank_one hM).exists_isGenerator x
  obtain rfl : U = ⊤ := top_unique fun y _ ↦ Subsingleton.elim x y ▸ hx
  obtain ⟨e, -⟩ := hz.exists_iso_unit
  exact (StackModule.constClass_congr hM (StackModule.isLocallyFreeOfRank_one_structureModule _)
    e).trans (StackModule.constClass_structureModule _)

/-- The class of the trivial line is trivial. -/
theorem repClass_trivialRep {θ : C.left.Modules} (hθ : θ.IsVectorBundle) :
    repClass C hθ (FDComod.trivialRep (k := k) H k) = 1 :=
  (repClass_trivial hθ _ _ (fun _ ↦ rfl) rfl).trans (constClass_eq_one _)

/-- **The twist by a line bundle from the curve does not matter**, if `V` has determinant one. -/
theorem nonempty_iso_normalisedDet_iff [CharZero k] {θ : C.left.Modules}
    (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ) (V : FDComod.{u, u} k H) {n : ℕ}
    (b : Module.Basis (Fin n) k V) (hV : (Matrix.of (FDComod.coeff V b)).det = 1)
    {L : StackModule (Bun.toBase (C := C)
      (G := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))}
    (hL : L.IsLineBundle) :
    Nonempty (L.tensor (normalisedDet V (structureModule C.left)) ≅
        StackModule.const _ (structureModule (Spec (CommRingCat.of k)))) ↔
      Nonempty (L.tensor (detCohomologyModule V θ) ≅
        StackModule.const _ (structureModule (Spec (CommRingCat.of k)))) := by
  obtain ⟨τ, hτ⟩ : ∃ τ, IsNaturalTwist C.hom τ :=
    exists_isNaturalTwist_of_scalar (exists_isTwistScalar C.hom).choose_spec
  have hO : (structureModule C.left).IsVectorBundle := isVectorBundle_structureModule _
  have hP := repClass_twist_of_det_eq_one b hV hO hθ hτ
  rw [repClass_trivialRep, repClass_trivialRep, one_pow, mul_one, mul_one] at hP
  rw [detCohomologyModule_eq V hθ.isVectorBundle]
  have hD := (repFamily V hθ.isVectorBundle).isLineBundle_detModule (detBaseChangeData C.hom)
  have hN := isLineBundle_normalisedDet V hO
  have hone := StackModule.isLineBundle_const (Bun.toBase (C := C)
    (G := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
      (StackModule.isLocallyFreeOfRank_one_structureModule (Spec (CommRingCat.of k)))
  rw [← StackModule.IsLineBundle.class_eq_iff (hL.tensor hN) hone,
    ← StackModule.IsLineBundle.class_eq_iff (hL.tensor hD) hone,
    StackModule.IsLineBundle.class_eq_mul (hL.tensor hN) hL hN (Iso.refl _),
    StackModule.IsLineBundle.class_eq_mul (hL.tensor hD) hL hD (Iso.refl _),
    class_normalisedDet V hO, constClass_eq_one, inv_one, mul_one, ← hP]
  rfl

end ClassicalLanglands.Bun

end
