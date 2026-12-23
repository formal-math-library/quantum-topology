import Canon.LanglandsStatement.DetLine
import Canon.Lemmas.ClassicalLanglands.AssociatedBundle.Constant
import Canon.Lemmas.ClassicalLanglands.BasicLineBundle.TrivialRepresentation
import Canon.Lemmas.LanglandsStatement.DetLine.DefaultLine

/-!
# Trivial determinant lines

If the determinant bundle is trivialised compatibly with all maps of families, the trivial line is
the determinant line.  This is so for every commutative group, which acts trivially on its Lie
algebra, and over schemes that are no curves.

## Main results

* `LanglandsStatement.isDetLine_trivial_of_isCocomm`.
* `LanglandsStatement.isDetLine_trivial_of_not_isCurveOrPoint`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
  ClassicalLanglands

/-- An isomorphism with a module with a trivialisation gives a trivialisation. -/
theorem AlgebraicGeometry.Scheme.Modules.TrivCompat.trans_left {X Y : Scheme.{u}} {g : X ⟶ Y}
    {M N : Y.Modules} {M' N' : X.Modules} {α : M ≅ N} {α' : M' ≅ N'} {s : N ≅ structureModule Y}
    {s' : N' ≅ structureModule X} {β : (pullback g).obj M ⟶ M'} {γ : (pullback g).obj N ⟶ N'}
    (h : TrivCompat g s s' γ) (e : β ≫ α'.hom = (pullback g).map α.hom ≫ γ) :
    TrivCompat g (α ≪≫ s) (α' ≪≫ s') β := by
  rw [TrivCompat, Iso.trans_hom, Iso.trans_hom, Functor.map_comp, Category.assoc, ← h,
    ← Category.assoc, e, Category.assoc]

namespace LanglandsStatement

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {C : Over (Spec (CommRingCat.of k))}

/-- Compatible trivialisations of the determinant bundle identify its sections with functions. -/
theorem isDetLine_trivial_of_trivCompat
    (t : ∀ a, (Bun.detAdjoint H C).obj a ≅ Scheme.Modules.structureModule (Bun.toBase.obj a).left)
    (ht : ∀ {a b : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))} (φ : a ⟶ b),
      Scheme.Modules.TrivCompat (Bun.toBase.map φ).left (t b) (t a)
        ((Bun.detAdjoint H C).map φ)) :
    IsDetLine (StackLine.trivial
      (bunStack C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))) := by
  refine ⟨fun a => ((t (bunFamily a)).inv.app ⊤).hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of a.algebra)).inv.hom.toAddMonoidHom, fun a => ?_,
    fun a r x => ?_, fun {a b} φ x => ?_⟩
  · have : IsIso ((t (bunFamily a)).inv.app ⊤) :=
      Scheme.Modules.Hom.isIso_iff_isIso_app.1 inferInstance ⊤
    exact (ConcreteCategory.bijective_of_isIso ((t (bunFamily a)).inv.app ⊤)).comp
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of a.algebra)).inv)
  · exact (congrArg ((t (bunFamily a)).inv.app ⊤)
      (map_mul (Scheme.ΓSpecIso (CommRingCat.of a.algebra)).inv.hom r x)).trans
        ((t (bunFamily a)).inv.app_smul _ _)
  · have : IsIso ((t (bunFamily b)).hom.app ⊤) :=
      Scheme.Modules.Hom.isIso_iff_isIso_app.1 inferInstance ⊤
    refine (ConcreteCategory.bijective_of_isIso ((t (bunFamily b)).hom.app ⊤)).1 ?_
    have hinv : ∀ (c : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
        (y : Γ(Scheme.Modules.structureModule (Bun.toBase.obj c).left, ⊤)),
        (t c).hom.app ⊤ ((t c).inv.app ⊤ y) = y := fun c y =>
      congrArg (fun φ : Scheme.Modules.structureModule (Bun.toBase.obj c).left ⟶ _ => φ.app ⊤ y)
        (t c).inv_hom_id
    refine (hinv (bunFamily b) _).trans ?_
    refine Eq.trans ?_ (Scheme.Modules.TrivCompat.app_pullbackSec _
      (ht (bunFamilyMap φ)) (U := ⊤)
      ((t (bunFamily a)).inv.app ⊤
        ((Scheme.ΓSpecIso (CommRingCat.of a.algebra)).inv.hom x))).symm
    refine Eq.trans ?_ (congrArg _ (hinv (bunFamily a) _)).symm
    exact congrArg (fun f => f.hom x)
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ.map.hom.toRingHom))

/-- Over a scheme that is neither a curve nor a point the trivial line is the determinant line. -/
theorem isDetLine_trivial_of_not_isCurveOrPoint (hC : ¬ DetCohomology.IsCurveOrPoint C.hom) :
    IsDetLine (StackLine.trivial
      (bunStack C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))) :=
  isDetLine_trivial_of_trivCompat (Bun.defaultTriv hC) (Bun.trivCompat_defaultTriv hC)

/-- If the determinant bundle is the constant bundle of functions, the trivial line is the
determinant line. -/
theorem isDetLine_trivial_of_iso (i : Bun.detAdjoint H C ≅
      StackModule.const _ (Scheme.Modules.structureModule (Spec (CommRingCat.of k)))) :
    IsDetLine (StackLine.trivial
      (bunStack C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))) :=
  isDetLine_trivial_of_trivCompat (fun a => StackModule.isoApp i a ≪≫
    Scheme.Modules.pullbackTriv (Bun.toBase.obj a).hom (Iso.refl _)) fun {_ b} φ =>
      (Scheme.Modules.trivCompat_pullbackTriv (Bun.toBase.map φ).left (Bun.toBase.obj b).hom
        (Over.w (Bun.toBase.map φ)) (Iso.refl _)).trans_left (i.hom.naturality φ).symm

variable [IsAlgClosed k] [Coalgebra.IsCocomm k H] [IsSmoothProjectiveCurve C.hom]

/-- For a commutative group on a curve the trivial line is the determinant line. -/
theorem isDetLine_trivial_of_isCocomm :
    IsDetLine (StackLine.trivial
      (bunStack C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))) := by
  have hO : (Scheme.Modules.structureModule C.left).IsVectorBundle :=
    (StackModule.isLocallyFreeOfRank_one_structureModule _).isVectorBundle
  obtain ⟨i⟩ := ((Bun.isLineBundle_normalisedDet (HopfAlgebra.adjointComodule k H) hO).class_eq_iff
    (StackModule.isLineBundle_const _ (StackModule.isLocallyFreeOfRank_one_structureModule _))).1
      ((Bun.class_normalisedDet_of_trivial _ HopfAlgebra.adjointCoact_of_isCocomm hO).trans
        (StackModule.constClass_structureModule _).symm)
  exact isDetLine_trivial_of_iso i

end LanglandsStatement

end
