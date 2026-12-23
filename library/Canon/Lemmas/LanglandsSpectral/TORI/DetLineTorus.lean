import Canon.ClassicalLanglands.Pinning
import Canon.Lemmas.ClassicalLanglands.AssociatedBundle.Constant
import Canon.Lemmas.ClassicalLanglands.BasicLineBundle.TrivialRepresentation
import Canon.Lemmas.LanglandsStatement.Whittaker.RootLine
import Canon.Lemmas.LanglandsStatement.LocalSystems.NilpTorusSupport
import Canon.LanglandsStatement.SatakeFunctor.DiscSections
import Canon.LanglandsStatement.StackLine

/-!
# The determinant line of a commutative group

For a commutative group the adjoint representation is trivial, so its determinant bundle on the
families of bundles is the constant trivial one and every determinant line is trivial.  A group
equal to the maximal torus of its pinning is commutative.

## Main results

* `LanglandsSpectral.nonempty_detAdjoint_iso_const`: the determinant bundle.
* `LanglandsSpectral.nonempty_iso_trivial_of_isDetLine`: the determinant line.
* `LanglandsSpectral.isCocomm_of_injective`: a group equal to its torus is commutative.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
  ClassicalLanglands LanglandsStatement

namespace LanglandsSpectral

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- A group equal to the maximal torus of a Borel pair is commutative. -/
theorem isCocomm_of_injective {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] {P : HopfAlgebra.BorelTorus k H Λ}
    (hT : Function.Injective P.torus) : Coalgebra.IsCocomm k H :=
  HopfAlgebra.isCocomm_of_equiv (BialgEquiv.ofBijective P.torus ⟨hT, P.torus_surjective⟩)

/-- An isomorphism of a module on a stack with a constant one gives sections from a global
section, which the comparison maps keep. -/
theorem map_pullbackSec_inv_app {B : Scheme.{u}} {Y : Type (u + 1)} [Category.{u} Y]
    {π : Y ⥤ Over B} {M : StackModule π} {N : B.Modules} [N.IsQuasicoherent]
    (i : M ≅ StackModule.const π N) (e : Γ(N, ⊤)) {a b : Y} (f : a ⟶ b) :
    (M.map f).app ⊤ (Scheme.Modules.pullbackSec (π.map f).left _ ⊤
      ((i.inv.app b).app ⊤ (Scheme.Modules.pullbackSec (π.obj b).hom N ⊤ e))) =
      (i.inv.app a).app ⊤ (Scheme.Modules.pullbackSec (π.obj a).hom N ⊤ e) :=
  (StackModule.naturality_pullbackSec i.inv f (U := ⊤)
    (Scheme.Modules.pullbackSec (π.obj b).hom N ⊤ e)).trans
    (congrArg ((i.inv.app a).app ⊤) (StackModule.const_map_pullbackSec π N f e))

variable [Algebra.FiniteType k H] [Coalgebra.IsCocomm k H]
  {C : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve C.hom]

/-- The determinant bundle of a commutative group is the constant trivial bundle. -/
theorem nonempty_detAdjoint_iso_const :
    Nonempty (Bun.detAdjoint H C ≅ StackModule.const _
      (Scheme.Modules.structureModule (Spec (CommRingCat.of k)))) := by
  have hO : (Scheme.Modules.structureModule C.left).IsVectorBundle :=
    (StackModule.isLocallyFreeOfRank_one_structureModule _).isVectorBundle
  have hD := Bun.isLineBundle_normalisedDet (HopfAlgebra.adjointComodule k H) hO
  exact (hD.class_eq_iff (StackModule.isLineBundle_const _
    (StackModule.isLocallyFreeOfRank_one_structureModule _))).1
      ((Bun.class_normalisedDet_of_trivial _ HopfAlgebra.adjointCoact_of_isCocomm hO).trans
        (StackModule.constClass_structureModule _).symm)

/-- The sections at the points given by an isomorphism of the determinant bundle with the
constant trivial bundle. -/
def unitSection {C : Over (Spec (CommRingCat.of k))}
    {M : StackModule (Bun.toBase (C := C) (G := hopfGroup k H))}
    (i : M ≅ StackModule.const _ (Scheme.Modules.structureModule (Spec (CommRingCat.of k))))
    (a : BunPoint C (hopfGroup k H)) : Γ(M.obj (bunFamily a), ⊤) :=
  (i.inv.app (bunFamily a)).app ⊤
    (Scheme.Modules.pullbackSec ((Bun.toBase.obj (bunFamily a)).hom)
      (Scheme.Modules.structureModule (Spec (CommRingCat.of k))) ⊤
      (show Γ(Spec (CommRingCat.of k), ⊤) from 1))

variable {M : StackModule (Bun.toBase (C := C) (G := hopfGroup k H))}
  (i : M ≅ StackModule.const _ (Scheme.Modules.structureModule (Spec (CommRingCat.of k))))

omit [IsAlgClosed k] [Algebra.FiniteType k H] [Coalgebra.IsCocomm k H]
  [IsSmoothProjectiveCurve C.hom] in
/-- The comparison maps keep these sections. -/
theorem unitSection_map {a b : BunPoint C (hopfGroup k H)} (φ : a ⟶ b) :
    (M.map (bunFamilyMap φ)).app ⊤
      (Scheme.Modules.pullbackSec ((algSpec (CommRingCat.of k)).map φ.map.op).left _ ⊤
        (unitSection i a)) = unitSection i b :=
  map_pullbackSec_inv_app i (show Γ(Spec (CommRingCat.of k), ⊤) from 1) (bunFamilyMap φ)

omit [IsAlgClosed k] [Algebra.FiniteType k H] [Coalgebra.IsCocomm k H]
  [IsSmoothProjectiveCurve C.hom] in
/-- These sections are generators. -/
theorem bijective_smul_unitSection (a : BunPoint C (hopfGroup k H)) :
    Function.Bijective fun r : Γ((Bun.toBase.obj (bunFamily a)).left, ⊤) =>
      r • unitSection i a :=
  have := (StackModule.isLocallyFreeOfRank_one_structureModule
    (Spec (CommRingCat.of k))).isVectorBundle.isQuasicoherent
  Scheme.Modules.bijective_smul_app_of_isFrame (StackModule.isoApp i.symm (bunFamily a))
    (Scheme.Modules.isFrame_pullbackSec ((Bun.toBase.obj (bunFamily a)).hom)
      (Scheme.Modules.isFrame_structureModule ⊤))

omit [IsAlgClosed k] in
/-- A line with generators at all points that its maps preserve is trivial. -/
theorem nonempty_iso_trivial_of_generators {Z : DerivedGeometry.ClassicalPrestack k}
    (M : StackLine Z) (g : ∀ a, M.module a)
    (hg : ∀ a, Function.Bijective fun r : Z.p.obj a => r • g a)
    (hmap : ∀ {a b : Z.obj} (φ : a ⟶ b), M.map φ (g a) = g b) :
    Nonempty (StackLine.Iso (StackLine.trivial Z) M) :=
  ⟨⟨fun a => LinearEquiv.ofBijective (LinearMap.toSpanSingleton _ _ (g a)) (hg a),
    fun {a _} φ x => ((M.map_smul φ (show Z.p.obj a from x) (g a)).trans
      (congrArg (_ • ·) (hmap φ))).symm⟩⟩

/-- **The determinant line of a commutative group is trivial.** -/
theorem nonempty_iso_trivial_of_isDetLine {L : StackLine (bunStack C (hopfGroup k H))}
    (hL : IsDetLine L) :
    Nonempty (StackLine.Iso (StackLine.trivial (bunStack C (hopfGroup k H))) L) := by
  obtain ⟨τ, hτ, hτs, hτn⟩ := hL
  obtain ⟨i⟩ := nonempty_detAdjoint_iso_const (H := H) (C := C)
  choose g hg using fun a : BunPoint C (hopfGroup k H) => (hτ a).2 (unitSection i a)
  refine nonempty_iso_trivial_of_generators L g (fun a => ?_) fun {a b} φ => ?_
  · refine (Function.Bijective.of_comp_iff' (hτ a) _).1 ?_
    convert! (bijective_smul_unitSection i a).comp
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of a.algebra)).inv) using 1
    funext r
    exact (hτs a r (g a)).trans (congrArg (_ • ·) (hg a))
  · exact (hτ b).1 ((hτn φ (g a)).trans
      ((congrArg (fun z => ((Bun.detAdjoint H C).map (bunFamilyMap φ)).app ⊤
        (Scheme.Modules.pullbackSec ((algSpec (CommRingCat.of k)).map φ.map.op).left _ ⊤ z))
        (hg a)).trans ((unitSection_map i φ).trans (hg b).symm)))

end LanglandsSpectral

end
