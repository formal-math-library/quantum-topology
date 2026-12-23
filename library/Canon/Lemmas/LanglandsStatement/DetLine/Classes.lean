import Canon.LanglandsStatement.StackLine.Tensor
import Canon.Lemmas.ClassicalLanglands.Picard.AffineClasses
import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.InducedStack
import Canon.Lemmas.LanglandsStatement.DetLine.DefaultLine
import Canon.Lemmas.LanglandsStatement.DetLine.GlobalSections
import Canon.Lemmas.FurtherNotions.SquareRootDet.Fibre

/-!
# Classes of the modules of the determinant line

The module of the determinant line at a bundle over `R` has the class of the determinant bundle in
the Picard group of `R`.  For a reductive group, at a bundle that a bundle `F` of a maximal torus
induces, this is the product of `D(n_F)` and `D(n⁻_F)`, `n` and `n⁻` the Lie algebras of two
opposite unipotent radicals.  It is a square, given a square root of the canonical bundle.

## Main results

* `LanglandsStatement.mk_module_sectionsLine`, `LanglandsStatement.mk_module_pullback`: the classes
  of the modules of a line of global sections and of an inverse image.
* `LanglandsStatement.IsDetLine.mk_module_eq`: the class of a module of the determinant line.
* `LanglandsStatement.IsDetLine.mk_module_eq_mul`, `LanglandsStatement.IsDetLine.mk_module_eq_sq`:
  it on the bundles of a torus.
* `LanglandsStatement.IsDetLine.mk_module_eq_one`: it on `Bun_{N,F}`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
open HopfAlgebra
open Scheme (LineClass)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsStatement

/-- The class of a module that is that of the sections of a line bundle. -/
theorem mk_eq_picEquiv_mk {A : CommRingCat.{u}} {D : (Spec A).Modules} (hD : D.IsInvertible)
    {M : Type u} [AddCommGroup M] [Module A M] [Module.Invertible A M] {τ : M →+ Γ(D, ⊤)}
    (hτ : Function.Bijective τ) (h : ∀ (r : A) x, τ (r • x) = (Scheme.ΓSpecIso A).inv r • τ x) :
    CommRing.Pic.mk A M = LineClass.picEquiv (LineClass.mk D hD) :=
  have := hD.invertible_sections_Spec
  CommRing.Pic.mk_eq_mk_iff.2 ⟨.ofBijective { τ with
    map_smul' := fun r x ↦ (h r x).trans (Scheme.Modules.smul_Spec_top D r _).symm } hτ⟩

section Lines

open LanglandsTheory.BunPicard

variable {k : Type u} [Field k] {C G G' : Over (Spec (CommRingCat.of k))} [GrpObj G] [GrpObj G']

/-- The class of a module of a line of global sections is that of the line bundle. -/
theorem mk_module_sectionsLine {H : Type u} [CommRing H] [HopfAlgebra k H] {M : StackModule
      (Bun.toBase (C := C) (G := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))}
    (hM : M.IsLineBundle) (a : (bunStack C _).obj) :
    CommRing.Pic.mk ((bunStack C _).p.obj a) ((sectionsLine hM).module a) =
      LineClass.picEquiv (R := .of a.algebra) (LineClass.mk _ (hM.isInvertible (bunFamily a))) :=
  @mk_eq_picEquiv_mk (.of a.algebra) _ (hM.isInvertible (bunFamily a)) ((sectionsLine hM).module a)
    _ _ ((sectionsLine hM).invertible a) (AddMonoidHom.id _) Function.bijective_id fun _ _ ↦ rfl

/-- A module over an equal algebra has the same class. -/
theorem mk_transportModule {R : CommAlgCat.{u} k} (M : ModuleCat.{u} R) [Module.Invertible R M]
    {h : Module.Invertible R (transportModule (rfl : R = R) M)} :
    CommRing.Pic.mk R (transportModule (rfl : R = R) M) = CommRing.Pic.mk R M :=
  CommRing.Pic.mk_eq_mk_iff.2 ⟨{ AddEquiv.refl M with map_smul' := transportModule_smul_self M }⟩

/-- The class of a module of an inverse image is that at the induced bundle. -/
theorem mk_module_pullback (π : G ⟶ G') [IsMonHom π] [IsAffineHom G'.hom] [Flat G'.hom]
    [LocallyOfFinitePresentation G'.hom] (L : StackLine (bunStack C G')) (a : (bunStack C G).obj) :
    CommRing.Pic.mk ((bunStack C G).p.obj a) ((L.pullback (bunStackMap C π)).module a) =
      CommRing.Pic.mk ((bunStack C G').p.obj ((bunStackMap C π).obj a))
        (L.module ((bunStackMap C π).obj a)) :=
  mk_transportModule (h := (L.pullback (bunStackMap C π)).invertible a)
    (L.module ((bunStackMap C π).obj a))

end Lines

variable {k : Type u} [Field k] {R : CommAlgCat.{u} k} {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {C : Over (Spec (CommRingCat.of k))}
  {L : StackLine (bunStack C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))}
  (hL : IsDetLine L) {E : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (.of k)))
    (C ⊗ (algSpec (CommRingCat.of k)).obj (.op R))}

include hL

namespace IsDetLine

/-- The class of a module of the determinant line is that of the determinant bundle. -/
theorem mk_module_eq (hD : ((Bun.detAdjoint H C).obj ⟨_, E⟩).IsInvertible) :
    CommRing.Pic.mk ((bunStack C _).p.obj ⟨R, E⟩) (L.module ⟨R, E⟩) =
      LineClass.picEquiv (R := .of R) (LineClass.mk _ hD) := by
  obtain ⟨τ, hτ, hsmul, -⟩ := hL
  exact @mk_eq_picEquiv_mk (.of R) _ hD (L.module ⟨R, E⟩) _ _ (L.invertible ⟨R, E⟩) _ (hτ ⟨R, E⟩)
    (hsmul ⟨R, E⟩)

/-- If the determinant bundle is a product then so is the class. -/
theorem mk_module_eq_of_iso {M N : (Spec (.of R)).Modules} {hM : M.IsInvertible}
    {hN : N.IsInvertible} (e : (Bun.detAdjoint H C).obj ⟨_, E⟩ ≅ M.tensorObj N) :
    CommRing.Pic.mk ((bunStack C _).p.obj ⟨R, E⟩) (L.module ⟨R, E⟩) =
      LineClass.picEquiv (LineClass.mk M hM) * LineClass.picEquiv (LineClass.mk N hN) :=
  (hL.mk_module_eq ((hM.tensorObj hN).of_iso e.symm)).trans
    ((congrArg (LineClass.picEquiv (R := .of R)) ((LineClass.mk_eq_mk_iff.2 ⟨e⟩).trans
      (LineClass.mk_mul_mk hM hN).symm)).trans (map_mul _ _ _))

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (P : BorelTorus k H Λ)
  [IsSmoothProjectiveCurve C.hom]

include hH

section Induced

variable {F : SchemeTorsor P.torusGroup (C ⊗ (algSpec (CommRingCat.of k)).obj (.op R))}
  {h : F.tot ⟶ E.tot} (hp : h ≫ E.proj = F.proj) (ha : F.act ≫ h = lift (fst _ _ ≫ h)
    (snd _ _ ≫ algHomEquivSpec (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ)) ≫ E.act)

include hp ha

/-- At a bundle that a torus bundle `F` induces the determinant line is `D(n_F) ⊗ D(n⁻_F)`. -/
theorem mk_module_eq_mul {hD hD'} :
    CommRing.Pic.mk ((bunStack C _).p.obj ⟨R, E⟩) (L.module ⟨R, E⟩) =
      LineClass.picEquiv (R := .of R) (LineClass.mk ((Bun.normalisedDet P.radicalComodule
        (Scheme.Modules.structureModule C.left)).obj ⟨_, F⟩) hD) *
      LineClass.picEquiv (R := .of R) (LineClass.mk ((Bun.normalisedDet
        (FDComod.dual P.radicalComodule)
          (Scheme.Modules.structureModule C.left)).obj ⟨_, F⟩) hD') := by
  obtain ⟨a⟩ := FurtherNotions.nonempty_normalisedDet_borel_iso (C := C) P hH
    (Scheme.Modules.isInvertible_unit C.left).isVectorBundle hp ha
  exact hL.mk_module_eq_of_iso a

/-- It is the square of the line `D(n_F ⊗ θ)`, for a square root `θ` of the canonical bundle. -/
theorem mk_module_eq_sq {θ : C.left.Modules} (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
    (hω : Nonempty (θ.tensorObj θ ≅ Scheme.canonicalBundle C.hom)) {hD} :
    CommRing.Pic.mk ((bunStack C _).p.obj ⟨R, E⟩) (L.module ⟨R, E⟩) =
      LineClass.picEquiv (R := .of R) (LineClass.mk ((P.radicalDet C θ).obj ⟨_, F⟩) hD) ^ 2 := by
  obtain ⟨a⟩ := FurtherNotions.nonempty_normalisedDet_borel_iso (C := C) P hH
    (Scheme.Modules.isInvertible_unit C.left).isVectorBundle hp ha
  obtain ⟨b⟩ := FurtherNotions.NormalisedDet.nonempty_tensor_dual_iso (C := C) hθ P.radicalComodule
  obtain ⟨c⟩ := FurtherNotions.NormalisedDet.nonempty_dual_iso (C := C) hθ P.radicalComodule hω
  exact (hL.mk_module_eq_of_iso (a ≪≫ StackModule.isoApp b ⟨_, F⟩ ≪≫
    Scheme.Modules.tensorMapIso (.refl _) (StackModule.isoApp c ⟨_, F⟩))).trans (sq _).symm

end Induced

/-- The determinant line is trivial at the bundles of the fibre `Bun_{N,F}`. -/
theorem mk_module_eq_one {F : SchemeTorsor P.torusGroup C} {y : BorelTorus.BunFibreInduced P F}
    (hy : (BorelTorus.BunFibreInduced.toBunGroup P F).obj y = ⟨(algSpec (.of k)).obj (.op R), E⟩) :
    CommRing.Pic.mk ((bunStack C _).p.obj ⟨R, E⟩) (L.module ⟨R, E⟩) = 1 := by
  obtain ⟨e⟩ := FurtherNotions.nonempty_detAdjoint_fibre_iso hH P C F
  have hM := StatementNotions.isInvertible_of_rank_one ((Bun.isLineBundle_normalisedDet (C := C)
    ((adjointComodule k H).restrict P.torus.toCoalgHom)
      (Scheme.Modules.isInvertible_unit C.left).isVectorBundle).isLocallyFree (Bun.ofTorsor F))
  have hk {M : (Spec (.of k)).Modules} (hM : M.IsInvertible) :
      Nonempty (M ≅ Scheme.Modules.structureModule _) :=
    LineClass.mk_eq_one_iff.1 ((LineClass.picEquiv (R := .of k)).injective
      (Subsingleton.elim (LineClass.picEquiv (LineClass.mk M hM)) _))
  obtain ⟨t⟩ := hk hM
  have i : (Bun.detAdjoint H C).obj ((BorelTorus.BunFibreInduced.toBunGroup P F).obj y) ≅
      Scheme.Modules.structureModule
        (Bun.toBase.obj ((BorelTorus.BunFibreInduced.toBunGroup P F).obj y)).left :=
    StackModule.isoApp e y ≪≫ Scheme.Modules.pullbackTriv _ t
  generalize (BorelTorus.BunFibreInduced.toBunGroup P F).obj y = b at hy i
  subst hy
  have hD : ((Bun.detAdjoint H C).obj ⟨(algSpec (.of k)).obj (.op R), E⟩).IsInvertible :=
    (Scheme.Modules.isInvertible_unit _).of_iso i.symm
  have h₁ : LineClass.mk _ hD = 1 := LineClass.mk_eq_one_iff.2 ⟨i⟩
  exact (hL.mk_module_eq hD).trans ((congrArg (LineClass.picEquiv (R := .of R)) h₁).trans
    (map_one _))

end IsDetLine

end LanglandsStatement

end
