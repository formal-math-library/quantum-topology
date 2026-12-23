import Canon.Lemmas.LanglandsStatement.LocalSystems.DeRham.Derivative

/-!
# One-forms as sections on the first neighbourhood, linearly over the constants

The one-forms with values in an associated bundle, as a sheaf of modules over the constants, are
over each open the sections on the first neighbourhood that vanish on the diagonal.  Constants act
through the first projection and the covariant derivative is the difference of the transported
and the plain inverse image.

## Main definitions

* `LanglandsSpectral.bundleConstant`: a constant as a function over an open.
* `LanglandsSpectral.sectionValueMap`: sections over the constants as sections.
* `LanglandsSpectral.formValueMap`: the values of one-forms on the neighbourhood.

## Main results

* `LanglandsSpectral.formValueMap_injective`, `LanglandsSpectral.exists_formValueMap_eq`
* `LanglandsSpectral.formValueMap_covariantDerivative`, `LanglandsSpectral.formValueMap_map`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
  AlgebraicGeometry AlgebraicGeometry.Scheme.diagonalNeighbourhood
open AlgebraicGeometry.SchemeTorsor (ConnectionAlongFst MapOver bundleComparison pullSection)

namespace LanglandsSpectral

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X Z : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) (X ⊗ Z)}
  {A : CommRingCat.{u}} (sA : Z.left ⟶ Spec A) (V : FDComod.{u, u} k H)

/-- A constant as a function over an open. -/
abbrev bundleConstant (W : (X ⊗ Z).left.Opens) (a : A) : Γ((X ⊗ Z).left, W) :=
  (X ⊗ Z).left.presheaf.map (homOfLE le_top).op
    (Scheme.Modules.globalScalars ((snd X Z).left ≫ sA) a)

variable (P) in
/-- A section over the constants, as a section of the bundle. -/
def sectionValueMap (W : (X ⊗ Z).left.Opens) :
    (((ConnectionAlongFst.scalars sA).obj (P.associatedBundle V)).obj.obj (op W) :
      ModuleCat.{u} A) →+ Γ(P.associatedBundle V, W) :=
  AddMonoidHom.mk' (fun s => s) fun _ _ => rfl

omit [IsSeparated X.hom] in
/-- Constants act on sections as functions. -/
theorem sectionValueMap_smul {W : (X ⊗ Z).left.Opens} (a : A)
    (s : (((ConnectionAlongFst.scalars sA).obj (P.associatedBundle V)).obj.obj (op W) :
      ModuleCat.{u} A)) :
    sectionValueMap P sA V W (a • s) =
      bundleConstant sA W a • sectionValueMap P sA V W s :=
  rfl

omit [IsSeparated X.hom] in
/-- Every section comes from one over the constants, exactly once. -/
theorem bijective_sectionValueMap (W : (X ⊗ Z).left.Opens) :
    Function.Bijective (sectionValueMap P sA V W) :=
  Function.bijective_id

omit [IsSeparated X.hom] in
/-- Sections over the constants restrict as sections. -/
theorem sectionValueMap_map {W W' : (X ⊗ Z).left.Opens} (h : W' ≤ W)
    (s : (((ConnectionAlongFst.scalars sA).obj (P.associatedBundle V)).obj.obj (op W) :
      ModuleCat.{u} A)) :
    sectionValueMap P sA V W'
        ((((ConnectionAlongFst.scalars sA).obj (P.associatedBundle V)).obj.map
          (homOfLE h).op).hom s) =
      (P.associatedBundle V).presheaf.map (homOfLE h).op (sectionValueMap P sA V W s) :=
  rfl

variable (P) in
/-- The value of a one-form on the neighbourhood. -/
def formValueMap (W : (X ⊗ Z).left.Opens) :
    ((ConnectionAlongFst.oneForms P sA V).obj.obj (op W) : ModuleCat.{u} A) →+
      Γ((P.pullback (firstFst X ▷ Z)).associatedBundle V, (firstFst X ▷ Z).left ⁻¹ᵁ W) :=
  (ConnectionAlongFst.formValue V).comp
    (AddMonoidHom.mk' (fun x => (show Γ(ConnectionAlongFst.formsModule P V, W) from
        ((ConnectionAlongFst.formsIso P sA V).inv.hom.app (op W)).hom x))
      fun x y => map_add ((ConnectionAlongFst.formsIso P sA V).inv.hom.app (op W)).hom x y)

/-- Constants act on one-forms through the first projection. -/
theorem formValueMap_smul {W : (X ⊗ Z).left.Opens} (a : A)
    (x : ((ConnectionAlongFst.oneForms P sA V).obj.obj (op W) : ModuleCat.{u} A)) :
    formValueMap P sA V W (a • x) =
      (firstFst X ▷ Z).left.appLE W _ le_rfl (bundleConstant sA W a) •
        formValueMap P sA V W x :=
  (congrArg (SchemeTorsor.ConnectionAlongFst.formValue V)
    (map_smul ((SchemeTorsor.ConnectionAlongFst.formsIso P sA V).inv.hom.app (op W)).hom a x)).trans
      (SchemeTorsor.ConnectionAlongFst.formValue_smul V (bundleConstant sA W a) _)

/-- The one-forms are determined by their values. -/
theorem formValueMap_injective (W : (X ⊗ Z).left.Opens) :
    Function.Injective (formValueMap P sA V W) := fun x y h => by
  let I := ConnectionAlongFst.formsIso P sA V
  have h' : (I.inv.hom.app (op W)).hom x = (I.inv.hom.app (op W)).hom y :=
    ConnectionAlongFst.formValue_injective V W h
  have hI : ∀ z, (I.hom.hom.app (op W)).hom ((I.inv.hom.app (op W)).hom z) = z := fun z =>
    ConcreteCategory.congr_hom (congrArg (fun φ => φ.hom.app (op W)) I.inv_hom_id) z
  rw [← hI x, h', hI]

/-- The value of a one-form vanishes on the diagonal. -/
theorem pullSection_onDiagonal_formValueMap {W : (X ⊗ Z).left.Opens}
    (x : ((ConnectionAlongFst.oneForms P sA V).obj.obj (op W) : ModuleCat.{u} A)) :
    pullSection (ConnectionAlongFst.onDiagonal P) V (formValueMap P sA V W x) = 0 :=
  ConcreteCategory.congr_hom (congrArg (fun φ => Scheme.Modules.Hom.app φ W)
    (kernel.condition ((Scheme.Modules.pushforward (firstFst X ▷ Z).left).map
      (bundleComparison (ConnectionAlongFst.onDiagonal P) V))))
    (show Γ(SchemeTorsor.ConnectionAlongFst.formsModule P V, W) from
      ((SchemeTorsor.ConnectionAlongFst.formsIso P sA V).inv.hom.app (op W)).hom x)

/-- A section on the neighbourhood vanishing on the diagonal is the value of a one-form. -/
theorem exists_formValueMap_eq {W : (X ⊗ Z).left.Opens}
    (z : Γ((P.pullback (firstFst X ▷ Z)).associatedBundle V, (firstFst X ▷ Z).left ⁻¹ᵁ W))
    (hz : pullSection (ConnectionAlongFst.onDiagonal P) V z = 0) :
    ∃ x, formValueMap P sA V W x = z := by
  let p := (firstFst X ▷ Z).left
  let c := bundleComparison (ConnectionAlongFst.onDiagonal P) V
  let Q := ShortComplex.mk (kernel.ι ((Scheme.Modules.pushforward p).map c))
    ((Scheme.Modules.pushforward p).map c) (kernel.condition _)
  have hQ : Q.Exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _)
  have : Mono Q.f := inferInstanceAs (Mono (kernel.ι _))
  obtain ⟨ω, hω⟩ := Scheme.Modules.exists_app_eq_of_exact hQ W z hz
  let I := SchemeTorsor.ConnectionAlongFst.formsIso P sA V
  let ω' : Γ(SchemeTorsor.ConnectionAlongFst.formsModule P V, W) := ω
  have hI : ∀ y, (I.inv.hom.app (op W)).hom ((I.hom.hom.app (op W)).hom y) = y := fun y =>
    ConcreteCategory.congr_hom (congrArg (fun φ => φ.hom.app (op W)) I.hom_inv_id) y
  refine ⟨(I.hom.hom.app (op W)).hom ω', ?_⟩
  exact (congrArg (SchemeTorsor.ConnectionAlongFst.formValue V) (hI ω')).trans hω

/-- **The value of the covariant derivative.** -/
theorem formValueMap_covariantDerivative (C : P.ConnectionAlongFst) {W : (X ⊗ Z).left.Opens}
    (s : (((ConnectionAlongFst.scalars sA).obj (P.associatedBundle V)).obj.obj (op W) :
      ModuleCat.{u} A)) :
    formValueMap P sA V W (((C.covariantDerivative sA V).hom.app (op W)).hom s) =
      C.transportSection V (sectionValueMap P sA V W s) -
        pullSection (MapOver.ofPullback P (firstFst X ▷ Z)) V (sectionValueMap P sA V W s) :=
  C.formValue_derivativeApp sA V (sectionValueMap P sA V W s)

/-- The values commute with restriction. -/
theorem formValueMap_map {W W' : (X ⊗ Z).left.Opens} (h : W' ≤ W)
    (x : ((ConnectionAlongFst.oneForms P sA V).obj.obj (op W) : ModuleCat.{u} A)) :
    formValueMap P sA V W' (((ConnectionAlongFst.oneForms P sA V).obj.map (homOfLE h).op).hom x) =
      ((P.pullback (firstFst X ▷ Z)).associatedBundle V).presheaf.map
        (homOfLE ((firstFst X ▷ Z).left.preimage_mono h)).op (formValueMap P sA V W x) :=
  (congrArg (ConnectionAlongFst.formValue V) (ConcreteCategory.congr_hom
    ((ConnectionAlongFst.formsIso P sA V).inv.hom.naturality (homOfLE h).op) x)).trans
      (ConnectionAlongFst.formValue_map V h _)

end LanglandsSpectral

end
