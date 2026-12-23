import Canon.Lemmas.Algebra.Homology.BoundedAssociator
import Canon.Lemmas.CategoryTheory.ExchangeAssociator
import Canon.Lemmas.CategoryTheory.LeftDerivedAdditive
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedDerivedExchange
import Canon.Lemmas.FurtherNotions.DModuleExamples.DerivedTensorUnit
import Canon.Lemmas.FurtherNotions.DModuleExamples.ExternalSplitting
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.TensorMiddleSwap

/-!
# Associativity of the derived tensor product of D-modules

On a smooth scheme over a field of characteristic zero, two complexes of D-modules bounded above,
one of them with terms flat over the functions, compute the derived tensor product. Since every
object bounded above comes from such a complex, the derived tensor product is associative.

## Main results

* `ClassicalLanglands.TensorAssociator.nonempty_derivedTensorProduct_Q_iso`
* `ClassicalLanglands.TensorAssociator.nonempty_derivedTensorProduct_assoc`
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  HomologicalComplex SatakePackage.LanglandsSatake

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra stalkFunctionModule

namespace RelativeBimodule

variable {X Y : TopCat.{u}} {k : Type u} [Field k] {f : X ⟶ Y}
  {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} (α : constRing Y k ⟶ R.obj)
  (T : RelativeBimodule f S.obj R.obj)
  [HasDerivedCategory.{w'} (SheafOfModules.{u} R)] [HasDerivedCategory.{w} (SheafOfModules.{u} S)]

/-- The derived tensor product of a complex bounded above without higher Tor is its tensor product
in each degree. -/
theorem nonempty_derivedTensor_Q_iso (E : CochainComplex (SheafOfModules.{u} R) ℤ) {b : ℤ}
    (hE : ∀ p, b < p → IsZero (E.X p))
    (h : ∀ p x, T.IsTorAcyclicAt x ((DerivedTensor.moduleStalk R.obj (f x)).obj (E.X p).val)) :
    Nonempty ((derivedTensor α T).obj (DerivedCategory.Q.obj E) ≅
      DerivedCategory.Q.obj ((T.sheafTensorOnSheaves.mapHomologicalComplex
        (ComplexShape.up ℤ)).obj E)) := by
  have : QuasiIso ((tensorComplexAugmentation α T).app E) :=
    quasiIso_tensorComplexAugmentation_app α T E hE fun p =>
      (quasiIso_tensorResolutionAugmentation_iff α T _).2 fun x => h p x
  exact ⟨(derivedTensorFactors α T).app E ≪≫
    asIso (DerivedCategory.Q.map ((tensorComplexAugmentation α T).app E))⟩

end RelativeBimodule

namespace TensorAssociator

open ExternalSplitting

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  (K L : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ)
  {b b' : ℤ} (hK : ∀ p, b < p → IsZero (K.X p)) (hL : ∀ q, b' < q → IsZero (L.X q))

/-- The tensor product over the functions of two complexes bounded above is a total complex. -/
def tensorSplitting :
    CochainComplex.TotalSplitting (tensorFunctor X) K L
      (((bidifferentialBimodule X).sheafTensorOnSheaves.mapHomologicalComplex
        (ComplexShape.up ℤ)).obj ((externalTensor X).obj (K, L))) :=
  (externalSplitting K L hK hL).mapFunctor (biModuleSheafify X)
    (bidifferentialBimodule X).sheafTensorOnSheaves

include hK hL in
theorem isZero_externalTensor_X (n : ℤ) (hn : b + b' < n) :
    IsZero (((externalTensor X).obj (K, L)).X n) :=
  (biModuleSheafify X).map_isZero (isZero_externalObj K L n fun p q h =>
    (lt_or_ge b p).imp (hK p) fun hp => hL q (by omega))

section Acyclic

variable [CharZero k] [Smooth X.hom]

/-- The terms of one of two complexes are flat over the functions. -/
def HasFlatTerms : Prop :=
  ∀ p (x : X.left), Module.Flat (X.left.presheaf.stalk x)
    ↑(TopCat.Presheaf.stalk (K.X p).val.presheaf x)

include hK hL in
theorem isTorAcyclicAt_externalTensor (h : HasFlatTerms K ∨ HasFlatTerms L) (n : ℤ) (x : X.left) :
    (bidifferentialBimodule X).IsTorAcyclicAt x
      ((DerivedTensor.moduleStalk (biOperatorSheaf X).obj
        ((𝟙 X.left.toTopCat : X.left.toTopCat ⟶ X.left.toTopCat) x)).obj
          (((externalTensor X).obj (K, L)).X n).val) := fun i => by
  let G := biModuleSheafify X ⋙ SheafOfModules.forget _ ⋙
    DerivedTensor.moduleStalk (biOperatorSheaf X).obj
        ((𝟙 X.left.toTopCat : X.left.toTopCat ⟶ X.left.toTopCat) x) ⋙
      ((bidifferentialBimodule X).stalkTensor x).leftDerived (i + 1)
  have : G.Additive := inferInstanceAs (Functor.Additive (_ ⋙ _ ⋙ _ ⋙ _))
  refine ((externalSplitting K L hK hL).map G).isZero (n := n) fun p q _ => ?_
  exact isTorAcyclicAt_pairs x (inDegreeZero.obj (K.X p)) (inDegreeZero.obj (L.X q))
    (fun p hp => isZero_single_obj_X _ _ _ _ hp)
      (h.imp (fun h => flat_stalk_single (h p x)) fun h => flat_stalk_single (h q x)) i

variable [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

include hK hL in
/-- **Complexes bounded above with flat terms compute the derived tensor product.** -/
theorem nonempty_derivedTensorProduct_Q_iso (h : HasFlatTerms K ∨ HasFlatTerms L) :
    Nonempty ((derivedTensorProduct X).obj (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L) ≅
      DerivedCategory.Q.obj (((bidifferentialBimodule X).sheafTensorOnSheaves.mapHomologicalComplex
        (ComplexShape.up ℤ)).obj ((externalTensor X).obj (K, L)))) := by
  let := HasDerivedCategory.standard (SheafOfModules.{u} (biOperatorSheaf X))
  obtain ⟨e⟩ := RelativeBimodule.nonempty_derivedTensor_Q_iso (biConstantsHom X)
    (bidifferentialBimodule X) ((externalTensor X).obj (K, L)) (isZero_externalTensor_X K L hK hL)
      (isTorAcyclicAt_externalTensor K L hK hL h)
  exact ⟨derivedTensorProductFactors.app (K, L) ≪≫ e⟩

end Acyclic

section Associativity

variable [CharZero k] [Smooth X.hom]

instance : (tensorFunctor X).Additive where
  map_add {_ _ f g} :=
    NatTrans.ext (funext fun N => ((tensorFunctor X).flip.obj N).map_add (f := f) (g := g))

variable (X) in
/-- The exchanges of the factors of tensor products over the functions. -/
def tensorExchange : (tensorFunctor X).Exchange where
  swap M N := asIso (tensorSwap M N)
  middle M N P := asIso (tensorMiddleSwap M N P)
  swap_left f N := tensorSwap_naturality_left f N
  swap_right N _ _ f := tensorSwap_naturality_right N f
  middle_naturality f g h := tensorMiddleSwap_naturality f g h

/-- The resolution of a complex has flat terms. -/
theorem hasFlatTerms_sheafResolution : HasFlatTerms ((sheafResolution (constantsHom X)).obj K) :=
  fun p x => by
    obtain ⟨M, hM, ⟨e⟩⟩ := exists_sheafResolution_X_iso (constantsHom X) K p
    let S := SheafOfModules.forget (differentialOperatorSheaf X) ⋙
      DerivedTensor.moduleStalk (differentialOperatorSheaf X).obj x
    let P := S.obj (((sheafResolution (constantsHom X)).obj K).X p)
    have h : Projective P :=
      Projective.of_iso (S.mapIso e) (projective_moduleStalk_sheafification (constantsHom X) hM x)
    have : Module.Projective (OperatorStalk X x) P := (IsProjective.iff_projective _).2 h
    exact flat_of_projective (stalkCoeff X x) (flat_operatorStalk x) P

variable [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- Every object bounded above comes from a complex bounded above with flat terms. -/
theorem exists_flat_complex (M : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)))
    (b : ℤ) [M.IsLE b] :
    ∃ K : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ,
      (∀ p, b < p → IsZero (K.X p)) ∧ HasFlatTerms K ∧ Nonempty (M ≅ DerivedCategory.Q.obj K) := by
  obtain ⟨K, _, ⟨e⟩⟩ := M.exists_iso_Q_obj_of_isLE b
  have hK : ∀ p, b < p → IsZero (K.X p) := fun p hp => K.isZero_of_isStrictlyLE b p hp
  obtain ⟨φ, _⟩ : ∃ φ : (sheafResolution (constantsHom X)).obj K ⟶ K, QuasiIso φ :=
    ⟨_, quasiIso_sheafResolutionAugmentation_app (constantsHom X) K hK⟩
  exact ⟨_, isZero_sheafResolution_X (constantsHom X) K hK, hasFlatTerms_sheafResolution K,
    ⟨e ≪≫ (asIso (DerivedCategory.Q.map φ)).symm⟩⟩

/-- **The derived tensor product over the functions is associative.** -/
theorem nonempty_derivedTensorProduct_assoc
    (M N P : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)))
    (a b c : ℤ) [M.IsLE a] [N.IsLE b] [P.IsLE c] :
    Nonempty ((derivedTensorProduct X).obj ((derivedTensorProduct X).obj (M, N), P) ≅
      (derivedTensorProduct X).obj (M, (derivedTensorProduct X).obj (N, P))) :=
  DerivedCategory.nonempty_assoc_of_totalSplitting (tensorFunctor X) (tensorExchange X).associator
    (derivedTensorProduct X) HasFlatTerms (fun M b _ => exists_flat_complex M b)
    (fun K L _ _ hK hL h => ⟨_, ⟨tensorSplitting K L hK hL⟩,
      nonempty_derivedTensorProduct_Q_iso K L hK hL h⟩) M N P a b c

end Associativity

end TensorAssociator

end ClassicalLanglands
