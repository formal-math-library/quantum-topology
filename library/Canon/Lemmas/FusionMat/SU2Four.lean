/-
The modular category `SU(2)₄`: the matrix model on five labels with the fusion rules, the
F-symbols and the R-symbols of `SU(2)` at level four.
-/
import Canon.Lemmas.FSymbol.Dual
import Canon.Lemmas.FSymbol.Fusion
import Canon.Lemmas.FSymbol.FusionRules
import Canon.Lemmas.FSymbol.SU2Four
import Canon.Lemmas.FusionMat.Dagger
import Canon.Lemmas.FusionMat.Monoidal
import Canon.Lemmas.FusionMat.Realization

/-!
# The modular category `SU(2)₄`

The matrix model of `Canon.FusionMat.Monoidal` over the complex numbers on the five labels
`0, …, 4` (twice the spin), with the fusion rules, F-symbols and R-symbols of
`Canon.Lemmas.FSymbol.SU2Four`, is a unitary modular category with five simple objects.

* `FSymbol.SU2Four.Model`: the category, with its linear, monoidal, braided and dagger structure.
* `FSymbol.SU2Four.Model.realization`: its five simple objects with the basis vectors of their
  fusion channels; it is unital, generates the category and has the F-symbols `fSymbol`.
* `FSymbol.SU2Four.Model.isFusion`, `isUnitaryModular`: the category is a unitary modular
  category.
* `FSymbol.SU2Four.Model.hasFusionRules`: its simple objects realise the fusion rules `fusion`.
-/

namespace FSymbol.SU2Four

open CategoryTheory MonoidalCategory Limits TensorCat

/-- The fusion rules and F-symbols of `SU(2)₄` satisfy the laws of a monoidal structure on the
matrix model, with the unit label `0`. -/
theorem coherent : FusionMat.Coherent fusion fSymbol fSymbolInv 0 :=
  ⟨supported, pentagon, isInverse, normalized, fusion_zero_left, fusion_zero_right⟩

/-- The fusion rules of `SU(2)₄` are symmetric. -/
theorem symmFusion : FusionMat.SymmFusion fusion :=
  fusion_symm

/-- The category `SU(2)₄`: the matrix model over the complex numbers on the labels `0, …, 4`,
twice the spins, with the fusion rules, F-symbols and R-symbols of `SU(2)` at level four. -/
def Model : Type 1 :=
  FusionMat.Obj ℂ (Fin 5)

namespace Model

noncomputable instance category : Category.{0} Model :=
  FusionMat.category

noncomputable instance preadditive : Preadditive Model :=
  FusionMat.preadditive

noncomputable instance linear : Linear ℂ Model :=
  FusionMat.linear

noncomputable instance monoidalCategory : MonoidalCategory Model :=
  FusionMat.monoidalCategory fusion fSymbol fSymbolInv 0 coherent

instance monoidalPreadditiveB : MonoidalPreadditive Model :=
  FusionMat.monoidalPreadditiveB _ _ _ _ coherent

instance monoidalLinear : MonoidalLinear ℂ Model :=
  FusionMat.monoidalLinear _ _ _ _ coherent

instance hasFiniteBiproducts : HasFiniteBiproducts Model :=
  FusionMat.hasFiniteBiproducts

/-- The braiding of `SU(2)₄`, with the R-symbols `rSymbol`; the inverse braiding has the
conjugate R-symbols. -/
noncomputable instance braidedCategory : BraidedCategory Model :=
  FusionMat.braidedCategory coherent symmFusion isInverseBraiding hexagon hexagon_inv

/-- The dagger of `SU(2)₄`: the conjugate transpose. -/
noncomputable instance daggerCategory : DaggerCategory Model :=
  FusionMat.daggerCategory

/-- The simple object of `SU(2)₄` with the label `s`, twice its spin. -/
def obj (s : Fin 5) : Model :=
  FusionMat.unitObj s

/-- The realisation of the fusion rules of `SU(2)₄` by its five simple objects and the basis
vectors of their fusion channels. -/
noncomputable def realization : Realization ℂ Model fusion :=
  FusionMat.realization coherent

/-- The F-symbols of `SU(2)₄` in the bases of its fusion channels are the F-symbols it was built
from. -/
theorem realization_fSymbol : realization.fSymbol = fSymbol :=
  FusionMat.realization_fSymbol coherent

/-- The realisation of the fusion rules in `SU(2)₄` is unital. -/
theorem realization_isUnital : realization.IsUnital 0 (Iso.refl _) :=
  FusionMat.realization_isUnital coherent

/-- Every object of `SU(2)₄` is a finite direct sum of copies of its five simple objects. -/
theorem realization_generates : realization.Generates :=
  FusionMat.realization_generates coherent

/-- The braiding of `SU(2)₄` acts on the basis vectors of the fusion channels by the
R-symbols. -/
theorem realization_v_braiding (s t u : Fin 5) :
    realization.v s t u ≫ (β_ (realization.X s) (realization.X t)).hom =
      rSymbol s t u • realization.v t s u :=
  FusionMat.vec_braidHom symmFusion _ s t u

/-- The category `SU(2)₄` is rigid: each of its five simple objects is dual to itself. -/
theorem nonempty_rigidCategory : Nonempty (RigidCategory Model) := by
  have hinv : IsInverse fusion realization.fSymbol fSymbolInv := realization_fSymbol ▸ isInverse
  have hG : ∀ s : Fin 5, realization.fSymbolInv s s s s 0 0 = fSymbolInv s s s s 0 0 := by
    intro s
    apply realization.fSymbol_isInverse.eq_of_isInverse hinv <;> revert s <;> decide
  refine realization.nonempty_rigidCategory realization_isUnital realization_generates id
    Function.surjective_id (fun s => (fSymbol s s s s 0 0)⁻¹) ?_ ?_
  · intro s
    rw [realization_fSymbol]
    exact inv_mul_cancel₀ (fSymbol_self_ne_zero s)
  · intro s
    rw [id, hG s]
    exact inv_mul_cancel₀ (fSymbol_self_ne_zero s)

/-- The category `SU(2)₄` is a fusion category. -/
instance isFusion : IsFusion ℂ Model :=
  realization.isFusion (Iso.refl _) realization_generates nonempty_rigidCategory

/-- The category `SU(2)₄` is a unitary fusion category. -/
theorem isUnitaryFusion : IsUnitaryFusion Model :=
  FusionMat.isUnitaryFusion fusion coherent
    (fun s t u v x y => (conj_fSymbol s t u v x y).symm) isFusion

/-- The category `SU(2)₄` is a unitary braided fusion category. -/
theorem isUnitaryBraidedFusion : IsUnitaryBraidedFusion Model :=
  { isUnitaryFusion with
    dagger_braiding := fun X Y => FusionMat.adjoint_braidHom symmFusion (fun _ _ _ => rfl) X Y }

/-- The Müger centre of `SU(2)₄` is trivial: every simple object other than the unit object has
a fusion channel on which the double braiding is not the identity. -/
theorem hasTrivialMugerCenter : HasTrivialMugerCenter Model := by
  refine realization.hasTrivialMugerCenter (e := 0) (Iso.refl _) realization_generates
    fun s hs => ?_
  obtain ⟨t, u, h, hne⟩ := exists_rSymbol_mul_ne_one s hs
  exact ⟨realization.X t, realization.not_centralize h (realization_v_braiding s t u)
    (realization_v_braiding t s u) hne⟩

/-- The category `SU(2)₄` is a unitary modular category. -/
theorem isUnitaryModular : IsUnitaryModular Model :=
  { isUnitaryBraidedFusion with hasTrivialMugerCenter := hasTrivialMugerCenter }

/-- The five simple objects of `SU(2)₄` realise its fusion rules. -/
theorem hasFusionRules :
    RealisesFusionRules ℂ (fun s t u : Fin 5 => if fusion s t u then 1 else 0) obj :=
  realization.hasFusionRules (Iso.refl _) realization_generates

end Model

end FSymbol.SU2Four
