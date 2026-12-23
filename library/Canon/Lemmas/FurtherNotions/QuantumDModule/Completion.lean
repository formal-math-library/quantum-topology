/-
The completion of a Hopf algebra by the modules of a class.
-/
import Canon.QuantumGroup.QuantumDModule.RibbonCompletion
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The completion of `U` by a class of modules

The natural families of endomorphisms of the modules of the class of a ribbon structure form an
algebra, the completion of `U` (`FurtherNotions.QuantumDModule.completion`).  Matrices over it are the
natural families of endomorphisms of `E ⊗ Z` (`FurtherNotions.QuantumDModule.matrixEquiv`), such as
the R-matrix on `W ⊗ Z`.
-/

open TensorProduct Hopf

noncomputable section

namespace FurtherNotions.QuantumDModule

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U] (𝓡 : RibbonCompletion k U)

/-- The natural families of endomorphisms of the modules of the class. -/
def naturalFamilies : Subalgebra k (∀ Z : Subtype 𝓡.category, Module.End k Z.1.V) where
  carrier := {t | ∀ (Z Z' : Subtype 𝓡.category) (f : Z.1.V →ₗ[k] Z'.1.V),
    IsRepHom Z.1.ρ Z'.1.ρ f → f ∘ₗ t Z = t Z' ∘ₗ f}
  mul_mem' {s t} hs ht Z Z' f hf := by
    change f ∘ₗ s Z ∘ₗ t Z = (s Z' ∘ₗ t Z') ∘ₗ f
    rw [← LinearMap.comp_assoc, hs Z Z' f hf, LinearMap.comp_assoc, ht Z Z' f hf,
      LinearMap.comp_assoc]
  add_mem' {s t} hs ht Z Z' f hf := by
    change f ∘ₗ (s Z + t Z) = (s Z' + t Z') ∘ₗ f
    rw [LinearMap.comp_add, hs Z Z' f hf, ht Z Z' f hf, LinearMap.add_comp]
  algebraMap_mem' c Z Z' f _ := LinearMap.ext fun z => by simp [Module.algebraMap_end_apply]

/-- The completion of `U` by the class: the natural families of endomorphisms. -/
def completion : Type _ := naturalFamilies 𝓡

instance : Ring (completion 𝓡) := inferInstanceAs (Ring (naturalFamilies 𝓡))

instance : Algebra k (completion 𝓡) := inferInstanceAs (Algebra k (naturalFamilies 𝓡))

namespace completion

/-- The action of the completion on a module of the class. -/
def eval (Z : Subtype 𝓡.category) : completion 𝓡 →ₐ[k] Module.End k Z.1.V :=
  (Pi.evalAlgHom k (fun Z : Subtype 𝓡.category => Module.End k Z.1.V) Z).comp
    (naturalFamilies 𝓡).val

variable {𝓡}

/-- The elements of the completion are natural. -/
theorem eval_comp (h : completion 𝓡) {Z Z' : Subtype 𝓡.category} {f : Z.1.V →ₗ[k] Z'.1.V}
    (hf : IsRepHom Z.1.ρ Z'.1.ρ f) : f ∘ₗ eval 𝓡 Z h = eval 𝓡 Z' h ∘ₗ f :=
  h.2 Z Z' f hf

/-- An element of the completion is given by its action on the modules of the class. -/
theorem ext {h h' : completion 𝓡} (e : ∀ Z, eval 𝓡 Z h = eval 𝓡 Z h') : h = h' :=
  Subtype.ext (funext e)

end completion

section Matrix

variable (E : Type*) [AddCommGroup E] [Module k E]

/-- The natural families of endomorphisms of `E ⊗ Z`, for the modules `Z` of the class. -/
def naturalEnd : Subalgebra k (∀ Z : Subtype 𝓡.category, Module.End k (E ⊗[k] Z.1.V)) where
  carrier := {t | ∀ (Z Z' : Subtype 𝓡.category) (f : Z.1.V →ₗ[k] Z'.1.V),
    IsRepHom Z.1.ρ Z'.1.ρ f → f.lTensor E ∘ₗ t Z = t Z' ∘ₗ f.lTensor E}
  mul_mem' {s t} hs ht Z Z' f hf := by
    change f.lTensor E ∘ₗ s Z ∘ₗ t Z = (s Z' ∘ₗ t Z') ∘ₗ f.lTensor E
    rw [← LinearMap.comp_assoc, hs Z Z' f hf, LinearMap.comp_assoc, ht Z Z' f hf,
      LinearMap.comp_assoc]
  add_mem' {s t} hs ht Z Z' f hf := by
    change f.lTensor E ∘ₗ (s Z + t Z) = (s Z' + t Z') ∘ₗ f.lTensor E
    rw [LinearMap.comp_add, hs Z Z' f hf, ht Z Z' f hf, LinearMap.add_comp]
  algebraMap_mem' c Z Z' f _ := LinearMap.ext fun z => by simp [Module.algebraMap_end_apply]

/-- Matrices over the completion act on `E ⊗ Z` naturally in `Z`. -/
def matrixHom : Module.End k E ⊗[k] completion 𝓡 →ₐ[k] naturalEnd 𝓡 E :=
  AlgHom.codRestrict (AlgHom.pi fun Z => actOn k E (completion 𝓡) (completion.eval 𝓡 Z)) _
    fun t Z Z' f hf => by
      change f.lTensor E ∘ₗ actOn k E _ (completion.eval 𝓡 Z) t =
        actOn k E _ (completion.eval 𝓡 Z') t ∘ₗ f.lTensor E
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add s t hs ht => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hs, ht]
      | tmul T h =>
        exact TensorProduct.ext' fun e z =>
          congrArg (T e ⊗ₜ[k] ·) (LinearMap.congr_fun (completion.eval_comp h hf) z)

variable {E}

/-- The entry of an endomorphism of `E ⊗ Z` at a linear form and a vector of `E`. -/
def blockEntry (Z : Type*) [AddCommGroup Z] [Module k Z] (φ : Module.Dual k E) (e : E) :
    Module.End k (E ⊗[k] Z) →ₗ[k] Module.End k Z where
  toFun t := (TensorProduct.lid k Z).toLinearMap ∘ₗ φ.rTensor Z ∘ₗ t ∘ₗ TensorProduct.mk k E Z e
  map_add' s t := LinearMap.ext fun z => by simp
  map_smul' c t := LinearMap.ext fun z => by simp

variable {𝓡} in
/-- The entries of a natural family of endomorphisms of `E ⊗ Z`. -/
def naturalEntry (φ : Module.Dual k E) (e : E) : naturalEnd 𝓡 E →ₗ[k] completion 𝓡 where
  toFun t := ⟨fun Z => blockEntry Z.1.V φ e (t.1 Z), fun Z Z' f hf => LinearMap.ext fun z => by
    have h : ∀ s : E ⊗[k] Z.1.V, f (TensorProduct.lid k _ (φ.rTensor _ s)) =
        TensorProduct.lid k _ (φ.rTensor _ (f.lTensor E s)) := fun s => by
      induction s using TensorProduct.induction_on with
      | zero => simp
      | add s t hs ht => simp only [map_add, hs, ht]
      | tmul e z => simp
    exact (h _).trans (congrArg (fun s => TensorProduct.lid k _ (φ.rTensor _ s))
      (LinearMap.congr_fun (t.2 Z Z' f hf) (e ⊗ₜ[k] z)))⟩
  map_add' s t := Subtype.ext (funext fun Z => map_add _ _ _)
  map_smul' c t := Subtype.ext (funext fun Z => (blockEntry Z.1.V φ e).map_smul c (t.1 Z))

variable (E) [FiniteDimensional k E]

/-- Matrices over the completion are the natural families of endomorphisms. -/
theorem matrixHom_bijective : Function.Bijective (matrixHom 𝓡 E) := by
  let b := Module.finBasis k E
  let inv : naturalEnd 𝓡 E →ₗ[k] Module.End k E ⊗[k] completion 𝓡 :=
    ∑ i, ∑ j, TensorProduct.mk k _ _ ((b.coord j).smulRight (b i)) ∘ₗ
      naturalEntry (b.coord i) (b j)
  refine Function.bijective_iff_has_inverse.2 ⟨inv, fun t => ?_, fun t => ?_⟩
  · induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul T h =>
      have e : ∀ i j, naturalEntry (b.coord i) (b j) (matrixHom 𝓡 E (T ⊗ₜ[k] h)) =
          b.coord i (T (b j)) • h := fun i j => completion.ext fun Z => LinearMap.ext fun z => by
        change TensorProduct.lid k _
            ((b.coord i).rTensor _ (T (b j) ⊗ₜ[k] completion.eval 𝓡 Z h z)) = _
        rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_smul, LinearMap.smul_apply]
      simp only [inv, LinearMap.sum_apply, LinearMap.comp_apply, e, TensorProduct.mk_apply,
        TensorProduct.tmul_smul, TensorProduct.smul_tmul', ← TensorProduct.sum_tmul]
      refine congrArg (· ⊗ₜ[k] h) (b.ext fun l => ?_)
      simp [Finsupp.single_apply, b.sum_repr]
  · refine Subtype.ext (funext fun Z => TensorProduct.ext' fun e z => ?_)
    have h : ∀ s : E ⊗[k] Z.1.V,
        ∑ i, b i ⊗ₜ[k] TensorProduct.lid k _ ((b.coord i).rTensor _ s) = s := fun s => by
      induction s using TensorProduct.induction_on with
      | zero => simp
      | add s t hs ht => simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, hs, ht]
      | tmul e z =>
        simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, TensorProduct.tmul_smul,
          TensorProduct.smul_tmul', ← TensorProduct.sum_tmul, Module.Basis.coord_apply, b.sum_repr]
    have h' : (matrixHom 𝓡 E (inv t)).1 Z (e ⊗ₜ[k] z) = ∑ i, ∑ j, (b.coord j e • b i) ⊗ₜ[k]
        TensorProduct.lid k _ ((b.coord i).rTensor _ (t.1 Z (b j ⊗ₜ[k] z))) := by
      let ev : Module.End k E ⊗[k] completion 𝓡 →ₗ[k] E ⊗[k] Z.1.V :=
        LinearMap.applyₗ (e ⊗ₜ[k] z) ∘ₗ (actOn k E _ (completion.eval 𝓡 Z)).toLinearMap
      change ev (inv t) = _
      simp only [inv, LinearMap.sum_apply, map_sum]
      rfl
    rw [h', ← h (t.1 Z (e ⊗ₜ[k] z))]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [← b.sum_repr e, TensorProduct.sum_tmul, map_sum, map_sum, map_sum,
      TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [← TensorProduct.smul_tmul']

end Matrix

end FurtherNotions.QuantumDModule

end
