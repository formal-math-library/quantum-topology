/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.ConvolutionMonoidalCategory
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.FiniteConvolution.Bounded
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.FiniteConvolution.ConvolutionLevels
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.FiniteConvolution.FlagHomology
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.FiniteConvolution.LeadingPart
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.FiniteConvolution.LeadingTerm
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.FiniteConvolution.UnipotentUnit

/-!
# The convolution of finite-dimensional factorizations

The representation of a convolution has infinite dimension.  Up to homotopy, the convolution of two
factorizations with finite-dimensional representations is isomorphic to one with a
finite-dimensional representation.

If the second factor is unipotent, then the leading part of the convolution has finite-dimensional
homology at the origin, and the convolution reduces to a unipotent factorization on this homology.
Every second factor is the convolution of itself with a unipotent unit, so it is isomorphic to a
unipotent one.

## Main results

* `FurtherNotions.OblomkovRozansky.exists_isUnipotent_convolutionObj`: the convolution with a unipotent
  factorization is isomorphic to a unipotent factorization.
* `FurtherNotions.OblomkovRozansky.exists_finite_convolutionObj`: the convolution of finite-dimensional
  factorizations is isomorphic to a finite-dimensional one.
-/

noncomputable section

open CategoryTheory Matrix MatrixFactorization OblomkovRozansky MatrixFactorization.BorelSpace
open MatrixFactorization.BorelSpace.Projection
open FurtherTheory FurtherTheory.EquivariantSplitting
open LinearAlgebraicGroup (regularFunctions)
open scoped TensorProduct

namespace FurtherNotions.OblomkovRozansky

section Inner

variable {n ℓ : ℕ} {k : Fin (ℓ + 1)} {W : Type} [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n (ℓ + 1)) W}

/-- The forms on `GL n × 𝔫` that lie in the representation of a push-forward. -/
theorem mem_fibreModule_iff (m : (flagSpace n).cochains W) :
    m.1 ∈ (forgetCopy n ℓ k).fibreModule ρ ↔
      ∀ c, weightC (ρ.comp (flagHom n k)) (1, c, 1) m = m := by
  have h : ∀ c : Fin n → ℂˣ, (forgetCopy n ℓ k).torusAction ρ c m.1 =
      (weightC (ρ.comp (flagHom n k)) (1, fun _ => c, 1) m).1 := fun c => by
    let s : StrongGroup Unit n 1 := (1, fun _ => c, 1)
    refine funext fun V => funext fun (y : (flagSpace n).Point) => ?_
    have h₁ : (monomialWeight _ (V.map (Root.inner k)) (copyTorus (GL (Fin n) ℂ) k c) : ℂ) =
        ∏ a ∈ V, (rootWeight Unit a s : ℂ) := by
      refine (congrArg Units.val (monomialWeight_flagStrong n k V s)).trans ?_
      simp [monomialWeight, MonoidHom.finsetProd_apply, Units.coe_prod]
    have h₂ : strongIncl _ n (ℓ + 1) (copyTorus (GL (Fin n) ℂ) k c) =
        flagHom n k (strongIncl Unit n 1 s) := (flagHom_strongIncl n k s).symm
    have h₃ : restrictHom _ n (innerCopy k)
        (strongIncl _ n (ℓ + 1) (copyTorus (GL (Fin n) ℂ) k c))⁻¹ =
          forgetUnit n (strongIncl Unit n 1 s)⁻¹ := by
      rw [map_inv, map_inv, h₂]
      refine congrArg _ (Prod.ext rfl (Prod.ext (funext fun j => ?_) rfl))
      rw [Subsingleton.elim j 0]
      exact Pi.mulSingle_eq_same (M := fun _ => borelSubgroup n) k _
    exact congrArg₂ (· • ·) h₁ (congrArg₂ (fun g w => ρ g w) h₂ (congrArg (m.1 V)
      (congrArg (fun g : EquivGroup (GL (Fin n) ℂ) n 1 => SMul.smul (α := flagFibre n) g y) h₃)))
  refine ⟨fun hm c => Subtype.ext ?_, fun hm => ⟨m.2, fun c => (h c).trans (congrArg _ (hm _))⟩⟩
  rw [show c = fun _ => c 0 from funext fun j => congrArg c (Subsingleton.elim j 0)]
  exact (h (c 0)).symm.trans (hm.2 (c 0))

end Inner

section Convolution

variable {n : ℕ} (F K : MixedFactorization (configurationSpace n 2) (potential n))

theorem firstField_add_zero :
    firstField F K + (configurationSpace n 3).rightField F.sign 1
      (0 : (configurationSpace n 3).Field K.carrier K.carrier) = firstField F K := by
  have h : (configurationSpace n 3).rightField F.sign 1
      (0 : (configurationSpace n 3).Field K.carrier K.carrier) = 0 :=
    funext fun T => funext fun z => TensorProduct.map_zero_right _
  rw [h, add_zero]

theorem leadingObj_diff : (leadingObj F K).diff =
    restrictFlagForm 1 (origin n 2) (F.carrier ⊗[ℂ] K.carrier →ₗ[ℂ] F.carrier ⊗[ℂ] K.carrier)
      (firstField F K) :=
  congrArg (restrictFlagForm 1 (origin n 2)
    (F.carrier ⊗[ℂ] K.carrier →ₗ[ℂ] F.carrier ⊗[ℂ] K.carrier)) (firstField_add_zero F K)

variable {F K}

theorem toFlag_leadingField (v : (forgetCopy n 2 1).fibreModule (kernelRep F K)) :
    (toFlag (leadingField F K ∅ (origin n 2) v)).1 = (leadingObj F K).total (toFlag v).1 :=
  (toFlag_innerField_empty _ _ v).trans (congrArg (fun d => (flagSpace n).totalOp
    ((kernelRep F K).comp (flagHom n 1)) (kernelSign F K) d (toFlag v).1)
      (leadingObj_diff F K).symm)

theorem leadingField_leadingField (v : (forgetCopy n 2 1).fibreModule (kernelRep F K)) :
    leadingField F K ∅ (origin n 2) (leadingField F K ∅ (origin n 2) v) = 0 := by
  refine toFlag_injective (Subtype.ext ?_)
  rw [toFlag_leadingField, toFlag_leadingField]
  refine ((leadingObj F K).total_total _ (toFlag v).2).trans ?_
  exact funext fun T => funext fun z => zero_smul ℂ _

/-- The leading part of the convolution has finite-dimensional homology at the origin. -/
theorem exists_finite_leadingField [FiniteDimensional ℂ F.carrier] [FiniteDimensional ℂ K.carrier] :
    ∃ E : Submodule ℂ ((forgetCopy n 2 1).fibreModule (kernelRep F K)), FiniteDimensional ℂ E ∧
      ∀ v, leadingField F K ∅ (origin n 2) v = 0 →
        ∃ e ∈ E, ∃ u, v = e + leadingField F K ∅ (origin n 2) u := by
  have : FiniteDimensional ℂ (leadingObj F K).carrier :=
    inferInstanceAs (FiniteDimensional ℂ (F.carrier ⊗[ℂ] K.carrier))
  obtain ⟨E, hE, h⟩ := exists_finite_invariant_cycles (leadingObj F K) (isNullScalar_leadingObj F K)
  let f : (forgetCopy n 2 1).fibreModule (kernelRep F K) →ₗ[ℂ]
    (flagSpace n).cochains (leadingObj F K).carrier := toFlag
  have hf : ∀ v, f (leadingField F K ∅ (origin n 2) v) = cochainTotal (leadingObj F K) (f v) :=
    fun v => Subtype.ext (toFlag_leadingField v)
  let g : E.comap f →ₗ[ℂ] E := (f.domRestrict (E.comap f)).codRestrict E fun v => v.2
  have hg : Function.Injective g := fun v w e => by
    have e' : f v.1 = f w.1 := congrArg (fun x : E => x.1) e
    exact Subtype.ext (toFlag_injective e')
  have : IsNoetherian ℂ E := isNoetherian_of_isNoetherianRing_of_finite ℂ E
  refine ⟨E.comap f, Module.Finite.of_injective g hg, fun v hv => ?_⟩
  obtain ⟨e, he, m, hm, hv'⟩ := h (f v) ((mem_fibreModule_iff (f v)).1 v.2)
    (by rw [← hf, hv, map_zero])
  let u : (forgetCopy n 2 1).fibreModule (kernelRep F K) := ⟨m.1, (mem_fibreModule_iff m).2 hm⟩
  refine ⟨v - leadingField F K ∅ (origin n 2) u, ?_, u, (sub_add_cancel _ _).symm⟩
  have hu : f (v - leadingField F K ∅ (origin n 2) u) = e := by
    rw [map_sub, hf, hv']
    exact add_sub_cancel_right _ _
  exact Submodule.mem_comap.2 (hu ▸ he)

/-! ### Reduction to a unipotent factorization -/

variable (F K) in
/-- The tensor product that a convolution pushes forward, with its fields written out. -/
abbrev kernelModel : MixedFactorization (configurationSpace n 3)
    fun z => potential n ((forgetCopy n 2 1).toMorphism.toFun z) where
  carrier := F.carrier ⊗[ℂ] K.carrier
  rep := kernelRep F K
  rational := (convolutionKernel F K).rational
  sign := kernelSign F K
  sign_sign := (convolutionKernel F K).sign_sign
  sign_rep := (convolutionKernel F K).sign_rep
  diff := firstField F K + secondField F K
  homogeneous := (isHomogeneous_firstField F K).add (isHomogeneous_secondField F K)
  filtered := (convolutionKernel F K).filtered
  total_total := (convolutionKernel F K).total_total

variable (F K) in
/-- The convolution, as the push-forward of this tensor product. -/
abbrev convolutionModel : MixedFactorization (configurationSpace n 2) (potential n) :=
  (forgetCopy n 2 1).pushObj (F := potential n) (kernelModel F K)

variable (F K) in
theorem convolutionModel_eq : convolutionModel F K = convolutionObj F K :=
  congrArg (forgetCopy n 2 1).pushObj (by exact rfl : kernelModel F K = convolutionKernel F K)

theorem isHomogeneous_leadingField : (configurationSpace n 2).IsHomogeneous
    (convolutionModel F K).rep (convolutionModel F K).sign (convolutionModel F K).rep
      (convolutionModel F K).sign 1 (leadingField F K) :=
  isHomogeneous_pushField (kernelModel F K).sign_rep (kernelModel F K).sign_rep _

theorem IsUnipotent.finite (hK : IsUnipotent K) : FiniteDimensional ℂ K.carrier := by
  obtain ⟨-, -, ι, _, b, -⟩ := hK
  exact Module.Finite.of_basis b

/-- Up to homotopy, the convolution of a finite-dimensional factorization with a unipotent one is
isomorphic to a unipotent factorization. -/
theorem exists_isUnipotent_convolutionObj [FiniteDimensional ℂ F.carrier] (hK : IsUnipotent K) :
    ∃ Z : MixedFactorization (configurationSpace n 2) (potential n), IsUnipotent Z ∧
      Nonempty ((homotopyClass n).obj Z ≅ (homotopyClass n).obj (convolutionObj F K)) := by
  have := hK.finite
  obtain ⟨ι, _, p, level, hp, hrep, hsign, hdiff⟩ := hK.exists_projections
  obtain ⟨E, hE, h⟩ := exists_finite_leadingField (F := F) (K := K)
  obtain ⟨e, he⟩ := exists_lowest_convolutionObj F K
  rw [← convolutionModel_eq F K] at he ⊢
  let E' : Submodule ℂ (convolutionModel F K).carrier := E
  have : FiniteDimensional ℂ E' := hE
  exact exists_isUnipotent_of_leadingPart (X := convolutionModel F K) (E := E')
    isHomogeneous_leadingField (fun x x' hX hg hY T => leadingField_congr hX hg hY T)
      leadingField_leadingField h (completeOrthogonalIdempotents_fibreProj hrep hp)
        (fibreProj_fibreRep hrep) (fibreProj_fibreSign hrep hsign)
          (fun a T z v => fibreProj_leadingField hrep a T z v)
            (fun T x hx k v hv => convolutionField_sub_mem hrep hp hdiff T hx hv) he

variable (F K) in
/-- **Convolution keeps finite dimension.**  Up to homotopy, the convolution of two factorizations
with finite-dimensional representations is isomorphic to one with a finite-dimensional
representation. -/
theorem exists_finite_convolutionObj [FiniteDimensional ℂ F.carrier]
    [FiniteDimensional ℂ K.carrier] :
    ∃ Z : MixedFactorization (configurationSpace n 2) (potential n),
      FiniteDimensional ℂ Z.carrier ∧
        Nonempty ((homotopyClass n).obj (convolutionObj F K) ≅ (homotopyClass n).obj Z) := by
  obtain ⟨U, hU, e⟩ := exists_unipotent_unit n
  obtain ⟨K', hK', ⟨i⟩⟩ := exists_isUnipotent_convolutionObj (F := K) hU
  obtain ⟨Z, hZ, ⟨j⟩⟩ := exists_isUnipotent_convolutionObj (F := F) hK'
  obtain ⟨k⟩ := e K
  exact ⟨Z, hZ.finite, ⟨((Prod.sectR ((homotopyClass n).obj F) _ ⋙ convolution n).mapIso
    (i ≪≫ k)).symm ≪≫ j.symm⟩⟩

end Convolution

end FurtherNotions.OblomkovRozansky
