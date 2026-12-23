import Canon.Lemmas.GarsideBaxter.Borel.Action
import Canon.Lemmas.GarsideBaxter.Loop.TensorDetect
import Canon.Lemmas.QuantumAffine.LoopExistence.TensorExists
import Canon.QuantumGroup.QuantumAffineBorelClasses
import Mathlib.RingTheory.Ideal.Maps

/-!
# The coproduct of the Borel algebra

When the finite-dimensional type 1 modules separate the Borel algebra, the coproduct
`Δ e = e ⊗ 1 + k ⊗ e` of the Drinfeld–Jimbo generators is an algebra map
`U_q(𝔟) → U_q(𝔟) ⊗ U_q(𝔟)`: a relation of the generators is sent to an element that kills the
tensor products of type 1 modules, and these separate `U_q(𝔟) ⊗ U_q(𝔟)`.

The elements `e_0` of two paths to the highest root are required to be proportional, as the
tensor products of type 1 modules are given by the formula along one path only.

## Main definitions

* `GarsideBaxter.Borel.TypeOneSeparates`, `GarsideBaxter.Borel.PathsProportional`.
* `GarsideBaxter.Borel.generatorHom`: the free algebra on the generators onto the Borel algebra.

## Main statements

* `GarsideBaxter.Borel.exists_comul`: the coproduct.
-/

open TensorProduct Module QuantumGroup QuantumGroup.QuantumAffine
open scoped ModuleCat

namespace GarsideBaxter.Borel

variable {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I) (q : ℂˣ)

/-- An element of the Borel algebra that kills every finite-dimensional type 1 module is zero. -/
def TypeOneSeparates : Prop :=
  ∀ b : borel C q, (∀ V : TypeOneModule C q, V.loopEnd (b : QuantumLoop C q) = 0) → b = 0

/-- The elements `e_0` along any two paths to the highest root are proportional in the quantum
loop algebra. -/
def PathsProportional : Prop :=
  ∀ (l : List I) (j : I) (l' : List I) (j' : I), IsHighestRootPath C l j →
    IsHighestRootPath C l' j' →
      ∃ c : ℂ, toLoop C q (eZero C q l' j') = c • toLoop C q (eZero C q l j)

/-- Names of the generators of the Borel algebra: `k_i^s`, `e_i`, and `e_0` along a path. -/
abbrev GenName : Type :=
  (ℤˣ × I) ⊕ I ⊕ {p : List I × I // IsHighestRootPath C p.1 p.2}

/-- The generators of the Borel algebra. -/
noncomputable def generatorMap : GenName C → borel C q
  | .inl (s, i) => QuantumAffine.Borel.k C q s i
  | .inr (.inl i) => QuantumAffine.Borel.e C q i
  | .inr (.inr p) => eNought C q p

/-- The free algebra on the generators maps to the Borel algebra. -/
noncomputable def generatorHom : FreeAlgebra ℂ (GenName C) →ₐ[ℂ] borel C q :=
  FreeAlgebra.lift ℂ (generatorMap C q)

/-- The generators generate. -/
theorem generatorHom_surjective : Function.Surjective (generatorHom C q) := by
  have h : borel C q ≤ ((borel C q).val.comp (generatorHom C q)).range := by
    refine Algebra.adjoin_le ?_
    rintro _ (⟨s, i, rfl⟩ | ⟨i, rfl⟩ | ⟨l, j, hlj, rfl⟩)
    · exact ⟨FreeAlgebra.ι ℂ (.inl (s, i)), by simp [generatorHom, generatorMap]; rfl⟩
    · exact ⟨FreeAlgebra.ι ℂ (.inr (.inl i)), by simp [generatorHom, generatorMap]; rfl⟩
    · exact ⟨FreeAlgebra.ι ℂ (.inr (.inr ⟨(l, j), hlj⟩)), by
        simp [generatorHom, generatorMap]; rfl⟩
  intro b
  obtain ⟨x, hx⟩ := h b.2
  exact ⟨x, Subtype.ext hx⟩

variable {C q}

/-- An algebra map out of the free algebra that kills what the generators kill factors through
the Borel algebra. -/
theorem exists_borelHom {A : Type*} [Ring A] [Algebra ℂ A] (f : GenName C → A)
    (hf : ∀ x, generatorHom C q x = 0 → FreeAlgebra.lift ℂ f x = 0) :
    ∃ F : borel C q →ₐ[ℂ] A, ∀ a, F (generatorMap C q a) = f a := by
  set p := (generatorHom C q).toRingHom
  have hp : Function.Surjective p := generatorHom_surjective C q
  set G := p.liftOfSurjective hp ⟨(FreeAlgebra.lift ℂ f).toRingHom, fun x hx =>
    RingHom.mem_ker.2 (hf x (RingHom.mem_ker.1 hx))⟩
  have hG : ∀ x, G (generatorHom C q x) = FreeAlgebra.lift ℂ f x :=
    fun x => RingHom.liftOfSurjective_comp_apply p hp _ x
  refine ⟨⟨G, fun c => ?_⟩, fun a => ?_⟩
  · have := hG (algebraMap ℂ _ c)
    rwa [AlgHom.commutes, AlgHom.commutes] at this
  · have := hG (FreeAlgebra.ι ℂ a)
    rwa [generatorHom, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply] at this

variable (C q)

/-- The values of the coproduct on the generators. -/
noncomputable def comulGen : GenName C → borel C q ⊗[ℂ] borel C q
  | .inl (s, i) => QuantumAffine.Borel.k C q s i ⊗ₜ QuantumAffine.Borel.k C q s i
  | .inr (.inl i) => QuantumAffine.Borel.e C q i ⊗ₜ 1 +
      QuantumAffine.Borel.k C q 1 i ⊗ₜ QuantumAffine.Borel.e C q i
  | .inr (.inr p) => eNought C q p ⊗ₜ 1 +
      QuantumAffine.Borel.kZero C q 1 ⊗ₜ eNought C q p

variable {C q}

/-- The action of the Borel algebra on a type 1 module. -/
noncomputable def borelEnd (V : TypeOneModule C q) : borel C q →ₐ[ℂ] End ℂ V :=
  V.loopEnd.comp (borel C q).val

/-- The action of `U_q(𝔟) ⊗ U_q(𝔟)` on the tensor product of two type 1 modules. -/
noncomputable def borelPairEnd (V W : TypeOneModule C q) :
    borel C q ⊗[ℂ] borel C q →ₐ[ℂ] End ℂ (V ⊗[ℂ] W) :=
  Module.endTensorEndAlgHom.comp (Algebra.TensorProduct.map (borelEnd V) (borelEnd W))

/-- The value of `borelPairEnd` on a pure tensor. -/
theorem borelPairEnd_tmul (V W : TypeOneModule C q) (a b : borel C q) (v : V) (w : W) :
    borelPairEnd V W (a ⊗ₜ b) (v ⊗ₜ w) = borelEnd V a v ⊗ₜ borelEnd W b w :=
  rfl

omit [Fintype I] [DecidableEq I] in
/-- The quantum loop algebra acts as the quantum affine algebra. -/
theorem loopEnd_toLoop (V : TypeOneModule C q) (u : QuantumAffine C q) :
    V.loopEnd (toLoop C q u) = Algebra.lsmul ℂ ℂ V u :=
  RingQuot.liftAlgHom_mkAlgHom_apply ℂ _ _ u

/-- The monomial `k_0` is `k_θ⁻¹` along any path. -/
theorem kTheta_neg_one_eq {l : List I} {j : I} (h : IsHighestRootPath C l j) :
    toLoop C q (kTheta C q l j (-1)) = (QuantumAffine.Borel.kZero C q 1 : QuantumLoop C q) := by
  change toLoop C q (kMonomial C q _ : (QuantumAffine C q)ˣ) =
    toLoop C q (kMonomial C q _ : (QuantumAffine C q)ˣ)
  rw [h.2]
  simp

/-- The action on `V ⊗ W` by the coproduct is the restriction of an action of the quantum loop
algebra. -/
theorem exists_pairAction (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) (hpath : PathsProportional C q) (V W : TypeOneModule C q) :
    ∃ σ : borel C q →ₐ[ℂ] End ℂ (V ⊗[ℂ] W),
      ∀ a, σ (generatorMap C q a) = borelPairEnd V W (comulGen C q a) := by
  obtain ⟨ρ, l, j, H⟩ := exists_isTensorAction hC hind hq W V
  let R : QuantumLoop C q →ₐ[ℂ] End ℂ (W ⊗[ℂ] V) :=
    RingQuot.liftAlgHom ℂ ⟨ρ, by rintro _ _ ⟨rfl, rfl⟩; rw [H.central, map_one]⟩
  have hR : ∀ u, R (toLoop C q u) = ρ u := fun u => RingQuot.liftAlgHom_mkAlgHom_apply ℂ _ _ u
  refine ⟨((TensorProduct.comm ℂ W V).conjAlgEquiv ℂ).toAlgHom.comp (R.comp (borel C q).val),
    fun a => ?_⟩
  refine TensorProduct.ext' fun v w => ?_
  change TensorProduct.comm ℂ W V (R (generatorMap C q a : QuantumLoop C q) (w ⊗ₜ v)) = _
  rcases a with ⟨s, i⟩ | i | ⟨⟨l', j'⟩, h'⟩
  · change TensorProduct.comm ℂ W V (R (toLoop C q (QuantumAffine.k C q s i)) (w ⊗ₜ v)) = _
    rw [hR, H.kk, comulGen, borelPairEnd_tmul]
    simp [tensorDiag, _root_.QuantumAffine.endTensor_apply, borelEnd, QuantumAffine.Borel.k,
      loopEnd_toLoop]
  · change TensorProduct.comm ℂ W V (R (toLoop C q (QuantumAffine.x C q 1 i 0)) (w ⊗ₜ v)) = _
    rw [hR, H.xPlus, comulGen]
    simp only [map_add, LinearMap.add_apply, borelPairEnd_tmul]
    simp [_root_.QuantumAffine.endTensor_apply, borelEnd, QuantumAffine.Borel.k,
      QuantumAffine.Borel.e, loopEnd_toLoop, add_comm]
  · obtain ⟨c, hc⟩ := hpath l j l' j' H.path h'
    have hc' : (eNought C q ⟨(l', j'), h'⟩ : QuantumLoop C q) = c • toLoop C q (eZero C q l j) :=
      hc
    change TensorProduct.comm ℂ W V (R (toLoop C q (eZero C q l' j')) (w ⊗ₜ v)) = _
    rw [hc, map_smul, hR, H.eZero, comulGen]
    simp only [LinearMap.smul_apply, map_add, LinearMap.add_apply, borelPairEnd_tmul]
    simp [_root_.QuantumAffine.endTensor_apply, borelEnd, hc', loopEnd_toLoop,
      ← kTheta_neg_one_eq H.path, TensorProduct.smul_tmul', TensorProduct.tmul_smul, add_comm]

/-- **The coproduct of the Borel algebra.** -/
theorem exists_comul (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
    (hsep : TypeOneSeparates C q) (hpath : PathsProportional C q) :
    ∃ Δ : borel C q →ₐ[ℂ] borel C q ⊗[ℂ] borel C q,
      ∀ a, Δ (generatorMap C q a) = comulGen C q a := by
  refine exists_borelHom (comulGen C q) fun x hx => ?_
  refine tensor_eq_zero_of_forall_map_eq_zero (fun V => (borelEnd V).toLinearMap)
    (fun W => (borelEnd W).toLinearMap) (fun b h => hsep b h) (fun b h => hsep b h) fun V W => ?_
  obtain ⟨σ, hσ⟩ := exists_pairAction hC hind hq hpath V W
  have h : (borelPairEnd V W).comp (FreeAlgebra.lift ℂ (comulGen C q)) =
      σ.comp (generatorHom C q) := by
    refine FreeAlgebra.hom_ext (funext fun a => ?_)
    simpa [generatorHom] using (hσ a).symm
  refine endTensorEndAlgHom_injective ((AlgHom.congr_fun h x).trans ?_)
  simp [hx]

end GarsideBaxter.Borel
