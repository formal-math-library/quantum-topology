/-
The functor of Gautam and Toledano Laredo on the category of all non-congruent modules.
-/
import Canon.Lemmas.QuantumGroup.GTL.Functor
import Canon.Lemmas.QuantumGroup.GTL.LoopModule
import Canon.Lemmas.QuantumGroup.GTL.Tensor.NonCongruent

/-!
# The functor on all non-congruent modules

`GTL.gtlFunctor` is defined on modules whose poles lie in one non-congruent set.  The poles of two
non-congruent modules may be congruent to each other, so naturality needs an argument: a map of
Yangian modules is a surjection onto its image followed by an injection, and the poles of the image
are poles of both modules.

## Main results

* `FurtherProofs.GautamToledanoLaredo.map_smul_of_isGTLAction`: maps of non-congruent modules
  commute with the actions of the quantum loop algebra.
* `FurtherProofs.GautamToledanoLaredo.exists_functor_isGTLAction`: the functor.
-/

noncomputable section

open CategoryTheory
open scoped ModuleCat

namespace FurtherProofs.GautamToledanoLaredo

open QuantumGroup QuantumGroup.GTL QuantumGroup.Yangian

universe u v

variable {I : Type u} {C : CartanDatum I} {ħ : ℂ}
  {V : Type v} [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V]
  [IsScalarTower ℂ (Yangian C ħ) V]
  {U : Type v} [AddCommGroup U] [Module ℂ U] [Module (Yangian C ħ) U]
  [IsScalarTower ℂ (Yangian C ħ) U] {S : I → Set ℂ}

/-- The evaluations of the currents of two modules are intertwined by a map of modules. -/
theorem map_evalSeq_xOp (g : V →ₗ[Yangian C ħ] U) (s : Bool) (i : I) (f : Polynomial ℂ) (v : V) :
    g (evalSeq (xOp C ħ V s i) f v) = evalSeq (xOp C ħ U s i) f (g v) := by
  have h₁ := map_evalSeq ((g.restrictScalars ℂ) ∘ₗ LinearMap.applyₗ v) (xOp C ħ V s i) f
  have h₂ := map_evalSeq (LinearMap.applyₗ (g v)) (xOp C ħ U s i) f
  refine h₁.trans (Eq.trans (congrArg (fun c => evalSeq c f) (funext fun r => ?_)) h₂.symm)
  exact g.map_smul (x C ħ s i r) v

/-- A quotient has its poles among those of the module. -/
theorem hasBoundIn_of_surjective (h : HasBoundIn C ħ V S) {g : V →ₗ[Yangian C ħ] U}
    (hg : Function.Surjective g) : HasBoundIn C ħ U S := by
  obtain ⟨P, K, hP, hS⟩ := h
  refine ⟨P, K, fun s i f => LinearMap.ext fun u => ?_, hS⟩
  obtain ⟨v, rfl⟩ := hg u
  exact (map_evalSeq_xOp g s i _ v).symm.trans
    ((congrArg (fun T : Module.End ℂ V => g (T v)) (hP s i f)).trans g.map_zero)

/-- A submodule has its poles among those of the module. -/
theorem hasBoundIn_of_injective (h : HasBoundIn C ħ U S) {g : V →ₗ[Yangian C ħ] U}
    (hg : Function.Injective g) : HasBoundIn C ħ V S := by
  obtain ⟨P, K, hP, hS⟩ := h
  refine ⟨P, K, fun s i f => LinearMap.ext fun v => hg ?_, hS⟩
  exact (map_evalSeq_xOp g s i _ v).trans
    ((congrArg (fun T : Module.End ℂ U => T (g v)) (hP s i f)).trans g.map_zero.symm)

variable [Fintype I] {q : ℂˣ} {c : Bool → I → ℂ}
  (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I * ħ)) (hħ : ∀ r : ℚ, ħ ≠ r)
  (hc : ∀ i, c true i * c false i = C.d i * Complex.Gamma (ħ * C.d i) ^ 2)

include hq hħ hc

/-- **Maps of non-congruent modules commute with the actions of the quantum loop algebra.** -/
theorem map_smul_of_isGTLAction {M N : ModuleCat.{v} (Yangian C ħ)}
    {GM GN : ModuleCat.{v} (QuantumAffine C q)} {gM : M ≃ₗ[ℂ] GM} {gN : N ≃ₗ[ℂ] GN}
    (hM : IsGTLAction (q := q) C ħ c gM) (hN : IsGTLAction (q := q) C ħ c gN)
    (f : M →ₗ[Yangian C ħ] N) (a : QuantumAffine C q) (v : M) :
    gN (f (gM.symm (a • gM v))) = a • gN (f v) := by
  have hħ0 := ne_zero_of_irrational hħ
  have := hM.nonCongruent.1
  have := hN.nonCongruent.1
  let R := LinearMap.range f
  have : FiniteDimensional ℂ R :=
    FiniteDimensional.finiteDimensional_submodule (R.restrictScalars ℂ)
  have hSM := isNonCongruent_xiPoles hħ0 hM.nonCongruent
  have hSN := isNonCongruent_xiPoles hħ0 hN.nonCongruent
  have hbM := hasBoundIn_xiPoles (C := C) hħ0 M
  have hbN := hasBoundIn_xiPoles (C := C) hħ0 N
  have hbR := hasBoundIn_of_surjective hbM f.surjective_rangeRestrict
  have hbR' := hasBoundIn_of_injective hbN R.subtype_injective
  have e₁ := gtlHom_natural hSM hq hħ hc hbM hbR (g := f.rangeRestrict.restrictScalars ℂ)
    (fun y v => f.rangeRestrict.map_smul y v) a v
  have e₂ := gtlHom_natural hSN hq hħ hc hbR' hbN (g := R.subtype.restrictScalars ℂ)
    (fun y v => R.subtype.map_smul y v) a (f.rangeRestrict v)
  have e₃ := eq_gtlHom hSN hq hħ hc hbR' _ _ (isGTLAction_gtlHom hSM hq hħ hc hbR) a
    (f.rangeRestrict v)
  rw [twistEquiv_symm_smul] at e₃
  have e₄ := eq_gtlHom hSM hq hħ hc hbM GM gM hM a v
  have e₅ := eq_gtlHom hSN hq hħ hc hbN GN gN hN a (f v)
  refine gN.symm.injective ?_
  rw [LinearEquiv.symm_apply_apply, e₄, e₅]
  refine (congrArg Subtype.val (e₁.trans e₃)).trans e₂

/-- **The functor of Gautam and Toledano Laredo on all non-congruent modules**: the identity on
underlying spaces and on maps, with the actions given by their formulas.  The second clause repeats
the conditions on the parameters, as `StatementNotions.IsGTLFunctor` does. -/
theorem exists_functor_isGTLAction :
    let P : ObjectProperty (ModuleCat.{v} (Yangian C ħ)) := fun V => IsNonCongruentModule C ħ V
    ∃ (Φ : P.FullSubcategory ⥤ ModuleCat.{v} (QuantumAffine C q))
      (g : ∀ V : P.FullSubcategory, V.obj ≃ₗ[ℂ] Φ.obj V),
      (∀ V, IsGTLAction (q := q) C ħ c (g V)) ∧ ∀ V W : P.FullSubcategory,
        ((∀ r : ℚ, ħ ≠ r) ∧ (q : ℂ) = Complex.exp (Real.pi * Complex.I * ħ) ∧
          ∀ i, c true i * c false i = C.d i * Complex.Gamma (ħ * C.d i) ^ 2) ∧
        ∀ (f : V ⟶ W) (v : V.obj), Φ.map f (g V v) = g W (f.hom v) := by
  intro P
  have hħ0 := ne_zero_of_irrational hħ
  have hex : ∀ V : P.FullSubcategory, ∃ (G : ModuleCat.{v} (QuantumAffine C q)) (g : V.obj ≃ₗ[ℂ] G),
      IsGTLAction (q := q) C ħ c g := fun V =>
    have := V.property.1
    exists_isGTLAction hq hħ hc V.obj (isNonCongruent_xiPoles hħ0 V.property)
  choose G g hg using hex
  let Φ : P.FullSubcategory ⥤ ModuleCat.{v} (QuantumAffine C q) :=
    { obj := G
      map := fun {V W} f => ModuleCat.ofHom
        { toFun := fun w => g W (f.hom ((g V).symm w))
          map_add' := fun a b => by simp
          map_smul' := fun a w => by
            obtain ⟨v, rfl⟩ := (g V).surjective w
            simpa using map_smul_of_isGTLAction hq hħ hc (hg V) (hg W) f.hom.hom a v }
      map_id := fun V => ModuleCat.hom_ext (LinearMap.ext fun w => (g V).apply_symm_apply w)
      map_comp := fun {U V W} f f' => ModuleCat.hom_ext (LinearMap.ext fun w =>
        congrArg (fun v => g W (f'.hom v)) ((g V).symm_apply_apply _).symm) }
  exact ⟨Φ, g, hg, fun V W => ⟨⟨hħ, hq, hc⟩, fun f v =>
    congrArg (fun v => g W (f.hom v)) ((g V).symm_apply_apply v)⟩⟩

end FurtherProofs.GautamToledanoLaredo

end
