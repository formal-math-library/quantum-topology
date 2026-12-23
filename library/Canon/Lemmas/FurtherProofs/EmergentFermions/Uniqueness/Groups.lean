/-
The groups of two presentations of a monoidal 2-category by fermion data.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Obstruction.Detection
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.Semisimple
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.EquivalenceOver
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.Presentation
import Canon.Lemmas.FurtherProofs.EmergentFermions.Recognition.Pseudofunctor

/-!
# The groups of two presentations

Let the deloopings of two fermion data present the same monoidal 2-category. The elements of each
group are its simple objects, up to equivalence, and products go to tensor products. So the groups
are isomorphic. The involution is the only other element with a nonzero 1-morphism from the unit, so
it is kept.

## Main results

* `FurtherProofs.EmergentFermions.FermionDatum.exists_mulEquiv`
-/

universe w₁ v₁ u₁ w v u

open CategoryTheory MonoidalCategory Limits Bicategory HigherFusion
open scoped CategoryTheory.Prod

noncomputable section

namespace FurtherProofs.EmergentFermions

/-- Equivalences of objects keep 1-morphisms that are not zero. -/
theorem not_isZero_comp_equivalence {D : Type u₁} [Bicategory.{w₁, v₁} D] {x x' y y' : D}
    (e : Bicategory.Equivalence x x') (d : Bicategory.Equivalence y y') {f : x ⟶ y}
    (hf : ¬ IsZero f) : ¬ IsZero (e.inv ≫ f ≫ d.hom) := by
  have h₁ := Reduction.isEquivalence_precomp (z := y') (f := e.inv)
    ⟨e.hom, ⟨e.counit.symm⟩, ⟨e.unit.symm⟩⟩
  have h₂ := Reduction.isEquivalence_postcomp (e := d.hom) ⟨d.inv, ⟨d.unit⟩, ⟨d.counit⟩⟩ x
  exact fun h => hf (.of_full_of_faithful_of_isZero ((postcomposing x y y').obj d.hom) f
    (.of_full_of_faithful_of_isZero (precomp y' e.inv) _ h))

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] [TensorCat.IsFusion ℂ M]
  {F : FermionLines M}

/-- Equivalent objects of the delooping of an Ising category are equal. -/
theorem FermionDelooping.eq_of_isEquivalence {K : Type w} [Group K] {c : CentralInvolution K}
    (hF : F.IsIsing) (hc : c.elt ≠ 1) {x y : FermionDelooping F c} {f : x ⟶ y}
    (hf : IsEquivalence f) : x = y := by
  have : Simple (𝟙 x) := (isFermion_loop hF hc x).simple_id
  have hf₀ : ¬ IsZero f := by
    obtain ⟨g, ⟨η⟩, -⟩ := hf
    refine fun h => Simple.not_isZero (𝟙 x) (.of_iso ?_ η)
    exact (StepDelooping.isZero_iff _).2 (isZero_tensor_left ((StepDelooping.isZero_iff f).1 h) _)
  obtain ⟨e, -, he⟩ := (StepDelooping.Hom.isStep f).resolve_left
    (mt (StepDelooping.isZero_iff f).2 hf₀)
  obtain rfl | rfl := bit_cases e
  · exact congrArg StepDelooping.mk (he.trans (c.shift_zero _)).symm
  · exact absurd hf (not_isEquivalence hF hc (he.trans (c.shift_one _)) f)

namespace FermionDatum

variable {P : LineCrossing F} {d d' : FermionDatum} {D : Type u₁} [Bicategory.{w₁, v₁} D]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear ℂ (a ⟶ b)] {MD : MonoidalBicategory D}

namespace Presentation

variable (hF : F.IsIsing) (p : d.Presentation P MD)

include hF

/-- Elements with equivalent objects are equal. -/
theorem eq_of_equivalent {k l : d.group}
    (h : Equivalent D (p.functor.obj ⟨k⟩) (p.functor.obj ⟨l⟩)) : k = l := by
  have := p.isEquivalence_mapFunctor
  obtain ⟨u, hu⟩ := h
  obtain ⟨f, hf⟩ := exists_isEquivalence_of_map p.functor hu
  exact congrArg StepDelooping.elt (FermionDelooping.eq_of_isEquivalence hF d.ne_one hf)

/-- The objects of the elements are simple. -/
theorem simple_id (k : d.group) : Simple (𝟙 (p.functor.obj ⟨k⟩)) := by
  have := p.isEquivalence_mapFunctor
  have : Simple (𝟙 (⟨k⟩ : FermionDelooping F d.involution)) :=
    (FermionDelooping.isFermion_loop hF d.ne_one _).simple_id
  have : Simple (p.functor.map (𝟙 (⟨k⟩ : FermionDelooping F d.involution))) :=
    simple_obj (p.functor.mapFunctor ⟨k⟩ ⟨k⟩) (𝟙 _)
  exact Simple.of_iso (p.functor.mapId ⟨k⟩).symm

omit [TensorCat.IsFusion ℂ M] hF in
/-- Products go to tensor products. -/
theorem equivalent_mul (k l : d.group) :
    Equivalent D (MD.tensorObj (p.functor.obj ⟨k⟩) (p.functor.obj ⟨l⟩))
      (p.functor.obj ⟨k * l⟩) :=
  let e := appEquivalence p.χ (⟨k⟩, ⟨l⟩)
  ⟨e.hom, e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩

variable (p' : d'.Presentation P MD)

/-- Every element of the first group has one of the second with an equivalent object. -/
theorem exists_equivalent (k : d.group) :
    ∃ l : d'.group, Equivalent D (p.functor.obj ⟨k⟩) (p'.functor.obj ⟨l⟩) := by
  obtain ⟨⟨l⟩, ⟨e⟩⟩ := p'.exists_equivalence _ (p.simple_id hF k)
  exact ⟨l, e.hom, e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩

end Presentation

/-- **The groups of two presentations are isomorphic.** -/
theorem exists_mulEquiv (hF : F.IsIsing) (p : d.Presentation P MD) (p' : d'.Presentation P MD) :
    ∃ φ : d.group ≃* d'.group, φ d.involution.elt = d'.involution.elt ∧
      ∀ k, Nonempty (Bicategory.Equivalence (p.functor.obj ⟨k⟩) (p'.functor.obj ⟨φ k⟩)) := by
  have := p.isEquivalence_mapFunctor
  have := p'.isEquivalence_mapFunctor
  choose φ hφ using p.exists_equivalent hF p'
  choose ψ hψ using p'.exists_equivalent hF p
  let Φ : d.group ≃* d'.group :=
    { toFun := φ
      invFun := ψ
      left_inv k := p.eq_of_equivalent hF (equivalent_symm (equivalent_trans (hφ k) (hψ _)))
      right_inv l := p'.eq_of_equivalent hF (equivalent_symm (equivalent_trans (hψ l) (hφ _)))
      map_mul' k l := p'.eq_of_equivalent hF (equivalent_trans (equivalent_symm (hφ _))
        (equivalent_trans (equivalent_symm (p.equivalent_mul k l))
          (equivalent_trans (equivalent_tensor MD (hφ k) (hφ l)) (p'.equivalent_mul _ _)))) }
  refine ⟨Φ, ?_, fun k => nonempty_equivalence (hφ k)⟩
  obtain ⟨σ, hσ, hσ₁, -⟩ := id hF
  let s : (⟨1⟩ : FermionDelooping F d.involution) ⟶ ⟨d.involution.elt⟩ :=
    ⟨σ, .inr ⟨1, hσ₁, ((d.involution.shift_one 1).trans (mul_one _)).symm⟩⟩
  have hs : ¬ IsZero s := fun h => Simple.not_isZero σ ((StepDelooping.isZero_iff s).1 h)
  obtain ⟨e₁⟩ := nonempty_equivalence (hφ 1)
  obtain ⟨e₂⟩ := nonempty_equivalence (hφ d.involution.elt)
  have h := not_isZero_comp_equivalence e₁ e₂ (f := p.functor.map s)
    fun h => hs (.of_full_of_faithful_of_isZero (p.functor.mapFunctor _ _) s h)
  let f := (p'.functor.mapFunctor ⟨φ 1⟩ ⟨φ d.involution.elt⟩).inv.obj
    (e₁.inv ≫ p.functor.map s ≫ e₂.hom)
  have hf : ¬ IsZero f := fun hf =>
    h (.of_full_of_faithful_of_isZero (p'.functor.mapFunctor _ _).inv _ hf)
  obtain ⟨e, -, he⟩ := (StepDelooping.Hom.isStep f).resolve_left
    (mt (StepDelooping.isZero_iff f).2 hf)
  obtain rfl | rfl := bit_cases e
  · exact absurd (Φ.injective (he.trans (d'.involution.shift_zero _))) d.ne_one
  · exact he.trans ((d'.involution.shift_one _).trans
      ((congrArg (d'.involution.elt * ·) (map_one Φ)).trans (mul_one _)))

end FermionDatum

end FurtherProofs.EmergentFermions
