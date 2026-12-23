import Canon.InfinityCat.ModuleExteriorProduct
import Canon.Lemmas.InfinityCat.CommutativeModules.LiftInner
import Canon.Lemmas.LanglandsTheory.Tori.EquivalentPullbacks
import Canon.Lemmas.FurtherNotions.ModuleUnit.Unique
import Canon.Lemmas.FurtherNotions.SelfModule.Basic
import Canon.Lemmas.FurtherNotions.SelfModule.ProjectionAutomorphisms
import Canon.Lemmas.FurtherNotions.SelfModule.Restriction

/-!
# Modules of equivalent symmetric monoidal functors

Naturally equivalent symmetric monoidal functors restrict a module to equivalent modules, and the
modules that they make of their target are equivalent: the equivalences lie over the finite sets
with a marked point and over the algebra that acts.

See more: Lurie, *Higher algebra*, Section 4.5.1.

## Main results

* `FurtherNotions.exists_isEquivalenceOver_restrictAlong`
* `FurtherNotions.exists_isEquivalenceOver_functorModule`
* `FurtherNotions.exists_isEquivalenceOver_selfModule`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace FurtherNotions

section Over

variable {X X' Y Y' Z S : SSet.{u}} {p : X ⟶ S} {p' : X' ⟶ S} {g : Y ⟶ S} {g' : Y' ⟶ S}
  {r : Z ⟶ S} {a : X ⟶ Y} {b : Y ⟶ Z}

/-- An equivalence over the base has an inverse that is one. -/
theorem exists_isEquivalenceOver_inverse [Quasicategory X] [Quasicategory Y]
    (h : IsEquivalenceOver p g a) : ∃ a', IsEquivalenceOver g p a' := by
  obtain ⟨h₀, a', h', h₁, h₂⟩ := h
  exact ⟨a', h', a, h₀, LanglandsSpectral.areNaturallyEquivalentOver_symm h₂,
    LanglandsSpectral.areNaturallyEquivalentOver_symm h₁⟩

/-- Equivalences over the base compose. -/
theorem isEquivalenceOver_comp [Quasicategory X] [Quasicategory Z] (ha : IsEquivalenceOver p g a)
    (hb : IsEquivalenceOver g r b) : IsEquivalenceOver p r (a ≫ b) := by
  obtain ⟨ha₀, a', ha', ha₁, ha₂⟩ := ha
  obtain ⟨hb₀, b', hb', hb₁, hb₂⟩ := hb
  have := ha₁.innerFibration
  have := hb₂.innerFibration
  refine ⟨by rw [Category.assoc, hb₀, ha₀], b' ≫ a', by rw [Category.assoc, ha', hb'], ?_, ?_⟩
  · refine LanglandsSpectral.areNaturallyEquivalentOver_trans ha₁ ?_
    simpa only [Category.assoc, Category.id_comp] using
      CatTransfer.areNaturallyEquivalentOver_comp_left a
        (CatTransfer.areNaturallyEquivalentOver_comp_right (r := p) a' ha' hb₁)
  · refine LanglandsSpectral.areNaturallyEquivalentOver_trans ?_ hb₂
    simpa only [Category.assoc, Category.id_comp] using
      CatTransfer.areNaturallyEquivalentOver_comp_left b'
        (CatTransfer.areNaturallyEquivalentOver_comp_right (r := r) b hb₀ ha₂)

/-- An equivalence over the base stays one after isomorphisms over the base. -/
theorem isEquivalenceOver_of_iso [InnerFibration p'] [InnerFibration g']
    (h : IsEquivalenceOver p g a) (i : X' ≅ X) (j : Y' ≅ Y) (hi : i.hom ≫ p = p')
    (hj : j.hom ≫ g = g') : IsEquivalenceOver p' g' (i.hom ≫ a ≫ j.inv) := by
  have hi' : i.inv ≫ p' = p := by rw [← hi, i.inv_hom_id_assoc]
  have hj' : j.inv ≫ g' = g := by rw [← hj, j.inv_hom_id_assoc]
  obtain ⟨he, d, hd, h₁, h₂⟩ := h
  refine ⟨by simp only [Category.assoc, hj', he, hi], j.hom ≫ d ≫ i.inv,
    by simp only [Category.assoc, hi', hd, hj], ?_, ?_⟩
  · simpa using CatTransfer.areNaturallyEquivalentOver_comp_left i.hom
      (CatTransfer.areNaturallyEquivalentOver_comp_right (r := p') i.inv hi' h₁)
  · simpa using CatTransfer.areNaturallyEquivalentOver_comp_left j.hom
      (CatTransfer.areNaturallyEquivalentOver_comp_right (r := g') j.inv hj' h₂)

end Over

variable {V W M : SSet.{u}} {q : V ⟶ NFin.{u}} {qW : W ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit}
  {r : M ⟶ V} {f f' : W ⟶ V}

/-- **Equivalent symmetric monoidal functors restrict a module to equivalent modules.** -/
theorem exists_isEquivalenceOver_restrictAlong (h : IsCommutativeModule q s r)
    (hW : IsSymmetricMonoidal qW) (hf : IsSymMonFunctor qW q f) (hf' : IsSymMonFunctor qW q f')
    (hff : AreNaturallyEquivalent f f') :
    ∃ e : pullback r f ⟶ pullback r f',
      IsEquivalenceOver (lift (pullback.fst r f ≫ s) (pullback.snd r f))
        (lift (pullback.fst r f' ≫ s) (pullback.snd r f')) e := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have := h.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory V := quasicategory_of_innerFibration q
  have := (IsCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback qW
    (NMarked.collapse : NMarked.{u} Unit ⟶ NFin.{u})) hW.isCoCartesianFibration).1
  have : Quasicategory (algebraOverMarked qW Unit) :=
    quasicategory_of_innerFibration (pullback.snd _ _)
  obtain ⟨v, v₀, v₁, hv⟩ := hff
  have hvq : v ≫ q = fst W Δ[1] ≫ qW := hW.transformation_eq
    (by rw [← Category.assoc, v₀, hf.1]) (by rw [← Category.assoc, v₁, hf'.1]) (hv.image q)
  -- the transformation over the marked sets
  let v' : (algebraOverMarked qW Unit : SSet.{u}) ⊗ Δ[1] ⟶ algebraOverMarked q Unit :=
    pullback.lift (pullback.fst _ _ ▷ Δ[1] ≫ v) (fst _ _ ≫ pullback.snd _ _) (by
      rw [Category.assoc, hvq, whiskerRight_fst_assoc, pullback.condition, Category.assoc])
  have v'₀ : ι₀ ≫ v' = mapOverMarked hf.1 := by
    refine pullback.hom_ext ?_ ?_
    · simp only [v', Category.assoc, pullback.lift_fst]
      rw [ι₀_comp_assoc, v₀]
    · simp only [v', Category.assoc, pullback.lift_snd, Category.comp_id]
      rw [ι₀_fst_assoc]
  have v'₁ : ι₁ ≫ v' = mapOverMarked hf'.1 := by
    refine pullback.hom_ext ?_ ?_
    · simp only [v', Category.assoc, pullback.lift_fst]
      rw [ι₁_comp_assoc, v₁]
    · simp only [v', Category.assoc, pullback.lift_snd, Category.comp_id]
      rw [ι₁_fst_assoc]
  have hv' : IsInvertibleTransformation v' := fun k => by
    refine isInvertibleEdge_of_isPullback (IsPullback.of_hasPullback q NMarked.collapse) _
      (isInvertibleEdge_of_edge_eq ?_ (hv ((pullback.fst qW NMarked.collapse).app _ k)))
      (s := (pullback.snd qW NMarked.collapse).app _ k) ?_
    · refine Eq.trans ?_ (SSet.yonedaEquiv_comp _ _)
      rw [Category.assoc, pullback.lift_fst, ← Category.assoc, lift_whiskerRight, const_comp]
      rfl
    · change (pullback.snd q NMarked.collapse).app _ (yonedaEquiv _) = _
      rw [← SSet.yonedaEquiv_comp, Category.assoc, pullback.lift_snd]
      exact component_fst_comp _ k
  obtain ⟨e, he, -⟩ :=
    LanglandsTheory.exists_isEquivalenceOver_pullback h.isIsofibration v' v'₀ v'₁ hv'
  have sq := isPullback_restrictAlong h hf.1
  have sq' := isPullback_restrictAlong h hf'.1
  have hm := isCommutativeModule_restrictAlong h hW hf
  have hm' := isCommutativeModule_restrictAlong h hW hf'
  have := hm.isIsofibration.2.2.1
  have := hm'.isIsofibration.2.2.1
  have he' := isEquivalenceOver_of_iso he sq.isoPullback sq'.isoPullback
    sq.isoPullback_hom_snd sq'.isoPullback_hom_snd
  let b : (algebraOverMarked qW Unit : SSet.{u}) ⟶ NMarked.{u} Unit ⊗ W :=
    lift (pullback.snd _ _) (pullback.fst _ _)
  have hb : pullback.lift (pullback.snd r f) (pullback.fst r f ≫ s) hm.comp_eq ≫ b =
      lift (pullback.fst r f ≫ s) (pullback.snd r f) := by
    rw [comp_lift, pullback.lift_snd, pullback.lift_fst]
  have hb' : pullback.lift (pullback.snd r f') (pullback.fst r f' ≫ s) hm'.comp_eq ≫ b =
      lift (pullback.fst r f' ≫ s) (pullback.snd r f') := by
    rw [comp_lift, pullback.lift_snd, pullback.lift_fst]
  have h₁ := hm.innerFibration_lift
  have h₂ := hm'.innerFibration_lift
  rw [← hb] at h₁
  rw [← hb'] at h₂
  have := he'.comp_base (b := b)
  rw [hb, hb'] at this
  exact ⟨_, this⟩

/-- **Equivalent symmetric monoidal functors make their target equivalent modules.** -/
theorem exists_isEquivalenceOver_functorModule (hW : IsSymmetricMonoidal qW)
    (hq : IsSymmetricMonoidal q) (hf : IsSymMonFunctor qW q f) (hf' : IsSymMonFunctor qW q f')
    (h : AreNaturallyEquivalent f f') :
    ∃ e : functorModule q f ⟶ functorModule q f',
      IsEquivalenceOver (lift (functorModule.toBase q f) (functorModule.toAlgebra q f))
        (lift (functorModule.toBase q f') (functorModule.toAlgebra q f')) e :=
  exists_isEquivalenceOver_restrictAlong (isCommutativeModule_selfModule hq) hW hf hf' h

/-- The module that the identity makes of a symmetric monoidal infinity-category is that of its
tensor product. -/
theorem exists_isEquivalenceOver_selfModule (hq : IsSymmetricMonoidal q) :
    ∃ e : selfModule q ⟶ functorModule q (𝟙 V),
      IsEquivalenceOver (lift (selfModule.toBase q) (selfModule.toAlgebra q))
        (lift (functorModule.toBase q (𝟙 V)) (functorModule.toAlgebra q (𝟙 V))) e := by
  have h₁ := (isCommutativeModule_selfModule hq).innerFibration_lift
  have h₂ : InnerFibration (lift (functorModule.toBase q (𝟙 V))
      (functorModule.toAlgebra q (𝟙 V))) :=
    (isCommutativeModule_restrictAlong (isCommutativeModule_selfModule hq) hq
      ⟨Category.id_comp _, fun _ he => he⟩).innerFibration_lift
  let i : functorModule q (𝟙 V) ≅ selfModule q :=
    asIso (pullback.fst (selfModule.toAlgebra q) (𝟙 V))
  have hi : i.hom ≫ lift (selfModule.toBase q) (selfModule.toAlgebra q) =
      lift (functorModule.toBase q (𝟙 V)) (functorModule.toAlgebra q (𝟙 V)) := by
    rw [comp_lift]
    exact congrArg (lift _) (pullback.condition.trans (Category.comp_id _))
  exact ⟨_, isEquivalenceOver_of_iso (CatTransfer.isEquivalenceOver_refl
    (lift (selfModule.toBase q) (selfModule.toAlgebra q))) (Iso.refl _) i (Category.id_comp _) hi⟩

end FurtherNotions
