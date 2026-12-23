/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.DressPart
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Matched

/-!
# Isomorphic dresses of ribbon graphs

The colours of the strands and coupons of a ribbon graph may be replaced by isomorphic ones, and the
graph by one with the same incidence.  This does not change the weight.

## Main definitions

* `FurtherTheory.GraphHQFT.Dress.Iso`: isomorphisms of dresses.

## Main results

* `FurtherTheory.GraphHQFT.Dress.Iso.openWeight_eq`
* `FurtherTheory.GraphHQFT.Dress.Iso.weight_eq`
-/

open CategoryTheory MonoidalCategory TensorCat HQFT.StateSum Function
open FieldTheoryResults.DeltaSurface (sideMiddlePoint)

universe w w' v v'' u u'

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {V W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph V} {Γ' : RibbonGraph W} {C : Type u}
  [Category.{v} C] [MonoidalCategory C] {D : Type u'} [Category.{v''} D] [MonoidalCategory D]
  [RightRigidCategory D] [PivotalCategoryB D] {F : D ⥤ C} {ι : Type} {tip : ι → Fin Γ.arcs × Bool}
  {tip' : ι → Fin Γ'.arcs × Bool}

/-- **An isomorphism of dresses** of two ribbon graphs with the same incidence. -/
structure Dress.Iso (d : Dress F Γ tip) (d' : Dress F Γ' tip') where
  /-- The image of an arc. -/
  arc : Fin Γ.arcs ≃ Fin Γ'.arcs
  /-- The image of a coupon. -/
  coupon : Fin Γ.coupons ≃ Fin Γ'.coupons
  legs_eq : ∀ c top, Γ'.legs (coupon c) top = (Γ.legs c top).map (Prod.map arc id)
  /-- The isomorphisms of the colours. -/
  toPart : d.Part d' legs_eq .inr
  near_eq : ∀ a, ∃ e, toPart.near (.inr a) = eqToIso e

namespace Dress.Iso

variable {d : Dress F Γ tip} {d' : Dress F Γ' tip'} (I : d.Iso d')

/-- The image of an end of an arc. -/
abbrev leg : Γ.Leg ⊕ ι → Γ'.Leg ⊕ ι :=
  RibbonGraph.mapPlace I.legs_eq .inr

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C]
  [F.Monoidal] (out : ι → Bool) (b : ι → ℕ) {ob : Γ'.Leg ⊕ ι → Bool → Bool → Fin 3 → C}
  (hm : IsMatched fun l => ob (.inl l))

theorem value_eq (y' : ∀ h, d'.Strand ob h) : d'.value (k := k) out b hm y' =
    d.value (ob := fun h => ob (I.leg h)) out b hm.comp_mapLeg
      fun h => y' (I.leg h) ≫ I.toPart.nearHom h ▷ _ := by
  refine congrArg₂ (· * ·) (Fintype.prod_equiv I.coupon _ _ fun c => ?_).symm
    (finprod_congr fun a => ?_)
  · exact (I.toPart.couponWeight_eq hm hm.comp_mapLeg y' c).symm
  · exact endTrace_eq (I.near_eq a) (congrArg Prod.snd (I.toPart.endOf_eq (.inr a))) _
      (y' (.inr a)) _ _

variable {G : Type w'} [Group G] {γ : Grading G C} (hγ : γ.IsGFusion k) (ρ : Γ'.Flank → Bool)
  {L R : Fin Γ.arcs → C} (hj : IsJoined tip (fun a => ρ (Prod.map I.arc id a.1, a.2))
    (fun h => ob (I.leg h)) L R) (ht : Bijective (endOf tip)) (s : Γ'.Leg ⊕ ι → Bool → Bool → ℕ)

include hγ hj ht hm in
/-- **Isomorphic dresses have the same weight.** -/
theorem openWeight_eq [Finite ι] : d'.openWeight (k := k) ρ out b ob s =
    d.openWeight (fun a => ρ (Prod.map I.arc id a.1, a.2)) out b (fun h => ob (I.leg h))
      fun h => s (I.leg h) := by
  rw [d'.openWeight_eq ρ out b s hm hγ, d.openWeight_eq _ out b _ hm.comp_mapLeg hγ,
    d.sum_mid_iso out b _ hm.comp_mapLeg hγ hj ht fun r => I.toPart.mid r (I.arc r) rfl]
  refine (finsum_comp_equiv (I.arc.arrowCongr (Equiv.refl ℕ))).symm.trans
    (finsum_congr fun m => (I.value_eq out b hm _).trans ?_)
  refine congrArg _ (funext fun h => (I.toPart.strandVec_comp ρ s _ h).trans ?_)
  simp

end Dress.Iso

/-- **Isomorphic dresses have the same weight** for labels and states of the sheets that
correspond. -/
theorem Dress.Iso.weight_eq {k : Type w} [Field k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
    [IsAdditiveSpherical k C] [F.Monoidal] [Finite ι] {d : Dress F Γ tip} {d' : Dress F Γ' tip'}
    (I : d.Iso d') (ht : Bijective (endOf tip)) {G : Type w'} [Group G] {γ : Grading G C}
    (hγ : γ.IsGFusion k) (R : Reps k γ) (out : ι → Bool) (b : ι → ℕ) {A : Γ.StripMap}
    {A' : Γ'.StripMap} {ρ : Γ.Flank → Bool} {ρ' : Γ'.Flank → Bool}
    (hρ : ∀ a, ρ a = ρ' (Prod.map (Prod.map I.arc id) id a)) {χ χ' s s'}
    (hχ : ∀ c m, χ (A.face ρ c (sideMiddlePoint m)) = χ' (A'.face ρ'
      (Prod.map (Prod.map (Prod.map I.arc id) id) id c) (sideMiddlePoint m)))
    (hs : ∀ c, s (A.face ρ c stdSimplex.barycenter) = s' (A'.face ρ'
      (Prod.map (Prod.map (Prod.map I.arc id) id) id c) stdSimplex.barycenter)) :
    d.weight (k := k) ρ out b R (A.face ρ) χ s = d'.weight ρ' out b R (A'.face ρ') χ' s' := by
  have hρ : (fun a => ρ' (Prod.map I.arc id a.1, a.2)) = ρ := (funext hρ).symm
  have hob : (fun h near o i => R.obj (χ' (A'.face ρ' ((endOf tip' (I.leg h), !o), near)
      (sideMiddlePoint i)))) = fun h near o i => R.obj (χ (A.face ρ ((endOf tip h, !o), near)
        (sideMiddlePoint i))) := by
    funext h near o i
    rw [hχ]
    exact congrArg (fun e => R.obj (χ' (A'.face ρ' ((e, !o), near) (sideMiddlePoint i))))
      (I.toPart.endOf_eq h)
  have hst : (fun h near o => s' (A'.face ρ' ((endOf tip' (I.leg h), !o), near)
      stdSimplex.barycenter)) = fun h near o => s (A.face ρ ((endOf tip h, !o), near)
        stdSimplex.barycenter) := by
    funext h near o
    rw [hs]
    exact congrArg (fun e => s' (A'.face ρ' ((e, !o), near) stdSimplex.barycenter))
      (I.toPart.endOf_eq h)
  have h := I.openWeight_eq (k := k) out b (ob := fun h near o i => R.obj (χ' (A'.face ρ'
    ((endOf tip' h, !o), near) (sideMiddlePoint i)))) (isMatched R.obj χ' A' ρ') hγ ρ'
      (by rw [hob, hρ]; exact isJoined R.obj χ A ρ tip) ht
        fun h near o => s' (A'.face ρ' ((endOf tip' h, !o), near) stdSimplex.barycenter)
  rw [hob, hst, hρ] at h
  exact h.symm

end FurtherTheory.GraphHQFT

end
