/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Block.Value

/-!
# Universal inclusions in restrictions

A factorization `M` on a subspace is included in the restriction of its push-forward `K`, as the
part without generators.  Every map from `M` to a restriction comes from exactly one map from `K`,
up to homotopy.

## Main definitions

* `FurtherTheory.IsUniversalInclusion`: a linear map is such an inclusion.

## Main results

* `FurtherTheory.isUniversalInclusion_koszulInr`: the push-forward from the zeros of an equation.
* `FurtherTheory.IsUniversalInclusion.comp`: push-forwards in succession.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky
open FurtherTheory.EquivariantSplitting
open EquivariantFactorization (IsConstantMap)

namespace FurtherTheory

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {Z S U : BorelSpace G R₀ n ℓ}

/-- A linear map of the values is a map from `M` to the restriction of `K` along `i`, and every map
from `M` to a restriction comes from exactly one map from `K`, up to homotopy. -/
def IsUniversalInclusion (i : Morphism Z S) {F : S.Point → ℂ}
    (M : MixedFactorization Z fun z => F (i.toFun z)) (K : MixedFactorization S F)
    (j : M.carrier →ₗ[ℂ] K.carrier) : Prop :=
  ∃ h : IsConstantMap M (i.pullbackObj K) j, ∀ N : LargeHomotopyCategory (split := false) S F,
    Function.Bijective fun f : (CategoryTheory.Quotient.functor _).obj K ⟶ N =>
      (CategoryTheory.Quotient.functor _).map h.hom ≫ i.pullbackHomotopy.map f

/-- A map of factorizations that applies a linear map to the values has constant coefficients. -/
theorem isConstantMap_of_cochainMap {F : S.Point → ℂ} {X Y : MixedFactorization S F}
    {q : X.carrier →ₗ[ℂ] Y.carrier} {f : X ⟶ Y} (hf : ∀ m, cochainMap f m = valueC q m)
    (hr : ∀ h v, q (X.rep h v) = Y.rep h (q v)) (hs : ∀ v, q (X.sign v) = Y.sign (q v)) :
    ∃ h : IsConstantMap X Y q, h.hom = f := by
  have h : IsConstantMap X Y q := ⟨hr, hs, fun v T z => by
    have e := cochainMap_cochainTotal f (constC v)
    rw [hf, hf, Equation.valueC_constC] at e
    have e' := congrFun (congrFun (congrArg Subtype.val e) T) z
    exact e'⟩
  refine ⟨h, cochainMap_injective fun m => ?_⟩
  rw [hf]
  exact Subtype.ext (h.act_eq m.1)

/-- A map between twists with constant coefficients is a map without the twists. -/
theorem isConstantMap_of_twistShift {F : S.Point → ℂ} {X Y : MixedFactorization S F}
    {χ : EquivGroup G n ℓ →* ℂˣ} {hχ : (fun h => (χ h : ℂ)) ∈ equivGroupRing R₀ n ℓ} {p : ℕ}
    {L : X.carrier →ₗ[ℂ] Y.carrier}
    (h : IsConstantMap ((shiftParity p).obj ((characterTwist χ hχ).obj X))
      ((shiftParity p).obj ((characterTwist χ hχ).obj Y)) L) : IsConstantMap X Y L where
  map_rep g v := by
    have e : L ((χ g : ℂ) • X.rep g v) = (χ g : ℂ) • Y.rep g (L v) := h.map_rep g v
    rw [map_smul] at e
    exact smul_right_injective _ (χ g).ne_zero e
  map_sign v := by
    have e : L ((-1 : ℂ) ^ p • X.sign v) = (-1 : ℂ) ^ p • Y.sign (L v) := h.map_sign v
    rw [map_smul] at e
    exact smul_right_injective _ (pow_ne_zero p (neg_ne_zero.2 one_ne_zero)) e
  map_total v T z := by
    have e := h.map_total v T z
    exact (congrArg L (congrFun (congrFun (total_twistShift X _) T) z)).symm.trans
      (e.trans (congrFun (congrFun (total_twistShift Y _) T) z))

/-- The push-forward from the zeros of an equation has a universal inclusion. -/
theorem isUniversalInclusion_koszulInr (E : Equation Z S) {F : S.Point → ℂ}
    (N : MixedFactorization Z fun z => F (E.toFun z)) (hF : F ∈ S.ring)
    (hF' : ∀ (h : EquivGroup G n ℓ) z, F (h • z) = (h.2.2.2 : ℂ) ^ 2 * F z) :
    IsUniversalInclusion E.incl N
      (E.koszul ((shiftParity 1).obj ((characterTwist E.twist E.twist_mem).obj N)) hF hF')
      (E.koszulInr ((shiftParity 1).obj ((characterTwist E.twist E.twist_mem).obj N)) hF hF') := by
  let X := (shiftParity 1).obj ((characterTwist E.twist E.twist_mem).obj N)
  let e := twistEquivalence (fun z => F (E.toFun z)) E.twist_mem E.line.regular 1
  obtain ⟨h, hu⟩ := isConstantMap_of_cochainMap (f := E.unit hF hF' X)
    (q := E.koszulInr X hF hF') (fun m => by
      obtain ⟨m, rfl⟩ := E.res_surjective m
      exact (E.cochainMap_unit hF hF' X m).trans (E.res_valueC _ m))
    (fun g v => by
      refine Prod.ext (((congrArg ((E.twist g : ℂ) • ·) (map_zero (X.rep g))).trans
        (smul_zero _)).symm) ?_
      show X.rep g v = (E.twist g : ℂ) • (((E.twist g)⁻¹ : ℂˣ) : ℂ) • X.rep g v
      rw [smul_smul, Units.mul_inv, one_smul])
    fun v => by
      refine Prod.ext (((congrArg (((-1 : ℂ) ^ 1) • ·) (map_zero X.sign)).trans
        (smul_zero _)).symm) ?_
      show X.sign v = (-1 : ℂ) ^ 1 • -X.sign v
      rw [pow_one, neg_smul, one_smul, neg_neg]
  refine ⟨isConstantMap_of_twistShift h, fun N' => ?_⟩
  let q : MixedFactorization S F ⥤ _ :=
    CategoryTheory.Quotient.functor EquivariantFactorization.homotopic
  let q' : MixedFactorization Z (fun z => F (E.toFun z)) ⥤ _ :=
    CategoryTheory.Quotient.functor EquivariantFactorization.homotopic
  have key : Function.Bijective fun f : q.obj (E.koszul X hF hF') ⟶ N' => q'.map (E.unit hF hF' X) ≫
      (E.incl.pullbackHomotopy ⋙ characterTwistHomotopy E.twist E.twist_mem ⋙
        shiftParityHomotopy 1).map f := by
    refine ⟨fun f f' h => ?_, fun g => ?_⟩
    · obtain ⟨f, rfl⟩ := q.map_surjective f
      obtain ⟨f', rfl⟩ := q.map_surjective f'
      exact CategoryTheory.Quotient.sound _ (E.homotopic_of_unit_comp hF hF'
        ((CategoryTheory.Quotient.functor_map_eq_iff _ _ _).1 h))
    · obtain ⟨g, rfl⟩ := q'.map_surjective g
      obtain ⟨f, rfl⟩ := E.exists_unit_comp hF hF' g
      exact ⟨q.map f, rfl⟩
  have hf (f : q.obj (E.koszul X hF hF') ⟶ N') :
      e.functor.map (q'.map (isConstantMap_of_twistShift h).hom ≫ E.incl.pullbackHomotopy.map f) =
        q'.map (E.unit hF hF' X) ≫ (E.incl.pullbackHomotopy ⋙
          characterTwistHomotopy E.twist E.twist_mem ⋙ shiftParityHomotopy 1).map f :=
    (e.functor.map_comp _ _).trans (congrArg (fun u => q'.map u ≫ (E.incl.pullbackHomotopy ⋙
      characterTwistHomotopy E.twist E.twist_mem ⋙ shiftParityHomotopy 1).map f) hu)
  exact (Function.Bijective.of_comp_iff' (e.fullyFaithfulFunctor.map_bijective _ _) _).1
    ((congrArg Function.Bijective (funext hf)).mpr key)

/-- The value of a left adjoint is determined by a universal map. -/
theorem nonempty_leftAdjoint_obj_iso {C D : Type*} [Category* C] [Category* D] {L : C ⥤ D}
    {R : D ⥤ C} (adj : L ⊣ R) {P : C} {Y : D} (c : P ⟶ R.obj Y)
    (h : ∀ X, Function.Bijective fun f : Y ⟶ X => c ≫ R.map f) : Nonempty (L.obj P ≅ Y) := by
  have : IsIso ((adj.homEquiv P Y).symm c) := (isIso_iff_coyoneda_map_bijective _).2 fun X => by
    simp only [← adj.homEquiv_naturality_right_symm]
    exact (adj.homEquiv P X).symm.bijective.comp (h X)
  exact ⟨asIso ((adj.homEquiv P Y).symm c)⟩

/-- Universal maps to the values of two functors in succession compose. -/
theorem bijective_comp_map {C D E : Type*} [Category* C] [Category* D] [Category* E] {L : C ⥤ D}
    {L' : D ⥤ E} {L'' : C ⥤ E} (e : L ⋙ L' ≅ L'') {P : C} {Q : D} {Y : E} {c : Q ⟶ L.obj P}
    {d : Y ⟶ L'.obj Q} {c' : Y ⟶ L''.obj P} (h : d ≫ L'.map c ≫ e.hom.app P = c')
    (hc : ∀ X, Function.Bijective fun f : P ⟶ X => c ≫ L.map f)
    (hd : ∀ X, Function.Bijective fun f : Q ⟶ X => d ≫ L'.map f) (X : C) :
    Function.Bijective fun f : P ⟶ X => c' ≫ L''.map f := by
  have key (f : P ⟶ X) : c' ≫ L''.map f = (d ≫ L'.map (c ≫ L.map f)) ≫ e.hom.app X := by
    rw [← h, Functor.map_comp, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
      ← Functor.comp_map, e.hom.naturality f]
  simp only [key]
  exact (Iso.homToEquiv (e.app X)).bijective.comp ((hd _).comp (hc X))

/-- Universal inclusions along two maps in succession compose. -/
theorem IsUniversalInclusion.comp {i : Morphism Z S} {j : Morphism S U} {F : U.Point → ℂ}
    {M : MixedFactorization Z fun z => F (j.toFun (i.toFun z))}
    {K : MixedFactorization S fun s => F (j.toFun s)} {L : MixedFactorization U F}
    {q : M.carrier →ₗ[ℂ] K.carrier} {q' : K.carrier →ₗ[ℂ] L.carrier}
    (h : IsUniversalInclusion i M K q) (h' : IsUniversalInclusion j K L q') :
    IsUniversalInclusion (i.comp j) M L (q' ∘ₗ q) := by
  obtain ⟨h, hc⟩ := h
  obtain ⟨h', hc'⟩ := h'
  let e := ConstantIso.pullbackPullback L i j (i.comp j) (fun _ => rfl) fun _ => rfl
  have hk := h.comp (h'.pullback i)
  refine ⟨hk.comp e.isConstant, bijective_comp_map (pullbackHomotopyComp i j) ?_ hc' hc⟩
  exact congrArg (CategoryTheory.Quotient.functor _).map
    ((congrArg (h.hom ≫ ·) ((congrArg (· ≫ e.iso.hom) (h'.pullbackMap_eq i)).trans
      (IsConstantMap.hom_comp (h'.pullback i) e.isConstant))).trans
        ((IsConstantMap.hom_comp h _).trans (IsConstantMap.hom_congr _ _ fun _ => rfl)))

/-- If a subspace contains all points, a factorization on it is its own push-forward. -/
theorem isUniversalInclusion_whole {V : SubMulAction (EquivGroup G n ℓ) S.Point}
    [Fact (S.IsClosedLocus V)] (hV : ∀ z, z ∈ V) {F : S.Point → ℂ}
    (M : MixedFactorization (S.restrictSpace V) fun z => F z.1) :
    IsUniversalInclusion (S.inclusion V) M ((toWhole S hV).pullbackObj M) LinearMap.id := by
  let e : ConstantIso ((S.inclusion V).pullbackObj ((toWhole S hV).pullbackObj M)) M :=
    (ConstantIso.pullbackPullback M (S.inclusion V) (toWhole S hV)
      ((S.inclusion V).comp (toWhole S hV)) (fun _ => rfl) fun _ => rfl).trans
        (pullbackSelf _ (fun _ => rfl) M)
  refine ⟨e.symm.isConstant, fun N => ?_⟩
  have h := (wholeEquivalence S hV F).fullyFaithfulFunctor.map_bijective
    ((CategoryTheory.Quotient.functor _).obj ((toWhole S hV).pullbackObj M)) N
  exact (Iso.homFromEquiv ((CategoryTheory.Quotient.functor _).mapIso e.iso)).bijective.comp h

end FurtherTheory
