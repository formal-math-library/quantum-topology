/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Block.KoszulPart
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Block.KoszulUniversal
import Canon.Lemmas.FurtherNotions.KnorrerPush.Agreement
import Canon.Lemmas.FurtherNotions.KnorrerPush.Tensor

/-!
# Functors with values of Koszul form

If the values of a functor are of Koszul form, their parts without generators are the pullbacks of
the values of another functor on the zeros of the coordinates, and it takes maps to lifts, then it
is the push-forward of this pullback.  Such functors have tensor products.

## Main definitions

* `FurtherNotions.KnorrerPush.HasKoszulPart`: the projection to the part without generators.
* `FurtherNotions.KnorrerPush.IsKoszulFamily`: functors with values of Koszul form.

## Main results

* `FurtherNotions.KnorrerPush.IsKoszulFamily.tensor`: the tensor product.
* `FurtherNotions.KnorrerPush.IsKoszulFamily.nonempty_iso`: the functor is a push-forward.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace
open EquivariantFactorization (IsConstantMap intertwines_pullback_tensor intertwines_tensorHom
  ofPotentialEqObj tensorDiff tensorHom tensorObj)
open FurtherTheory FurtherNotions.OblomkovRozansky
open scoped TensorProduct

namespace FurtherNotions.KnorrerPush

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S T Z : BorelSpace G R₀ n ℓ}

/-- A factorization `X` has Koszul form for the coordinates `c`, and `q` is the projection to its
part without generators, which on `Z` is the pullback of `E`. -/
structure HasKoszulPart (i : Morphism Z S) (p : Morphism Z T) {F : S.Point → ℂ} {F' : T.Point → ℂ}
    (X : MixedFactorization S F) (E : MixedFactorization T F') {ι : Type} [Fintype ι]
    (c : ι → S.Point → ℂ) (χ : ι → StrongGroup G n ℓ → ℂˣ) (q : X.carrier →ₗ[ℂ] E.carrier) :
    Prop where
  exists_isKoszulPart : ∃ e d j, IsKoszulPart X E.rep E.sign c χ e d q j
  map_rep : ∀ g v, q (X.rep g v) = E.rep g (q v)
  map_sign : ∀ v, q (X.sign v) = E.sign (q v)
  map_diff : ∀ U z v, q (X.diff U (i.toFun z) v) = E.diff U (p.toFun z) (q v)

/-- The values of the functor `A` have Koszul form for the coordinates `c`.  Their parts without
generators are on `Z` the pullbacks of the values of `E`, and the maps are lifts of the pullbacks of
those of `E`. -/
structure IsKoszulFamily (i : Morphism Z S) (p : Morphism Z T) {F : S.Point → ℂ} {F' : T.Point → ℂ}
    {C : Type*} [Category* C] (A : C ⥤ LargeHomotopyCategory (split := false) S F)
    (E : C ⥤ LargeHomotopyCategory (split := false) T F') {ι : Type} [Fintype ι]
    (c : ι → S.Point → ℂ) (χ : ι → StrongGroup G n ℓ → ℂˣ)
    (q : ∀ X, (A.obj X).as.carrier →ₗ[ℂ] (E.obj X).as.carrier) : Prop where
  hasKoszulPart : ∀ X, HasKoszulPart i p (A.obj X).as (E.obj X).as c χ (q X)
  exists_map_eq : ∀ {X Y} (f : X ⟶ Y), ∃ (φ : (A.obj X).as ⟶ (A.obj Y).as)
    (ψ : (E.obj X).as ⟶ (E.obj Y).as), (CategoryTheory.Quotient.functor _).map φ = A.map f ∧
      (CategoryTheory.Quotient.functor _).map ψ = E.map f ∧
        ∀ U z v, q Y (φ.field U (i.toFun z) v) = ψ.field U (p.toFun z) (q X v)

variable {i : Morphism Z S} {p : Morphism Z T} {F F₁ F₂ : S.Point → ℂ} {F' F₁' F₂' : T.Point → ℂ}
  {ι ι₁ ι₂ : Type} [Fintype ι] [Fintype ι₁] [Fintype ι₂] {c : ι → S.Point → ℂ}
  {c₁ : ι₁ → S.Point → ℂ} {c₂ : ι₂ → S.Point → ℂ} {χ : ι → StrongGroup G n ℓ → ℂˣ}
  {χ₁ : ι₁ → StrongGroup G n ℓ → ℂˣ} {χ₂ : ι₂ → StrongGroup G n ℓ → ℂˣ}

namespace HasKoszulPart

variable {X : MixedFactorization S F} {X₁ : MixedFactorization S F₁} {X₂ : MixedFactorization S F₂}
  {E : MixedFactorization T F'} {E₁ : MixedFactorization T F₁'} {E₂ : MixedFactorization T F₂'}
  {q : X.carrier →ₗ[ℂ] E.carrier} {q₁ : X₁.carrier →ₗ[ℂ] E₁.carrier}
  {q₂ : X₂.carrier →ₗ[ℂ] E₂.carrier}

/-- On `Z` the projection is a map of factorizations. -/
theorem isConstantMap (h : HasKoszulPart i p X E c χ q) :
    IsConstantMap (i.pullbackObj X) (p.pullbackObj E) q :=
  isConstantMap_of_diff (fun g v => by
    rw [pullbackObj_rep, pullbackObj_rep]
    exact h.map_rep g v) h.map_sign fun U z v => by
      have h₁ : (i.pullbackObj X).diff U z = X.diff U (i.toFun z) := comap_apply i X.diff U z
      have h₂ : (p.pullbackObj E).diff U z = E.diff U (p.toFun z) := comap_apply p E.diff U z
      rw [h₁, h₂]
      exact h.map_diff U z v

/-- The tensor product of two factorizations of Koszul form. -/
theorem tensor (h₁ : HasKoszulPart i p X₁ E₁ c₁ χ₁ q₁) (h₂ : HasKoszulPart i p X₂ E₂ c₂ χ₂ q₂) :
    HasKoszulPart i p (tensorObj X₁ X₂) (tensorObj E₁ E₂) (Sum.elim c₁ c₂) (Sum.elim χ₁ χ₂)
      (TensorProduct.map q₁ q₂) where
  exists_isKoszulPart := by
    obtain ⟨_, _, _, k₁⟩ := h₁.exists_isKoszulPart
    obtain ⟨_, _, _, k₂⟩ := h₂.exists_isKoszulPart
    exact ⟨_, _, _, k₁.tensor k₂⟩
  map_rep g := LinearMap.congr_fun (f := TensorProduct.map q₁ q₂ ∘ₗ X₁.rep.tprod X₂.rep g)
    (g := E₁.rep.tprod E₂.rep g ∘ₗ TensorProduct.map q₁ q₂) (TensorProduct.ext' fun v w =>
      congrArg₂ (· ⊗ₜ[ℂ] ·) (h₁.map_rep g v) (h₂.map_rep g w))
  map_sign := (h₁.isConstantMap.tensor h₂.isConstantMap).map_sign
  map_diff U z := by
    have hk (k : ℕ) (v) : q₁ ((X₁.sign ^ k) v) = (E₁.sign ^ k) (q₁ v) := by
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply,
          h₁.map_sign, ih]
    exact LinearMap.congr_fun (f := TensorProduct.map q₁ q₂ ∘ₗ tensorDiff X₁ X₂ U (i.toFun z))
      (g := tensorDiff E₁ E₂ U (p.toFun z) ∘ₗ TensorProduct.map q₁ q₂)
      (TensorProduct.ext' fun v w => by
        simp [tensorDiff, leftField, rightField, h₁.map_diff, h₂.map_diff, hk])

/-- The same factorization over an equal potential. -/
theorem ofPotentialEq (h : HasKoszulPart i p X E c χ q) (e : ∀ z, F z = F₁ z)
    (e' : ∀ z, F' z = F₁' z) :
    HasKoszulPart i p (ofPotentialEqObj e X) (ofPotentialEqObj e' E) c χ q where
  exists_isKoszulPart := by
    obtain ⟨_, _, _, k⟩ := h.exists_isKoszulPart
    exact ⟨_, _, _, { k with }⟩
  map_rep := h.map_rep
  map_sign := h.map_sign
  map_diff := h.map_diff

end HasKoszulPart

/-- Maps that correspond at the points of `Z` have intertwined pullbacks. -/
theorem intertwines_pullbackMap_iff {X X' : MixedFactorization S F} {E E' : MixedFactorization T F'}
    {q : X.carrier →ₗ[ℂ] E.carrier} {q' : X'.carrier →ₗ[ℂ] E'.carrier} {φ : X ⟶ X'} {ψ : E ⟶ E'} :
    Z.Intertwines q q' (i.pullbackMap φ).field (p.pullbackMap ψ).field ↔
      ∀ U z v, q' (φ.field U (i.toFun z) v) = ψ.field U (p.toFun z) (q v) :=
  forall_congr' fun U => forall_congr' fun z => by
    have h₁ : (i.pullbackMap φ).field U z = φ.field U (i.toFun z) := comap_apply i φ.field U z
    have h₂ : (p.pullbackMap ψ).field U z = ψ.field U (p.toFun z) := comap_apply p ψ.field U z
    rw [h₁, h₂]

/-- The tensor products of maps that correspond at the points of `Z`. -/
theorem map_tensorHom_field {X₁ X₁' : MixedFactorization S F₁} {X₂ X₂' : MixedFactorization S F₂}
    {E₁ E₁' : MixedFactorization T F₁'} {E₂ E₂' : MixedFactorization T F₂'}
    {q₁ : X₁.carrier →ₗ[ℂ] E₁.carrier} {q₁' : X₁'.carrier →ₗ[ℂ] E₁'.carrier}
    {q₂ : X₂.carrier →ₗ[ℂ] E₂.carrier} {q₂' : X₂'.carrier →ₗ[ℂ] E₂'.carrier} {φ₁ : X₁ ⟶ X₁'}
    {φ₂ : X₂ ⟶ X₂'} {ψ₁ : E₁ ⟶ E₁'} {ψ₂ : E₂ ⟶ E₂'}
    (h : IsConstantMap (i.pullbackObj X₁') (p.pullbackObj E₁') q₁')
    (h₁ : ∀ U z v, q₁' (φ₁.field U (i.toFun z) v) = ψ₁.field U (p.toFun z) (q₁ v))
    (h₂ : ∀ U z v, q₂' (φ₂.field U (i.toFun z) v) = ψ₂.field U (p.toFun z) (q₂ v)) :
    ∀ U z v, TensorProduct.map q₁' q₂' ((tensorHom φ₁ φ₂).field U (i.toFun z) v) =
      (tensorHom ψ₁ ψ₂).field U (p.toFun z) (TensorProduct.map q₁ q₂ v) := by
  have k₁ : Z.Intertwines q₁ q₁' (i.pullbackMap φ₁).field (p.pullbackMap ψ₁).field :=
    intertwines_pullbackMap_iff.2 h₁
  have k₂ : Z.Intertwines q₂ q₂' (i.pullbackMap φ₂).field (p.pullbackMap ψ₂).field :=
    intertwines_pullbackMap_iff.2 h₂
  have k := intertwines_tensorHom h (f := i.pullbackMap φ₁) (a := p.pullbackMap ψ₁)
    (g := i.pullbackMap φ₂) (b := p.pullbackMap ψ₂) k₁ k₂
  have e := intertwines_pullback_tensor i φ₁ φ₂
  have e' := intertwines_pullback_tensor p ψ₁ ψ₂
  exact (intertwines_pullbackMap_iff (φ := tensorHom φ₁ φ₂) (ψ := tensorHom ψ₁ ψ₂)).1
    fun U z v => (congrArg (TensorProduct.map q₁' q₂') (e U z v)).trans
      ((k U z v).trans (e' U z (TensorProduct.map q₁ q₂ v)).symm)

namespace IsKoszulFamily

variable {C C₁ C₂ : Type*} [Category* C] [Category* C₁] [Category* C₂]
  {A : C ⥤ LargeHomotopyCategory (split := false) S F}
  {A₁ : C₁ ⥤ LargeHomotopyCategory (split := false) S F₁}
  {A₂ : C₂ ⥤ LargeHomotopyCategory (split := false) S F₂}
  {E : C ⥤ LargeHomotopyCategory (split := false) T F'}
  {E₁ : C₁ ⥤ LargeHomotopyCategory (split := false) T F₁'}
  {E₂ : C₂ ⥤ LargeHomotopyCategory (split := false) T F₂'}
  {q : ∀ X, (A.obj X).as.carrier →ₗ[ℂ] (E.obj X).as.carrier}
  {q₁ : ∀ X, (A₁.obj X).as.carrier →ₗ[ℂ] (E₁.obj X).as.carrier}
  {q₂ : ∀ X, (A₂.obj X).as.carrier →ₗ[ℂ] (E₂.obj X).as.carrier}

/-- **The tensor product** of two functors with values of Koszul form. -/
theorem tensor (h₁ : IsKoszulFamily i p A₁ E₁ c₁ χ₁ q₁) (h₂ : IsKoszulFamily i p A₂ E₂ c₂ χ₂ q₂) :
    IsKoszulFamily i p (A₁.prod A₂ ⋙ EquivariantHomotopyCategory.tensor S F₁ F₂)
      (E₁.prod E₂ ⋙ EquivariantHomotopyCategory.tensor T F₁' F₂') (Sum.elim c₁ c₂) (Sum.elim χ₁ χ₂)
      fun X => TensorProduct.map (q₁ X.1) (q₂ X.2) where
  hasKoszulPart X := (h₁.hasKoszulPart X.1).tensor (h₂.hasKoszulPart X.2)
  exists_map_eq {X Y} f := by
    obtain ⟨φ₁, ψ₁, e₁, e₁', k₁⟩ := h₁.exists_map_eq f.1
    obtain ⟨φ₂, ψ₂, e₂, e₂', k₂⟩ := h₂.exists_map_eq f.2
    exact ⟨tensorHom φ₁ φ₂, tensorHom ψ₁ ψ₂, congrArg₂ (fun u v =>
        (EquivariantHomotopyCategory.tensor S F₁ F₂).map (Prod.mkHom u v)) e₁ e₂,
      congrArg₂ (fun u v =>
        (EquivariantHomotopyCategory.tensor T F₁' F₂').map (Prod.mkHom u v)) e₁' e₂',
      map_tensorHom_field (h₁.hasKoszulPart Y.1).isConstantMap k₁ k₂⟩

/-- The same functor over an equal potential. -/
theorem ofPotentialEq (h : IsKoszulFamily i p A E c χ q) (e : ∀ z, F z = F₁ z)
    (e' : ∀ z, F' z = F₁' z) :
    IsKoszulFamily i p (A ⋙ EquivariantHomotopyCategory.ofPotentialEq e)
      (E ⋙ EquivariantHomotopyCategory.ofPotentialEq e') c χ q where
  hasKoszulPart X := (h.hasKoszulPart X).ofPotentialEq e e'
  exists_map_eq f := by
    obtain ⟨φ, ψ, e₁, e₂, k⟩ := h.exists_map_eq f
    exact ⟨(EquivariantFactorization.ofPotentialEq e).map φ,
      (EquivariantFactorization.ofPotentialEq e').map ψ,
      congrArg (EquivariantHomotopyCategory.ofPotentialEq e).map e₁,
      congrArg (EquivariantHomotopyCategory.ofPotentialEq e').map e₂, k⟩

end IsKoszulFamily

section Locus

variable {V : SubMulAction (EquivGroup G n ℓ) S.Point} [Fact (S.IsClosedLocus V)]
  {p : Morphism (S.restrictSpace V) T} (e : ∀ z, F' (p.toFun z) = F ((S.inclusion V).toFun z))
  {τ : ι → S.Point → ℂ → S.Point} (hτ : ∀ a, IsWeightedTranslation S (c a) (τ a) (χ a))
  (hc : ∀ a b, a ≠ b → ∀ z t, c a (τ b z t) = c a z) (hV : ∀ z, z ∈ V ↔ ∀ a, c a z = 0)
  (hF : F ∈ S.ring)

include hτ hc hV hF

/-- On the zeros of the coordinates the projection to the part without generators is universal. -/
theorem HasKoszulPart.isUniversalProjection {X : MixedFactorization S F}
    {E : MixedFactorization T F'} {q : X.carrier →ₗ[ℂ] E.carrier}
    (h : HasKoszulPart (S.inclusion V) p X E c χ q) :
    IsUniversalProjection (S.inclusion V) X (ofPotentialEqObj e (p.pullbackObj E)) q := by
  obtain ⟨_, _, _, k⟩ := h.exists_isKoszulPart
  have k' : IsKoszulPart X (ofPotentialEqObj e (p.pullbackObj E)).rep
    (ofPotentialEqObj e (p.pullbackObj E)).sign c χ _ _ q _ := (pullbackObj_rep (i := p) E).symm ▸ k
  exact (k'.isKoszulExtension (h.isConstantMap.comp
    (ConstantIso.ofPotentialEq _ e).symm.isConstant)).isUniversalProjection hτ hc hV hF

/-- **The functor is the push-forward of the pullback**, from the zeros of the coordinates. -/
theorem IsKoszulFamily.nonempty_iso {C : Type*} [Category* C]
    {A : C ⥤ LargeHomotopyCategory (split := false) S F}
    {E : C ⥤ LargeHomotopyCategory (split := false) T F'}
    {q : ∀ X, (A.obj X).as.carrier →ₗ[ℂ] (E.obj X).as.carrier}
    (h : IsKoszulFamily (S.inclusion V) p A E c χ q)
    {R : LargeHomotopyCategory (split := false) (S.restrictSpace V)
      (fun z => F ((S.inclusion V).toFun z)) ⥤ LargeHomotopyCategory (split := false) S F}
    (adj : (S.inclusion V).pullbackHomotopy ⊣ R) :
    Nonempty (A ≅ E ⋙ (p.pullbackHomotopy ⋙ EquivariantHomotopyCategory.ofPotentialEq e) ⋙ R) := by
  have H X := (h.hasKoszulPart X).isUniversalProjection e hτ hc hV hF
  refine ⟨NatIso.ofComponents (fun X => universalIso adj (c := projection (H X)) (H X).snd)
    fun {X Y} f => ?_⟩
  obtain ⟨φ, ψ, e₁, e₂, k⟩ := h.exists_map_eq f
  have k' := (H X).fst.hom_comp_eq (H Y).fst (f := (S.inclusion V).pullbackMap φ)
    (g := (EquivariantFactorization.ofPotentialEq e).map (p.pullbackMap ψ))
      (intertwines_pullbackMap_iff.2 k)
  refine (universalIso_naturality adj ?_).symm
  rw [← e₁]
  exact (congrArg (CategoryTheory.Quotient.functor _).map k'.symm).trans
    (congrArg (fun g => projection (H X) ≫ (p.pullbackHomotopy ⋙
      EquivariantHomotopyCategory.ofPotentialEq e).map g) e₂)

end Locus

end FurtherNotions.KnorrerPush
