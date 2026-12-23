/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Block.KoszulUniversal
import Canon.OblomkovRozansky.KnorrerSlice

/-!
# Products with the fibre of the slice

A cochain on a product with the space `𝔫` of strictly upper triangular matrices is a cochain on the
first factor whose values are regular maps from `𝔫`.  So the extension of operators from a subspace,
and the exactness of a Koszul complex, pass to the products with `𝔫`.

## Main definitions and results

* `FurtherTheory.IsFibreProduct`: a space is the product of another one and `𝔫`.
* `FurtherTheory.ExtendsOperators.fibreProduct`, `FurtherTheory.IsKoszulExact.fibreProduct`.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky
open FurtherTheory.EquivariantSplitting

namespace FurtherTheory

section Restriction

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {Z S : BorelSpace G R₀ n ℓ}

/-- An operator restricts to another one if it does so on the constants. -/
theorem pullC_eq_of_constC {W Y : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup Y] [Module ℂ Y]
    {p : ℤ} {ρ : Representation ℂ (EquivGroup G n ℓ) W} {σ : W →ₗ[ℂ] W}
    {ρ' : Representation ℂ (EquivGroup G n ℓ) Y} {σ' : Y →ₗ[ℂ] Y} (k : Morphism Z S)
    {B : S.cochains W →ₗ[ℂ] S.cochains Y} {A : Z.cochains W →ₗ[ℂ] Z.cochains Y}
    (hB : IsFormMap ⊤ p ρ σ ρ' σ' B) (hA : IsFormMap ⊤ p ρ σ ρ' σ' A)
    (h : ∀ w, pullC k (B (constC w)) = A (constC w)) (m : S.cochains W) :
    pullC k (B m) = A (pullC k m) := by
  induction m using EquivariantSplitting.cochains_induction with
  | const w => rw [h, pullC_constC]
  | add m m' hm hm' => rw [map_add, map_add, map_add, map_add, hm, hm']
  | mul g m hm =>
    have e {V : Type} [AddCommGroup V] [Module ℂ V] (m : S.cochains V) :
        pullC k (mulC g m) = mulC ⟨_, k.regular _ g.2⟩ (pullC k m) := rfl
    rw [hB.map_mul, e, hm, e, hA.map_mul]
  | ext a m hm =>
    have e {V : Type} [AddCommGroup V] [Module ℂ V] (m : S.cochains V) :
        pullC k (extC a m) = extC a (pullC k m) :=
      Subtype.ext (funext fun T => funext fun z => by
        show Forms.ext a m.1 T (k.toFun z) = Forms.ext a (fun T z => m.1 T (k.toFun z)) T z
        rw [Forms.ext_apply, Forms.ext_apply])
    rw [hB.map_ext, map_smul, e, hm, e, hA.map_ext]

end Restriction

variable {n : ℕ} {S₀ S Z₀ Z : BorelSpace Unit unitFunctions n 2}

/-- The space `S` is the product of `S₀` and `𝔫`. -/
structure IsFibreProduct (S₀ S : BorelSpace Unit unitFunctions n 2)
    (mk : S₀.Point → (sliceFibre n).Point → S.Point) (base : S.Point → S₀.Point)
    (fibre : S.Point → (sliceFibre n).Point) : Prop where
  mk_base : ∀ z, mk (base z) (fibre z) = z
  base_mk : ∀ r A, base (mk r A) = r
  fibre_mk : ∀ r A, fibre (mk r A) = A
  mk_smul : ∀ (h : EquivGroup Unit n 2) r A, mk (h • r) (h • A) = h • mk r A
  mk_mem : ∀ a ∈ S.ring, (fun p : S₀.Point × (sliceFibre n).Point => a (mk p.1 p.2)) ∈
    prodRing S₀.ring (sliceFibre n).ring
  base_mem : ∀ a ∈ S₀.ring, (fun z => a (base z)) ∈ S.ring
  fibre_mem : ∀ a ∈ (sliceFibre n).ring, (fun z => a (fibre z)) ∈ S.ring

variable {mk : S₀.Point → (sliceFibre n).Point → S.Point} {base : S.Point → S₀.Point}
  {fibre : S.Point → (sliceFibre n).Point} {mk' : Z₀.Point → (sliceFibre n).Point → Z.Point}
  {base' : Z.Point → Z₀.Point} {fibre' : Z.Point → (sliceFibre n).Point}

namespace IsFibreProduct

variable {W Y : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup Y] [Module ℂ Y]
  (hS : IsFibreProduct S₀ S mk base fibre)

/-- A cochain on a product, as a cochain on the first factor. -/
def curry : S.cochains Y →ₗ[ℂ] S₀.cochains (fibreMaps n Y) where
  toFun m := ⟨fun T r => ⟨fun A => m.1 T (mk r A), section_vec_mem_regularMaps
      (f := fun q : S₀.Point × (sliceFibre n).Point => m.1 T (mk q.1 q.2))
      (comp_mem_regularMaps _ hS.mk_mem (m.2 T)) r⟩, fun T => codRestrict_mem_regularMaps
    (curry_vec_mem_regularMaps (f := fun q : S₀.Point × (sliceFibre n).Point => m.1 T (mk q.1 q.2))
      (comp_mem_regularMaps _ hS.mk_mem (m.2 T))) _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A cochain on the first factor whose values are regular maps from the second, as a cochain on the
product. -/
def uncurry : S₀.cochains (fibreMaps n Y) →ₗ[ℂ] S.cochains Y where
  toFun m := ⟨fun T z => (m.1 T (base z)).1 (fibre z), fun T => regularMaps_induction
    (P := fun f => (fun z => (f (base z)).1 (fibre z)) ∈ regularMaps S.ring Y) (m.2 T)
    (fun a ha v => smul_mem_regularMaps (hS.base_mem a ha)
      (comp_mem_regularMaps fibre hS.fibre_mem v.2)) fun _ _ hf hg => add_mem hf hg⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem uncurry_curry (m : S.cochains Y) : hS.uncurry (hS.curry m) = m :=
  Subtype.ext (funext fun T => funext fun z => congrArg (m.1 T) (hS.mk_base z))

variable {p : ℤ} {ρ : Representation ℂ (EquivGroup Unit n 2) W} {σ : W →ₗ[ℂ] W}
  {ρ' : Representation ℂ (EquivGroup Unit n 2) Y} {σ' : Y →ₗ[ℂ] Y}

theorem isValueMap_curry {φ : W →ₗ[ℂ] S.cochains Y} (hφ : IsValueMap p ρ σ ρ' σ' φ) :
    IsValueMap p ρ σ (regularMapsRep (sliceFibre n) ρ') (fibreMap σ') (hS.curry ∘ₗ φ) where
  map_sign w := Subtype.ext (funext fun T => funext fun r => Subtype.ext (funext fun A => by
    show (φ (σ w)).1 T (mk r A) = _
    rw [hφ.map_sign]
    rfl))
  map_weight s w := Subtype.ext (funext fun T => funext fun r => Subtype.ext (funext fun A => by
    show (φ (ρ (strongIncl Unit n 2 s) w)).1 T (mk r A) = _
    rw [hφ.map_weight, Submodule.coe_smul, Pi.smul_apply, Pi.smul_apply, coe_weightC,
      ← hS.mk_smul]
    rfl))

theorem isValueMap_uncurry {φ : W →ₗ[ℂ] S₀.cochains (fibreMaps n Y)}
    (hφ : IsValueMap p ρ σ (regularMapsRep (sliceFibre n) ρ') (fibreMap σ') φ) :
    IsValueMap p ρ σ ρ' σ' (hS.uncurry ∘ₗ φ) where
  map_sign w := Subtype.ext (funext fun T => funext fun z => by
    show ((φ (σ w)).1 T (base z)).1 (fibre z) = _
    rw [hφ.map_sign]
    rfl)
  map_weight s w := Subtype.ext (funext fun T => funext fun z => by
    have hb (h : EquivGroup Unit n 2) :
        base (h • z) = h • base z ∧ fibre (h • z) = h • fibre z := by
      rw [← hS.mk_base z, ← hS.mk_smul, hS.base_mk, hS.fibre_mk, hS.base_mk, hS.fibre_mk]
      exact ⟨rfl, rfl⟩
    show ((φ (ρ (strongIncl Unit n 2 s) w)).1 T (base z)).1 (fibre z) = _
    rw [hφ.map_weight]
    show _ = (s.2.2.2 : ℂ) ^ p • ((∏ a ∈ T, (rootWeight Unit a s : ℂ)) • ρ' (strongIncl Unit n 2 s)
      (((φ w).1 T (base ((strongIncl Unit n 2 s)⁻¹ • z))).1
        (fibre ((strongIncl Unit n 2 s)⁻¹ • z))))
    rw [(hb _).1, (hb _).2]
    rfl)

theorem curry_sum_mulC {ι : Type*} [Fintype ι] (g : ι → S₀.ring) (m : ι → S.cochains Y) :
    hS.curry (∑ a, mulC ⟨_, hS.base_mem _ (g a).2⟩ (m a)) = ∑ a, mulC (g a) (hS.curry (m a)) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => Subtype.ext (funext fun T => funext fun r =>
    Subtype.ext (funext fun A => ?_))
  show (g a).1 (base (mk r A)) • (m a).1 T (mk r A) = _
  rw [hS.base_mk]
  rfl

theorem uncurry_sum_mulC {ι : Type*} [Fintype ι] (g : ι → S₀.ring)
    (m : ι → S₀.cochains (fibreMaps n Y)) :
    hS.uncurry (∑ a, mulC (g a) (m a)) =
      ∑ a, mulC ⟨_, hS.base_mem _ (g a).2⟩ (hS.uncurry (m a)) := by
  rw [map_sum]
  rfl

omit hS in
theorem isParityRep_fibreMaps (h : IsParityRep unitFunctions ρ' σ') :
    IsParityRep unitFunctions (regularMapsRep (sliceFibre n) ρ') (fibreMap σ') where
  rational := isRationalRep_regularMapsRep _ h.rational
  sign_sign _ := Subtype.ext (funext fun _ => h.sign_sign _)
  sign_rep _ _ := Subtype.ext (funext fun _ => h.sign_rep _ _)

end IsFibreProduct

/-- If operators extend from a subspace, then also from its product with `𝔫`. -/
theorem ExtendsOperators.fibreProduct {k₀ : Morphism Z₀ S₀} {k : Morphism Z S}
    (h : ExtendsOperators k₀) (hS : IsFibreProduct S₀ S mk base fibre)
    (hZ : IsFibreProduct Z₀ Z mk' base' fibre')
    (hk : ∀ r A, k.toFun (mk' r A) = mk (k₀.toFun r) A) : ExtendsOperators k := by
  intro W Y _ _ _ _ ρ σ ρ' σ' hρ hρ' p A hA
  have hY := IsFibreProduct.isParityRep_fibreMaps hρ'
  obtain ⟨A₀, hA₀, eA₀⟩ :=
    (hZ.isValueMap_curry (isValueMap_constC hA)).exists_formMap hρ hY
  obtain ⟨B₀, hB₀, eB₀⟩ := h hρ hY hA₀
  obtain ⟨B, hB, eB⟩ :=
    (hS.isValueMap_uncurry (isValueMap_constC hB₀)).exists_formMap hρ hρ'
  refine ⟨B, hB, pullC_eq_of_constC k hB hA fun w => ?_⟩
  rw [eB]
  refine Subtype.ext (funext fun T => funext fun z => ?_)
  have e := congrFun₂ (congrArg Subtype.val (eB₀ (constC w))) T (base' z)
  rw [pullC_constC, eA₀] at e
  show ((B₀ (constC w)).1 T (base (k.toFun z))).1 (fibre (k.toFun z)) = _
  rw [← hZ.mk_base z, hk, hS.base_mk, hS.fibre_mk]
  exact congrFun (congrArg Subtype.val e) (fibre' z)

/-- If the complex of some functions is exact, then also that of their pullbacks to the product with
`𝔫`. -/
theorem IsKoszulExact.fibreProduct {k₀ : Z₀.Point → S₀.Point} {k : Z.Point → S.Point} {ι : Type}
    [Fintype ι] {g : ι → S₀.ring} {χ : ι → StrongGroup Unit n 2 → ℂˣ} (h : IsKoszulExact k₀ g χ)
    (hS : IsFibreProduct S₀ S mk base fibre)
    (hk : ∀ r A, ∃ z, k z = mk (k₀ r) A) :
    IsKoszulExact k (fun a => ⟨_, hS.base_mem _ (g a).2⟩) χ := by
  intro W Y _ _ _ _ ρ σ ρ' σ' hρ hρ' θ d hθ p φ hφ h₀ hv
  obtain ⟨ψ, hψ, eψ⟩ := h hρ (IsFibreProduct.isParityRep_fibreMaps hρ') hθ
    (hS.isValueMap_curry hφ)
    (fun w => (hS.curry_sum_mulC g fun a => φ (θ a w)).symm.trans (by rw [h₀, map_zero]))
    fun w hw T r => Subtype.ext (funext fun A => by
      obtain ⟨z, hz⟩ := hk r A
      exact (congrArg ((φ w).1 T) hz).symm.trans (hv w hw T z))
  refine ⟨hS.uncurry ∘ₗ ψ, hS.isValueMap_uncurry hψ, fun w => ?_⟩
  exact (hS.uncurry_sum_mulC g fun a => ψ (θ a w)).symm.trans
    ((congrArg hS.uncurry (eψ w)).trans (hS.uncurry_curry (φ w)))

end FurtherTheory
