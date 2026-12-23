/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.FamilyLiftGeneric
import Canon.Lemmas.LanglandsSatake.Fibre.RootSplitFamily
import Canon.Lemmas.LanglandsSatake.Fibre.SwapKunneth
import Canon.Lemmas.LanglandsSatake.Fibre.SwapOddProjection
import Canon.Lemmas.LanglandsSatake.Fibre.SwapTranslationSlices

/-!
# The exchange of the Künneth equivalences at opposite points of the line

At opposite points `c`, `-c` the sums of the lattices of two levels in the two orders differ by
the translation by `c` and the exchange of the factors.  So some map of the direct images of the
products of two Satake modules along these sums exchanges their Künneth equivalences without
sign, the classes moved along the translation.

## Main results

* `LanglandsSatake.sumFibre_latticeTranslation`: the square of the sums.
* `LanglandsSatake.exists_swap_kunneth_of_eq`: the exchange, the factors given over the field.
* `LanglandsSatake.exists_swap_lattice_kunneth`: the exchange of the Künneth equivalences.
-/

noncomputable section

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison LanglandsStatement LanglandsStatement.MatrixRealisation
open scoped Polynomial TensorProduct
open Polynomial (X)

namespace LanglandsSatake

attribute [local instance] SheafOfModules.hasExt smooth_prod smooth_latticeAmbient

section Generic

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {X' Y' : Over (Spec (CommRingCat.of k))}
  {W : Over (Spec (CommRingCat.of k))} [Smooth X'.hom] [Smooth Y'.hom] [Smooth (X' ⨯ Y').hom]
  [Smooth (Y' ⨯ X').hom] [QuasiCompact (X' ⨯ Y').hom] [QuasiCompact (Y' ⨯ X').hom]
  [Smooth W.hom] [QuasiCompact W.hom]
  (X Y : SmoothVariety k) (hX : X.obj = X') (hY : Y.obj = Y')
  (σ : X' ⨯ Y' ⟶ W) [IsClosedImmersion σ.left] (σ' : Y' ⨯ X' ⟶ W) [IsClosedImmersion σ'.left]
  [PreservesFiniteLimits (pushforwardDModule σ)] [PreservesFiniteColimits (pushforwardDModule σ)]
  [PreservesFiniteLimits (pushforwardDModule σ')] [PreservesFiniteColimits (pushforwardDModule σ')]
  (g : W ⟶ W) [IsIso g.left] (hsq : σ ≫ g = (prod.braiding X' Y').hom ≫ σ')
  [PreservesFiniteLimits (modulePullback g)] [PreservesFiniteColimits (modulePullback g)]
  (v : structureModule W ⟶ (modulePullback g).obj (structureModule W))
  {A : SheafOfModules.{u} (differentialOperatorSheaf X')}
  {B : SheafOfModules.{u} (differentialOperatorSheaf Y')}
  {HA HB : Type u} [AddCommGroup HA] [_root_.Module k HA] [AddCommGroup HB] [_root_.Module k HB]
  (fA : HA →ₗ[k] ∀ n, Ext (structureModule X') A n)
  (fB : HB →ₗ[k] ∀ n, Ext (structureModule Y') B n)
  (hπA : ∃ π : A ⟶ A, ∀ (p : ℕ) (a : Ext (structureModule X') A p),
    a.comp (Ext.mk₀ π) (add_zero p) = if Odd p then a else 0)
  (hπB : ∃ π : B ⟶ B, ∀ (q : ℕ) (b : Ext (structureModule Y') B q),
    b.comp (Ext.mk₀ π) (add_zero q) = if Odd q then b else 0)
  (v₀ : structureModule (X' ⨯ Y') ≅
    ((externalProduct X' Y').obj (structureModule X')).obj (structureModule Y'))
  (v₀' : structureModule (Y' ⨯ X') ≅
    ((externalProduct Y' X').obj (structureModule Y')).obj (structureModule X'))
  (G : ∀ c, Ext (structureModule W) ((pushforwardDModule σ).obj (structureModule (X' ⨯ Y'))) c)
  (hG : ∀ M : SheafOfModules.{u} (differentialOperatorSheaf (X' ⨯ Y')), Function.Bijective
    fun x : ∀ l, Ext (structureModule (X' ⨯ Y')) M l =>
      gradedComp G (gradedMap (pushforwardDModule σ) x))
  (hdeg : ∀ m : ℕ, gradedPost G ((pushforwardDModule σ).map (dimensionProjection (X' ⨯ Y') m)) ∈
    degreeClasses (-(m : ℤ)) (structureModule W)
      ((pushforwardDModule σ).obj (structureModule (X' ⨯ Y'))))
  (G' : ∀ c, Ext (structureModule W) ((pushforwardDModule σ').obj (structureModule (Y' ⨯ X'))) c)
  (hdeg' : ∀ m : ℕ, gradedPost G' ((pushforwardDModule σ').map (dimensionProjection (Y' ⨯ X') m)) ∈
    degreeClasses (-(m : ℤ)) (structureModule W)
      ((pushforwardDModule σ').obj (structureModule (Y' ⨯ X'))))
  (e : HA ⊗[k] HB ≃ₗ[k] ∀ n, Ext (structureModule W)
    ((pushforwardDModule σ).obj (((externalProduct X' Y').obj A).obj B)) n)
  (he : ∀ x y, e (x ⊗ₜ y) = gradedComp G (gradedMap (pushforwardDModule σ) (gradedPre v₀.hom
    (productClasses.{u, u} k (externalProduct X' Y') (structureModule X') A (structureModule Y') B
      (fA x) (fB y)))))
  (e' : HB ⊗[k] HA ≃ₗ[k] ∀ n, Ext (structureModule W)
    ((pushforwardDModule σ').obj (((externalProduct Y' X').obj B).obj A)) n)
  (he' : ∀ y x, e' (y ⊗ₜ x) = gradedComp G' (gradedMap (pushforwardDModule σ') (gradedPre v₀'.hom
    (productClasses.{u, u} k (externalProduct Y' X') (structureModule Y') B (structureModule X') A
      (fB y) (fA x)))))

omit [IsAlgClosed k] [QuasiCompact W.hom] in
include hX hY hsq hπA hπB hG hdeg hdeg' he he' in
/-- The exchange of the Künneth equivalences, the two factors given over the field. -/
theorem exists_swap_kunneth_of_eq :
    ∃ w₀ : (pushforwardDModule σ).obj (((externalProduct X' Y').obj A).obj B) ⟶
      (modulePullback g).obj ((pushforwardDModule σ').obj (((externalProduct Y' X').obj B).obj A)),
      ∀ z, gradedPost (e z) w₀ =
        gradedPre v (gradedMap (modulePullback g) (e' (TensorProduct.comm k _ _ z))) := by
  subst hX hY
  exact exists_swap_kunneth σ σ' g hsq v fA fB v₀ v₀' hπA hπB G hG hdeg G' hdeg' e he e' he'

end Generic

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  {N a b : ℕ} {R' : Type u} [CommRing R'] [Algebra k R'] [Algebra k[X] R']
  [IsScalarTower k k[X] R'] [IsLocalization.Away (X : k[X]) R'] (hb : N + a = b) (hb' : a + N = b)
  (hs : IsUnit (IsScalarTower.toAlgHom k k[X] R' X)) {r q r' q' : R'[X]}
  (hq : IsRootMultiplier N a (IsScalarTower.toAlgHom k k[X] R' X) r q)
  (hq' : IsRootMultiplier a N (IsScalarTower.toAlgHom k k[X] R' X) r' q')
  (ψ ψ' : R' →ₐ[k] k) {c : k} (hψ : ψ (IsScalarTower.toAlgHom k k[X] R' X) = c)
  (hψ' : ψ' (IsScalarTower.toAlgHom k k[X] R' X) = -c)

include hψ hψ' in
/-- **The sums of lattices at `c` and `-c` are exchanged** by the translation by `c` and the
exchange of the factors. -/
theorem sumFibre_latticeTranslation :
    (rationalSlice ψ (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) ≫
        familySumAmbient ρ (slotRootSplit ρ N a b (IsScalarTower.toAlgHom k k[X] R' X) r q)
          (fun j => (exists_inverse_slotRootSplit ρ hs hq hb j).imp fun _ e => e.1) ≫ prod.fst) ≫
        latticeTranslation ρ b c =
      (prod.braiding (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).hom ≫
        (rationalSlice ψ' (ρ.latticeAmbient a k ⨯ ρ.latticeAmbient N k) ≫
          familySumAmbient ρ (slotRootSplit ρ a N b (IsScalarTower.toAlgHom k k[X] R' X) r' q')
            (fun j => (exists_inverse_slotRootSplit ρ hs hq' hb' j).imp fun _ e => e.1) ≫
            prod.fst) := by
  obtain ⟨σ', hσ', hs'', hι⟩ := exists_involution_away (R' := R')
    lineInvolution_comp_self (X : k[X]) lineInvolution_X
  have hs' : σ' (IsScalarTower.toAlgHom k k[X] R' X) = -IsScalarTower.toAlgHom k k[X] R' X := hs''
  have hψσ : ψ.comp σ' = ψ' :=
    IsLocalization.algHom_ext (Submonoid.powers (X : k[X])) (Polynomial.algHom_ext (by
      change ψ (σ' (IsScalarTower.toAlgHom k k[X] R' X)) = ψ' (IsScalarTower.toAlgHom k k[X] R' X)
      rw [hs', map_neg, hψ, hψ']))
  let sums := familySumAmbient ρ (slotRootSplit ρ N a b (IsScalarTower.toAlgHom k k[X] R' X) r q)
    fun j => (exists_inverse_slotRootSplit ρ hs hq hb j).imp fun _ e => e.1
  have h₁ := rationalSlice_comp_eq ψ sums (familySumAmbient_snd ρ _ _)
  have h₂ := rationalSlice_productTranslation ρ b hσ' hs' ψ
  rw [hψσ] at h₂
  simp only [hψ] at h₂
  have h₃ := congrArg (fun f => rationalSlice ψ _ ≫ f ≫ prod.fst)
    (familySumAmbient_slotRootSplit_exchange ρ hσ' hs' hs hb hq hq')
  simp only [Category.assoc] at h₃
  rw [← Category.assoc (rationalSlice ψ _) sums, h₁, Category.assoc,
    reassoc_of% h₂] at h₃
  have h₄ : rationalSlice ψ' (ρ.latticeAmbient b k) ≫
      (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k R' ⟶ _) = 𝟙 _ := prod.lift_fst _ _
  rw [h₄, Category.comp_id] at h₃
  have h₅ : rationalSlice ψ (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) ≫
      prod.map (prod.lift prod.snd prod.fst) (baseMap k σ') =
        (prod.braiding (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).hom ≫
          rationalSlice ψ' (ρ.latticeAmbient a k ⨯ ρ.latticeAmbient N k) := by
    refine Limits.prod.hom_ext ?_ ?_
    · simp only [rationalSlice, Category.assoc, prod.map_fst, prod.lift_fst, prod.lift_fst_assoc,
        prod.braiding_hom, Category.id_comp, Category.comp_id]
    · simp only [rationalSlice, Category.assoc, prod.map_snd, prod.lift_snd, prod.lift_snd_assoc,
        ← hψσ]
      rw [← baseMap_comp_baseMap, ← Category.assoc _ (toBaseOver _), comp_toBaseOver]
  rw [reassoc_of% h₅] at h₃
  exact h₃

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
  (hG : HopfAlgebra.IsReductive k H) {Λ : Type u} [AddCommGroup Λ] [_root_.Module.Free ℤ Λ]
  [_root_.Module.Finite ℤ Λ] {B : HopfAlgebra.BorelTorus k H Λ}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n))
  (A C : ρ.SatakeCategory B) (hA : ρ.IsSatakeModule B N (StableSystem.obj A.obj N))
  (hC : ρ.IsSatakeModule B a (StableSystem.obj C.obj a))
  (σ₀ : ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k ⟶ ρ.latticeAmbient b k)
  (hσ₀ : rationalSlice ψ (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) ≫
    familySumAmbient ρ (slotRootSplit ρ N a b (IsScalarTower.toAlgHom k k[X] R' X) r q)
      (fun j => (exists_inverse_slotRootSplit ρ hs hq hb j).imp fun _ e => e.1) ≫ prod.fst = σ₀)
  [IsClosedImmersion σ₀.left]
  [PreservesFiniteLimits (pushforwardDModule σ₀)] [PreservesFiniteColimits (pushforwardDModule σ₀)]
  (σ₀' : ρ.latticeAmbient a k ⨯ ρ.latticeAmbient N k ⟶ ρ.latticeAmbient b k)
  (hσ₀' : rationalSlice ψ' (ρ.latticeAmbient a k ⨯ ρ.latticeAmbient N k) ≫
    familySumAmbient ρ (slotRootSplit ρ a N b (IsScalarTower.toAlgHom k k[X] R' X) r' q')
      (fun j => (exists_inverse_slotRootSplit ρ hs hq' hb' j).imp fun _ e => e.1) ≫ prod.fst = σ₀')
  [IsClosedImmersion σ₀'.left]
  [PreservesFiniteLimits (pushforwardDModule σ₀')]
  [PreservesFiniteColimits (pushforwardDModule σ₀')]
  [PreservesFiniteLimits (modulePullback (latticeTranslation ρ b c))]
  [PreservesFiniteColimits (modulePullback (latticeTranslation ρ b c))]
  (v : structureModule (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) ≅
    ((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj
      (structureModule (ρ.latticeAmbient N k))).obj (structureModule (ρ.latticeAmbient a k)))
  (v' : structureModule (ρ.latticeAmbient a k ⨯ ρ.latticeAmbient N k) ≅
    ((externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient N k)).obj
      (structureModule (ρ.latticeAmbient a k))).obj (structureModule (ρ.latticeAmbient N k)))
  (G : ∀ m, Ext (structureModule (ρ.latticeAmbient b k))
    ((pushforwardDModule σ₀).obj (structureModule (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k))) m)
  (hGb : ∀ M, Function.Bijective fun x : ∀ l,
      Ext (structureModule (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k)) M l =>
    gradedComp G (gradedMap (pushforwardDModule σ₀) x))
  (hdeg : ∀ m : ℕ, gradedPost G ((pushforwardDModule σ₀).map
      (dimensionProjection (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k) m)) ∈
    degreeClasses (-(m : ℤ)) (structureModule (ρ.latticeAmbient b k))
      ((pushforwardDModule σ₀).obj
        (structureModule (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k))))
  (G' : ∀ m, Ext (structureModule (ρ.latticeAmbient b k))
    ((pushforwardDModule σ₀').obj
      (structureModule (ρ.latticeAmbient a k ⨯ ρ.latticeAmbient N k))) m)
  (hdeg' : ∀ m : ℕ, gradedPost G' ((pushforwardDModule σ₀').map
      (dimensionProjection (ρ.latticeAmbient a k ⨯ ρ.latticeAmbient N k) m)) ∈
    degreeClasses (-(m : ℤ)) (structureModule (ρ.latticeAmbient b k))
      ((pushforwardDModule σ₀').obj
        (structureModule (ρ.latticeAmbient a k ⨯ ρ.latticeAmbient N k))))
  (κ : (ρ.cohomology B γ).obj A ⊗[k] (ρ.cohomology B γ).obj C ≃ₗ[k]
    ∀ n, Ext (structureModule (ρ.latticeAmbient b k)) ((pushforwardDModule σ₀).obj
      (((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj
        (StableSystem.obj A.obj N)).obj (StableSystem.obj C.obj a))) n)
  (hκ : ∀ x y, κ (x ⊗ₜ y) = gradedComp G (gradedMap (pushforwardDModule σ₀) (gradedPre v.hom
    (productClasses.{u, u} k (externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k))
      (structureModule (ρ.latticeAmbient N k)) (StableSystem.obj A.obj N)
      (structureModule (ρ.latticeAmbient a k)) (StableSystem.obj C.obj a)
      (cohomologyClasses ρ γ hγ A N x) (cohomologyClasses ρ γ hγ C a y)))))
  (κ' : (ρ.cohomology B γ).obj C ⊗[k] (ρ.cohomology B γ).obj A ≃ₗ[k]
    ∀ n, Ext (structureModule (ρ.latticeAmbient b k)) ((pushforwardDModule σ₀').obj
      (((externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient N k)).obj
        (StableSystem.obj C.obj a)).obj (StableSystem.obj A.obj N))) n)
  (hκ' : ∀ y x, κ' (y ⊗ₜ x) = gradedComp G' (gradedMap (pushforwardDModule σ₀') (gradedPre v'.hom
    (productClasses.{u, u} k (externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient N k))
      (structureModule (ρ.latticeAmbient a k)) (StableSystem.obj C.obj a)
      (structureModule (ρ.latticeAmbient N k)) (StableSystem.obj A.obj N)
      (cohomologyClasses ρ γ hγ C a y) (cohomologyClasses ρ γ hγ A N x)))))
  (v₁ : structureModule (ρ.latticeAmbient b k) ⟶
    (modulePullback (latticeTranslation ρ b c)).obj (structureModule (ρ.latticeAmbient b k)))

include hψ hψ' hG hA hC hσ₀ hσ₀' hGb hdeg hdeg' hκ hκ' in
/-- **The exchange of the Künneth equivalences at opposite points**, moved by the translation. -/
theorem exists_swap_lattice_kunneth :
    ∃ w₀ : (pushforwardDModule σ₀).obj
          (((externalProduct (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)).obj
            (StableSystem.obj A.obj N)).obj (StableSystem.obj C.obj a)) ⟶
        (modulePullback (latticeTranslation ρ b c)).obj ((pushforwardDModule σ₀').obj
          (((externalProduct (ρ.latticeAmbient a k) (ρ.latticeAmbient N k)).obj
            (StableSystem.obj C.obj a)).obj (StableSystem.obj A.obj N))),
      ∀ z, gradedPost (κ z) w₀ = gradedPre v₁
        (gradedMap (modulePullback (latticeTranslation ρ b c))
          (κ' (TensorProduct.comm k _ _ z))) := by
  have : QuasiCompact (ρ.latticeAmbient b k).hom := (ambientVariety ρ b).property.2.2
  have : QuasiCompact (ρ.latticeAmbient N k).hom := (ambientVariety ρ N).property.2.2
  have : QuasiCompact (ρ.latticeAmbient a k).hom := (ambientVariety ρ a).property.2.2
  have := compactSpace_prod (ρ.latticeAmbient N k) (ρ.latticeAmbient a k)
  have := compactSpace_prod (ρ.latticeAmbient a k) (ρ.latticeAmbient N k)
  have : QuasiCompact (ρ.latticeAmbient N k ⨯ ρ.latticeAmbient a k).hom :=
    (quasiCompact_iff_compactSpace _).2 inferInstance
  have : QuasiCompact (ρ.latticeAmbient a k ⨯ ρ.latticeAmbient N k).hom :=
    (quasiCompact_iff_compactSpace _).2 inferInstance
  have := isIso_latticeTranslation ρ b c
  subst hσ₀ hσ₀'
  exact exists_swap_kunneth_of_eq (X' := ρ.latticeAmbient N k) (Y' := ρ.latticeAmbient a k)
    (ambientVariety ρ N) (ambientVariety ρ a) rfl rfl _ _
    (latticeTranslation ρ b c) (sumFibre_latticeTranslation ρ hb hb' hs hq hq' ψ ψ' hψ hψ') v₁
    (cohomologyClasses ρ γ hγ A N) (cohomologyClasses ρ γ hγ C a)
    (exists_odd_endomorphism_satake hG ρ hA) (exists_odd_endomorphism_satake hG ρ hC) v v'
    G hGb hdeg G' hdeg' κ hκ κ' hκ'

end LanglandsSatake

end
