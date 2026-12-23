/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ThomClass
import Canon.Lemmas.KTheory.ExteriorProduct
import Canon.Lemmas.KTheory.ScalarTwisting
import Canon.Lemmas.FurtherNotions.TwistedDegree.Pullback

/-!
# Exterior products of pulled back classes

The pull-back of an exterior product of twisted classes is the exterior product of the pull-backs.

## Main results

* `KTheory.CompactOperatorBundle.Pairing.exteriorProduct_eq_iff`: the characterisation of products.
* `KTheory.CompactOperatorBundle.Pairing.IsProduct.k0Map`: exterior products commute with pull-back.
* `KTheory.CompactOperatorBundle.IsBundleMap.twistedMap_twistedMap`: pull-back is functorial.
* `KTheory.CompactOperatorBundle.exteriorProduct_twistedMap`: products with a pulled back class.
* `KTheory.CompactOperatorBundle.IsBundleMap.rankAt_k0Map`: ranks of pulled back classes.
-/

noncomputable section

open Topology FurtherNotions.TwistedDegree

namespace KTheory.CompactOperatorBundle

namespace Pairing

variable {G K X₁ X₂ X X₁' X₂' X' H₁ H₂ H P₁ P₂ P P₁' P₂' P' : Type*} [Group G]
  [TopologicalSpace G] [Group K] [TopologicalSpace K]
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace X₁'] [MulAction K X₁'] [ContinuousSMul K X₁']
  [TopologicalSpace X₂'] [MulAction K X₂'] [ContinuousSMul K X₂']
  [TopologicalSpace X'] [MulAction K X'] [ContinuousSMul K X']
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P₁'] [MulAction K P₁']
  [TopologicalSpace P₂'] [MulAction K P₂'] [TopologicalSpace P'] [MulAction K P']
  {τ₁ : CompactOperatorBundle G X₁ H₁ P₁} {τ₂ : CompactOperatorBundle G X₂ H₂ P₂}
  {τ : CompactOperatorBundle G X H P} {f : EquivariantMap G (X₁ × X₂) X}
  {τ₁' : CompactOperatorBundle K X₁' H₁ P₁'} {τ₂' : CompactOperatorBundle K X₂' H₂ P₂'}
  {τ' : CompactOperatorBundle K X' H P'} {f' : EquivariantMap K (X₁' × X₂') X'}
  {μ : Pairing τ₁ τ₂ τ f} {μ' : Pairing τ₁' τ₂' τ' f'} {φ : K →ₜ* G}
  {f₁ : X₁' → Along φ X₁} {F₁ : P₁' → Along φ P₁} {f₂ : X₂' → Along φ X₂} {F₂ : P₂' → Along φ P₂}
  {f₀ : X' → Along φ X} {F₀ : P' → Along φ P}

/-- The exterior product of `x` and `y` is the only class that is a product of them. -/
theorem exteriorProduct_eq_iff [IsTopologicalGroup G] [CompactSpace G] (μ : Pairing τ₁ τ₂ τ f)
    (hf : IsHomeomorph f.1) (x : τ₁.twistedK) (y : τ₂.twistedK) (z : τ.twistedK) :
    μ.exteriorProduct hf x y = z ↔ μ.IsProduct x.1 y.1 z.1 :=
  ⟨fun e => e ▸ μ.isProduct_exteriorProduct hf x y,
    fun hz => Subtype.ext ((μ.isProduct_exteriorProduct hf x y).unique hz)⟩

/-- **Exterior products commute with pull-back.** -/
theorem IsProduct.k0Map {x : equivariantK0 τ₁.action} {y : equivariantK0 τ₂.action}
    {z : equivariantK0 τ.action} (h : μ.IsProduct x y z) (hf' : IsHomeomorph f'.1)
    (hF₁ : IsBundleMap τ₁' (τ₁.along φ) f₁ F₁) (h₁ : IsProperMap f₁)
    (hF₂ : IsBundleMap τ₂' (τ₂.along φ) f₂ F₂) (h₂ : IsProperMap f₂)
    (hF₀ : IsBundleMap τ' (τ.along φ) f₀ F₀) (h₀ : IsProperMap f₀) (hl : μ'.left = μ.left)
    (hr : μ'.right = μ.right)
    (hF : ∀ p q, (F₀ (μ'.frame p q)).out = μ.frame (F₁ p).out (F₂ q).out) :
    μ'.IsProduct (hF₁.k0Map h₁ x) (hF₂.k0Map h₂ y) (hF₀.k0Map h₀ z) := by
  rw [k0Map_eq_pullClass, k0Map_eq_pullClass, k0Map_eq_pullClass]
  exact IsProduct.restrict φ.continuous (isPairingMap_of_comp hl hr hF (fun _ => rfl)
    (fun _ => rfl) fun _ => rfl) hf' ((isBundleMapAlong_out hF₁).pullSections_translate h₁)
    ((isBundleMapAlong_out hF₂).pullSections_translate h₂)
    ((isBundleMapAlong_out hF₀).pullSections_translate h₀) h

end Pairing

variable {G X Y V W H P : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V]
  [TopologicalSpace W] [MulAction G W] [ContinuousSMul G W]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P]

/-- Pull-back of the classes of the twisted groups is functorial. -/
theorem IsBundleMap.twistedMap_twistedMap [IsTopologicalGroup G] [CompactSpace G] {Q R : Type*}
    [TopologicalSpace Q] [MulAction G Q] [TopologicalSpace R] [MulAction G R]
    {τ : CompactOperatorBundle G X H P} {σ : CompactOperatorBundle G Y H Q}
    {ρ : CompactOperatorBundle G V H R} {f : Y → Along (.id G) X} {F : Q → Along (.id G) P}
    {f' : V → Along (.id G) Y} {F' : R → Along (.id G) Q} (hF : IsBundleMap σ (τ.along (.id G)) f F)
    (hf : IsProperMap f) (hF' : IsBundleMap ρ (σ.along (.id G)) f' F') (hf' : IsProperMap f')
    {f₀ : V → Along (.id G) X} {F₀ : R → Along (.id G) P}
    (h₀ : IsBundleMap ρ (τ.along (.id G)) f₀ F₀) (hf₀ : IsProperMap f₀) (e : f₀ = f ∘ f')
    (e' : F₀ = F ∘ F') (x : τ.twistedK) :
    hF'.twistedMap hf' (hF.twistedMap hf x) = h₀.twistedMap hf₀ x := by
  subst e e'
  exact Subtype.ext (k0Map_k0Map hF hf hF' hf' x.1)

/-- An equivariant map as a map of the trivial twistings. -/
theorem isBundleMap_trivial (c : EquivariantMap G W V) :
    IsBundleMap (trivialTwisting G W ℂ) ((trivialTwisting G V ℂ).along (.id G)) c.1
      (fun p => (c.1 p.1, p.2)) where
  continuous_map := (c.1.continuous.comp continuous_fst).prodMk continuous_snd
  proj_map _ := rfl
  map_act _ _ := rfl
  map_smul g p := Prod.ext (c.2 g p.1) rfl

variable (τ : CompactOperatorBundle G X H P) (a : EquivariantMap G Y X)

/-- A map of the second factor as a map of the pull-backs of a twisting. -/
theorem isBundleMap_sndMap (c : EquivariantMap G W V) :
    IsBundleMap (τ.pullback (compFst (V := W) a)) ((τ.pullback (compFst (V := V) a)).along (.id G))
      (fun w => (w.1, c.1 w.2)) (fun q => ⟨((q.1.1.1, c.1 q.1.1.2), q.1.2), q.2⟩) where
  continuous_map := Continuous.subtype_mk ((((continuous_fst.comp continuous_fst).prodMk
    (c.1.continuous.comp (continuous_snd.comp continuous_fst))).prodMk continuous_snd).comp
      continuous_subtype_val) _
  proj_map _ := rfl
  map_act _ _ := rfl
  map_smul g q := Subtype.ext (Prod.ext (Prod.ext rfl (c.2 g q.1.1.2)) rfl)

variable [IsTopologicalGroup G] [CompactSpace G]

/-- **Exterior products with a pulled back class** are pulled back. -/
theorem exteriorProduct_twistedMap (c : EquivariantMap G W V) (hc : IsProperMap c.1)
    (x : (τ.pullback a).twistedK) (u : (trivialTwisting G V ℂ).twistedK) :
    (τ.scalarPairing (V := W) a).exteriorProduct IsHomeomorph.id x
        ((isBundleMap_trivial c).twistedMap hc u) =
      (isBundleMap_sndMap τ a c).twistedMap (isProperMap_id.prodMap hc)
        ((τ.scalarPairing (V := V) a).exteriorProduct IsHomeomorph.id x u) := by
  have h := (Pairing.exteriorProduct_eq_iff (τ.scalarPairing (V := V) a)
    IsHomeomorph.id x u _).1 rfl
  refine (Pairing.exteriorProduct_eq_iff _ _ _ _ _).2 ?_
  have hid : IsBundleMap (τ.pullback a) ((τ.pullback a).along (ContinuousMonoidHom.id G))
      (Along.mk _) (Along.mk _) := ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have hp := h.k0Map (μ' := τ.scalarPairing (V := W) a) IsHomeomorph.id hid isProperMap_id
    (isBundleMap_trivial c) hc (isBundleMap_sndMap τ a c) (isProperMap_id.prodMap hc) rfl rfl
    fun _ _ => rfl
  rw [k0Map_id] at hp
  exact hp

section rank

variable {G K X Y P Q : Type*} [Group G] [TopologicalSpace G] [Group K] [TopologicalSpace K]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [TopologicalSpace Y] [MulAction K Y]
  [ContinuousSMul K Y] [TopologicalSpace P] [MulAction G P] [TopologicalSpace Q] [MulAction K Q]
  {τ : CompactOperatorBundle G X ℂ P} {σ : CompactOperatorBundle K Y ℂ Q} {φ : K →ₜ* G}
  {f : Y → Along φ X} {F : Q → Along φ P}

/-- The rank of a pulled back class. -/
theorem IsBundleMap.rankAt_k0Map (hF : IsBundleMap σ (τ.along φ) f F) (hf : IsProperMap f)
    (x : equivariantK0 τ.action) (q : Q) :
    σ.rankAt q (hF.k0Map hf x) = τ.rankAt (F q).out x := by
  have h : (σ.valueAt q).comp (hF.unitMap hf) = τ.valueAt (F q).out :=
    Unitization.algHom_ext'' fun s => by
      simp [IsBundleMap.unitMap, valueAt]
      rfl
  refine DFunLike.congr_fun (equivariantK0.hom_ext (φ := (σ.rankAt q).comp (hF.k0Map hf))
    (ψ := τ.rankAt (F q).out) fun e => ?_) x
  simp only [AddMonoidHom.comp_apply, IsBundleMap.k0Map, equivariantK0.restrict_of,
    equivariantK0.map_of, rankAt_of]
  rw [← h, AlgHom.comp_apply, Matrix.trace, Matrix.trace, map_sum (hF.unitMap hf)]
  rfl

end rank

end KTheory.CompactOperatorBundle
