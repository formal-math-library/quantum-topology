/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.HomotopyInvariance.MoritaNaturality

/-!
# Thom homomorphisms and Morita equivalences

The isomorphisms of twisted `K`-groups of a Morita equivalence commute with exterior products with
untwisted classes, and with the Thom homomorphisms of `K`-oriented vector bundles.

## Main results

* `KTheory.CompactOperatorBundle.MoritaEquivalence.equiv_exteriorProduct`: exterior products.
* `KTheory.KOrientedBundle.equiv_thomHom`: Thom homomorphisms.
-/

noncomputable section

open Topology FurtherNotions.TwistedDegree

namespace KTheory

namespace CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

variable {G X Y V H₁ H₂ H P₁ P₂ P : Type} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P] {σ : CompactOperatorBundle G X H₁ P₁}

/-- **Products with untwisted classes** are multiplied by classes of a point. -/
theorem Pairing.IsProduct.mul_scalar
    {A : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) H₂ P₂}
    {ρ : CompactOperatorBundle G X H P} (α : Pairing σ A ρ EquivariantMap.fst)
    {b : EquivariantMap G Y X} {x u z} (h : (σ.scalarPairing (V := V) b).IsProduct x u z) {c s}
    (hs : (α.comap b).IsProduct x c s) {w} (hw : (α.comap (compFst (V := V) b)).IsProduct z c w) :
    (ρ.scalarPairing b).IsProduct s u w := by
  have hg : IsHomeomorph fun q : Y × (WithTrivialAction G PUnit.{1} × V) => (q.1, q.2.2) :=
    IsHomeomorph.id.prodMap (Homeomorph.uniqueProd _ V).isHomeomorph
  obtain ⟨e, he⟩ := ((A.prodPairing V).existsUnique_isProduct IsHomeomorph.id
    hs.augmentation_right h.augmentation_right).exists
  have h₁ := Pairing.IsProduct.assoc (isAssociated_scalarPairing α b (h := fun _ _ => rfl)) hg h
    (he.comm (fun _ _ => rfl) rfl rfl) hw
  obtain ⟨t, ht⟩ := ((ρ.scalarPairing b).existsUnique_isProduct IsHomeomorph.id
    hs.augmentation_product h.augmentation_right).exists
  rwa [h₁.unique (Pairing.IsProduct.assoc (isAssociated_comap α b) hg hs he ht)]

variable [IsTopologicalGroup G] [CompactSpace G]

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- Classes with one multiple by a class of a point, times an untwisted class. -/
theorem Pairing.exists_isProduct_scalar {K A : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [Nontrivial K] [TopologicalSpace A] [MulAction G A]
    {τ : CompactOperatorBundle G X H₂ P₂} {ρ : CompactOperatorBundle G X H P}
    {κ : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) K A}
    (μ : Pairing σ κ ρ EquivariantMap.fst) (ν : Pairing τ κ ρ EquivariantMap.fst)
    {b : EquivariantMap G Y X} {x y u c s z z'} (hx : (μ.comap b).IsProduct x c s)
    (hy : (ν.comap b).IsProduct y c s) (hz : (σ.scalarPairing (V := V) b).IsProduct x u z)
    (hz' : (τ.scalarPairing b).IsProduct y u z') :
    ∃ w, (μ.comap (compFst (V := V) b)).IsProduct z c w ∧
      (ν.comap (compFst (V := V) b)).IsProduct z' c w := by
  have hfst : IsHomeomorph (EquivariantMap.fst :
      EquivariantMap G ((Y × V) × WithTrivialAction G PUnit.{1}) (Y × V)).1 :=
    (Homeomorph.prodUnique _ _).isHomeomorph
  obtain ⟨w, hw⟩ := ((μ.comap (compFst (V := V) b)).existsUnique_isProduct hfst
    hz.augmentation_product hx.augmentation_right).exists
  obtain ⟨w', hw'⟩ := ((ν.comap (compFst (V := V) b)).existsUnique_isProduct hfst
    hz'.augmentation_product hx.augmentation_right).exists
  exact ⟨w, hw, (hz.mul_scalar μ hx hw).unique (hz'.mul_scalar ν hy hw') ▸ hw'⟩

/-- **The isomorphism of a Morita equivalence commutes with exterior products** with untwisted
classes. -/
theorem MoritaEquivalence.equiv_exteriorProduct {τ : CompactOperatorBundle G X H₂ P₂}
    (e : MoritaEquivalence σ τ) (b : EquivariantMap G Y X) (x : (σ.pullback b).twistedK)
    (u : (trivialTwisting G V ℂ).twistedK) :
    (e.pullback (compFst (V := V) b)).equiv
        ((σ.scalarPairing b).exteriorProduct IsHomeomorph.id x u) =
      (τ.scalarPairing b).exteriorProduct IsHomeomorph.id ((e.pullback b).equiv x) u := by
  have h := ((e.pullback b).equiv_eq_iff x ((e.pullback b).equiv x)).1 rfl
  refine ((e.pullback (compFst (V := V) b)).equiv_eq_iff _ _).2 ?_
  have hz := (σ.scalarPairing (V := V) b).isProduct_exteriorProduct IsHomeomorph.id x u
  have hz' := (τ.scalarPairing (V := V) b).isProduct_exteriorProduct IsHomeomorph.id
    ((e.pullback b).equiv x) u
  obtain ⟨s, hx, hy⟩ := h
  exact Pairing.exists_isProduct_scalar (b := b) e.left.pairing e.pairing hx hy hz hz'

/-- The isomorphisms of the pull-backs of a Morita equivalence commute with maps between the
pull-backs. -/
theorem MoritaEquivalence.equiv_twistedMap_pullback {Z : Type} [TopologicalSpace Z] [MulAction G Z]
    [ContinuousSMul G Z] {τ : CompactOperatorBundle G X H₂ P₂} (e : MoritaEquivalence σ τ)
    {b : EquivariantMap G Y X} {n : EquivariantMap G Z X} {g : Z → Along (.id G) Y}
    {F₁ : σ.PullbackFrames n → Along (.id G) (σ.PullbackFrames b)}
    {F₂ : τ.PullbackFrames n → Along (.id G) (τ.PullbackFrames b)}
    (hσ : IsBundleMap (σ.pullback n) ((σ.pullback b).along (.id G)) g F₁)
    (hτ : IsBundleMap (τ.pullback n) ((τ.pullback b).along (.id G)) g F₂) (hg : IsProperMap g)
    (hs : ∀ (k : G) z, g (k • z) = k • g z)
    (h₁ : ∀ q, (F₁ q).out.1.2 = q.1.2) (h₂ : ∀ q, (F₂ q).out.1.2 = q.1.2)
    (z : (σ.pullback b).twistedK) :
    (e.pullback n).equiv (hσ.twistedMap hg z) = hτ.twistedMap hg ((e.pullback b).equiv z) := by
  obtain ⟨k, rfl⟩ : ∃ k : EquivariantMap G Z Y, ⇑k.1 = g := ⟨⟨⟨g, hg.continuous⟩, hs⟩, rfl⟩
  have k₁ : IsBundleMap (σ.pullback n) (σ.pullback b) k.1 F₁ :=
    ⟨hσ.continuous_map, hσ.proj_map, hσ.map_act, hσ.map_smul⟩
  have k₂ : IsBundleMap (τ.pullback n) (τ.pullback b) k.1 F₂ :=
    ⟨hτ.continuous_map, hτ.proj_map, hτ.map_act, hτ.map_smul⟩
  have h : ((e.pullback b).pullbackAlong k₁ k₂).equiv = (e.pullback n).equiv :=
    e.equiv_pullbackAlong_pullbackAlong (σ.isBundleMap_pullback b) (τ.isBundleMap_pullback b) k₁ k₂
      (σ.isBundleMap_pullback n) (τ.isBundleMap_pullback n) h₁ h₂
  rw [← h]
  exact (e.pullback b).equiv_pullbackAlong k₁ k₂ hg hσ hτ z

end CompactOperatorBundle

open CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

variable {G X H₁ H₂ P₁ P₂ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction G X]
  [ContinuousSMul G X]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  {σ : CompactOperatorBundle G X H₁ P₁} {τ : CompactOperatorBundle G X H₂ P₂}

/-- **The isomorphism of a Morita equivalence commutes with the Thom homomorphism.** -/
theorem KOrientedBundle.equiv_thomHom (N : KOrientedBundle G X) (a : ℕ) (e : MoritaEquivalence σ τ)
    (x : (σ.pullback (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)).twistedK) :
    (e.pullback (N.toBase a)).equiv (N.thomHom a σ x) = N.thomHom a τ
      ((e.pullback (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)).equiv x) := by
  have h := e.equiv_twistedMap_pullback (N.isBundleMap_graph a σ) (N.isBundleMap_graph a τ)
    (N.isProperMap_graph a) (fun g v => Prod.ext (Prod.ext (N.proj_smul g v.1) rfl) rfl)
    (fun _ => rfl) (fun _ => rfl) ((σ.scalarPairing (EquivariantMap.fst :
      EquivariantMap G (Suspended G X a) X)).exteriorProduct IsHomeomorph.id x N.thomClass)
  have h' := e.equiv_exteriorProduct (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X) x
    N.thomClass
  have h₀ : N.thomHom a σ x = (N.isBundleMap_graph a σ).twistedMap (N.isProperMap_graph a)
      ((σ.scalarPairing (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)).exteriorProduct
        IsHomeomorph.id x N.thomClass) := rfl
  rw [h₀]
  exact h.trans (congrArg (DFunLike.coe ((N.isBundleMap_graph a τ).twistedMap
    (N.isProperMap_graph a))) h')

/-- Morita equivalences with one isomorphism in degree `-a` agree on Thom classes. -/
theorem KOrientedBundle.equiv_thomHom_congr (N : KOrientedBundle G X) (a : ℕ)
    {e e' : MoritaEquivalence σ τ}
    (h : (e.pullback (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)).equiv =
      (e'.pullback (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)).equiv)
    (x : (σ.pullback (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)).twistedK) :
    (e.pullback (N.toBase a)).equiv (N.thomHom a σ x) =
      (e'.pullback (N.toBase a)).equiv (N.thomHom a σ x) := by
  rw [N.equiv_thomHom a e x, N.equiv_thomHom a e' x, h]

end KTheory
