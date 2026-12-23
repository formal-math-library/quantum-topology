/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.PeriodicityRestrict
import Canon.Lemmas.KTheory.FHT.ProductNatural

/-!
# Exterior products under a change of group

Maps of pairings that are equivariant along a continuous homomorphism of groups take exterior
products to exterior products of the images in the groups of the smaller symmetry.  Composition of
sections with a map of frames over a proper map of the bases gives such maps.

## Main results

* `KTheory.CompactOperatorBundle.Pairing.IsProduct.restrict`: products commute with the change.
* `KTheory.CompactOperatorBundle.sectionsComp`: composition of sections with a map of frames.
-/

noncomputable section

namespace KTheory

/-- Maps equivariant along a homomorphism that commute with two products of commuting maps take
solutions of the first equation to solutions of the second. -/
theorem restrictMap_cross_eq {G K R S D T R' S' D' T' : Type*} [Group G] [TopologicalSpace G]
    [Group K] [TopologicalSpace K] {ψ : K →* G} (hψ : Continuous ψ)
    [Semiring R] [Algebra ℂ R] [Semiring S] [Algebra ℂ S] [Semiring D] [Algebra ℂ D]
    [Semiring T] [Algebra ℂ T] [Semiring R'] [Algebra ℂ R'] [Semiring S'] [Algebra ℂ S']
    [Semiring D'] [Algebra ℂ D'] [Semiring T'] [Algebra ℂ T']
    {α : G →* (R →ₐ[ℂ] R)} {β : G →* (S →ₐ[ℂ] S)} {δ : G →* (D →ₐ[ℂ] D)} {γ : G →* (T →ₐ[ℂ] T)}
    {α' : K →* (R' →ₐ[ℂ] R')} {β' : K →* (S' →ₐ[ℂ] S')} {δ' : K →* (D' →ₐ[ℂ] D')}
    {γ' : K →* (T' →ₐ[ℂ] T')} (i : CommutingMaps α β δ) (i' : CommutingMaps α' β' δ')
    {t : T →ₐ[ℂ] D} (ht : ∀ g u, t (γ g u) = δ g (t u)) {t' : T' →ₐ[ℂ] D'}
    (ht' : ∀ k u, t' (γ' k u) = δ' k (t' u)) {φ₁ : R →ₐ[ℂ] R'}
    (h₁ : ∀ k u, φ₁ (α (ψ k) u) = α' k (φ₁ u)) {φ₂ : S →ₐ[ℂ] S'}
    (h₂ : ∀ k u, φ₂ (β (ψ k) u) = β' k (φ₂ u)) {φ : T →ₐ[ℂ] T'}
    (h₀ : ∀ k u, φ (γ (ψ k) u) = γ' k (φ u)) {Φ : D →ₐ[ℂ] D'}
    (hΦ : ∀ k u, Φ (δ (ψ k) u) = δ' k (Φ u)) (hl : ∀ u, Φ (i.left u) = i'.left (φ₁ u))
    (hr : ∀ u, Φ (i.right u) = i'.right (φ₂ u)) (hc : ∀ u, Φ (t u) = t' (φ u))
    {x : equivariantK0 α} {y : equivariantK0 β} {z : equivariantK0 γ}
    (h : equivariantK0.map t ht z = equivariantK0.cross i x y) :
    equivariantK0.map t' ht' (restrictMap h₀ hψ z) =
      equivariantK0.cross i' (restrictMap h₁ hψ x) (restrictMap h₂ hψ y) := by
  have ha : ∀ k u, Φ.comp t (γ (ψ k) u) = δ' k (Φ.comp t u) := fun k u => by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, ht, hΦ]
  have hb : ∀ k u, t'.comp φ (γ (ψ k) u) = δ' k (t'.comp φ u) := fun k u => by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, h₀, ht']
  rw [map_restrictMap hψ h₀ t' ht' hb, restrictMap_congr hψ (AlgHom.ext fun u => (hc u).symm)
    hb ha, ← restrictMap_map hψ t ht hΦ ha, h, i.cross_eq_k0Product, i'.cross_eq_k0Product]
  exact restrictMap_k0Product hψ hΦ h₁ h₂ hl hr x y

namespace CompactOperatorBundle

/-- A map of sections along a change of group takes classes of rank zero to classes of rank
zero. -/
theorem augmentation_restrictMap {G K X Y H H' P Q : Type*} [Group G] [TopologicalSpace G]
    [Group K] [TopologicalSpace K] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    [TopologicalSpace Y] [MulAction K Y] [ContinuousSMul K Y]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H'] [Nontrivial H']
    [TopologicalSpace P] [MulAction G P] [TopologicalSpace Q] [MulAction K Q]
    {τ : CompactOperatorBundle G X H P} {σ : CompactOperatorBundle K Y H' Q} {ψ : K →* G}
    (hψ : Continuous ψ) (φ : τ.sectionAlgebra →ₙₐ[ℂ] σ.sectionAlgebra)
    (hφ : ∀ k s, φ (τ.translate (ψ k) s) = σ.translate k (φ s)) {z : equivariantK0 τ.action}
    (hz : τ.augmentation z = 0) :
    σ.augmentation (restrictMap (sectionUnitMap_action_along φ hφ) hψ z) = 0 := by
  have h : ∀ (k : K) r, (Unitization.fstHom ℂ σ.sectionAlgebra).comp (sectionUnitMap φ)
      (τ.action (ψ k) r) = (1 : K →* (ℂ →ₐ[ℂ] ℂ)) k
        ((Unitization.fstHom ℂ σ.sectionAlgebra).comp (sectionUnitMap φ) r) := fun k r => by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, sectionUnitMap_action_along φ hφ]
    exact σ.fstHom_action k _
  have h' : ∀ (k : K) r, (AlgHom.id ℂ ℂ).comp (Unitization.fstHom ℂ τ.sectionAlgebra)
      (τ.action (ψ k) r) = (1 : K →* (ℂ →ₐ[ℂ] ℂ)) k
        ((AlgHom.id ℂ ℂ).comp (Unitization.fstHom ℂ τ.sectionAlgebra) r) := fun k r =>
    τ.fstHom_action (ψ k) r
  rw [augmentation, map_restrictMap hψ _ _ _ h,
    restrictMap_congr hψ (f' := (AlgHom.id ℂ ℂ).comp (Unitization.fstHom ℂ τ.sectionAlgebra))
      (AlgHom.ext fun r => by simp [sectionUnitMap, Unitization.algebraMap_eq_inl]) h h']
  exact (restrictMap_map hψ (Unitization.fstHom ℂ τ.sectionAlgebra) τ.fstHom_action
    (υ := (1 : K →* (ℂ →ₐ[ℂ] ℂ))) (fun _ _ => rfl) h' z).symm.trans
      ((congrArg _ hz).trans (map_zero _))

namespace Pairing

variable {G K X₁ X₂ X X₁' X₂' X' H₁ H₂ H H₁' H₂' H' P₁ P₂ P P₁' P₂' P' : Type*} [Group G]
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
  [NormedAddCommGroup H₁'] [InnerProductSpace ℂ H₁'] [CompleteSpace H₁'] [Nontrivial H₁']
  [NormedAddCommGroup H₂'] [InnerProductSpace ℂ H₂'] [CompleteSpace H₂'] [Nontrivial H₂']
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H'] [Nontrivial H']
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P₁'] [MulAction K P₁']
  [TopologicalSpace P₂'] [MulAction K P₂'] [TopologicalSpace P'] [MulAction K P']
  {τ₁ : CompactOperatorBundle G X₁ H₁ P₁} {τ₂ : CompactOperatorBundle G X₂ H₂ P₂}
  {τ : CompactOperatorBundle G X H P} {f : EquivariantMap G (X₁ × X₂) X}
  {τ₁' : CompactOperatorBundle K X₁' H₁' P₁'} {τ₂' : CompactOperatorBundle K X₂' H₂' P₂'}
  {τ' : CompactOperatorBundle K X' H' P'} {f' : EquivariantMap K (X₁' × X₂') X'}
  {μ : Pairing τ₁ τ₂ τ f} {μ' : Pairing τ₁' τ₂' τ' f'}
  {φ₁ : τ₁.sectionAlgebra →ₙₐ[ℂ] τ₁'.sectionAlgebra}
  {φ₂ : τ₂.sectionAlgebra →ₙₐ[ℂ] τ₂'.sectionAlgebra}
  {φ : τ.sectionAlgebra →ₙₐ[ℂ] τ'.sectionAlgebra} {ψ : K →* G}

/-- **Exterior products commute with a change of group.** -/
theorem IsProduct.restrict (hψ : Continuous ψ) (hm : IsPairingMap μ μ' φ₁ φ₂ φ)
    (hf' : IsHomeomorph f'.1)
    (h₁ : ∀ k s, φ₁ (τ₁.translate (ψ k) s) = τ₁'.translate k (φ₁ s))
    (h₂ : ∀ k s, φ₂ (τ₂.translate (ψ k) s) = τ₂'.translate k (φ₂ s))
    (h₀ : ∀ k s, φ (τ.translate (ψ k) s) = τ'.translate k (φ s))
    {x : equivariantK0 τ₁.action} {y : equivariantK0 τ₂.action} {z : equivariantK0 τ.action}
    (h : μ.IsProduct x y z) :
    μ'.IsProduct (restrictMap (sectionUnitMap_action_along φ₁ h₁) hψ x)
      (restrictMap (sectionUnitMap_action_along φ₂ h₂) hψ y)
      (restrictMap (sectionUnitMap_action_along φ h₀) hψ z) := by
  obtain ⟨Φ, hl, hr, ht⟩ := hm.exists_algHom h.isHomeomorph
  exact μ'.isProduct_of_map_eq hf' (augmentation_restrictMap hψ φ₁ h₁ h.augmentation_left)
    (augmentation_restrictMap hψ φ₂ h₂ h.augmentation_right)
    (restrictMap_cross_eq hψ μ.commutingMaps μ'.commutingMaps μ.targetMap_action
      μ'.targetMap_action (sectionUnitMap_action_along φ₁ h₁) (sectionUnitMap_action_along φ₂ h₂)
      (sectionUnitMap_action_along φ h₀)
      (productMap_action ψ μ h.isHomeomorph h₁ h₂ h₀ hl hr ht) hl hr ht h.map_eq_cross)

end Pairing

section Comp

variable {G K X X' H P P' : Type*} [Group G] [TopologicalSpace G] [Group K] [TopologicalSpace K]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace X'] [MulAction K X'] [ContinuousSMul K X']
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P'] [MulAction K P']
  (τ : CompactOperatorBundle G X H P) (τ' : CompactOperatorBundle K X' H P') {s : X' → X}
  (hs : IsProperMap s) (F : P' → P) (hF : Continuous F)
  (hproj : ∀ p, τ.proj (F p) = s (τ'.proj p)) (hact : ∀ p u, F (τ'.act p u) = τ.act (F p) u)

/-- Composition of sections with a map of frames over a proper map of the bases, for twistings of
possibly different groups. -/
def sectionsComp : τ.sectionAlgebra →ₙₐ[ℂ] τ'.sectionAlgebra where
  toFun a := ⟨a.1 ∘ F, by
    obtain ⟨hc, hk, hu, hv⟩ := a.2
    refine ⟨hc.comp hF, fun p => hk _, fun p u => ?_, fun ε hε => ?_⟩
    · simp only [Function.comp_apply, hact, hu]
    · obtain ⟨C, hC, hout⟩ := hv ε hε
      exact ⟨s ⁻¹' C, hs.isCompact_preimage hC,
        fun p hp => hout _ fun h => hp (show s _ ∈ C from hproj p ▸ h)⟩⟩
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- The values of a composite. -/
@[simp]
theorem sectionsComp_apply (a : τ.sectionAlgebra) (p : P') :
    (τ.sectionsComp τ' hs F hF hproj hact a).1 p = a.1 (F p) := rfl

/-- Composition commutes with the translations along a homomorphism. -/
theorem sectionsComp_translate {ψ : K →* G} (hsmul : ∀ k p, F (k • p) = ψ k • F p) (k : K)
    (a : τ.sectionAlgebra) :
    τ.sectionsComp τ' hs F hF hproj hact (τ.translate (ψ k) a) =
      τ'.translate k (τ.sectionsComp τ' hs F hF hproj hact a) :=
  Subtype.ext <| funext fun p =>
    show a.1 ((ψ k)⁻¹ • F p) = a.1 (F (k⁻¹ • p)) by rw [hsmul, map_inv]

end Comp

end CompactOperatorBundle

end KTheory

end
