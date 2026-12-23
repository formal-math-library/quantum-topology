/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PushForward.ClassPullback
import Canon.Lemmas.KTheory.PushForward.MoritaPullback
import Canon.Lemmas.KTheory.PushForward.MoritaRelation

/-!
# Morita equivalences and pull-backs

The isomorphism of twisted `K`-groups of a Morita equivalence commutes with pull-backs, and the
pull-back of a pull-back has the isomorphism of the pull-back along the composite.

## Main results

* `KTheory.CompactOperatorBundle.MoritaEquivalence.equiv_pullbackAlong`: pull-backs of classes.
* `KTheory.CompactOperatorBundle.MoritaEquivalence.equiv_pullbackAlong_pullbackAlong`: composites.
-/

noncomputable section

open Topology FurtherNotions.TwistedDegree

namespace KTheory.CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

variable {G X Y Z H₁ H₂ H₃ P₁ P₂ P₃ Q₁ Q₂ Q₃ R₁ R₂ : Type} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃] [CompleteSpace H₃] [Nontrivial H₃]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P₃] [MulAction G P₃] [TopologicalSpace Q₁] [MulAction G Q₁]
  [TopologicalSpace Q₂] [MulAction G Q₂] [TopologicalSpace Q₃] [MulAction G Q₃]
  [TopologicalSpace R₁] [MulAction G R₁] [TopologicalSpace R₂] [MulAction G R₂]

/-- **Products with a class of a point** are pulled back. -/
theorem Pairing.IsProduct.k0Map_left {K S S' A : Type} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K] [TopologicalSpace S] [MulAction G S]
    [TopologicalSpace S'] [MulAction G S'] [TopologicalSpace A] [MulAction G A]
    {σ : CompactOperatorBundle G X H₁ P₁} {σ' : CompactOperatorBundle G Y H₁ Q₁}
    {ρ : CompactOperatorBundle G X K S} {ρ' : CompactOperatorBundle G Y K S'}
    {κ : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) H₂ A}
    {μ : Pairing σ κ ρ EquivariantMap.fst} {μ' : Pairing σ' κ ρ' EquivariantMap.fst} {x u z}
    (h : μ.IsProduct x u z) {f : EquivariantMap G Y X} (hf : IsProperMap f.1) {F : Q₁ → P₁}
    (hF : IsBundleMap σ' (σ.along (.id G)) f.1 F) {F₀ : S' → S}
    (h₀ : IsBundleMap ρ' (ρ.along (.id G)) f.1 F₀) (hl : μ'.left = μ.left) (hr : μ'.right = μ.right)
    (hμ : ∀ p q, F₀ (μ'.frame p q) = μ.frame (F p) q) :
    μ'.IsProduct (hF.k0Map hf x) u (h₀.k0Map hf z) := by
  have hid : IsBundleMap κ (κ.along (.id G)) (Along.mk _) (Along.mk _) :=
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have h' := h.k0Map (μ' := μ') isHomeomorph_fst_punit hF hf hid isProperMap_id h₀ hf hl hr hμ
  rwa [k0Map_id] at h'

/-- Products with a class of a point, for two isomorphic targets. -/
theorem Pairing.IsProduct.k0Map_target {K S S' A : Type} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K] [TopologicalSpace S] [MulAction G S]
    [TopologicalSpace S'] [MulAction G S'] [TopologicalSpace A] [MulAction G A]
    {σ : CompactOperatorBundle G X H₁ P₁} {ρ : CompactOperatorBundle G X K S}
    {ρ' : CompactOperatorBundle G X K S'}
    {κ : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) H₂ A}
    {μ : Pairing σ κ ρ EquivariantMap.fst} {μ' : Pairing σ κ ρ' EquivariantMap.fst} {x u z}
    (h : μ.IsProduct x u z) {F₀ : S' → S} (h₀ : IsBundleMap ρ' (ρ.along (.id G)) (Along.mk _) F₀)
    (hl : μ'.left = μ.left) (hr : μ'.right = μ.right)
    (hμ : ∀ p q, F₀ (μ'.frame p q) = μ.frame p q) :
    μ'.IsProduct x u (h₀.k0Map isProperMap_id z) := by
  have hid : IsBundleMap σ (σ.along (.id G)) (Along.mk _) (Along.mk _) :=
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have h' := h.k0Map_left (μ' := μ') (f := ⟨.id X, fun _ _ => rfl⟩) isProperMap_id hid h₀ hl hr hμ
  exact (congrArg (fun t => μ'.IsProduct t u _) (k0Map_id hid x)).mp h'

/-- The pull-back along a composite, as the pull-back of a pull-back. -/
theorem isBundleMap_pullback_pullback (ρ : CompactOperatorBundle G X H₁ P₁)
    {f : EquivariantMap G Y X} {k : EquivariantMap G Z Y} {n : EquivariantMap G Z X}
    (hn : ∀ z, f.1 (k.1 z) = n.1 z) :
    IsBundleMap (ρ.pullback n) (((ρ.pullback f).pullback k).along (.id G)) (Along.mk _)
      fun q => ⟨(q.1.1, ⟨(k.1 q.1.1, q.1.2), (hn _).trans q.2⟩), rfl⟩ where
  continuous_map := (continuous_fst.comp continuous_subtype_val).prodMk
    (((k.1.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _) |>.subtype_mk _
  proj_map _ := rfl
  map_act _ _ := rfl
  map_smul g q := Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext (k.2 g q.1.1) rfl)))

/-- Products with a class of a point, pulled back in two steps. -/
theorem Pairing.IsProduct.pullbackLeft {K S A : Type} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K] [TopologicalSpace S] [MulAction G S]
    [TopologicalSpace A] [MulAction G A] {σ : CompactOperatorBundle G X H₁ P₁}
    {σ' : CompactOperatorBundle G Y H₁ Q₁} {σ'' : CompactOperatorBundle G Z H₁ R₁}
    {ρ : CompactOperatorBundle G X K S}
    {κ : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) H₂ A}
    {μ : Pairing σ κ ρ EquivariantMap.fst} {f : EquivariantMap G Y X} {k : EquivariantMap G Z Y}
    {n : EquivariantMap G Z X} {F : Q₁ → P₁} {F' : R₁ → Q₁} {E : R₁ → P₁}
    (hF : IsBundleMap σ' σ f.1 F) (hF' : IsBundleMap σ'' σ' k.1 F') {x u z}
    (h : ((μ.pullbackLeft hF).pullbackLeft hF').IsProduct x u z) (hE : IsBundleMap σ'' σ n.1 E)
    (hn : ∀ z, f.1 (k.1 z) = n.1 z) (he : ∀ q, F (F' q) = E q) :
    (μ.pullbackLeft hE).IsProduct x u
      ((isBundleMap_pullback_pullback ρ hn).k0Map isProperMap_id z) :=
  h.k0Map_target _ rfl rfl fun p q => Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext
    (hF'.proj_map p).symm (congrArg (fun r => μ.frame r q) (he p).symm))))

variable [IsTopologicalGroup G] [CompactSpace G]

namespace MoritaEquivalence

section equiv

variable {σ : CompactOperatorBundle G X H₁ P₁} {τ : CompactOperatorBundle G X H₂ P₂}
  (e : MoritaEquivalence σ τ)

/-- The isomorphism of a Morita equivalence takes a class to the one with the same multiple in the
common stabilisation. -/
theorem equiv_eq_iff (x : σ.twistedK) (y : τ.twistedK) :
    e.equiv x = y ↔ ∃ s, e.left.pairing.IsProduct x.1 e.left.unit.1 s ∧
      e.pairing.IsProduct y.1 e.left.unit.1 s := by
  refine ⟨fun h => h ▸ e.exists_isProduct x, fun ⟨s, hx, hy⟩ => ?_⟩
  let z : e.stable.twistedK := ⟨s, hx.augmentation_product⟩
  exact (AddEquiv.symm_apply_eq e.right.equiv).2
    (((e.left.equiv_eq_iff x z).2 hx).trans ((e.right.equiv_eq_iff y z).2 hy).symm)

end equiv

variable {σ : CompactOperatorBundle G X H₁ P₁} {τ : CompactOperatorBundle G X H₂ P₂}
  {σ' : CompactOperatorBundle G Y H₁ Q₁} {τ' : CompactOperatorBundle G Y H₂ Q₂}
  {f : EquivariantMap G Y X} {F₁ : Q₁ → P₁} {F₂ : Q₂ → P₂} (e : MoritaEquivalence σ τ)

/-- The pull-back of a Morita equivalence along an equivariant map. -/
abbrev pullback (f : EquivariantMap G Y X) : MoritaEquivalence (σ.pullback f) (τ.pullback f) :=
  e.pullbackAlong (σ.isBundleMap_pullback f) (τ.isBundleMap_pullback f)

/-- **The isomorphism of a Morita equivalence commutes with pull-back.** -/
theorem equiv_pullbackAlong (h₁ : IsBundleMap σ' σ f.1 F₁) (h₂ : IsBundleMap τ' τ f.1 F₂)
    (hf : IsProperMap f.1) (h₁' : IsBundleMap σ' (σ.along (.id G)) f.1 F₁)
    (h₂' : IsBundleMap τ' (τ.along (.id G)) f.1 F₂) (x : σ.twistedK) :
    (e.pullbackAlong h₁ h₂).equiv (h₁'.twistedMap hf x) = h₂'.twistedMap hf (e.equiv x) := by
  have h₀ : IsBundleMap (e.stable.pullback f) (e.stable.along (.id G)) f.1 fun q => q.1.2 :=
    ⟨continuous_snd.comp continuous_subtype_val, fun q => q.2.symm, fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨s, hx, hy⟩ := (e.equiv_eq_iff x _).1 rfl
  exact ((e.pullbackAlong h₁ h₂).equiv_eq_iff _ _).2 ⟨h₀.k0Map hf s,
    hx.k0Map_left hf h₁' h₀ rfl rfl fun _ _ => rfl, hy.k0Map_left hf h₂' h₀ rfl rfl fun _ _ => rfl⟩

/-- The pull-back along the identity has the same isomorphism. -/
theorem equiv_pullbackAlong_id {i : EquivariantMap G X X} (h₁ : IsBundleMap σ σ i.1 id)
    (h₂ : IsBundleMap τ τ i.1 id) : (e.pullbackAlong h₁ h₂).equiv = e.equiv := by
  obtain rfl : i = ⟨.id X, fun _ _ => rfl⟩ := Subtype.ext <| ContinuousMap.ext fun x => by
    obtain ⟨p, rfl⟩ := σ.surjective_proj x
    exact (h₁.proj_map p).symm
  refine AddEquiv.ext fun x => ?_
  have h := e.equiv_pullbackAlong h₁ h₂ isProperMap_id
    ⟨h₁.continuous_map, h₁.proj_map, h₁.map_act, h₁.map_smul⟩
    ⟨h₂.continuous_map, h₂.proj_map, h₂.map_act, h₂.map_smul⟩ x
  exact (congrArg (e.pullbackAlong h₁ h₂).equiv (Subtype.ext (k0Map_id _ x.1)).symm).trans
    (h.trans (Subtype.ext (k0Map_id _ _)))

/-- **The pull-back of a pull-back** has the isomorphism of the pull-back along the composite. -/
theorem equiv_pullbackAlong_pullbackAlong {σ'' : CompactOperatorBundle G Z H₁ R₁}
    {τ'' : CompactOperatorBundle G Z H₂ R₂} {k : EquivariantMap G Z Y} {K₁ : R₁ → Q₁} {K₂ : R₂ → Q₂}
    (h₁ : IsBundleMap σ' σ f.1 F₁) (h₂ : IsBundleMap τ' τ f.1 F₂) (k₁ : IsBundleMap σ'' σ' k.1 K₁)
    (k₂ : IsBundleMap τ'' τ' k.1 K₂) {n : EquivariantMap G Z X} {E₁ : R₁ → P₁} {E₂ : R₂ → P₂}
    (j₁ : IsBundleMap σ'' σ n.1 E₁) (j₂ : IsBundleMap τ'' τ n.1 E₂)
    (e₁ : ∀ q, F₁ (K₁ q) = E₁ q) (e₂ : ∀ q, F₂ (K₂ q) = E₂ q) :
    ((e.pullbackAlong h₁ h₂).pullbackAlong k₁ k₂).equiv = (e.pullbackAlong j₁ j₂).equiv := by
  have hn (z : Z) : f.1 (k.1 z) = n.1 z := by
    obtain ⟨q, rfl⟩ := σ''.surjective_proj z
    rw [← k₁.proj_map, ← h₁.proj_map, e₁, j₁.proj_map]
  refine AddEquiv.ext fun x => ?_
  obtain ⟨s, hx, hy⟩ := (((e.pullbackAlong h₁ h₂).pullbackAlong k₁ k₂).equiv_eq_iff x _).1 rfl
  exact (((e.pullbackAlong j₁ j₂).equiv_eq_iff _ _).2
    ⟨_, hx.pullbackLeft h₁ k₁ j₁ hn e₁, hy.pullbackLeft h₂ k₂ j₂ hn e₂⟩).symm

end MoritaEquivalence

end KTheory.CompactOperatorBundle
