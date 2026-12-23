/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.HomotopyInvariance.MoritaNaturality

/-!
# Composition of Morita equivalences

Morita equivalences can be composed such that the isomorphisms of twisted `K`-groups are composed,
for the equivalences and for all their pull-backs.  So a Morita equivalence over a retract is the
restriction of one over the whole space, as far as isomorphisms of twisted `K`-groups are concerned.

## Main results

* `KTheory.CompactOperatorBundle.MoritaEquivalence.exists_trans`: the composite.
* `KTheory.CompactOperatorBundle.MoritaEquivalence.exists_equiv_restrict_eq`: retracts.
-/

noncomputable section

open Topology

namespace KTheory.CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

namespace Pairing

open EquivariantMap

section bracketing

variable {G X₁ X₂ X₃ X₁₂ X₂₃ X H₁ H₂ H₃ H₁₂ H₂₃ H P₁ P₂ P₃ P₁₂ P₂₃ P : Type}
  [Group G] [TopologicalSpace G]
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X₃] [MulAction G X₃] [ContinuousSMul G X₃]
  [TopologicalSpace X₁₂] [MulAction G X₁₂] [ContinuousSMul G X₁₂]
  [TopologicalSpace X₂₃] [MulAction G X₂₃] [ContinuousSMul G X₂₃]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃] [CompleteSpace H₃] [Nontrivial H₃]
  [NormedAddCommGroup H₁₂] [InnerProductSpace ℂ H₁₂] [CompleteSpace H₁₂] [Nontrivial H₁₂]
  [NormedAddCommGroup H₂₃] [InnerProductSpace ℂ H₂₃] [CompleteSpace H₂₃] [Nontrivial H₂₃]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P₃] [MulAction G P₃] [TopologicalSpace P₁₂] [MulAction G P₁₂]
  [TopologicalSpace P₂₃] [MulAction G P₂₃] [TopologicalSpace P] [MulAction G P]
  {τ₁ : CompactOperatorBundle G X₁ H₁ P₁} {τ₂ : CompactOperatorBundle G X₂ H₂ P₂}
  {τ₃ : CompactOperatorBundle G X₃ H₃ P₃} {τ₁₂ : CompactOperatorBundle G X₁₂ H₁₂ P₁₂}
  {τ₂₃ : CompactOperatorBundle G X₂₃ H₂₃ P₂₃} {τ : CompactOperatorBundle G X H P}
  {f : EquivariantMap G (X₁ × X₂) X₁₂} {g : EquivariantMap G (X₁₂ × X₃) X}
  {f' : EquivariantMap G (X₂ × X₃) X₂₃} {g' : EquivariantMap G (X₁ × X₂₃) X}

/-- **The other bracketing of a triple product**, from right to left. -/
theorem exists_isAssociated_left (μ : Pairing τ₁ τ₂ τ₁₂ f) (μ' : Pairing τ₂ τ₃ τ₂₃ f')
    (ν' : Pairing τ₁ τ₂₃ τ g') (hf : IsHomeomorph f.1)
    (h : ∀ x₁ x₂ x₃, g.1 (f.1 (x₁, x₂), x₃) = g'.1 (x₁, f'.1 (x₂, x₃))) :
    ∃ ν : Pairing τ₁₂ τ₃ τ g, IsAssociated μ ν μ' ν' := by
  obtain ⟨ν, hν⟩ := exists_isAssociated (μ'.exchange (f' := flip f') fun _ _ => rfl)
    (ν'.exchange (f' := flip g') fun _ _ => rfl) (μ.exchange (f' := flip f) fun _ _ => rfl)
    (g' := flip g) (isHomeomorph_flip hf) fun _ _ _ => h _ _ _
  exact ⟨ν.exchange fun _ _ => rfl, fun p q r => (hν.frame_eq r q p).symm,
    fun T => (hν.right_eq T).symm, fun T => (hν.middle_eq T).symm, fun T => (hν.left_eq T).symm⟩

end bracketing

section pullback

variable {G X Y Y₁ Y₂ Y₀ H H₁ H₂ K K₁ K₂ P P₁ P₂ P' Q Q₁ Q₂ : Type}
  [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace Y₁] [MulAction G Y₁] [ContinuousSMul G Y₁]
  [TopologicalSpace Y₂] [MulAction G Y₂] [ContinuousSMul G Y₂]
  [TopologicalSpace Y₀] [MulAction G Y₀] [ContinuousSMul G Y₀]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
  [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁] [Nontrivial K₁]
  [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂] [Nontrivial K₂]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P₁] [MulAction G P₁]
  [TopologicalSpace P₂] [MulAction G P₂] [TopologicalSpace P'] [MulAction G P']
  [TopologicalSpace Q] [MulAction G Q] [TopologicalSpace Q₁] [MulAction G Q₁]
  [TopologicalSpace Q₂] [MulAction G Q₂]
  {σ : CompactOperatorBundle G X H P} {ρ₁ : CompactOperatorBundle G X H₁ P₁}
  {ρ : CompactOperatorBundle G X H₂ P₂} {σ' : CompactOperatorBundle G Y H P'}
  {A : CompactOperatorBundle G Y₁ K₁ Q₁} {B : CompactOperatorBundle G Y₂ K₂ Q₂}
  {C : CompactOperatorBundle G Y₀ K Q} {k : EquivariantMap G (Y₁ × Y₂) Y₀}
  {μ : Pairing σ A ρ₁ EquivariantMap.fst} {ν : Pairing ρ₁ B ρ EquivariantMap.fst}
  {κ : Pairing A B C k} {ν' : Pairing σ C ρ EquivariantMap.fst}

/-- Two bracketings that agree are pulled back to two that agree. -/
theorem IsAssociated.pullbackLeft (h : IsAssociated μ ν κ ν') {f : EquivariantMap G Y X}
    {F : P' → P} (hF : IsBundleMap σ' σ f.1 F) :
    IsAssociated (μ.pullbackLeft hF) (ν.comap f) κ (ν'.pullbackLeft hF) where
  frame_eq p q r := Subtype.ext (Prod.ext rfl (h.frame_eq (F p) q r))
  left_eq := h.left_eq
  middle_eq := h.middle_eq
  right_eq := h.right_eq

end pullback

end Pairing

variable {G X H₁ H₂ H₃ P₁ P₂ P₃ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃] [CompleteSpace H₃] [Nontrivial H₃]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P₃] [MulAction G P₃] {σ : CompactOperatorBundle G X H₁ P₁}
  {τ : CompactOperatorBundle G X H₂ P₂} {υ : CompactOperatorBundle G X H₃ P₃}

/-- The inverse of a Morita equivalence has the inverse isomorphism, on all pull-backs. -/
theorem MoritaEquivalence.equiv_symm_pullbackAlong (e : MoritaEquivalence σ τ) {Y Q₁ Q₂ : Type}
    [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] [TopologicalSpace Q₁] [MulAction G Q₁]
    [TopologicalSpace Q₂] [MulAction G Q₂] {σ' : CompactOperatorBundle G Y H₁ Q₁}
    {τ' : CompactOperatorBundle G Y H₂ Q₂} {f : EquivariantMap G Y X} {F₁ : Q₁ → P₁} {F₂ : Q₂ → P₂}
    (h₁ : IsBundleMap σ' σ f.1 F₁) (h₂ : IsBundleMap τ' τ f.1 F₂) :
    (e.symm.pullbackAlong h₂ h₁).equiv = (e.pullbackAlong h₁ h₂).equiv.symm := by
  refine AddEquiv.ext fun y => ?_
  obtain ⟨x, rfl⟩ := (e.pullbackAlong h₁ h₂).equiv.surjective y
  obtain ⟨s, hx, hy⟩ := ((e.pullbackAlong h₁ h₂).equiv_eq_iff x _).1 rfl
  exact (((e.symm.pullbackAlong h₂ h₁).equiv_eq_iff _ x).2 ⟨s, hy, hx⟩).trans
    (AddEquiv.symm_apply_apply _ x).symm

/-- **Morita equivalences can be composed**, such that the isomorphisms of all their pull-backs are
composed. -/
theorem MoritaEquivalence.exists_trans (e : MoritaEquivalence σ τ) (e' : MoritaEquivalence τ υ) :
    ∃ e'' : MoritaEquivalence σ υ, ∀ {Y Q₁ Q₂ Q₃ : Type} [TopologicalSpace Y] [MulAction G Y]
      [ContinuousSMul G Y] [TopologicalSpace Q₁] [MulAction G Q₁] [TopologicalSpace Q₂]
      [MulAction G Q₂] [TopologicalSpace Q₃] [MulAction G Q₃] {σ' : CompactOperatorBundle G Y H₁ Q₁}
      {τ' : CompactOperatorBundle G Y H₂ Q₂} {υ' : CompactOperatorBundle G Y H₃ Q₃}
      {f : EquivariantMap G Y X} {F₁ : Q₁ → P₁} {F₂ : Q₂ → P₂} {F₃ : Q₃ → P₃}
      (h₁ : IsBundleMap σ' σ f.1 F₁) (h₂ : IsBundleMap τ' τ f.1 F₂) (h₃ : IsBundleMap υ' υ f.1 F₃),
      (e''.pullbackAlong h₁ h₃).equiv =
        (e.pullbackAlong h₁ h₂).equiv.trans (e'.pullbackAlong h₂ h₃).equiv := by
  have hfst : ∀ {Z : Type} [TopologicalSpace Z] [MulAction G Z], IsHomeomorph (EquivariantMap.fst :
      EquivariantMap G (Z × WithTrivialAction G PUnit.{1}) Z).1 := fun {Z} _ _ =>
    (Homeomorph.prodUnique Z _).isHomeomorph
  obtain ⟨K, _, _, _, _, T, hT, hd⟩ := exists_tensorSpace e.left.Space e'.left.Space
  obtain ⟨R, _, _, C, ⟨κ⟩⟩ := exists_pairing_of_tensor e.left.point e'.left.point hT hd
    EquivariantMap.fst hfst
  obtain ⟨c, hκ, hc⟩ := κ.exists_isProduct_one hfst
    e.left.isRepresentationClass_unit.isSplitRepresentationClass_one
    e'.left.isRepresentationClass_unit.isSplitRepresentationClass_one
  obtain ⟨L, _, _, _, _, S, hS, hS'⟩ := exists_tensorSpace e.Fibre e'.left.Space
  obtain ⟨P, _, _, ρ, ⟨ν⟩⟩ := exists_pairing_of_tensor e.stable e'.left.point hS hS'
    EquivariantMap.fst hfst
  let α : Pairing e'.left.point e.left.point C EquivariantMap.fst :=
    κ.exchange fun _ _ => Subsingleton.elim _ _
  obtain ⟨μ₁, hμ₁⟩ := Pairing.exists_isAssociated e.left.pairing ν κ (g' := EquivariantMap.fst) hfst
    fun _ _ _ => rfl
  obtain ⟨μ₂, hμ₂⟩ := Pairing.exists_isAssociated e.pairing ν κ (g' := EquivariantMap.fst) hfst
    fun _ _ _ => rfl
  obtain ⟨ν', hν'⟩ := Pairing.exists_isAssociated_left (g := EquivariantMap.fst) e'.left.pairing α
    μ₂ hfst fun _ _ _ => rfl
  obtain ⟨μ₃, hμ₃⟩ := Pairing.exists_isAssociated e'.pairing ν' α (g' := EquivariantMap.fst) hfst
    fun _ _ _ => rfl
  obtain ⟨p, π, W, -, -, -, hW⟩ :=
    IsSplitRepresentationClass.exists_isRepresentationClass (c := ⟨c, hc.augmentation_eq_zero⟩) hc
  let s : Stabilization σ ρ :=
    { Space := K
      Frames := R
      point := C
      frame := p
      character := W
      unit := _
      isRepresentationClass_unit := hW
      pairing := μ₁ }
  refine ⟨{ Fibre := L, Frames := P, stable := ρ, left := s, pairing := μ₃ },
    fun {Y} {_ _ _} _ _ _ _ _ _ _ _ _ {_ _ _ f _ _ _} h₁ h₂ h₃ => AddEquiv.ext fun x => ?_⟩
  have hκ' : α.IsProduct e'.left.unit.1 e.left.unit.1 c := hκ.comm (fun _ _ => rfl) rfl rfl
  obtain ⟨s₁, hx₁, hy₁⟩ := ((e.pullbackAlong h₁ h₂).equiv_eq_iff x _).1 rfl
  obtain ⟨s₂, hy₂, hz₂⟩ :=
    ((e'.pullbackAlong h₂ h₃).equiv_eq_iff ((e.pullbackAlong h₁ h₂).equiv x) _).1 rfl
  obtain ⟨w, hw⟩ := ((ν.comap f).existsUnique_isProduct hfst hx₁.augmentation_product
    e'.left.unit.2).exists
  obtain ⟨w', hw'⟩ := ((ν'.comap f).existsUnique_isProduct hfst hy₂.augmentation_product
    e.left.unit.2).exists
  have a₁ := Pairing.IsProduct.assoc (hμ₁.pullbackLeft h₁) hfst hx₁ hκ hw
  have a₂ := Pairing.IsProduct.assoc (hμ₂.pullbackLeft h₂) hfst hy₁ hκ hw
  have a₂' := Pairing.IsProduct.assoc (hν'.pullbackLeft h₂) hfst hy₂ hκ' hw'
  obtain rfl := a₂.unique a₂'
  exact (MoritaEquivalence.equiv_eq_iff _ _ _).2
    ⟨w, a₁, Pairing.IsProduct.assoc (hμ₃.pullbackLeft h₃) hfst hz₂ hκ' hw'⟩

section retract

variable {T S Q₀ Q₁ : Type} [TopologicalSpace T] [MulAction G T] [ContinuousSMul G T]
  [TopologicalSpace S] [MulAction G S] [TopologicalSpace Q₀] [MulAction G Q₀] [TopologicalSpace Q₁]
  [MulAction G Q₁] {σ' : CompactOperatorBundle G T H₁ S} {ρ₀ : CompactOperatorBundle G T H₂ Q₀}
  {ρ₁ : CompactOperatorBundle G T H₂ Q₁} {r : EquivariantMap G T X} {s : EquivariantMap G X T}
  {R₁ : S → P₁} {R₂ : Q₀ → P₂} {S₁ : P₁ → S} {S₂ : P₂ → Q₀} {T₂ : P₂ → Q₁}

/-- **Morita equivalences over a retract are restrictions**, up to the isomorphisms of all their
pull-backs, if the twisting of the whole space is Morita equivalent to the pull-back of the one of
the retract. -/
theorem MoritaEquivalence.exists_equiv_restrict_eq (hR₁ : IsBundleMap σ' σ r.1 R₁)
    (hR₂ : IsBundleMap ρ₀ τ r.1 R₂) (hS₁ : IsBundleMap σ σ' s.1 S₁) (hS₂ : IsBundleMap τ ρ₀ s.1 S₂)
    (hT : IsBundleMap τ ρ₁ s.1 T₂) (h₁ : ∀ p, R₁ (S₁ p) = p) (h₂ : ∀ p, R₂ (S₂ p) = p)
    (e₀ : MoritaEquivalence ρ₀ ρ₁) (e : MoritaEquivalence σ τ) :
    ∃ θ : MoritaEquivalence σ' ρ₁, ∀ {Y A B : Type} [TopologicalSpace Y] [MulAction G Y]
      [ContinuousSMul G Y] [TopologicalSpace A] [MulAction G A] [TopologicalSpace B] [MulAction G B]
      {α : CompactOperatorBundle G Y H₁ A} {β : CompactOperatorBundle G Y H₂ B}
      {k : EquivariantMap G Y X} {K₁ : A → P₁} {K₂ : B → P₂} (k₁ : IsBundleMap α σ k.1 K₁)
      (k₂ : IsBundleMap β τ k.1 K₂),
      ((θ.pullbackAlong hS₁ hT).pullbackAlong k₁ k₂).equiv = (e.pullbackAlong k₁ k₂).equiv := by
  obtain ⟨e', he'⟩ := e.exists_trans (e₀.pullbackAlong hS₂ hT).symm
  obtain ⟨θ, hθ⟩ := (e'.pullbackAlong hR₁ hR₂).exists_trans e₀
  refine ⟨θ, fun {Y A B} _ _ _ _ _ _ _ {α β k K₁ K₂} k₁ k₂ => ?_⟩
  let n : EquivariantMap G Y T :=
    ⟨s.1.comp k.1, fun g y => (congrArg s.1 (k.2 g y)).trans (s.2 g _)⟩
  have n₁ : IsBundleMap α σ' n.1 fun q => S₁ (K₁ q) :=
    ⟨hS₁.continuous_map.comp k₁.continuous_map, fun q => (hS₁.proj_map _).trans
      (congrArg s.1 (k₁.proj_map q)), fun q u => (congrArg S₁ (k₁.map_act q u)).trans
        (hS₁.map_act _ u), fun g q => (congrArg S₁ (k₁.map_smul g q)).trans (hS₁.map_smul g _)⟩
  have n₀ : IsBundleMap β ρ₀ n.1 fun q => S₂ (K₂ q) :=
    ⟨hS₂.continuous_map.comp k₂.continuous_map, fun q => (hS₂.proj_map _).trans
      (congrArg s.1 (k₂.proj_map q)), fun q u => (congrArg S₂ (k₂.map_act q u)).trans
        (hS₂.map_act _ u), fun g q => (congrArg S₂ (k₂.map_smul g q)).trans (hS₂.map_smul g _)⟩
  have n₂ : IsBundleMap β ρ₁ n.1 fun q => T₂ (K₂ q) :=
    ⟨hT.continuous_map.comp k₂.continuous_map, fun q => (hT.proj_map _).trans
      (congrArg s.1 (k₂.proj_map q)), fun q u => (congrArg T₂ (k₂.map_act q u)).trans
        (hT.map_act _ u), fun g q => (congrArg T₂ (k₂.map_smul g q)).trans (hT.map_smul g _)⟩
  rw [θ.equiv_pullbackAlong_pullbackAlong hS₁ hT k₁ k₂ n₁ n₂ (fun _ => rfl) fun _ => rfl,
    hθ n₁ n₀ n₂, e'.equiv_pullbackAlong_pullbackAlong hR₁ hR₂ n₁ n₀ k₁ k₂ (fun q => h₁ (K₁ q))
      fun q => h₂ (K₂ q), he' k₁ k₂ k₂, MoritaEquivalence.equiv_symm_pullbackAlong,
    e₀.equiv_pullbackAlong_pullbackAlong hS₂ hT k₂ k₂ n₀ n₂ (fun _ => rfl) fun _ => rfl]
  exact AddEquiv.ext fun x =>
    (e₀.pullbackAlong n₀ n₂).equiv.apply_symm_apply ((e.pullbackAlong k₁ k₂).equiv x)

end retract

end KTheory.CompactOperatorBundle
