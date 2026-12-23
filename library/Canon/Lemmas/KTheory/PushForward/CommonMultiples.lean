/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PushForward.PointTwistings
import Canon.Lemmas.KTheory.RestrictionClasses
import Canon.Lemmas.FurtherProofs.PushForward.Pairings.Multiples
import Canon.Lemmas.FurtherProofs.PushForward.Pairings.StableMultiple

/-!
# Push-forwards in common multiples of twistings

A push-forward may be computed after the twistings have been multiplied with twistings of a point.
The results for two such multiples agree, since the multiples have a common multiple.

## Main results

* `KTheory.CompactOperatorBundle.Pairing.exists_of_commonMultiple`: common multiples of a twisting.
* `KTheory.CompactOperatorBundle.exists_multiple_correspondence`: the change of the multiple.
-/

open Set Topology

noncomputable section

namespace KTheory.CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

section multiple

open EquivariantMap

variable {G X Y H H₁ H₂ H' K₁ K₂ K₃ K₄ K₅ P P₁ P₂ P' Q₁ Q₂ Q₃ Q₄ Q₅ : Type} [Group G]
  [TopologicalSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [Unique Y] [MulAction G Y] [ContinuousSMul G Y]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H'] [Nontrivial H']
  [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁] [Nontrivial K₁]
  [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂] [Nontrivial K₂]
  [NormedAddCommGroup K₃] [InnerProductSpace ℂ K₃] [CompleteSpace K₃] [Nontrivial K₃]
  [NormedAddCommGroup K₄] [InnerProductSpace ℂ K₄] [CompleteSpace K₄] [Nontrivial K₄]
  [NormedAddCommGroup K₅] [InnerProductSpace ℂ K₅] [CompleteSpace K₅] [Nontrivial K₅]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P₁] [MulAction G P₁]
  [TopologicalSpace P₂] [MulAction G P₂] [TopologicalSpace P'] [MulAction G P']
  [TopologicalSpace Q₁] [MulAction G Q₁] [TopologicalSpace Q₂] [MulAction G Q₂]
  [TopologicalSpace Q₃] [MulAction G Q₃] [TopologicalSpace Q₄] [MulAction G Q₄]
  [TopologicalSpace Q₅] [MulAction G Q₅]
  {τ : CompactOperatorBundle G X H P} {τ₁ : CompactOperatorBundle G X H₁ P₁}
  {τ₂ : CompactOperatorBundle G X H₂ P₂} {τ' : CompactOperatorBundle G X H' P'}
  {E : CompactOperatorBundle G Y K₁ Q₁} {A : CompactOperatorBundle G Y K₂ Q₂}
  {ρ : CompactOperatorBundle G Y K₃ Q₃} {σ : CompactOperatorBundle G Y K₄ Q₄}
  {W : CompactOperatorBundle G Y K₅ Q₅}

/-- **Two multiples of a twisting** have a common multiple, if the twistings of the point have. -/
theorem Pairing.exists_of_commonMultiple (ν₁ : Pairing τ E τ₁ EquivariantMap.fst)
    (ν : Pairing τ₁ ρ τ' EquivariantMap.fst) (κ : Pairing E ρ W EquivariantMap.fst)
    (ν₂ : Pairing τ A τ₂ EquivariantMap.fst) (α : Pairing A σ W EquivariantMap.fst) :
    ∃ ν' : Pairing τ₂ σ τ' EquivariantMap.fst, ∀ {y y₁ y₂ y' e r w a s},
      ν₁.IsProduct y e y₁ → ν.IsProduct y₁ r y' → κ.IsProduct e r w → ν₂.IsProduct y a y₂ →
      α.IsProduct a s w → ν'.IsProduct y₂ s y' := by
  have hX : IsHomeomorph (EquivariantMap.fst : EquivariantMap G (X × Y) X).1 :=
    (Homeomorph.prodUnique _ _).isHomeomorph
  have hY : IsHomeomorph (EquivariantMap.fst : EquivariantMap G (Y × Y) Y).1 :=
    (Homeomorph.prodUnique _ _).isHomeomorph
  obtain ⟨ν₃, h₃⟩ := exists_isAssociated ν₁ ν κ (g' := EquivariantMap.fst) hY fun _ _ _ => rfl
  obtain ⟨ν₄, h₄⟩ := exists_isAssociated (α.exchange (f' := flip EquivariantMap.fst) fun _ _ => rfl)
    (ν₃.exchange (f' := flip EquivariantMap.fst) fun _ _ => rfl)
    (ν₂.exchange (f' := flip EquivariantMap.fst) fun _ _ => rfl)
    (g' := flip EquivariantMap.fst) (isHomeomorph_flip hX) fun _ _ _ => rfl
  refine ⟨ν₄.exchange fun _ _ => rfl, fun h₁ h₁' hw h₂ hw' => ?_⟩
  have h := IsProduct.assoc h₃ hX h₁ hw h₁'
  exact (IsProduct.assoc h₄ (isHomeomorph_flip hX) (hw'.comm (fun _ _ => rfl) rfl rfl)
    (h₂.comm (fun _ _ => rfl) rfl rfl) (h.comm (fun _ _ => rfl) rfl rfl)).comm
      (fun _ _ => rfl) rfl rfl

end multiple

section stable

variable {G X X' Y₀ Y V V' H F K H₀ K₁ K₂ H' P P' P₀ A₀ P₁ A₁ P₂ A₂ Q₀ Q₁ Q₂ Q₃ : Type} [Group G]
  [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace X'] [MulAction G X'] [ContinuousSMul G X']
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V]
  [AddCommGroup V'] [Module ℝ V'] [TopologicalSpace V'] [T2Space V'] [MulAction G V']
  [ContinuousSMul G V']
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀] [Nontrivial H₀]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H'] [Nontrivial H']
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [Nontrivial F]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
  [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁] [Nontrivial K₁]
  [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂] [Nontrivial K₂]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P'] [MulAction G P']
  [TopologicalSpace P₀] [MulAction G P₀] [TopologicalSpace A₀] [MulAction G A₀]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace A₁] [MulAction G A₁]
  [TopologicalSpace P₂] [MulAction G P₂] [TopologicalSpace A₂] [MulAction G A₂]
  [TopologicalSpace Q₀] [MulAction G Q₀] [TopologicalSpace Q₁] [MulAction G Q₁]
  [TopologicalSpace Q₂] [MulAction G Q₂] [TopologicalSpace Q₃] [MulAction G Q₃]

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SimplyConnectedSpace G]
  [LocallyPathConnectedSpace G] [T2Space X]
  {τ₀ : CompactOperatorBundle G X H P₀} {α₀ : CompactOperatorBundle G Y F A₀}
  {τ₁ : CompactOperatorBundle G X K P₁} {α₁ : CompactOperatorBundle G Y K A₁}
  {τ₂ : CompactOperatorBundle G X K₂ P₂} {α₂ : CompactOperatorBundle G Y K₂ A₂}
  {E : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) K₁ Q₁}
  {A : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) K Q₂}
  {B : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) K Q₃}
  {q : V → ℝ} {q' : V' → ℝ} {S : SpinorModule G V q} {S' : SpinorModule G V' q'}

/-- **Push-forwards in one multiple of the twistings** of a correspondence are push-forwards in a
multiple of others, if these are multiples by twistings of the point with invariant frames. -/
theorem exists_multiple_correspondence (ν₂ : Pairing τ₀ E τ₂ EquivariantMap.fst)
    (μ₂ : Pairing α₀ E α₂ EquivariantMap.fst) (ν₁ : Pairing τ₀ A τ₁ EquivariantMap.fst)
    (μ₁ : Pairing α₀ B α₁ EquivariantMap.fst)
    {a : Q₂} (ha : ∀ g : G, g • a = a) {b : Q₃} (hb : ∀ g : G, g • b = b)
    {T : K₁ →ₗ[ℂ] K →ₗ[ℂ] K}
    (hT : ∀ v v' w w', inner ℂ (T v w) (T v' w') = inner ℂ v v' * inner ℂ w w')
    (hd : (Submodule.span ℂ (range fun q : K₁ × K => T q.1 q.2)).topologicalClosure = ⊤)
    {T' : K →ₗ[ℂ] K →ₗ[ℂ] K}
    (hT' : ∀ v v' w w', inner ℂ (T' v w) (T' v' w') = inner ℂ v v' * inner ℂ w w')
    (hd' : (Submodule.span ℂ (range fun q : K × K => T' q.1 q.2)).topologicalClosure = ⊤)
    {T₂ : K₂ →ₗ[ℂ] K →ₗ[ℂ] K}
    (hT₂ : ∀ v v' w w', inner ℂ (T₂ v w) (T₂ v' w') = inner ℂ v v' * inner ℂ w w')
    (hd₂ : (Submodule.span ℂ (range fun q : K₂ × K => T₂ q.1 q.2)).topologicalClosure = ⊤)
    {e c c' x₀ x₁ x₂ y₀ y₁ y₂}
    (he : E.IsSplitRepresentationClass (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) e)
    (hc : A.IsSplitRepresentationClass (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) c)
    (hc' : B.IsSplitRepresentationClass (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) c')
    (hx₂ : μ₂.IsProduct x₀ e x₂) (hy₂ : ν₂.IsProduct y₀ e y₂)
    (hx₁ : μ₁.IsProduct x₀ c' x₁) (hy₁ : ν₁.IsProduct y₀ c y₁)
    {i : EquivariantMap G X X} {hi : IsProperMap i.1} {j : EquivariantMap G (Y × V) (X × V')}
    {hj : IsOpenEmbedding j.1} {z : equivariantK0 (τ₂.pullback (compFst (V := V') i)).action}
    (h : ∃ κ, τ₂.IsTubularPushforward (compFst (V := V') i) j hj κ S x₂ z)
    (h' : τ₂.IsThomImage i S' (τ₂.pullbackK0 i hi y₂) z) :
    ∃ (Q₀ : Type) (_ : TopologicalSpace Q₀) (_ : MulAction G Q₀)
      (σ₀ : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) K Q₀)
      (c₀ : equivariantK0 σ₀.action) (P : Type) (_ : TopologicalSpace P) (_ : MulAction G P)
      (τ : CompactOperatorBundle G X K P) (ν : Pairing τ₁ σ₀ τ EquivariantMap.fst)
      (y : equivariantK0 τ.action) (A' : Type) (_ : TopologicalSpace A') (_ : MulAction G A')
      (α : CompactOperatorBundle G Y K A') (μ : Pairing α₁ σ₀ α EquivariantMap.fst)
      (x : equivariantK0 α.action) (z : equivariantK0 (τ.pullback (compFst (V := V') i)).action),
      σ₀.IsSplitRepresentationClass (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) c₀ ∧
      ν.IsProduct y₁ c₀ y ∧ μ.IsProduct x₁ c₀ x ∧
      (∃ κ, τ.IsTubularPushforward (compFst (V := V') i) j hj κ S x z) ∧
      τ.IsThomImage i S' (τ.pullbackK0 i hi y) z := by
  have hfst : ∀ {Z : Type} [TopologicalSpace Z] [MulAction G Z], IsHomeomorph (EquivariantMap.fst :
      EquivariantMap G (Z × WithTrivialAction G PUnit.{1}) Z).1 := fun {Z} _ _ =>
    (Homeomorph.prodUnique Z _).isHomeomorph
  obtain ⟨R, _, _, ρ, r, S₀, _, _, σ, s, U, _, _, W, w, κ, α, β, hr, hs, hw, hw₁, hw₂⟩ :=
    exists_commonMultiple E A B ha hb hT hd hT' hd' he hc hc'
  have hr₀ := hr.augmentation_eq_zero
  obtain ⟨P, _, _, τ, ⟨ν⟩⟩ := exists_pairing_of_tensor τ₂ ρ hT₂ hd₂ EquivariantMap.fst hfst
  obtain ⟨A', _, _, α', ⟨μ⟩⟩ := exists_pairing_of_tensor α₂ ρ hT₂ hd₂ EquivariantMap.fst hfst
  obtain ⟨ν', hν'⟩ := Pairing.exists_of_commonMultiple ν₂ ν κ ν₁ α
  obtain ⟨μ', hμ'⟩ := Pairing.exists_of_commonMultiple μ₂ μ κ μ₁ β
  obtain ⟨y, hy⟩ := (ν.existsUnique_isProduct hfst hy₂.augmentation_product hr₀).exists
  obtain ⟨x, hx⟩ := (μ.existsUnique_isProduct hfst hx₂.augmentation_product hr₀).exists
  obtain ⟨z', hz'⟩ := ((ν.comap (compFst (V := V') i)).existsUnique_isProduct hfst
    (Pairing.IsProduct.augmentation_product h') hr₀).exists
  exact ⟨S₀, _, _, σ, s, P, _, _, τ, ν', y, A', _, _, α', μ', x, z', hs,
    hν' hy₂ hy hw hy₁ hw₁, hμ' hx₂ hx hw hx₁ hw₂, IsTubularPushforward.mul ν μ h hx hz',
    IsThomImage.mul ν h' (hy.comap i hi) hz'⟩

end stable

end KTheory.CompactOperatorBundle
