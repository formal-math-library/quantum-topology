/-
Null Y-graphs which give the same surgery as other solid tori.
-/
import Canon.Clasper.NullMove
import Canon.Lemmas.Clasper.ClasperSum
import Canon.Lemmas.Clasper.FramedSurgeryResult

/-!
# Fission into null Y-graphs

A clasper splits into Y-graphs near it when the surgery along the Y-graphs has the same result as
the surgery along the clasper, whatever surgery is made away from it.

## Main definitions and results

* `FurtherNotions.NullFission.IsNullFission`
* `FurtherNotions.NullFission.IsNullFission.sum`: two claspers with disjoint neighbourhoods.
-/

open Set Metric Clasper
open scoped Manifold ContDiff

namespace FurtherNotions.NullFission

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The Y-graphs `S v`, which are null claspers for the knot `K`, with solid tori `θ v` in disjoint
neighbourhoods `V v` in the set `U`, **split** the solid tori `κ`: a result of the surgery along `κ`
and solid tori `μ` outside of `U` is one of the surgery along the `θ v` and `μ`, and nothing changes
outside of `U`. -/
structure IsNullFission (K : Knot.Link (𝓡 3) M 1) (U : Set M) {α β : Type} (κ : α → ℝ × ℂ → M)
    (S : β → GraphClasper o K.carrier) (V : β → Set M)
    (θ : ∀ v, Fin (S v).numEdges × Bool → ℝ × ℂ → M) : Prop where
  isYGraph : ∀ v, (S v).IsYGraph
  isNullClasper : ∀ v, (S v).IsNullClasper K
  isSurgeryTube : ∀ v, (S v).IsSurgeryTube (V v) (θ v)
  subset : ∀ v, V v ⊆ U
  disjoint : Pairwise fun v w => Disjoint (V v) (V w)
  exists_isFramedSurgery : ∀ {ι : Type} {μ : ι → ℝ × ℂ → M} {M' : Type} [TopologicalSpace M']
    [T2Space M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
    {o' : Manifold.Orientation (𝓡 3) M'} {f : M → M'} {ν : ι ⊕ α → ℝ × ℂ → M'},
    (∀ i, ∀ q ∈ (univ : Set ℝ) ×ˢ closedBall (0 : ℂ) 1, μ i q ∉ U) →
    IsFramedSurgery o (Sum.elim μ κ) o' f ν →
    ∃ f' ν', IsFramedSurgery o (Sum.elim μ fun x : Σ v, Fin (S v).numEdges × Bool => θ x.1 x.2)
      o' f' ν' ∧ ∀ p ∉ U, f' p = f p

variable {K : Knot.Link (𝓡 3) M 1} {U U₁ U₂ : Set M} {α α₁ α₂ β β₁ β₂ : Type}
  {κ : α → ℝ × ℂ → M} {κ₁ : α₁ → ℝ × ℂ → M} {κ₂ : α₂ → ℝ × ℂ → M}
  {S : β → GraphClasper o K.carrier} {S₁ : β₁ → GraphClasper o K.carrier}
  {S₂ : β₂ → GraphClasper o K.carrier} {V : β → Set M} {V₁ : β₁ → Set M} {V₂ : β₂ → Set M}
  {θ : ∀ v, Fin (S v).numEdges × Bool → ℝ × ℂ → M}
  {θ₁ : ∀ v, Fin (S₁ v).numEdges × Bool → ℝ × ℂ → M}
  {θ₂ : ∀ v, Fin (S₂ v).numEdges × Bool → ℝ × ℂ → M}

/-- A surgery with its solid tori numbered in another way. -/
theorem exists_isFramedSurgery_of_equiv {M' : Type} [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
    {o' : Manifold.Orientation (𝓡 3) M'} {f : M → M'} {ν : α → ℝ × ℂ → M'}
    (h : IsFramedSurgery o κ o' f ν) (e : α₁ ≃ α) (hκ : ∀ x, κ₁ x = κ (e x)) :
    ∃ ν', IsFramedSurgery o κ₁ o' f ν' := by
  obtain rfl : κ₁ = fun x => κ (e x) := funext hκ
  exact ⟨_, h.reindex e⟩

/-- No solid tori split into no Y-graphs. -/
theorem IsNullFission.of_isEmpty [IsEmpty α] [IsEmpty β] : IsNullFission K U κ S V θ where
  isYGraph := isEmptyElim
  isNullClasper := isEmptyElim
  isSurgeryTube := isEmptyElim
  subset := isEmptyElim
  disjoint := isEmptyElim
  exists_isFramedSurgery {ι μ M'} _ _ _ _ {o' f ν} _ hf := by
    obtain ⟨ν', h'⟩ := exists_isFramedSurgery_of_equiv
      (κ₁ := Sum.elim μ fun x : Σ v, Fin (S v).numEdges × Bool => θ x.1 x.2) hf
      ((Equiv.refl ι).sumCongr (Equiv.equivOfIsEmpty _ _)) (Sum.rec (fun _ => rfl) isEmptyElim)
    exact ⟨f, ν', h', fun _ _ => rfl⟩

/-- The solid tori may be numbered in another way. -/
theorem IsNullFission.of_equiv (h : IsNullFission K U κ₁ S V θ) (e : α₁ ≃ α)
    (hκ : ∀ x, κ₁ x = κ (e x)) : IsNullFission K U κ S V θ where
  isYGraph := h.isYGraph
  isNullClasper := h.isNullClasper
  isSurgeryTube := h.isSurgeryTube
  subset := h.subset
  disjoint := h.disjoint
  exists_isFramedSurgery {ι μ M'} _ _ _ _ {o' f ν} hμ hf := by
    obtain ⟨ν', h'⟩ := exists_isFramedSurgery_of_equiv (κ₁ := Sum.elim μ κ₁) hf
      ((Equiv.refl ι).sumCongr e) (Sum.rec (fun _ => rfl) hκ)
    exact h.exists_isFramedSurgery hμ h'

/-- The Y-graphs may be numbered in another way. -/
theorem IsNullFission.comp (h : IsNullFission K U κ S V θ) (e : β₁ ≃ β) :
    IsNullFission K U κ (fun v => S (e v)) (fun v => V (e v)) fun v => θ (e v) where
  isYGraph v := h.isYGraph (e v)
  isNullClasper v := h.isNullClasper (e v)
  isSurgeryTube v := h.isSurgeryTube (e v)
  subset v := h.subset (e v)
  disjoint v w hvw := h.disjoint (e.injective.ne hvw)
  exists_isFramedSurgery {ι μ M'} _ _ _ _ {o' f ν} hμ hf := by
    obtain ⟨f', ν', h', hf'⟩ := h.exists_isFramedSurgery hμ hf
    obtain ⟨ν'', h''⟩ := exists_isFramedSurgery_of_equiv
      (κ₁ := Sum.elim μ fun x : Σ v, Fin (S (e v)).numEdges × Bool => θ (e x.1) x.2) h'
      ((Equiv.refl ι).sumCongr (Equiv.sigmaCongrLeft (β := fun v => Fin (S v).numEdges × Bool) e))
      (Sum.rec (fun _ => rfl) fun _ => rfl)
    exact ⟨f', ν'', h'', hf'⟩

/-- Two claspers with disjoint neighbourhoods are split one after the other. -/
theorem IsNullFission.sum (h₁ : IsNullFission K U₁ κ₁ S₁ V₁ θ₁)
    (h₂ : IsNullFission K U₂ κ₂ S₂ V₂ θ₂) (hd : Disjoint U₁ U₂)
    (hκ₂ : ∀ x, ∀ q ∈ (univ : Set ℝ) ×ˢ closedBall (0 : ℂ) 1, κ₂ x q ∈ U₂) :
    IsNullFission K (U₁ ∪ U₂) (Sum.elim κ₁ κ₂) (Sum.elim S₁ S₂) (Sum.elim V₁ V₂)
      (Sum.rec θ₁ θ₂) where
  isYGraph := Sum.rec h₁.isYGraph h₂.isYGraph
  isNullClasper := Sum.rec h₁.isNullClasper h₂.isNullClasper
  isSurgeryTube := Sum.rec h₁.isSurgeryTube h₂.isSurgeryTube
  subset := Sum.rec (fun v => (h₁.subset v).trans subset_union_left)
    fun v => (h₂.subset v).trans subset_union_right
  disjoint := by
    rintro (v | v) (w | w) hvw
    · exact h₁.disjoint fun e => hvw (congrArg _ e)
    · exact hd.mono (h₁.subset v) (h₂.subset w)
    · exact hd.symm.mono (h₂.subset v) (h₁.subset w)
    · exact h₂.disjoint fun e => hvw (congrArg _ e)
  exists_isFramedSurgery {ι μ M'} _ _ _ _ {o' f ν} hμ hf := by
    obtain ⟨ν₁, hf₁⟩ := exists_isFramedSurgery_of_equiv (κ₁ := Sum.elim (Sum.elim μ κ₂) κ₁) hf
      ((Equiv.sumAssoc _ _ _).trans ((Equiv.refl _).sumCongr (Equiv.sumComm _ _)))
      (Sum.rec (Sum.rec (fun _ => rfl) fun _ => rfl) fun _ => rfl)
    obtain ⟨f₁, ν₂, hf₂, he₁⟩ := h₁.exists_isFramedSurgery (Sum.rec
      (fun i q hq h => hμ i q hq (.inl h)) fun x q hq h => disjoint_left.1 hd h (hκ₂ x q hq)) hf₁
    obtain ⟨ν₃, hf₃⟩ := exists_isFramedSurgery_of_equiv (κ₁ := Sum.elim (Sum.elim μ
      fun x : Σ v, Fin (S₁ v).numEdges × Bool => θ₁ x.1 x.2) κ₂) hf₂
      ((Equiv.sumAssoc _ _ _).trans (((Equiv.refl _).sumCongr (Equiv.sumComm _ _)).trans
        (Equiv.sumAssoc _ _ _).symm)) (Sum.rec (Sum.rec (fun _ => rfl) fun _ => rfl) fun _ => rfl)
    obtain ⟨f₂, ν₄, hf₄, he₂⟩ := h₂.exists_isFramedSurgery (Sum.rec
      (fun i q hq h => hμ i q hq (.inr h)) fun x q hq h => disjoint_left.1 hd (h₁.subset x.1
        ((h₁.isSurgeryTube x.1).apply_mem x.2 q.1 (mem_closedBall_zero_iff.1 hq.2))) h) hf₃
    obtain ⟨ν₅, hf₅⟩ := exists_isFramedSurgery_of_equiv (κ₁ := Sum.elim μ
      fun x : Σ v, Fin (Sum.elim S₁ S₂ v).numEdges × Bool =>
        (Sum.rec θ₁ θ₂ x.1 : Fin (Sum.elim S₁ S₂ x.1).numEdges × Bool → ℝ × ℂ → M) x.2) hf₄
      (((Equiv.refl _).sumCongr (Equiv.sumSigmaDistrib _)).trans (Equiv.sumAssoc _ _ _).symm) (by
        rintro (i | ⟨v | v, x⟩) <;> rfl)
    exact ⟨f₂, ν₅, hf₅, fun p hp => (he₂ p fun h => hp (.inr h)).trans
      (he₁ p fun h => hp (.inl h))⟩

end FurtherNotions.NullFission
