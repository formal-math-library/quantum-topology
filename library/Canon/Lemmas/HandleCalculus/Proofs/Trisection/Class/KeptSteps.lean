/-
Flow maps and births on one side keep the class.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Class.Push
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Class.SideBirth
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Class.Uniqueness

/-!
# Flow maps and births on one side keep the class

A step by a flow map, and a birth of indices zero and one or of indices three and four, keep the
class of a generic field.

## Main results

* `HandleCalculus.Trisect.keepsClass_fieldImage`: flow maps.
* `HandleCalculus.Trisect.keepsClass_of_isBirth_side`: births on one side of the level.
-/

noncomputable section

open Set Canon HandleCalculus.Cerf
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {X Y : M → EuclideanSpace ℝ (Fin 4)}

/-- A flow map keeps the class. -/
theorem keepsClass_fieldImage (o : Manifold.Orientation (𝓡 4) M) (hX : IsGenericField X)
    {ψ : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M} (hψ : IsFlowMap ψ) : KeepsClass o X (fieldImage ψ X) := by
  obtain ⟨T, φ, N, hN, hT⟩ := exists_isFieldTriple o.toOther hX
  obtain ⟨φ', N', hN', T', hT', hc⟩ := hT.exists_push hN hψ o
  exact ⟨T, T', ⟨φ, N, hN, hT⟩, ⟨φ', N', hN', hT'⟩, .of_isCarried hc⟩

/-- A birth of indices zero and one below the level of a node, or of indices three and four above
it and an upper cut, keeps the class. -/
theorem keepsClass_of_isBirth_side (o : Manifold.Orientation (𝓡 4) M) {f g : M → ℝ} {j : ℕ}
    {a c : ℝ} {ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4))} {φ : ℝ → M → M} {N : Node M}
    {h : M → ℝ} (hf : IsMorseFunction (𝓡 4) f) (hg : IsMorseFunction (𝓡 4) g)
    (hX : IsPseudoGradient f X) (hY : IsPseudoGradient g Y)
    (hb : IsBirth (n := 3) f g j a c ψ) (hout : ∀ x ∉ ψ.source, Y x = X x)
    (hN : IsFieldNode X φ N) (hYg : IsGenericField Y)
    (hside : (j = 0 ∧ closure ψ.source ⊆ N.low) ∨ (j = 3 ∧ ∃ k, IsFlowCut X k ∧
      (∀ p i, IsLinearZero X p i → (k p < 0 ↔ i ≤ 2)) ∧
      closure ψ.source ⊆ {x | 0 < N.cut x ∧ 0 < k x}))
    (hcut : IsFlowCut Y h) (hneg : ∀ p i, IsLinearZero Y p i → (h p < 0 ↔ i ≤ 1))
    (hh : ∀ x, (j ≠ 1 ∨ x ∉ ψ.source) → h x = N.cut x) : KeepsClass o X Y := by
  obtain rfl : h = N.cut := funext fun x => hh x (.inl (by
    rcases hside with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num))
  obtain ⟨T, hT⟩ := exists_isTubedTriple o.toOther hf hX hN
  obtain ⟨φ', N', hN', T', hT', hc⟩ :=
    hT.exists_birth_side hf hg hX hY hb hout hN hYg hside hcut hneg o
  exact ⟨T, T', ⟨φ, N, hN, hT⟩, ⟨φ', N', hN', hT'⟩, .of_isCarried hc⟩

end HandleCalculus.Trisect

end
