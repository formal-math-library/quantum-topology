/-
Two four-orbifolds with ends, glued along a neck with one generator.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Glued
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.SeenParts

/-!
# Gluing of four-orbifolds which see homology

## Main result

* `FurtherProofs.Orbifold.IsMarkedSpace.exists_glued`: two four-orbifolds with ends are glued
  along a neck with one generator; the result sees what both parts see.
-/

open scoped Manifold Quaternion
open Function Set

namespace FurtherProofs.Orbifold

open SliceType
open InstantonKnot.Join (IsCut)

variable {ι₁ ι₂ κ₁ κ₂ : Type} [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂] [DecidableEq ι₁]
  [DecidableEq ι₂] [DecidableEq κ₁] [DecidableEq κ₂]
  {N₁ : ι₁ → ModTwoSlice} {N₂ : ι₂ → ModTwoSlice} {N₁' : κ₁ → ModTwoSlice}
  {N₂' : κ₂ → ModTwoSlice} {K : ModTwoSlice} {M₁ M₂ : Type} [TopologicalSpace M₁] [T2Space M₁]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M₁] [TopologicalSpace M₂] [T2Space M₂]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M₂] {T₁ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M₁ 4}
  {T₂ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M₂ 4} {F₁ : QuaternionBundle T₁} {F₂ : QuaternionBundle T₂}
  {e₁ : ∀ i, OpenPartialHomeomorph (ℝ × (datum (N₁ i)).Slice) M₁}
  {e₁' : ∀ k, OpenPartialHomeomorph (ℝ × (datum (N₁' k)).Slice) M₁}
  {e₂ : ∀ i, OpenPartialHomeomorph (ℝ × (datum (N₂ i)).Slice) M₂}
  {e₂' : ∀ k, OpenPartialHomeomorph (ℝ × (datum (N₂' k)).Slice) M₂} {m₁ m₁' m₂ m₂'}
  {c₁ : OpenPartialHomeomorph (ℝ × (datum K).Slice) M₁}
  {c₂ : OpenPartialHomeomorph (ℝ × (datum K).Slice) M₂} {n} {U₁ V₁ : Set M₁} {U₂ V₂ : Set M₂}

/-- **Two four-orbifolds are glued** along a neck with one generator: the part of the first one
before its neck `c₁`, and the part of the second one after its neck `c₂`. -/
theorem IsMarkedSpace.exists_glued (h₁ : IsMarkedSpace F₁ e₁ e₁' m₁ m₁')
    (h₂ : IsMarkedSpace F₂ e₂ e₂' m₂ m₂') (hc₁ : IsMark F₁ K c₁ n) (hc₂ : IsMark F₂ K c₂ n)
    (hUV₁ : IsCut (fun _ : Unit => c₁) (fun k => k.elim :
      ∀ k, OpenPartialHomeomorph (ℝ × (datum (noSlice k : ModTwoSlice)).Slice) M₁) U₁ V₁)
    (hUV₂ : IsCut (fun _ : Unit => c₂) (fun k => k.elim :
      ∀ k, OpenPartialHomeomorph (ℝ × (datum (noSlice k : ModTwoSlice)).Slice) M₂) U₂ V₂)
    (he₁ : ∀ i, (e₁ i).target ⊆ U₁ \ c₁.target) (he₁' : ∀ k, (e₁' k).target ⊆ U₁ \ c₁.target)
    (he₂ : ∀ i, (e₂ i).target ⊆ V₂ \ c₂.target) (he₂' : ∀ k, (e₂' k).target ⊆ V₂ \ c₂.target)
    -- each component of a stratum of the first part has an end
    (hs : ∀ V : Set M₁, (∀ x ∈ U₁ ∪ c₁.target, IsClopenOnStratumAt (𝓘(ℝ, ℝ).prod (𝓡 3)) V x) →
      (V ∩ (U₁ ∪ c₁.target)).Nonempty →
        ∃ y ∈ V, (∃ i, y ∈ (e₁ i).target) ∨ ∃ k, y ∈ (e₁' k).target)
    (hK : Nat.card K.Generator = 1) {a₁ : ∀ i, (N₁ i).Generator → ZMod 2}
    {a₂ : ∀ i, (N₂ i).Generator → ZMod 2} {φ₁ : ∀ k, (N₁' k).Generator → ZMod 2}
    {φ₂ : ∀ k, (N₂' k).Generator → ZMod 2} (ha₁ : ∀ i, (N₁ i).IsCycle (a₁ i))
    (ha₂ : ∀ i, (N₂ i).IsCycle (a₂ i)) (hφ₁ : ∀ k, (N₁' k).IsCocycle (φ₁ k))
    (hφ₂ : ∀ k, (N₂' k).IsCocycle (φ₂ k))
    (s₁ : F₁.SeesModTwo (fun i => e₁ i) (fun k => e₁' k) m₁ m₁' a₁ φ₁)
    (s₂ : F₂.SeesModTwo (fun i => e₂ i) (fun k => e₂' k) m₂ m₂' a₂ φ₂) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M)
      (_ : OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M) (T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4)
      (F : QuaternionBundle T) (j₁ : OpenPartialHomeomorph M₁ M) (j₂ : OpenPartialHomeomorph M₂ M)
      (e : ∀ i, OpenPartialHomeomorph (ℝ × (datum (Sum.elim N₁ N₂ i)).Slice) M)
      (e' : ∀ k, OpenPartialHomeomorph (ℝ × (datum (Sum.elim N₁' N₂' k)).Slice) M)
      (m : ∀ i, ℝ × (datum (Sum.elim N₁ N₂ i)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
      (m' : ∀ k, ℝ × (datum (Sum.elim N₁' N₂' k)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]),
      j₁.source = U₁ ∪ c₁.target ∧ j₂.source = V₂ ∪ c₂.target ∧
      F₁.AgreesAlong F.toMetricBundle j₁ ∧ F₂.AgreesAlong F.toMetricBundle j₂ ∧
      j₁.target ∪ j₂.target = univ ∧ (∀ x ∈ j₁.source, ∀ y ∈ j₂.source,
        j₁ x = j₂ y ↔ ∃ p ∈ c₁.source, c₁ p = x ∧ c₂ p = y) ∧
      (∀ i, e (.inl i) = (e₁ i).trans j₁) ∧ (∀ i, e (.inr i) = (e₂ i).trans j₂) ∧
      (∀ k, e' (.inl k) = (e₁' k).trans j₁) ∧ (∀ k, e' (.inr k) = (e₂' k).trans j₂) ∧
      IsMarkedSpace F e e' m m' ∧
      F.SeesModTwo (fun i => e i) (fun k => e' k) m m' (Sum.rec a₁ a₂) (Sum.rec φ₁ φ₂) := by
  have := K.connectedSpace
  -- the empty families of ends on the other side of each neck
  have h₁' := (IsMarkedSpace.of_reindex (.sumEmpty ι₁ Empty) (.sumEmpty κ₁ Empty)
    (N := Sum.elim N₁ noSlice) (N' := Sum.elim N₁' noSlice) (e := Sum.rec e₁ fun i => i.elim)
    (e' := Sum.rec e₁' fun k => k.elim) (m := Sum.rec m₁ fun i => i.elim)
    (m' := Sum.rec m₁' fun k => k.elim) h₁).isMarkedCut hc₁ hUV₁ he₁ (fun i => i.elim) he₁'
      fun k => k.elim
  have h₂' := (IsMarkedSpace.of_reindex (.emptySum Empty ι₂) (.emptySum Empty κ₂)
    (N := Sum.elim noSlice N₂) (N' := Sum.elim noSlice N₂') (e := Sum.rec (fun i => i.elim) e₂)
    (e' := Sum.rec (fun k => k.elim) e₂') (m := Sum.rec (fun i => i.elim) m₂)
    (m' := Sum.rec (fun k => k.elim) m₂') h₂).isMarkedCut hc₂ hUV₂ (fun i => i.elim) he₂
      (fun k => k.elim) he₂'
  obtain ⟨M, _, _, _, T, F, j₁, j₂, hj₁, hj₂, hF₁, hF₂, hM, hj, h⟩ := h₁'.exists_glued h₂'
    fun V hV hne => by
      obtain ⟨y, hy, h3⟩ := hs V hV hne
      exact ⟨y, hy, h3.imp (fun ⟨i, hi⟩ => ⟨.inl i, hi⟩) fun ⟨k, hk⟩ => ⟨.inl k, hk⟩⟩
  refine ⟨M, _, ‹_›, _, T, F, j₁, j₂, _, _, _, _, hj₁, hj₂, hF₁, hF₂, hM, hj, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, h.toIsMarkedSpace, ?_⟩
  have hc : c₁.source = c₂.source := (hUV₁.source_eq ()).trans (hUV₂.source_eq ()).symm
  exact h.seesModTwo_glued h₁' h₂' hj₁ hj₂ hF₁ hF₂ (fun p hp =>
      (hj _ (hj₁.ge (.inr (c₁.map_source hp))) _ (hj₂.ge (.inr (c₂.map_source (hc.le hp))))).2
        ⟨p, hp, rfl, rfl⟩)
    (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => ⟨rfl, rfl⟩)
    (fun _ _ => ⟨rfl, rfl⟩) hK ha₁ ha₂ hφ₁ hφ₂
    (.of_reindex (.sumEmpty ι₁ Empty) (.sumEmpty κ₁ Empty) (Sum.rec ha₁ fun i => i.elim)
      (Sum.rec hφ₁ fun k => k.elim) s₁)
    (.of_reindex (.emptySum Empty ι₂) (.emptySum Empty κ₂) (Sum.rec (fun i => i.elim) ha₂)
      (Sum.rec (fun k => k.elim) hφ₂) s₂)

end FurtherProofs.Orbifold
