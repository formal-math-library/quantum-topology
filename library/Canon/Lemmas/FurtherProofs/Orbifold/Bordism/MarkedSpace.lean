/-
Ends of four-orbifolds which are numbered in another way, and cuts along one neck.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Marks

/-!
# Numberings of the ends of four-orbifolds

## Main results

* `FurtherProofs.Orbifold.IsMarkedSpace.reindex`: other numberings of the ends.
* `FurtherProofs.Orbifold.IsMarkedSpace.isMarkedCut`: **one neck** with the ends on its two sides.
-/

open scoped Manifold Quaternion
open Function Set

namespace FurtherProofs.Orbifold

open SliceType
open InstantonKnot.Join (IsCut)

variable {𝒮 : Type*} [SliceType 𝒮] {M : Type} [TopologicalSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T}

section Reindex

variable {ι κ ι' κ' : Type} {f : ι' ≃ ι} {f' : κ' ≃ κ}

/-- The ends may be numbered in another way. -/
theorem IsMarkedSpace.reindex {N : ι → 𝒮} {N' : κ → 𝒮}
    {e : ∀ i, OpenPartialHomeomorph (ℝ × (datum (N i)).Slice) M}
    {e' : ∀ k, OpenPartialHomeomorph (ℝ × (datum (N' k)).Slice) M} {m m'}
    (h : IsMarkedSpace F e e' m m') (f : ι' ≃ ι) (f' : κ' ≃ κ) :
    IsMarkedSpace F (fun i => e (f i)) (fun k => e' (f' k)) (fun i => m (f i))
      fun k => m' (f' k) where
  hasIndexStep := h.hasIndexStep
  source_incoming i := h.source_incoming (f i)
  source_outgoing k := h.source_outgoing (f' k)
  isMark_incoming i := h.isMark_incoming (f i)
  isMark_outgoing k := h.isMark_outgoing (f' k)
  isClosed_incoming i := h.isClosed_incoming (f i)
  isClosed_outgoing k := h.isClosed_outgoing (f' k)
  disjoint := by
    rintro (i | i) (k | k) hik
    · exact h.disjoint (i := .inl (f i)) (j := .inl (f k)) (by simpa using hik)
    · exact h.disjoint (i := .inl (f i)) (j := .inr (f' k)) (by simp)
    · exact h.disjoint (i := .inr (f' i)) (j := .inl (f k)) (by simp)
    · exact h.disjoint (i := .inr (f' i)) (j := .inr (f' k)) (by simpa using hik)
  isCompact r hr := by
    have h1 := h.isCompact r hr
    rwa [← f.surjective.iUnion_comp, ← f'.surjective.iUnion_comp] at h1
  exists_mem_target V hV hne := by
    obtain ⟨y, hy, h1⟩ := h.exists_mem_target V hV hne
    refine ⟨y, hy, h1.imp (fun ⟨i, hi⟩ => ⟨f.symm i, ?_⟩) fun ⟨k, hk⟩ => ⟨f'.symm k, ?_⟩⟩
    · rwa [f.apply_symm_apply]
    · rwa [f'.apply_symm_apply]

/-- The ends may be numbered in another way. -/
theorem IsMarkedSpace.of_reindex (f : ι' ≃ ι) (f' : κ' ≃ κ) {N : ι' → 𝒮} {N' : κ' → 𝒮}
    {e : ∀ i, OpenPartialHomeomorph (ℝ × (datum (N i)).Slice) M}
    {e' : ∀ k, OpenPartialHomeomorph (ℝ × (datum (N' k)).Slice) M} {m m'}
    (h : IsMarkedSpace F (fun i => e (f.symm i)) (fun k => e' (f'.symm k))
      (fun i => m (f.symm i)) fun k => m' (f'.symm k)) : IsMarkedSpace F e e' m m' := by
  have key {g : ι' → ι'} {g' : κ' → κ'} (hg : ∀ i, g i = i) (hg' : ∀ k, g' k = k)
      (h : IsMarkedSpace F (fun i => e (g i)) (fun k => e' (g' k)) (fun i => m (g i))
        fun k => m' (g' k)) : IsMarkedSpace F e e' m m' := by
    obtain rfl : g = id := funext hg
    obtain rfl : g' = id := funext hg'
    exact h
  exact key f.symm_apply_apply f'.symm_apply_apply (h.reindex f f')

end Reindex

/-- **One neck** divides the four-orbifold, and the ends lie on its two sides. -/
theorem IsMarkedSpace.isMarkedCut {ι₁ ι₂ κ₁ κ₂ : Type} {N₁ : ι₁ → 𝒮} {N₂ : ι₂ → 𝒮} {N₁' : κ₁ → 𝒮}
    {N₂' : κ₂ → 𝒮} {K : 𝒮} [Nonempty (datum K).Slice]
    {e : ∀ i, OpenPartialHomeomorph (ℝ × (datum (Sum.elim N₁ N₂ i)).Slice) M}
    {e' : ∀ k, OpenPartialHomeomorph (ℝ × (datum (Sum.elim N₁' N₂' k)).Slice) M} {m m'}
    (h : IsMarkedSpace F e e' m m') {c : OpenPartialHomeomorph (ℝ × (datum K).Slice) M} {n}
    (hc : IsMark F K c n) {U V : Set M}
    (hUV : IsCut (fun _ : Unit => c)
      (fun k => k.elim : ∀ k, OpenPartialHomeomorph (ℝ × (datum (noSlice k : 𝒮)).Slice) M) U V)
    (h₁ : ∀ i, (e (.inl i)).target ⊆ U \ c.target) (h₂ : ∀ i, (e (.inr i)).target ⊆ V \ c.target)
    (h₁' : ∀ k, (e' (.inl k)).target ⊆ U \ c.target)
    (h₂' : ∀ k, (e' (.inr k)).target ⊆ V \ c.target) :
    IsMarkedCut F e e' m m' (fun _ : Unit => c) (fun _ => n) U V := by
  have hd (q) :
      Disjoint c.target (Sum.elim (fun i => (e i).target) (fun k => (e' k).target) q) := by
    refine disjoint_left.2 fun x hx hx' => ?_
    obtain (i | i) | (k | k) := q
    exacts [(h₁ i hx').2 hx, (h₂ i hx').2 hx, (h₁' k hx').2 hx, (h₂' k hx').2 hx]
  obtain ⟨y⟩ : Nonempty (datum K).Slice := inferInstance
  exact {
    h with
    isCut := hUV
    nonempty_left := ⟨_, hUV.mem_left () (-2⁻¹) y (by norm_num) (by norm_num)⟩
    nonempty_right := ⟨_, hUV.mem_right () 2⁻¹ y (by norm_num) (by norm_num)⟩
    isMark := fun _ => hc
    disjoint_neck := by
      rintro (i | i) (k | k) hik
      · exact absurd rfl hik
      · exact hd k
      · exact (hd i).symm
      · exact h.disjoint (by simpa using hik)
    incoming_inl := fun i x hx => (h₁ i hx).1
    incoming_inr := fun i x hx => (h₂ i hx).1
    outgoing_inl := fun k x hx => (h₁' k hx).1
    outgoing_inr := fun k x hx => (h₂' k hx).1 }

end FurtherProofs.Orbifold
