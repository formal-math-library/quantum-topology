/-
The tori of a split triple on its block.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.TriangleBlock

/-!
# The torus of split circles on a block

If, after a renumbering, the circles of a family are those of a piece on its image and further
circles on `U`, then on the block a tuple of the torus is a pair of tuples of the two tori, unless
its further part has a point on a circle numbered with the piece.  Such tuples form a closed set,
which is empty where those circles miss `U` and misses the torus of the further circles as soon as
these are disjoint from the circles numbered with the piece.

## Main results

* `FloerTheory.BorderedUniqueness.isTorusBlock_of_circles`: the torus on the block.
* `FloerTheory.BorderedUniqueness.isTorusBlock_empty`: the case of circles missing `U`.
-/

open Set SymmetricProductSpace HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {S : Type*} [TopologicalSpace S] {S' : Type*} [TopologicalSpace S'] {d m : ℕ}
  {e : OpenPartialHomeomorph S S'} {U : Set S'} {a : Fin d → Set S} {α : Fin m → Set S'}
  {A : Fin (d + m) → Set S'}
  (π : Equiv.Perm (Fin (d + m)))

/-- The tuples with a point in a closed set form a closed set. -/
theorem isClosed_setOf_exists_mem {F : Set S'} (hF : IsClosed F) :
    IsClosed {q : SymmetricProductSpace S' m | ∃ p ∈ points q, p ∈ F} := by
  rw [← isQuotientMap_mk.isClosed_preimage]
  have : SymmetricProductSpace.mk ⁻¹' {q : SymmetricProductSpace S' m | ∃ p ∈ points q, p ∈ F} =
      ⋃ i : Fin m, (fun r : Fin m → S' => r i) ⁻¹' F := by
    ext r
    simp [mem_points_mk]
  rw [this]
  exact isClosed_iUnion_of_finite fun i => hF.preimage (continuous_apply i)

/-- **The torus on a block.**  Outside the further tuples with a point on a circle numbered with
the piece, a tuple of the torus in the block is a pair of tuples of the two tori. -/
theorem isTorusBlock_of_circles (hA : ∀ k, IsClosed (A (π (Fin.castAdd m k))))
    (hα' : ∀ l, α l ⊆ A (π (Fin.natAdd d l)))
    (hα : ∀ l k, Disjoint (α l) (A (π (Fin.castAdd m k))))
    (h₁ : ∀ k, ∀ x ∈ e.source, e x ∈ A (π (Fin.castAdd m k)) ↔ x ∈ a k)
    (h₂ : ∀ l, ∀ x ∈ U, x ∈ A (π (Fin.natAdd d l)) ↔ x ∈ α l) :
    IsTorusBlock e U a α A
      {q | ∃ p ∈ points q, p ∈ ⋃ k, A (π (Fin.castAdd m k))} where
  exists_perm := ⟨π, fun k => image_subset_iff.2 fun x hx => (h₁ k x hx.2).2 hx.1,
    hα'⟩
  isClosed := isClosed_setOf_exists_mem (isClosed_iUnion_of_finite hA)
  disjoint := by
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, hpA⟩ ⟨r, hr, rfl⟩
    obtain ⟨l, rfl⟩ := mem_points_mk.1 hp
    obtain ⟨k, hk⟩ := mem_iUnion.1 hpA
    exact disjoint_left.1 (hα l k) (hr l) hk
  subset := by
    rintro ⟨q₁, q₂⟩ hq₁ hq₂ ⟨t, ht, heq⟩
    obtain ⟨p, rfl⟩ := mk_surjective q₁
    obtain ⟨r, rfl⟩ := mk_surjective q₂
    by_cases hZ : SymmetricProductSpace.mk r ∈
        {q : SymmetricProductSpace S' m | ∃ x ∈ points q, x ∈ ⋃ k, A (π (Fin.castAdd m k))}
    · exact Or.inr hZ
    refine Or.inl ?_
    rw [gluePair_mk] at heq
    obtain ⟨σ, hσ⟩ := (mk_eq_mk_iff _ _).1 heq
    -- each point of the further part lies on a circle numbered with it
    have hout : ∀ l, ∃ l', π.symm (σ (Fin.natAdd d l)) = Fin.natAdd d l' := fun l => by
      induction h : π.symm (σ (Fin.natAdd d l)) using Fin.addCases with
      | left k =>
        refine absurd ⟨r l, mem_points_mk.2 ⟨l, rfl⟩, mem_iUnion.2 ⟨k, ?_⟩⟩ hZ
        have := congrFun hσ (Fin.natAdd d l)
        simp only [Function.comp_apply, Fin.append_right] at this
        rw [this, ← h, Equiv.apply_symm_apply]
        exact ht _
      | right l' => exact ⟨l', rfl⟩
    choose f hf using hout
    have hfbij : Function.Bijective f := Finite.injective_iff_bijective.1 fun l l' hll =>
      Fin.natAdd_injective _ _ (σ.injective (π.symm.injective (by rw [hf, hf, hll])))
    have hin : ∀ k, ∃ k', π.symm (σ (Fin.castAdd m k)) = Fin.castAdd m k' := fun k => by
      induction h : π.symm (σ (Fin.castAdd m k)) using Fin.addCases with
      | left k' => exact ⟨k', rfl⟩
      | right l' =>
        obtain ⟨l, rfl⟩ := hfbij.2 l'
        exact absurd (σ.injective (π.symm.injective (h.trans (hf l).symm)))
          fun h' => by simp [Fin.ext_iff] at h'; omega
    choose g hg using hin
    have hgbij : Function.Bijective g := Finite.injective_iff_bijective.1 fun k k' hkk =>
      Fin.castAdd_injective _ _ (σ.injective (π.symm.injective (by rw [hg, hg, hkk])))
    refine ⟨⟨p ∘ (Equiv.ofBijective g hgbij).symm, fun k => ?_,
        (mk_eq_mk_iff _ _).2 ⟨Equiv.ofBijective g hgbij, by ext; simp⟩⟩,
      ⟨r ∘ (Equiv.ofBijective f hfbij).symm, fun l => ?_,
        (mk_eq_mk_iff _ _).2 ⟨Equiv.ofBijective f hfbij, by ext; simp⟩⟩⟩
    · obtain ⟨k, rfl⟩ := hgbij.2 k
      rw [Function.comp_apply, Equiv.ofBijective_symm_apply_apply]
      have := congrFun hσ (Fin.castAdd m k)
      simp only [Function.comp_apply, Fin.append_left] at this
      refine (h₁ _ _ (hq₁ _ (mem_points_mk.2 ⟨k, rfl⟩))).1 ?_
      rw [this, ← hg, Equiv.apply_symm_apply]
      exact ht _
    · obtain ⟨l, rfl⟩ := hfbij.2 l
      rw [Function.comp_apply, Equiv.ofBijective_symm_apply_apply]
      have := congrFun hσ (Fin.natAdd d l)
      simp only [Function.comp_apply, Fin.append_right] at this
      refine (h₂ _ _ (hq₂ _ (mem_points_mk.2 ⟨l, rfl⟩))).1 ?_
      rw [this, ← hf, Equiv.apply_symm_apply]
      exact ht _

/-- **The torus on a block without further tuples.**  If the circles numbered with the piece miss
`U`, the torus is the product on the block. -/
theorem isTorusBlock_empty (h : ∀ k, Disjoint (A (π (Fin.castAdd m k))) U)
    (h₁ : ∀ k, ∀ x ∈ e.source, e x ∈ A (π (Fin.castAdd m k)) ↔ x ∈ a k)
    (h₂ : ∀ l, ∀ x ∈ U, x ∈ A (π (Fin.natAdd d l)) ↔ x ∈ α l)
    (hA : ∀ k, IsClosed (A (π (Fin.castAdd m k))))
    (hα' : ∀ l, α l ⊆ A (π (Fin.natAdd d l)))
    (hα : ∀ l k, Disjoint (α l) (A (π (Fin.castAdd m k)))) :
    IsTorusBlock e U a α A ∅ where
  exists_perm := (isTorusBlock_of_circles π hA hα' hα h₁ h₂).exists_perm
  isClosed := isClosed_empty
  disjoint := empty_disjoint _
  subset := fun q hq₁ hq₂ hq =>
    ((isTorusBlock_of_circles π hA hα' hα h₁ h₂).subset q hq₁ hq₂ hq).imp id
      fun ⟨p, hp, hpA⟩ => by
        obtain ⟨k, hk⟩ := mem_iUnion.1 hpA
        exact disjoint_left.1 (h k) hk (hq₂ p hp)

end FloerTheory.BorderedUniqueness

end
