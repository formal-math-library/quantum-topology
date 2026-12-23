/-
Crosswise gluings along thick collars.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.CollarPush
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Regluing

/-!
# Thick collars of crosswise gluings

Two spaces are cut along the middles of a collar each and glued crosswise.  A homeomorphism of the
new space pushes the middles to the ends of the thick collars, so that the two spaces without their
thick collars fill the new one.

## Main result

* `FurtherProofs.InstantonKnot.exists_homeomorph_exchange_collars`: the homeomorphism.
-/

open Set Topology

namespace FurtherProofs.InstantonKnot

variable {S Y₁ Y₂ Z : Type*} [TopologicalSpace S] [TopologicalSpace Y₁] [TopologicalSpace Y₂]
  [TopologicalSpace Z] {u₁ : S × ℝ → Y₁} {u₂ : S × ℝ → Y₂} {v₁ v₂ : S × ℝ → Z} {Ψ : Y₁ ⊕ Y₂ ≃ Z}

/-- **The thick collars of a crosswise gluing** can be taken from one side to the other: the first
manifold without its thick collar and the second one without its thick collar fill the new manifold,
after a homeomorphism, and meet in the ends of the collars. -/
theorem exists_homeomorph_exchange_collars [CompactSpace S] [T2Space Z]
    (X : IsReglued
      (fun q : (S ⊕ S) × ℝ => Sum.map (fun p => u₁ (p, q.2)) (fun p => u₂ (p, q.2)) q.1)
      (fun q => Sum.elim (fun p => v₁ (p, q.2)) (fun p => v₂ (p, q.2)) q.1)
      (Homeomorph.sumComm S S) Ψ) {s : ℝ} (hs : 0 < s) :
    ∃ δ : Z ≃ₜ Z,
      (∀ z, δ z = z ∨ (∃ p t t', z = v₁ (p, t) ∧ δ z = v₁ (p, t')) ∨
        ∃ p t t', z = v₂ (p, t) ∧ δ z = v₂ (p, t')) ∧
      (∀ p, δ (Ψ (.inl (u₁ (p, -s)))) = Ψ (.inr (u₂ (p, s))) ∧
        δ (Ψ (.inl (u₁ (p, s)))) = Ψ (.inr (u₂ (p, -s)))) ∧
      (∀ z, (∃ y ∉ u₁ '' (univ ×ˢ Ioo (-s) s), δ (Ψ (.inl y)) = z) ∨
        ∃ y ∉ u₂ '' (univ ×ˢ Ioo (-s) s), Ψ (.inr y) = z) ∧
      ∀ y ∉ u₁ '' (univ ×ˢ Ioo (-s) s), ∀ y' ∉ u₂ '' (univ ×ˢ Ioo (-s) s),
        δ (Ψ (.inl y)) = Ψ (.inr y') → ∃ p, y' = u₂ (p, s) ∨ y' = u₂ (p, -s) := by
  have hv := X.isOpenEmbedding_target
  have hv₁ : IsOpenEmbedding v₁ := hv.comp (IsOpenEmbedding.inl.prodMap .id)
  have hv₂ : IsOpenEmbedding v₂ := hv.comp (IsOpenEmbedding.inr.prodMap .id)
  have hne (x y) : v₁ x ≠ v₂ y := fun h => by
    simpa using @hv.injective (.inl x.1, x.2) (.inr y.1, y.2) h
  have hl (p t) (ht : t ≤ 0) :
      v₁ (p, t) = Ψ (.inl (u₁ (p, t))) ∧ v₂ (p, t) = Ψ (.inr (u₂ (p, t))) :=
    ⟨(X.apply_of_nonpos (.inl p) t ht).symm, (X.apply_of_nonpos (.inr p) t ht).symm⟩
  have hr (p t) (ht : 0 < t) :
      v₁ (p, t) = Ψ (.inr (u₂ (p, t))) ∧ v₂ (p, t) = Ψ (.inl (u₁ (p, t))) :=
    ⟨(X.apply_of_pos (.inr p) t ht).symm, (X.apply_of_pos (.inl p) t ht).symm⟩
  have hu₁ : Function.Injective u₁ := fun x y h => by
    simpa [Prod.ext_iff] using
      @X.isOpenEmbedding_source.injective (.inl x.1, x.2) (.inl y.1, y.2) (congrArg Sum.inl h)
  have hu₂ : Function.Injective u₂ := fun x y h => by
    simpa [Prod.ext_iff] using
      @X.isOpenEmbedding_source.injective (.inr x.1, x.2) (.inr y.1, y.2) (congrArg Sum.inr h)
  obtain ⟨δ₁, κ₁, hκ₁, h₁, hδ₁, hδ₁'⟩ := exists_homeomorph_push hv₁ (-s) s
  obtain ⟨δ₂, κ₂, hκ₂, h₂, hδ₂, hδ₂'⟩ := exists_homeomorph_push hv₂ s (-s)
  have e₁ (p t) : δ₁.trans δ₂ (v₁ (p, t)) = v₁ (p, κ₁ t) := by
    rw [Homeomorph.trans_apply, hδ₁, hδ₂' _ fun ⟨y, hy⟩ => hne _ _ hy.symm]
  have e₂ (p t) : δ₁.trans δ₂ (v₂ (p, t)) = v₂ (p, κ₂ t) := by
    rw [Homeomorph.trans_apply, hδ₁' _ fun ⟨y, hy⟩ => hne _ _ hy, hδ₂]
  have e₃ (z) : (∃ p t, z = v₁ (p, t)) ∨ (∃ p t, z = v₂ (p, t)) ∨
      (z ∉ range v₁ ∧ z ∉ range v₂ ∧ δ₁.trans δ₂ z = z) := by
    by_cases hz₁ : z ∈ range v₁
    · exact .inl (by simpa [eq_comm] using hz₁)
    by_cases hz₂ : z ∈ range v₂
    · exact .inr (.inl (by simpa [eq_comm] using hz₂))
    exact .inr (.inr ⟨hz₁, hz₂, by rw [Homeomorph.trans_apply, hδ₁' z hz₁, hδ₂' z hz₂]⟩)
  have hs' : -s ≤ 0 := by linarith
  refine ⟨δ₁.trans δ₂, fun z => ?_, fun p => ?_, fun z => ?_, fun y hy y' hy' h => ?_⟩
  · obtain ⟨p, t, rfl⟩ | ⟨p, t, rfl⟩ | h := e₃ z
    exacts [.inr (.inl ⟨p, t, _, rfl, e₁ p t⟩), .inr (.inr ⟨p, t, _, rfl, e₂ p t⟩), .inl h.2.2]
  · rw [← (hl p _ hs').1, ← (hr p _ hs).2, e₁, e₂, h₁, h₂]
    exact ⟨(hr p s hs).1, (hl p _ hs').2⟩
  · obtain ⟨z, rfl⟩ := (δ₁.trans δ₂).surjective z
    obtain ⟨p, t, rfl⟩ | ⟨p, t, rfl⟩ | ⟨h, h', e⟩ := e₃ z
    · obtain ht | ht := le_or_gt t (-s)
      · exact .inl ⟨u₁ (p, t), by simp [hu₁.eq_iff, ht], by rw [(hl p t (ht.trans hs')).1]⟩
      · have := h₁ ▸ hκ₁ ht
        exact .inr ⟨u₂ (p, κ₁ t), by simp [hu₂.eq_iff, this.le], by
          rw [e₁, (hr p _ (hs.trans this)).1]⟩
    · obtain ht | ht := le_or_gt s t
      · exact .inl ⟨u₁ (p, t), by simp [hu₁.eq_iff, ht], by rw [(hr p t (hs.trans_le ht)).2]⟩
      · have := h₂ ▸ hκ₂ ht
        exact .inr ⟨u₂ (p, κ₂ t), by simp [hu₂.eq_iff, this.le], by
          rw [e₂, (hl p _ (this.le.trans hs')).2]⟩
    · rw [e]
      obtain ⟨y | y, rfl⟩ := Ψ.surjective z
      · refine .inl ⟨y, ?_, e⟩
        rintro ⟨⟨p, t⟩, -, rfl⟩
        obtain ht | ht := le_or_gt t 0
        exacts [h ⟨_, (hl p t ht).1⟩, h' ⟨_, (hr p t ht).2⟩]
      · refine .inr ⟨y, ?_, rfl⟩
        rintro ⟨⟨p, t⟩, -, rfl⟩
        obtain ht | ht := le_or_gt t 0
        exacts [h' ⟨_, (hl p t ht).2⟩, h ⟨_, (hr p t ht).1⟩]
  · obtain ⟨p, t, e⟩ | ⟨p, t, e⟩ | ⟨-, -, e⟩ := e₃ (Ψ (.inl y))
    · obtain ht | ht := le_or_gt t 0
      · rw [e, e₁] at h
        obtain ht' | ht' := le_or_gt (κ₁ t) 0
        · simp [(hl p _ ht').1] at h
        obtain rfl : y = u₁ (p, t) := by simpa [(hl p t ht).1] using e
        obtain rfl : u₂ (p, κ₁ t) = y' := by simpa [(hr p _ ht').1] using h
        have h₃ : t ≤ -s := not_lt.1 fun h => hy ⟨_, ⟨trivial, h, ht.trans_lt hs⟩, rfl⟩
        have h₄ : s ≤ κ₁ t := not_lt.1 fun h => hy' ⟨_, ⟨trivial, hs'.trans_lt ht', h⟩, rfl⟩
        exact ⟨p, .inl (by rw [h₄.antisymm (h₁ ▸ hκ₁.monotone h₃)])⟩
      · simp [(hr p t ht).1] at e
    · obtain ht | ht := le_or_gt t 0
      · simp [(hl p t ht).2] at e
      · rw [e, e₂] at h
        obtain ht' | ht' := le_or_gt (κ₂ t) 0
        · obtain rfl : y = u₁ (p, t) := by simpa [(hr p t ht).2] using e
          obtain rfl : u₂ (p, κ₂ t) = y' := by simpa [(hl p _ ht').2] using h
          have h₃ : s ≤ t := not_lt.1 fun h => hy ⟨_, ⟨trivial, hs'.trans_lt ht, h⟩, rfl⟩
          have h₄ : κ₂ t ≤ -s := not_lt.1 fun h => hy' ⟨_, ⟨trivial, h, ht'.trans_lt hs⟩, rfl⟩
          exact ⟨p, .inr (by rw [h₄.antisymm (h₂ ▸ hκ₂.monotone h₃)])⟩
        · simp [(hr p _ ht').2] at h
    · simp [e] at h

end FurtherProofs.InstantonKnot
