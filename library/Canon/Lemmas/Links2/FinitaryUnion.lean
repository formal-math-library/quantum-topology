import Canon.FactorizationHomology.Manifold

/-!
# Finite disjoint unions of finitary manifolds

## Main statements

* `Published2.FinitaryUnion.of_finite_cover`: the members of the cover of a finitary manifold may
  be indexed by any finite type.
* `Published2.FinitaryUnion.sigma`: a finite disjoint union of finitary manifolds of dimension `n`
  is a finitary manifold of dimension `n`.
-/

universe u

open TopologicalSpace Topology Set FactorizationHomology

namespace Published2.FinitaryUnion

variable {n : ℕ}

/-- A Hausdorff space with a cover by open sets indexed by a finite type, all of whose non-empty
finite intersections are homeomorphic to `ℝ^n`, is a finitary manifold. -/
theorem of_finite_cover {M : Type u} [TopologicalSpace M] [T2Space M] {κ : Type*} [Finite κ]
    (U : κ → Set M) (ho : ∀ k, IsOpen (U k)) (hc : ∀ x, ∃ k, x ∈ U k)
    (hi : ∀ s : Set κ, s.Nonempty → (⋂ k ∈ s, U k).Nonempty →
      Nonempty ((⋂ k ∈ s, U k : Set M) ≃ₜ EuclideanSpace ℝ (Fin n))) :
    IsFinitaryManifold n M := by
  have e : κ ≃ Fin (Nat.card κ) := Finite.equivFin κ
  refine ⟨inferInstance, Nat.card κ, fun i => ⟨U (e.symm i), ho _⟩, ?_, fun s hs hne => ?_⟩
  · refine top_unique fun x _ => ?_
    obtain ⟨k, hk⟩ := hc x
    exact Opens.mem_iSup.2 ⟨e k, by simpa using hk⟩
  · have h : (⋂ i ∈ s, U (e.symm i)) = ⋂ k ∈ e.symm '' s, U k := by
      simp only [biInter_image, Finset.mem_coe]
    change (⋂ i ∈ s, U (e.symm i)).Nonempty at hne
    change Nonempty ((⋂ i ∈ s, U (e.symm i) : Set M) ≃ₜ _)
    rw [h] at hne ⊢
    exact hi _ (Finset.coe_nonempty.2 hs |>.image _) hne

/-- The disjoint union of finitely many finitary manifolds of dimension `n` is a finitary manifold
of dimension `n`. -/
theorem sigma {ι : Type*} [Finite ι] {X : ι → Type u} [∀ i, TopologicalSpace (X i)]
    (h : ∀ i, IsFinitaryManifold n (X i)) : IsFinitaryManifold n (Σ i, X i) := by
  have : ∀ i, T2Space (X i) := fun i => (h i).1
  choose _ m U hU hs using h
  refine of_finite_cover (κ := Σ i, Fin (m i)) (fun k => Sigma.mk k.1 '' (U k.1 k.2))
    (fun k => isOpenMap_sigmaMk _ (U k.1 k.2).isOpen) ?_ ?_
  · rintro ⟨i, x⟩
    have hx : x ∈ (⨆ a, U i a : Opens (X i)) := hU i ▸ Opens.mem_top x
    obtain ⟨a, ha⟩ := Opens.mem_iSup.1 hx
    exact ⟨⟨i, a⟩, x, ha, rfl⟩
  · classical
    rintro s ⟨⟨i, a⟩, ha⟩ ⟨y, hy⟩
    have hy' := mem_iInter₂.1 hy
    have hfst : ∀ k ∈ s, k.1 = i := fun k hk => by
      obtain ⟨z, -, hz⟩ := hy' k hk
      obtain ⟨w, -, hw⟩ := hy' _ ha
      exact congrArg Sigma.fst (hz.trans hw.symm)
    let t : Finset (Fin (m i)) := {b | (⟨i, b⟩ : Σ i, Fin (m i)) ∈ s}
    have ht : (⋂ k ∈ s, Sigma.mk k.1 '' (U k.1 k.2 : Set (X k.1))) =
        Sigma.mk i '' (⋂ b ∈ t, (U i b : Set (X i))) := by
      ext x
      constructor
      · intro hx
        have hx' := mem_iInter₂.1 hx
        obtain ⟨z, -, rfl⟩ := hx' _ ha
        refine ⟨z, mem_iInter₂.2 fun b hb => ?_, rfl⟩
        obtain ⟨w, hw, hwz⟩ := hx' ⟨i, b⟩ (by simpa [t] using hb)
        exact sigma_mk_injective hwz ▸ hw
      · rintro ⟨z, hz, rfl⟩
        refine mem_iInter₂.2 fun k hk => ?_
        obtain ⟨j, b⟩ := k
        obtain rfl : j = i := hfst _ hk
        exact ⟨z, mem_iInter₂.1 hz b (by simpa [t] using hk), rfl⟩
    rw [ht] at hy ⊢
    obtain ⟨z, hz, -⟩ := hy
    obtain ⟨φ⟩ := hs i t ⟨a, by simpa [t] using ha⟩ ⟨z, hz⟩
    exact ⟨(IsEmbedding.sigmaMk.homeomorphImage _).symm.trans φ⟩

end Published2.FinitaryUnion
