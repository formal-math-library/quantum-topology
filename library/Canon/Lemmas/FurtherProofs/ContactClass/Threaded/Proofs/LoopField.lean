/-
Fields that move loops forward, and functions that increase along them.
-/
import Canon.Lemmas.Manifold.TangentSection
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.LoopIsotopy
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.Bouquet
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.NullField

/-!
# Fields that move loops forward

Two fields that move loops at a point forward lie on the same side of the loops.  So a function that
vanishes on the loops and increases along the first field is carried by an isotopy, which fixes the
loops, to a function that increases along the second one.

## Main results

* `FurtherProofs.ContactClass.IsBouquet.exists_isotopy_of_isForward`: the isotopy.
-/

open Set Function Filter Topology FloerTheory.AbsoluteGrading
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {κ : Type*} [Finite κ] {w : M} {γ : κ → ℝ → M}

/-- **A function follows a field that moves loops forward.** -/
theorem IsBouquet.exists_isotopy_of_isForward (hγ : IsBouquet w γ) {B : Set M} {π : M → ℂ}
    {φ : M → ℝ} (hB : IsClosed B) (hπ : ∀ x ∉ B, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x)
    (hφ : ∀ x ∈ ⋃ k, γ k '' Icc 0 1, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ φ x)
    (hπφ : ∀ x ∈ ⋃ k, γ k '' Icc 0 1, x ∉ B →
      π x = Complex.exp (φ x * Complex.I) ∨ π x = -Complex.exp (φ x * Complex.I))
    (htr : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, γ k u ∈ B → ∃ f, IsAcross π f (γ k u) ∧ (show ℂ from
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) f (γ k u) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (γ k) u (1 : ℝ))) ≠ 0)
    {N N' : (x : M) → TangentSpace (𝓡 3) x} (hN : IsForward o B π (⋃ k, γ k '' Icc 0 1) φ N)
    (hN' : IsForward o B π (⋃ k, γ k '' Icc 0 1) φ N') (hw : N' w = N w) {f : M → ℝ}
    (hf : ∀ᶠ x in 𝓝ˢ (⋃ k, γ k '' Icc 0 1), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ f x)
    (hf0 : ∀ x ∈ ⋃ k, γ k '' Icc 0 1, f x = 0)
    (hfN : ∀ x ∈ ⋃ k, γ k '' Icc 0 1, 0 < rate f x (N x)) :
    ∃ (g : M → ℝ) (ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M),
      (∀ᶠ x in 𝓝ˢ (⋃ k, γ k '' Icc 0 1), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ g x) ∧
      (∀ x ∈ ⋃ k, γ k '' Icc 0 1, g x = 0) ∧
      (∀ x ∈ ⋃ k, γ k '' Icc 0 1, 0 < rate g x (N' x)) ∧
      Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ ∧
      (∀ t, ∀ x ∈ ⋃ k, γ k '' Icc 0 1, ψ t x = x) ∧
      ∀ᶠ x in 𝓝ˢ (⋃ k, γ k '' Icc 0 1), g (ψ 1 x) = f x := by
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, ∀ b : ℝ,
      (1 - t) • N (γ k u) + t • N' (γ k u) ≠ b • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (γ k) u (1 : ℝ) :=
    fun t ht k u hu b => by
      have hx : γ k u ∈ ⋃ k, γ k '' Icc 0 1 := mem_iUnion.2 ⟨k, u, hu, rfl⟩
      exact ne_smul_of_mem_forwardVectors (hγ.contMDiff k) (uniqueDiffOn_Icc zero_lt_one) hu hB
        (hπ _) (hφ _ hx) (fun s hs => hπφ _ (mem_iUnion.2 ⟨k, s, hs, rfl⟩)) (htr k u hu)
        (convex_forwardVectors o B π φ _ ⟨hN.phase_lt _ hx, hN.isBindingVector _ hx⟩
          ⟨hN'.phase_lt _ hx, hN'.isBindingVector _ hx⟩ (sub_nonneg.2 ht.2) ht.1
          (sub_add_cancel _ _)) b
  obtain ⟨g, ψ, hg, hg0, hgN, h⟩ := exists_isotopy_of_moving_field hγ.contMDiff hγ.mfderiv_ne_zero
    hγ.eq_of_eq (fun k => ⟨hγ.apply_zero k, hγ.apply_one k⟩)
    (P := fun t x => (1 - t) • N x + t • N' x) (Manifold.continuous_tangent_smul_add_smul
      (hN.contMDiff.continuous.comp continuous_snd) (hN'.contMDiff.continuous.comp continuous_snd)
      (continuous_const.sub continuous_fst) continuous_fst)
    (fun t => hN.contMDiff.const_smul_section.add_section hN'.contMDiff.const_smul_section)
    (fun t => by simp only [hw, ← add_smul, sub_add_cancel]) hne hf hf0 (by simpa using hfN)
  exact ⟨g, ψ, hg, hg0, by simpa using hgN, h⟩

end FurtherProofs.ContactClass
