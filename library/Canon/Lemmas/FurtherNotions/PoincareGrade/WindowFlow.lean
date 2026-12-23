/-
The spectral flow of a family with finitely many known eigenvectors in a window.
-/
import Canon.Lemmas.SpectralFlow.Diagonal
import Canon.Lemmas.SpectralFlow.Flow

/-!
# Spectral flow from eigenvectors in a window

If the eigenvectors of `D t` for the numbers in `[-a, a]` are spanned by members of an independent
finite family `E t i`, whose eigenvalues `d t i` depend continuously on `t` and never have absolute
value `a`, then the spectral flow is the change of the number of those in `[0, a]`.

## Main results

* `FurtherNotions.PoincareGrade.isSpectralFlow_of_eigenvectors`: the flow.
-/

open Module Set SpectralFlow

noncomputable section

namespace FurtherNotions.PoincareGrade

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V] {E : ι → V} {d : ι → ℝ} {T : V →ₗ.[ℝ] V}
  {s : Set ℝ}

/-- The spectral subspace is spanned by the eigenvectors. -/
theorem spectralSubspace_eq_span
    (h : ∀ μ ∈ s, eigenspace T μ = Submodule.span ℝ (E '' {i | d i = μ})) :
    spectralSubspace T s = Submodule.span ℝ (E '' {i | d i ∈ s}) := by
  rw [spectralSubspace, biSup_congr h, ← Submodule.span_iUnion₂]
  congr 1
  ext v
  simp only [mem_iUnion, mem_image, mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨μ, hμ, i, rfl, rfl⟩
    exact ⟨i, hμ, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨d i, hi, i, rfl, rfl⟩

/-- Eigenvalues are counted by the eigenvectors. -/
theorem eigenCount_eq_ncard (hE : LinearIndependent ℝ E)
    (h : ∀ μ ∈ s, eigenspace T μ = Submodule.span ℝ (E '' {i | d i = μ})) :
    eigenCount T s = ncard {i | d i ∈ s} := by
  rw [eigenCount, spectralSubspace_eq_span h, ncard,
    ← toENat_rank_span_set (hE.linearIndepOn {i | d i ∈ s}), finrank]
  exact (Cardinal.toNat_toENat _).symm

/-- **The spectral flow from the eigenvectors in a window.** -/
theorem isSpectralFlow_of_eigenvectors [Finite ι] {E : ℝ → ι → V} {d : ℝ → ι → ℝ}
    {D : ℝ → (V →ₗ.[ℝ] V)} {α β a : ℝ} (hαβ : α ≤ β) (ha : 0 < a)
    (hE : ∀ t ∈ Icc α β, LinearIndependent ℝ (E t))
    (hd : ∀ i, ContinuousOn (fun t => d t i) (Icc α β))
    (hda : ∀ t ∈ Icc α β, ∀ i, |d t i| ≠ a)
    (h : ∀ t ∈ Icc α β, ∀ μ ∈ Icc (-a) a,
      eigenspace (D t) μ = Submodule.span ℝ (E t '' {i | d t i = μ})) :
    IsSpectralFlow D α β
      ((ncard {i | d β i ∈ Icc 0 a} : ℤ) - (ncard {i | d α i ∈ Icc 0 a} : ℤ)) := by
  have hcount : ∀ t ∈ Icc α β, ∀ s : Set ℝ, s ⊆ Icc (-a) a →
      eigenCount (D t) s = ncard {i | d t i ∈ s} := fun t ht s hs =>
    eigenCount_eq_ncard (hE t ht) fun μ hμ => h t ht μ (hs hμ)
  have hbot : ∀ t ∈ Icc α β, ∀ μ ∈ Icc (-a) a, eigenspace (D t) μ = ⊥ ↔ ∀ i, d t i ≠ μ :=
    fun t ht μ hμ => by
      rw [h t ht μ hμ, Submodule.span_eq_bot]
      refine ⟨fun h0 i hi => (hE t ht).ne_zero i (h0 _ ⟨i, hi, rfl⟩), ?_⟩
      rintro h0 _ ⟨i, hi, rfl⟩
      exact absurd hi (h0 i)
  have hsub : Icc 0 a ⊆ Icc (-a) a := Icc_subset_Icc (by linarith) le_rfl
  have hgap : IsGapLevel D α β a := by
    refine ⟨ha, fun t ht => ⟨?_, ?_, ?_, fun x hx y hy hx0 hy0 => ?_⟩⟩
    · refine (hbot t ht a (right_mem_Icc.2 (by linarith))).2 fun i hi => hda t ht i ?_
      rw [hi, abs_of_pos ha]
    · refine (hbot t ht (-a) (left_mem_Icc.2 (by linarith))).2 fun i hi => hda t ht i ?_
      rw [hi, abs_neg, abs_of_pos ha]
    · rw [spectralSubspace_eq_span (h t ht)]
      exact FiniteDimensional.span_of_finite ℝ (toFinite _)
    · have hxy : Icc x y ⊆ Icc (-a) a := Icc_subset_Icc hx.1 hy.2
      have hev : ∀ᶠ r in nhdsWithin t (Icc α β), ∀ i, d r i ∈ Icc x y ↔ d t i ∈ Icc x y :=
        Filter.eventually_all.2 fun i => eventually_mem_Icc_iff_of_tendsto (hd i t ht)
          ((hbot t ht x hx).1 hx0 i) ((hbot t ht y hy).1 hy0 i)
      filter_upwards [hev, self_mem_nhdsWithin] with r hr hrI
      rw [hcount r hrI _ hxy, hcount t ht _ hxy]
      simp only [hr]
  have key := hgap.isSpectralFlow hαβ
  rwa [hcount β (right_mem_Icc.2 hαβ) _ hsub, hcount α (left_mem_Icc.2 hαβ) _ hsub] at key

end FurtherNotions.PoincareGrade
