/-
Vector bundles of large rank on manifolds have sections without zeros.
-/
import Canon.Lemmas.Manifold.DenseComplImage
import Canon.Lemmas.Manifold.GenericSection

/-!
# Sections without zeros

A vector bundle, given by its changes of frames on an open cover, has a section without zeros when
its rank is larger than the dimension of the manifold: generic local changes remove the zeros.

## Main results

* `FurtherProofs.InstantonKnot.Official.exists_section_ne_zero`: the section.
-/

open scoped Manifold ContDiff Topology
open Set Module

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Sections without zeros.**  Let `T k l` be the changes of frames, from `l` to `k`, of a vector
bundle of rank larger than the dimension of the manifold.  Then there is a section, given by its
values `s k` in the frames, without zeros. -/
theorem exists_section_ne_zero (hdim : finrank ℝ E < finrank ℝ V) {κ : Type*} {O : κ → Set M}
    (hO : ∀ k, IsOpen (O k)) (hcov : ∀ x, ∃ k, x ∈ O k) {T : κ → κ → M → V →ₗ[ℝ] V}
    (hT1 : ∀ k, ∀ x ∈ O k, T k k x = LinearMap.id)
    (hT : ∀ k l m, ∀ x ∈ O k, x ∈ O l → x ∈ O m → ∀ v, T k l x (T l m x v) = T k m x v)
    (hTs : ∀ k l v, ContMDiffOn I 𝓘(ℝ, V) ∞ (fun x => T k l x v) (O k ∩ O l)) :
    ∃ s : κ → M → V, (∀ k, ContMDiffOn I 𝓘(ℝ, V) ∞ (s k) (O k)) ∧ (∀ k, ∀ x ∈ O k, s k x ≠ 0) ∧
      ∀ k l, ∀ x ∈ O k, x ∈ O l → T k l x (s l x) = s k x := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by norm_cast)
  obtain ⟨s, hs, hT', hne⟩ := Manifold.exists_section_forall (I := I) hO hcov hT1 hT hTs
    (Q := fun _ s x => s x ≠ 0) (fun _ _ _ _ h h' => h.self_of_nhds ▸ h')
    (fun k s β hs hβ hsub => by
      -- a vector that the section, divided by the function, does not take
      obtain ⟨y, hy⟩ := (Manifold.dense_compl_image_of_contMDiffOn (I := I)
        (f := fun x => (β x)⁻¹ • s x) (hβ.continuous.isOpen_support) (fun x hx =>
          (((hβ x).inv₀ hx).smul (hs.contMDiffAt
            ((hO _).mem_nhds (hsub hx)))).contMDiffWithinAt.of_le (by norm_cast)) hdim).nonempty
      exact ⟨y, fun x hx h0 => hy ⟨x, hx, by
        show (β x)⁻¹ • s x = y
        rw [sub_eq_zero.1 h0, inv_smul_smul₀ hx]⟩⟩)
    fun _ _ _ _ _ _ _ _ _ _ h0 h => by simpa [h0] using h
  refine ⟨s, hs, fun k x hk h0 => ?_, hT'⟩
  obtain ⟨l, hl, h⟩ := hne x
  exact h (by rw [← hT' l k x hl hk, h0, map_zero])

end FurtherProofs.InstantonKnot.Official
