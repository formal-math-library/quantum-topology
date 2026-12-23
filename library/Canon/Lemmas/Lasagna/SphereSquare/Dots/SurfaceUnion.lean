/-
Disjoint unions of framed surfaces.
-/
import Canon.Lasagna.Filling
import Canon.Lemmas.Manifold.Orientation.Sum

/-!
# Disjoint unions of surfaces

Two compact framed oriented surfaces without a common point form one, parametrised by the
disjoint union of their parameter manifolds.

## Main results

* `Lasagna.Surface.exists_union`: the union.
-/

open scoped Manifold ContDiff
open Module Set

noncomputable section

namespace Lasagna

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W]

/-- Two surfaces without a common point form one surface, orientations and framings included. -/
theorem Surface.exists_union (S₁ S₂ : Surface I W) (h : Disjoint S₁.carrier S₂.carrier) :
    ∃ S : Surface I W, S.carrier = S₁.carrier ∪ S₂.carrier ∧
      S.boundary = S₁.boundary ∪ S₂.boundary ∧ S.frames = S₁.frames ∪ S₂.frames ∧
      S.normal = S₁.normal ∪ S₂.normal := by
  obtain ⟨A, _, _, _, _, _, oA, f, μ, hf, hfi, hfd, hμ, hμp, hμn, hcA, hbA, hFA, hnA⟩ :=
    S₁.exists_parametrization'
  obtain ⟨B, _, _, _, _, _, oB, g, ν, hg, hgi, hgd, hν, hνp, hνn, hcB, hbB, hFB, hnB⟩ :=
    S₂.exists_parametrization'
  have hl : ∀ a : A, mfderiv (𝓡∂ 2) I (Sum.elim f g) (Sum.inl a) = mfderiv (𝓡∂ 2) I f a :=
    fun a => (Manifold.mfderiv_comp_inl (Sum.elim f g) a).symm
  have hr : ∀ b : B, mfderiv (𝓡∂ 2) I (Sum.elim f g) (Sum.inr b) = mfderiv (𝓡∂ 2) I g b :=
    fun b => (Manifold.mfderiv_comp_inr (Sum.elim f g) b).symm
  refine ⟨{ carrier := S₁.carrier ∪ S₂.carrier
            boundary := S₁.boundary ∪ S₂.boundary
            frames := S₁.frames ∪ S₂.frames
            normal := S₁.normal ∪ S₂.normal
            exists_parametrization' :=
              ⟨A ⊕ B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
                oA.sum oB, Sum.elim f g, Sum.elim μ ν, hf.sumElim hg, ?_, ?_, hμ.sumElim hν,
                ?_, ?_, ?_, ?_, ?_, ?_⟩ }, rfl, rfl, rfl, rfl⟩
  · refine hfi.sumElim hgi fun a b hab => ?_
    exact disjoint_left.1 h (hcA ▸ mem_range_self a) (hab ▸ hcB ▸ mem_range_self b)
  · rintro (a | b)
    · rw [hl]; exact hfd a
    · rw [hr]; exact hgd b
  · rintro (a | b)
    exacts [hμp a, hνp b]
  · rintro (a | b) w
    · rw [hl]; exact hμn a w
    · rw [hr]; exact hνn b w
  · rw [hcA, hcB, Sum.elim_range]
  · rw [hbA, hbB, ModelWithCorners.boundary_disjointUnion, image_union, image_image, image_image]
    rfl
  · rw [hFA, hFB]
    ext p
    constructor
    · rintro (⟨a, b, hb, rfl⟩ | ⟨a, b, hb, rfl⟩)
      · exact ⟨Sum.inl a, b, hb, by rw [hl]; rfl⟩
      · exact ⟨Sum.inr a, b, hb, by rw [hr]; rfl⟩
    · rintro ⟨a | a, b, hb, rfl⟩
      · exact Or.inl ⟨a, b, hb, by rw [hl]; rfl⟩
      · exact Or.inr ⟨a, b, hb, by rw [hr]; rfl⟩
  · rw [hnA, hnB, Sum.elim_range]

end Lasagna

end
