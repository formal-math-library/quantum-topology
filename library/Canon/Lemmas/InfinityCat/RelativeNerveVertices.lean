import Canon.Lemmas.Links3.InfinityCat.RelativeNerveEdge
import Canon.Published2.RelativeNerve.Fibre

/-!
# The vertices of a relative nerve

A vertex of the nerve of `I` relative to a diagram `F` is a vertex of a value `F i`.  A map `i ⟶ j`
in `I` joins it to its image in `F j`.

## Main results

* `Export.relativeNerve.exists_value_eq`: every vertex is a vertex of a value.
* `Export.relativeNerve.nonempty_edge_map`: the edge from a vertex to its image.
-/

universe u

open CategoryTheory SSet Simplicial Opposite
open Published2 (relativeNerveOfValue)

namespace Export.relativeNerve

variable {I : Type u} [SmallCategory I] {F : I ⥤ SSet.{u}}

/-- Two vertices of a relative nerve are equal if they are one vertex of one value. -/
theorem vertex_ext {s t : RelativeNerveSimplex F ⦋0⦌} (h : s.chain.obj 0 = t.chain.obj 0)
    (h' : s.family ⦋0⦌ (𝟙 _) ≍ t.family ⦋0⦌ (𝟙 _)) : s = t := by
  obtain ⟨c, f, hf⟩ := s
  obtain ⟨d, g, hg⟩ := t
  obtain rfl : c = d := ComposableArrows.ext₀ h
  obtain ⟨i, rfl⟩ : ∃ i, c = (Functor.const _).obj i := ⟨c.obj 0, ComposableArrows.ext₀ rfl⟩
  refine RelativeNerveSimplex.ext rfl (heq_of_eq (funext fun k ↦ funext fun θ ↦ ?_))
  obtain ⟨θ, rfl⟩ : ∃ θ', θ' ≫ 𝟙 _ = θ := ⟨θ, Category.comp_id θ⟩
  have h₁ := hf ⦋0⦌ k θ (𝟙 _)
  have h₂ := hg ⦋0⦌ k θ (𝟙 _)
  change (F.map (𝟙 i)).app _ _ = _ at h₁ h₂
  rw [F.map_id] at h₁ h₂
  exact h₁.trans ((congrArg _ (eq_of_heq h')).trans h₂.symm)

/-- Every vertex of a relative nerve is a vertex of a value. -/
theorem exists_value_eq (s : (relativeNerve F) _⦋0⦌) :
    ∃ i x, (relativeNerveOfValue F i).app _ x = s :=
  let s : RelativeNerveSimplex F ⦋0⦌ := s
  ⟨_, s.family ⦋0⦌ (𝟙 _), vertex_ext rfl (heq_of_eq (Functor.map_id_apply _ _ _))⟩

/-- A map of the index category joins a vertex of a value to its image. -/
theorem nonempty_edge_map {i j : I} (g : i ⟶ j) (x : (F.obj i) _⦋0⦌) :
    Nonempty (Edge ((relativeNerveOfValue F i).app _ x)
      ((relativeNerveOfValue F j).app _ ((F.map g).app _ x))) := by
  have h : (F.obj j).δ 1 ((F.obj j).σ 0 ((F.map g).app _ x)) = (F.map g).app _ x :=
    (F.obj j).δ_comp_σ_succ_apply (i := 0) _
  refine ⟨⟨Published3.RelativeNerveEdge.mk g x _ h, vertex_ext rfl (heq_of_eq ?_),
    vertex_ext rfl (heq_of_eq ?_)⟩⟩
  · exact (Published3.RelativeNerveEdge.family_δ_one_mk g x _ h).trans
      ((F.obj i).map_id_apply _ x).symm
  · change (F.obj j).map (𝟙 _ ≫ SimplexCategory.δ 0).op ((F.obj j).σ 0 _) = (F.obj j).map (𝟙 _) _
    rw [Category.id_comp, Functor.map_id_apply]
    exact (F.obj j).δ_comp_σ_self_apply (i := 0) _

end Export.relativeNerve
