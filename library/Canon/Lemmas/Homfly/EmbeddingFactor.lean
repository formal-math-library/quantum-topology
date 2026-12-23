/-
Families of embeddings of thickened surfaces that factor through other families.
-/
import Canon.Homfly.SkeinPushMap
import Canon.Lemmas.Homfly.EmbeddingPath
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# Compositions and factors of families of embeddings

## Main results

* `Homfly.IsEmbeddingFamily.comp`: a family of embeddings, followed by an embedding.
* `Homfly.IsEmbeddingFamily.of_comp`: the factors of a family of embeddings.
* `Homfly.IsEmbeddingFamily.image_points_pushUnion`,
  `Homfly.IsEmbeddingFamily.points_eq_of_comp`: the links that they give.
-/

namespace Homfly.IsEmbeddingFamily

open Set
open scoped ContDiff

variable {k : ℕ} {F F' : Fin k → Set ℂ} {F₀ F'' : Set ℂ}
  {E G T : Fin k → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- A family of embeddings, followed by an embedding. -/
theorem comp {e : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (he : IsEmbeddingFamily (fun _ : Fin 1 => F₀) F'' fun _ => e) (hE : IsEmbeddingFamily F F₀ E) :
    IsEmbeddingFamily F F'' fun i => e ∘ E i where
  contDiffOn i _ hp :=
    ((he.contDiffAt 0 (hE.mapsTo i hp)).comp _ (hE.contDiffAt i hp)).contDiffWithinAt
  preservesAt i p hp := (he.preservesAt 0 _ (hE.mapsTo i hp)).comp (hE.preservesAt i p hp)
    (he.differentiableAt 0 (hE.mapsTo i hp)).mdifferentiableAt
    (hE.differentiableAt i hp).mdifferentiableAt
  eq_imp i j p hp q hq h :=
    hE.eq_imp i j p hp q hq (he.eq_imp 0 0 _ (hE.mapsTo i hp) _ (hE.mapsTo j hq) h).2
  mapsTo i _ hp := he.mapsTo 0 (hE.mapsTo i hp)

/-- The links that a family of embeddings gives, followed by an embedding. -/
theorem image_points_pushUnion {e : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (he : IsEmbeddingFamily (fun _ : Fin 1 => F₀) F'' fun _ => e) (hE : IsEmbeddingFamily F F₀ E)
    (D : ∀ i, ClosedLink (F i)) : pushPoints e '' (pushUnion E fun i => (D i).1).points =
      (pushUnion (fun i => e ∘ E i) fun i => (D i).1).points := by
  rw [hE.points_pushUnion fun i => (D i).2, (he.comp hE).points_pushUnion fun i => (D i).2,
    image_iUnion]
  refine iUnion_congr fun i => ?_
  rw [← image_comp]
  refine image_congr fun q hq => ?_
  have hq' := fst_mem_thickening (D i).2 hq
  exact (pushPoints_comp (he.differentiableAt 0 (hE.mapsTo i hq'))
    (hE.differentiableAt i hq')).symm

variable (hG : IsEmbeddingFamily F' F'' G) (hT : IsEmbeddingFamily F F'' T)
  (h : ∀ i, EqOn (T i) (G i ∘ E i) (thickening (F i)))
include hG hT h

/-- The factors of a family of embeddings are embeddings. -/
theorem of_comp (i : Fin k) (hE : ContDiffOn ℝ ∞ (E i) (thickening (F i)))
    (hm : MapsTo (E i) (thickening (F i)) (thickening (F' i))) :
    IsEmbeddingFamily (fun _ : Fin 1 => F i) (F' i) fun _ => E i where
  contDiffOn _ := hE
  preservesAt _ p hp := by
    have hn := (isOpen_thickening (F i)).mem_nhds hp
    exact (hG.preservesAt i _ (hm hp)).of_comp_left
      ((hT.preservesAt i p hp).congr_of_eventuallyEq ((h i).eventuallyEq_of_mem hn))
      (hG.differentiableAt i (hm hp)).mdifferentiableAt
      ((hE.contDiffAt hn).differentiableAt (by simp)).mdifferentiableAt
  eq_imp _ _ p hp q hq e := ⟨Subsingleton.elim _ _,
    (hT.eq_imp i i p hp q hq ((h i hp).trans ((congrArg (G i) e).trans (h i hq).symm))).2⟩
  mapsTo _ := hm

/-- The links that a family of embeddings gives, through its factors. -/
theorem points_eq_of_comp (hE : ∀ i, IsEmbeddingFamily (fun _ : Fin 1 => F i) (F' i) fun _ => E i)
    (D : ∀ i, ClosedLink (F i)) :
    (pushUnion G fun i => ((hE i).push fun _ => D i).1).points =
      (pushUnion T fun i => (D i).1).points := by
  rw [hG.points_pushUnion fun i => ((hE i).push fun _ => D i).2,
    hT.points_pushUnion fun i => (D i).2]
  refine iUnion_congr fun i => ?_
  refine (congrArg (pushPoints (G i) '' ·)
    (((hE i).points_pushUnion fun _ => (D i).2).trans (iUnion_const _))).trans ?_
  rw [← image_comp]
  refine image_congr fun q hq => ?_
  have hq' := fst_mem_thickening (D i).2 hq
  rw [pushPoints_congr (isOpen_thickening (F i)) (h i) hq', Function.comp_apply,
    pushPoints_comp (hG.differentiableAt i ((hE i).mapsTo 0 hq')) ((hE i).differentiableAt 0 hq')]

end Homfly.IsEmbeddingFamily
