/-
Parametrized links as families of smooth embeddings of the circle.
-/
import Canon.Knot.Basic
import Canon.Lemmas.Manifold.ImmersionCriterion

/-!
# Links and smooth embeddings of circles

A parametrized link `Knot.Link 𝓘(ℝ, E) M n` is given by `n` periodic curves. This file shows
that, in a finite-dimensional Hausdorff manifold without boundary, this is the same thing as a
family of `n` smooth embeddings (in the sense of Mathlib) of the unit circle with pairwise
disjoint images, the `i`-th curve being `t ↦ e i (exp (i t))`.

## Main definitions and results

* `Knot.Link.toCircle L i`: the `i`-th component of `L` as a map of the unit circle.
* `Knot.Link.isSmoothEmbedding_toCircle`, `Knot.Link.pairwise_disjoint_range_toCircle`: these
  maps are smooth embeddings with pairwise disjoint images.
* `Knot.Link.ofCircle`: the link of a family of smooth embeddings of the circle with pairwise
  disjoint images.
* `Knot.Link.equivCircleEmbeddings`: the resulting bijection.
-/

open Set Function
open scoped Manifold ContDiff

namespace Knot

namespace Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {n : ℕ}

/-- The `i`-th component of a link as a map of the unit circle: the point `exp (i t)` is sent
to `L i t`. -/
noncomputable def toCircle (L : Link 𝓘(ℝ, E) M n) (i : Fin n) : Circle → M :=
  Manifold.circleDescent (L i)

/-- The circle map of a component, evaluated at `exp (i t)`, is the component at `t`. -/
@[simp] theorem toCircle_exp (L : Link 𝓘(ℝ, E) M n) (i : Fin n) (t : ℝ) :
    L.toCircle i (Circle.exp t) = L i t :=
  Manifold.circleDescent_exp (L.periodic i) t

/-- The circle map of a component has the same image as the component. -/
theorem range_toCircle (L : Link 𝓘(ℝ, E) M n) (i : Fin n) :
    range (L.toCircle i) = range (L i) :=
  Manifold.range_circleDescent (L.periodic i)

/-- The image of a link is the union of the images of its circle maps. -/
theorem carrier_eq_iUnion_range_toCircle (L : Link 𝓘(ℝ, E) M n) :
    L.carrier = ⋃ i, range (L.toCircle i) := by
  simp only [carrier, range_toCircle]

/-- The circle maps of distinct components of a link have disjoint images. -/
theorem pairwise_disjoint_range_toCircle (L : Link 𝓘(ℝ, E) M n) :
    Pairwise fun i j => Disjoint (range (L.toCircle i)) (range (L.toCircle j)) := by
  intro i j hij
  rw [range_toCircle, range_toCircle, Set.disjoint_left]
  rintro x ⟨s, rfl⟩ ⟨t, ht⟩
  exact hij (L.injective ht.symm).1

/-- The circle map of a component of a link is injective. -/
theorem injective_toCircle (L : Link 𝓘(ℝ, E) M n) (i : Fin n) : Injective (L.toCircle i) :=
  Manifold.injective_circleDescent fun _ _ h => (L.injective h).2

/-- The circle map of a component of a link is smooth. -/
theorem contMDiff_toCircle (L : Link 𝓘(ℝ, E) M n) (i : Fin n) :
    ContMDiff (𝓡 1) 𝓘(ℝ, E) ∞ (L.toCircle i) :=
  Manifold.contMDiff_circleDescent (L.contMDiff i) (L.periodic i)

section Embedding

variable [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

/-- **A link is a smooth embedding of circles.** Each component of a link in a
finite-dimensional Hausdorff manifold without boundary, seen as a map of the unit circle, is a
smooth embedding in the sense of Mathlib. -/
theorem isSmoothEmbedding_toCircle [FiniteDimensional ℝ E] (L : Link 𝓘(ℝ, E) M n) (i : Fin n) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ (L.toCircle i) :=
  Manifold.isSmoothEmbedding_circleDescent (by simp) (L.contMDiff i) (L.periodic i)
    (L.mfderiv_ne_zero i) fun _ _ h => (L.injective h).2

/-- The link given by a family of smooth embeddings of the unit circle with pairwise disjoint
images: the `i`-th component is the curve `t ↦ e i (exp (i t))`. -/
noncomputable def ofCircle (e : Fin n → Circle → M)
    (he : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ (e i))
    (hdisj : Pairwise fun i j => Disjoint (range (e i)) (range (e j))) : Link 𝓘(ℝ, E) M n where
  toFun i := e i ∘ Circle.exp
  contMDiff' i := ((he i).comp_circleExp (by simp)).1
  periodic' i := ((he i).comp_circleExp (by simp)).2.1
  mfderiv_ne_zero' i := ((he i).comp_circleExp (by simp)).2.2.1
  injective' i j s t h := by
    have hij : i = j := by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hne) ⟨Circle.exp s, rfl⟩ ⟨Circle.exp t, h.symm⟩
    subst hij
    exact ⟨rfl, ((he i).comp_circleExp (by simp)).2.2.2 s t h⟩

/-- The components of `ofCircle e` are the curves `t ↦ e i (exp (i t))`. -/
@[simp] theorem ofCircle_apply (e : Fin n → Circle → M)
    (he : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ (e i))
    (hdisj : Pairwise fun i j => Disjoint (range (e i)) (range (e j))) (i : Fin n) (t : ℝ) :
    ofCircle e he hdisj i t = e i (Circle.exp t) := rfl

/-- The circle maps of `ofCircle e` are the given embeddings. -/
@[simp] theorem toCircle_ofCircle (e : Fin n → Circle → M)
    (he : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ (e i))
    (hdisj : Pairwise fun i j => Disjoint (range (e i)) (range (e j))) :
    (ofCircle e he hdisj).toCircle = e := by
  funext i
  exact Manifold.circleDescent_comp_exp (e i)

/-- The image of `ofCircle e` is the union of the images of the given embeddings. -/
theorem carrier_ofCircle (e : Fin n → Circle → M)
    (he : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ (e i))
    (hdisj : Pairwise fun i j => Disjoint (range (e i)) (range (e j))) :
    (ofCircle e he hdisj).carrier = ⋃ i, range (e i) := by
  rw [carrier_eq_iUnion_range_toCircle, toCircle_ofCircle]

/-- A link is recovered from its circle maps. -/
@[simp] theorem ofCircle_toCircle [FiniteDimensional ℝ E] (L : Link 𝓘(ℝ, E) M n) :
    ofCircle L.toCircle L.isSmoothEmbedding_toCircle L.pairwise_disjoint_range_toCircle = L := by
  ext i t
  simp

/-- **Links are families of disjoint smoothly embedded circles.** In a finite-dimensional
Hausdorff manifold `M` without boundary, parametrized links with `n` components correspond
bijectively to families of `n` smooth embeddings (in the sense of Mathlib) of the unit circle
into `M` with pairwise disjoint images; the `i`-th component of the link is the curve
`t ↦ e i (exp (i t))`. -/
noncomputable def equivCircleEmbeddings [FiniteDimensional ℝ E] :
    Link 𝓘(ℝ, E) M n ≃ {e : Fin n → Circle → M //
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ (e i)) ∧
        Pairwise fun i j => Disjoint (range (e i)) (range (e j))} where
  toFun L := ⟨L.toCircle, L.isSmoothEmbedding_toCircle, L.pairwise_disjoint_range_toCircle⟩
  invFun e := ofCircle e.1 e.2.1 e.2.2
  left_inv L := ofCircle_toCircle L
  right_inv e := Subtype.ext (toCircle_ofCircle e.1 e.2.1 e.2.2)

/-- The equivalence `equivCircleEmbeddings` sends a link to its circle maps. -/
@[simp] theorem equivCircleEmbeddings_apply [FiniteDimensional ℝ E] (L : Link 𝓘(ℝ, E) M n) :
    (equivCircleEmbeddings L : Fin n → Circle → M) = L.toCircle := rfl

/-- The inverse of `equivCircleEmbeddings` sends a family `e` to the link with components
`t ↦ e i (exp (i t))`. -/
@[simp] theorem equivCircleEmbeddings_symm_apply [FiniteDimensional ℝ E]
    (e : {e : Fin n → Circle → M //
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ (e i)) ∧
        Pairwise fun i j => Disjoint (range (e i)) (range (e j))}) (i : Fin n) (t : ℝ) :
    equivCircleEmbeddings.symm e i t = e.1 i (Circle.exp t) := rfl

end Embedding

end Link

end Knot
