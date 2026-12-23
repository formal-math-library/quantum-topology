import Canon.Lemmas.Checks.GluedManifold
import Canon.Lemmas.FactorizationHomology.Clopen
import Canon.Lemmas.FurtherTheory.GluedHomology.Basic

/-!
# The class of finitary manifolds

The finitary manifolds of one dimension are topological manifolds, and finite disjoint unions of
them are finitary.

## Main definition

* `FurtherTheory.finitaryClass n`: the finitary manifolds, as a class of manifolds.
-/

universe u

open FactorizationHomology Set Topology

namespace FurtherTheory

variable {n : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]

/-- A finitary manifold is a topological manifold. -/
theorem IsGluedManifold.isManifold (h : IsGluedManifold n M) : IsCollarGluing.IsManifold n M := by
  cases h with
  | disks k e => exact Checks.isManifold_of_homeomorph e.symm (Checks.isManifold_fin_prod n k)
  | glue f hf => exact hf.1

/-- A disjoint union of two finitary manifolds is finitary. -/
theorem IsGluedManifold.sum (hM : IsGluedManifold n M) (hN : IsGluedManifold n N) :
    IsGluedManifold n (M ⊕ N) := by
  obtain ⟨⟨e⟩, ⟨e'⟩⟩ := Checks.nonempty_homeomorph_sumHeight M N
  have : IsEmpty (Checks.sumHeight M N ⁻¹' {(0 : ℝ)}) :=
    ⟨fun ⟨x, hx⟩ => by rcases x with x | x <;> simp [Checks.sumHeight] at hx⟩
  exact .glue _ (Checks.isCollarGluing_sum hM.isManifold hN.isManifold)
    (Checks.isGluedManifold_of_homeomorph hM e) (Checks.isGluedManifold_of_homeomorph hN e')
    (.disks 0 Homeomorph.empty)

/-- A space with a finite cover by disjoint open subsets that are finitary manifolds is one. -/
theorem IsGluedManifold.of_disjoint_cover {k : ℕ} (W : Fin k → Set M) (ho : ∀ i, IsOpen (W i))
    (hd : Pairwise (Function.onFun Disjoint W)) (hc : ⋃ i, W i = univ)
    (h : ∀ i, IsGluedManifold n (W i)) : IsGluedManifold n M := by
  suffices ∀ s : Finset (Fin k), IsGluedManifold n (⋃ i ∈ s, W i : Set M) from
    Checks.isGluedManifold_of_homeomorph (this Finset.univ)
      ((Homeomorph.setCongr (by simpa using hc)).trans (Homeomorph.Set.univ M))
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have : IsEmpty (⋃ i ∈ (∅ : Finset (Fin k)), W i : Set M) := by simp
    exact .disks 0 Homeomorph.empty
  | insert i s hi hs =>
    obtain ⟨e⟩ := nonempty_homeomorph_union_sum (ho i) (isOpen_biUnion fun j (_ : j ∈ s) => ho j)
      (disjoint_iUnion₂_right.2 fun j hj => hd (ne_of_mem_of_not_mem hj hi).symm)
    exact Checks.isGluedManifold_of_homeomorph ((h i).sum hs)
      (e.symm.trans (Homeomorph.setCongr (Finset.set_biUnion_insert i s W).symm))

/-- The finitary manifolds of dimension `n`, as a class of manifolds. -/
def finitaryClass (n : ℕ) : GluedHomology.ManifoldClass.{u} n where
  Mem M _ := IsGluedManifold n M
  t2Space h := h.isManifold.1
  exists_chart h x := by
    obtain ⟨-, -, ⟨_⟩⟩ := h.isManifold
    let φ := chartAt (EuclideanSpace ℝ (Fin n)) x
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 φ.open_target _ (φ.map_source (mem_chart_source _ x))
    let β := OpenPartialHomeomorph.univBall (φ x) r
    have hβ : β.target ⊆ φ.target := by rwa [OpenPartialHomeomorph.univBall_target _ hr]
    exact ⟨β.trans φ.symm, OpenPartialHomeomorph.isOpenEmbedding _ (eq_univ_of_forall fun v =>
      ⟨by simp [β], hβ (β.map_source (by simp [β]))⟩), 0, by simp [β, φ]⟩
  of_homeomorph := Checks.isGluedManifold_of_homeomorph
  of_disjoint_cover := .of_disjoint_cover
  disk := .disks 1 (Homeomorph.ulift.trans (Homeomorph.uniqueProd (Fin 1) _).symm)

end FurtherTheory
