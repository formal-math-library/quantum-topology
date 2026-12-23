/-
The sign of a topological chart against an orientation.
-/
import Canon.Lemmas.AlgebraicTopology.LocalHomologyChain
import Canon.Lemmas.AlgebraicTopology.OpenSimplex

/-!
# The sign of a topological chart against an orientation

Let `M` be an oriented `C¹` manifold of dimension `n ≠ 0`, and let `g` map an open subset `D` of
a normed space `F` of dimension `n` homeomorphically onto an open subset of `M`: a topological
chart, with no differentiability.  At every point `q` of `D` the affine simplices of `D` around
`q` whose frames have a given orientation `ω` of `F`, read through `g`, represent the
orientation of `M` at `g q` up to one sign `c = ±1`, which is locally constant in `q`.  This
rests on the local homology at a point of an embedded simplex, which is infinite cyclic.

## Main definitions

* `AlgebraicTopology.IsLocalGenerator x σ`: the singular simplex `σ` generates the local
  homology at `x`, on finite chains.
* `Manifold.ChartRep o hg q ω c`: the affine simplices around `q` with frames of the orientation
  `ω`, read through `g` and multiplied by `c`, represent the orientation `o` at `g q`.

## Main results

* `AlgebraicTopology.exists_affineSimplexOn_isLocalGenerator`: a chart has, around every point,
  affine simplices that generate the local homology.
-/

open CategoryTheory Simplicial Opposite Module AlgebraicTopology
open scoped Manifold Topology

noncomputable section

namespace FurtherProofs.RationalSurgery.AlgebraicTopology

section Generator

variable {X : Type} [TopologicalSpace X]

/-- If two chains are homologous relative to `S`, their difference is homologous to zero. -/
theorem HomologousRel.sub_zero {S : Set X} {n : ℕ} {c c' : singularChain X n}
    (h : HomologousRel S c c') : HomologousRel S (c' - c) 0 := by
  obtain ⟨w, u, hu, hw⟩ := h
  exact ⟨-w, -u, Submodule.neg_mem _ hu, by rw [map_neg, hw]; abel⟩

/-- The singular simplex `σ` **generates the local homology at `x`**, on finite chains: no
multiple `k σ` with `k ≠ 0` is homologous to zero relative to the complement of `x`, and every
chain whose boundary misses `x` is homologous to a multiple of `σ` relative to the complement
of `x`. -/
def IsLocalGenerator (x : X) {n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) : Prop :=
  (∀ k : ℤ, HomologousRel {x}ᶜ (Finsupp.single σ k) 0 → k = 0) ∧
    ∀ z : singularChain X n, singularChainBoundary X n z ∈ singularChainsIn X {x}ᶜ (n - 1) →
      ∃ m : ℤ, HomologousRel {x}ᶜ z (Finsupp.single σ m)

/-- **An affine simplex in a chart generates the local homology.**  The standard simplex of
dimension `d + 1` has a point `b` with positive barycentric coordinates such that: if `g` maps
an open subset `D` of a normed space of dimension `d + 1` homeomorphically onto an open subset
of a Hausdorff space, every affine simplex in `D` whose edge vectors form a basis, read through
`g`, generates the local homology at the image of its point with the barycentric coordinates
`b`. -/
theorem exists_stdSimplex_point_forall_isLocalGenerator (d : ℕ) :
    ∃ b : stdSimplex ℝ (Fin (d + 1 + 1)), (∀ i, 0 < b i) ∧
      ∀ {X : Type} [TopologicalSpace X] [T2Space X] {F : Type} [NormedAddCommGroup F]
        [NormedSpace ℝ F] [FiniteDimensional ℝ F] {D : Set F} {g : F → X}
        (hg : ContinuousOn g D), Set.InjOn g D → (∀ U ⊆ D, IsOpen U → IsOpen (g '' U)) →
        ∀ (a : Fin (d + 1 + 1) → F)
          (ha : ∀ t : stdSimplex ℝ (Fin (d + 1 + 1)), SingularSimplex.affine a t ∈ D)
          (w : Basis (Fin (d + 1)) ℝ F), (∀ i, w i = a i.succ - a 0) →
          IsLocalGenerator (g (SingularSimplex.affine a b)) (affineSimplexOn hg a ha) := by
  obtain ⟨b, hb, h⟩ := exists_stdSimplex_point_forall_homologousRel.{0} d
  refine ⟨b, hb, fun {X} _ _ {F} _ _ _ {D} {g} hg hinj hopen a ha w hw => ?_⟩
  let σ : C(stdSimplex ℝ (Fin (d + 2)), X) := ⟨fun t => g (SingularSimplex.affine a t),
    hg.comp_continuous (SingularSimplex.affine a).continuous ha⟩
  have hemb : Topology.IsEmbedding σ :=
    (Continuous.isClosedEmbedding σ.continuous fun t t' htt' =>
      affine_injective_of_basis a w hw (hinj (ha t) (ha t') htt')).isEmbedding
  have hsub : openSimplex a ⊆ D := by
    rintro _ ⟨t, -, rfl⟩
    exact ha t
  have hnhds : Set.range σ ∈ 𝓝 (σ b) := by
    refine Filter.mem_of_superset ((hopen _ hsub (isOpen_openSimplex a w hw)).mem_nhds
      ⟨_, affine_mem_openSimplex a hb, rfl⟩) ?_
    rintro _ ⟨_, ⟨t, -, rfl⟩, rfl⟩
    exact ⟨t, rfl⟩
  exact h σ hemb hnhds

/-- **Generating simplices of a chart.**  Let `g` map an open subset `D` of a normed space of
dimension `d + 1` homeomorphically onto an open subset of a Hausdorff space.  Around every point
`q` of `D` there is an affine simplex in `D`, with `q` in its open interior and with a frame of
any given orientation, which read through `g` generates the local homology at `g q` and whose
boundary misses `g q`. -/
theorem exists_affineSimplexOn_isLocalGenerator [T2Space X] {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {d : ℕ} (hF : finrank ℝ F = d + 1) {D : Set F}
    {g : F → X} (hD : IsOpen D) (hg : ContinuousOn g D) (hinj : Set.InjOn g D)
    (hopen : ∀ U ⊆ D, IsOpen U → IsOpen (g '' U)) {q : F} (hq : q ∈ D)
    (ω : Orientation ℝ F (Fin (d + 1))) :
    ∃ (a : Fin (d + 1 + 1) → F)
      (ha : ∀ t : stdSimplex ℝ (Fin (d + 1 + 1)), SingularSimplex.affine a t ∈ D)
      (t₀ : stdSimplex ℝ (Fin (d + 1 + 1))) (w : Basis (Fin (d + 1)) ℝ F),
      (∀ k, 0 < t₀ k) ∧ SingularSimplex.affine a t₀ = q ∧ (∀ i, w i = a i.succ - a 0) ∧
        w.orientation = ω ∧ IsLocalGenerator (g q) (affineSimplexOn hg a ha) ∧
        singularChainBoundary X (d + 1) (Finsupp.single (affineSimplexOn hg a ha) 1) ∈
          singularChainsIn X {g q}ᶜ d := by
  obtain ⟨b, hb, hgen⟩ := exists_stdSimplex_point_forall_isLocalGenerator d
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hD q hq
  obtain ⟨w, hwω, hsub⟩ :=
    exists_basis_simplexAround_subset_ball hF (Nat.succ_ne_zero d) q ω hr b
  have ha : ∀ t : stdSimplex ℝ (Fin (d + 1 + 1)),
      SingularSimplex.affine (simplexAround q w b) t ∈ D := fun t => hball (hsub t)
  have hw : ∀ i, w i = simplexAround q w b i.succ - simplexAround q w b 0 := fun i =>
    (simplexAround_succ_sub q w b i).symm
  have h₀ : SingularSimplex.affine (simplexAround q w b) b = q :=
    sum_smul_simplexAround q w (stdSimplex.sum_eq_one b)
  have h1 := hgen hg hinj hopen _ ha w hw
  rw [h₀] at h1
  refine ⟨_, ha, b, w, hb, h₀, hw, hwω, h1, ?_⟩
  refine singularChainBoundary_single_affineSimplexOn_mem hg _ ha 1 fun t ht hgt => ?_
  have h2 : SingularSimplex.affine (simplexAround q w b) t = q := hinj (ha t) hq hgt
  have h3 := affine_injective_of_basis _ w hw (h2.trans h₀.symm)
  obtain ⟨k, hk⟩ := ht
  rw [h3] at hk
  exact (hb k).ne' hk

end Generator

end FurtherProofs.RationalSurgery.AlgebraicTopology
