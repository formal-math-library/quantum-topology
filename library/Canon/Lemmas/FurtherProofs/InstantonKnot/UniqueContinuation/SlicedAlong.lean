/-
Terms on closed four-manifolds which only depend on the slices of products, one of which is a given
piece of a cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.UniqueContinuation.Equation
import Canon.Lemmas.FurtherProofs.InstantonKnot.UniqueContinuation.Products

/-!
# Terms which are sliced along a piece of a cylinder

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsSlicedAlong F c Q`: the term `Q` only depends on
  the slices of products, one of which is the piece `c` of a cylinder.

## Main result

* `FurtherProofs.InstantonKnot.MetricFrame.isProductSystem_univ`: a piece of a cylinder as the
  only product.
-/

open scoped Manifold ContDiff
open Set Manifold
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {c : OpenPartialHomeomorph (ℝ × N) M}

/-- A piece of a cylinder as the only product. -/
theorem MetricFrame.isProductSystem_univ {n : ℕ} [BoundarylessManifold J N] [CompactSpace N]
    [ConnectedSpace N] {T : MetricFrame I M (n + 1)} {T' : MetricFrame J N n}
    (hc : T'.cylinder.IsIdentification T c) {s t : ℝ} (hcs : c.source = Ioo s t ×ˢ univ) :
    T.IsProductSystem univ (fun (_ : Unit) y => (c.symm y).1) (fun _ => c.target)
      fun _ => Ioo s t where
  isOpen := isOpen_univ
  isProduct _ := by
    have h1 := (T'.isProduct_cylinder.inter_preimage isOpen_Ioo ordConnected_Ioo
      (subset_univ (Ioo s t))).image hc (by rw [hcs, univ_inter, ← prod_univ])
    rwa [univ_inter, ← prod_univ, ← hcs, c.image_source_eq_target] at h1
  mem_or_exists_mem _ := .inl trivial
  eq_of_mem _ _ _ _ _ := rfl
  exists_inter_eq _ := ⟨univ, isOpen_univ, by simp⟩
  isPreconnected _ O _ hO hOJ := by
    have h1 : O ×ˢ univ ⊆ c.source := hcs ▸ prod_mono_left hOJ
    have h2 : c.target ∩ (fun y => (c.symm y).1) ⁻¹' O = c '' O ×ˢ univ := by
      ext y
      constructor
      · exact fun hy => ⟨_, ⟨hy.2, mem_univ _⟩, c.right_inv hy.1⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨c.map_source (h1 hp), by rw [mem_preimage, c.left_inv (h1 hp)]; exact hp.1⟩
    rw [h2]
    exact (hO.isPreconnected.prod isPreconnected_univ).image _ (c.continuousOn.mono h1)

/-- The term `Q` vanishes on an open set, and on disjoint products, which cover the rest, it only
depends on the connection on the slices.  The piece `c` of a cylinder is one of the products, and it
meets the open set. -/
def QuaternionBundle.IsSlicedAlong {T : MetricFrame I M 4} (F : QuaternionBundle T)
    (c : OpenPartialHomeomorph (ℝ × N) M) (Q : (M → FormSpace) → M → FormSpace) : Prop :=
  ∃ (κ : Type) (Ω : Set M) (t : κ → M → ℝ) (L : κ → Set M) (J' : κ → Set ℝ) (k : κ),
    T.IsProductSystem Ω t L J' ∧ F.IsSliced Ω t L Q ∧ L k = c.target ∧
      (∀ q ∈ c.source, t k (c q) = q.1) ∧ (Ω ∩ L k).Nonempty

end FurtherProofs.InstantonKnot
