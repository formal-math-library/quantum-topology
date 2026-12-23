/-
Excision of the point at infinity of the one-point compactification.
-/
import Canon.Lemmas.AlgebraicTopology.RelativeMap
import Canon.Lemmas.RelativeCohomology.BundlePullback
import Canon.Lemmas.RelativeCohomology.ComplRestrict
import Canon.Lemmas.RelativeCohomology.Excision
import Canon.Lemmas.RelativeCohomology.Forget
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Excision of the point at infinity

For a compact subset `K` of a Hausdorff space `M` the inclusion of `M` into its one-point
compactification induces an isomorphism from the cohomology relative to the complement of `K` in
the compactification to that relative to the complement of `K` in `M`.

## Main results

* `FurtherTheory.OnePointExcision.bijective_map_coe`: the isomorphism.
* `FurtherTheory.OnePointExcision.mapsTo_coe`: the map of pairs.
-/

open TopologicalSpace Set AlgebraicTopology

namespace FurtherTheory.OnePointExcision

variable (R : Type) [CommRing R] (A : Type) [AddCommGroup A] [Module R A] {M : Type}
  [TopologicalSpace M]

/-- The inclusion of a space into its one-point compactification. -/
def coe : C(M, OnePoint M) :=
  ⟨(↑), OnePoint.continuous_coe⟩

/-- The inclusion carries the complement of a set to the complement of its image. -/
theorem mapsTo_coe (K : Set M) : MapsTo (coe : C(M, OnePoint M)) Kᶜ ((↑) '' K)ᶜ :=
  fun _ hx ⟨_, hy, he⟩ => hx (OnePoint.coe_injective he ▸ hy)

/-- The complements of the images of two sets are ordered as those of the sets. -/
theorem mapsTo_id_compl_image {K L : Set M} (h : K ⊆ L) :
    MapsTo (ContinuousMap.id (OnePoint M)) ((↑) '' L)ᶜ ((↑) '' K)ᶜ :=
  fun _ hx hK => hx (image_mono h hK)

/-- **Excision.** The point at infinity may be cut out. -/
theorem bijective_map_coe [T2Space M] (n : ℕ) (K : Compacts M) :
    Function.Bijective
      (relativeCohomology.map R A n (coe : C(M, OnePoint M)) (mapsTo_coe (K : Set M))) := by
  have hpre : (coe : C(M, OnePoint M)) ⁻¹' ((↑) '' (K : Set M))ᶜ = (K : Set M)ᶜ := by
    ext z
    show (z : OnePoint M) ∉ (↑) '' (K : Set M) ↔ z ∉ (K : Set M)
    rw [OnePoint.coe_injective.mem_set_image]
  have hcov : interior (range (coe : C(M, OnePoint M))) ∪
      interior ((↑) '' (K : Set M) : Set (OnePoint M))ᶜ = univ := by
    rw [show range (coe : C(M, OnePoint M)) = range ((↑) : M → OnePoint M) from rfl,
      OnePoint.isOpen_range_coe.interior_eq,
      (OnePoint.isClosed_image_coe.2 ⟨K.isCompact.isClosed, K.isCompact⟩).isOpen_compl.interior_eq]
    refine eq_univ_of_forall fun x => ?_
    induction x using OnePoint.rec with
    | infty => exact Or.inr OnePoint.infty_notMem_image_coe
    | coe x => exact Or.inl (mem_range_self x)
  have key : ∀ (W : Set M), W = (coe : C(M, OnePoint M)) ⁻¹' ((↑) '' (K : Set M))ᶜ →
      ∀ h : MapsTo (coe : C(M, OnePoint M)) W ((↑) '' (K : Set M))ᶜ,
        Function.Bijective (relativeCohomology.map R A n coe h) := by
    rintro _ rfl h
    exact relativeCohomology.bijective_map_excision (R := R) (A := A) coe
      OnePoint.isOpenEmbedding_coe.isEmbedding _ hcov n h
  exact key _ hpre.symm _

end FurtherTheory.OnePointExcision
