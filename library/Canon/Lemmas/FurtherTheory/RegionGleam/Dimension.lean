/-
The dimension of simplicial complexes under piecewise linear maps.
-/
import Canon.Lemmas.SimplicialComplex.OnFinsupp
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Basic
import Mathlib.Analysis.Convex.Radon
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Dimension

If finitely many sets cover a simplex then one of them contains as many affinely independent points
as the simplex has vertices, for instance points on a moment curve.  So a piecewise linear
homeomorphism does not lower the dimension, and a combinatorial `n`-manifold with boundary has no
faces of more than `n + 1` vertices.

## Main results

* `FurtherTheory.RegionGleam.exists_affineIndependent_of_cover`: covers of a simplex.
* `FurtherTheory.RegionGleam.card_le_of_isCombinatorialManifoldWithBoundary`: faces of manifolds.
-/

open Set Geometry Geometry.SimplicialComplex

namespace FurtherTheory.RegionGleam

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- **Covers of a simplex.**  If finitely many sets cover a simplex then one of them contains as
many affinely independent points of it as it has vertices. -/
theorem exists_affineIndependent_of_cover {t : Finset E} (ht : AffineIndependent ℝ ((↑) : t → E))
    (hne : t.Nonempty) {ι : Type*} [Finite ι] {P : ι → Set E}
    (hP : convexHull ℝ (t : Set E) ⊆ ⋃ i, P i) :
    ∃ i, ∃ q : Fin t.card → E, AffineIndependent ℝ q ∧
      ∀ k, q k ∈ convexHull ℝ (t : Set E) ∩ P i := by
  classical
  let v : Fin t.card → E := fun j => (t.equivFin.symm j : E)
  have hv : AffineIndependent ℝ v := ht.comp_embedding t.equivFin.symm.toEmbedding
  -- a moment curve
  let a : ℕ → ℝ := fun m => m + 1
  have ha : ∀ m, 0 < a m := fun m => by positivity
  let S : ℕ → ℝ := fun m => ∑ j : Fin t.card, a m ^ (j : ℕ)
  have hS : ∀ m, 0 < S m := fun m => Finset.sum_pos (fun j _ => pow_pos (ha m) _)
    ⟨⟨0, hne.card_pos⟩, Finset.mem_univ _⟩
  let x : ℕ → E := fun m => ∑ j : Fin t.card, (a m ^ (j : ℕ) / S m) • v j
  have hx : ∀ m, x m ∈ convexHull ℝ (t : Set E) := fun m =>
    (convex_convexHull ℝ _).sum_mem (fun j _ => (div_pos (pow_pos (ha m) _) (hS m)).le)
      (by rw [← Finset.sum_div]; exact div_self (hS m).ne')
      fun j _ => subset_convexHull ℝ _ (t.equivFin.symm j).2
  choose i hi using fun m => mem_iUnion.1 (hP (hx m))
  obtain ⟨i₀, hinf⟩ := Finite.exists_infinite_fiber i
  let m : Fin t.card → ℕ := fun k => (Infinite.natEmbedding (i ⁻¹' {i₀}) k : ℕ)
  have hm : Function.Injective m := fun k l h =>
    Fin.ext ((Infinite.natEmbedding (i ⁻¹' {i₀})).injective (Subtype.ext h))
  have hmi : ∀ k, i (m k) = i₀ := fun k => (Infinite.natEmbedding (i ⁻¹' {i₀}) k).2
  refine ⟨i₀, fun k => x (m k), ?_, fun k => ⟨hx _, hmi k ▸ hi _⟩⟩
  refine (affineIndependent_iff_of_fintype _ _).2 fun c hc0 hc k => ?_
  rw [Finset.univ.weightedVSub_eq_linear_combination hc0] at hc
  have hsum : ∑ j : Fin t.card, (∑ k, c k * (a (m k) ^ (j : ℕ) / S (m k))) • v j = 0 := by
    rw [← hc]
    simp only [x, Finset.sum_smul, Finset.smul_sum, mul_smul]
    exact Finset.sum_comm
  have hzero := affineIndependent_iff.1 hv Finset.univ _ (by
    rw [Finset.sum_comm, ← hc0]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum, ← Finset.sum_div, div_self (hS _).ne', mul_one]) hsum
  have key := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (f := fun k => a (m k))
    (v := fun k => c k / S (m k)) (fun k l h => hm (by exact_mod_cast add_right_cancel h))
    fun j => by
      rw [← hzero j (Finset.mem_univ j)]
      exact Finset.sum_congr rfl fun k _ => by ring
  exact (div_eq_zero_iff.1 (congrFun key k)).resolve_right (hS _).ne'

/-- An affine map that is injective on the convex hull of affinely independent points keeps them
affinely independent. -/
theorem affineIndependent_comp_of_injOn {ι : Type*} {q : ι → E} (hq : AffineIndependent ℝ q)
    {g : E →ᵃ[ℝ] F} (hg : InjOn g (convexHull ℝ (range q))) : AffineIndependent ℝ (g ∘ q) := by
  by_contra h
  obtain ⟨I, y, hy, hy'⟩ := Convex.radon_partition h
  rw [image_comp, ← g.image_convexHull] at hy hy'
  obtain ⟨a, ha, rfl⟩ := hy
  obtain ⟨b, hb, hab⟩ := hy'
  rw [hg (convexHull_mono (image_subset_range q _) hb)
    (convexHull_mono (image_subset_range q _) ha) hab] at hb
  exact disjoint_left.1 (hq.affineSpan_disjoint_of_disjoint disjoint_compl_right)
    (convexHull_subset_affineSpan _ ha) (convexHull_subset_affineSpan _ hb)

/-- A piecewise linear homeomorphism does not lower the dimension. -/
theorem exists_card_le {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F} (f : PLEquiv K L)
    {t : Finset E} (ht : t ∈ K.faces) : ∃ s ∈ L.faces, t.card ≤ s.card := by
  classical
  obtain ⟨-, T, hT, hTK, hf⟩ := f.isPLMap_toFun
  have := hT.to_subtype
  have := f.isPLMap_invFun.1.to_subtype
  obtain ⟨⟨i, j⟩, q, hq, hqP⟩ := exists_affineIndependent_of_cover (K.indep ht)
    (K.nonempty_of_mem_faces ht) (ι := T.faces × L.faces)
    (P := fun i => {x | x ∈ convexHull ℝ (i.1 : Set E) ∧
      ∃ h : x ∈ K.space, (f.toFun ⟨x, h⟩ : F) ∈ convexHull ℝ (i.2 : Set F)}) fun x hx => by
    have hxK := K.convexHull_subset_space ht hx
    obtain ⟨a, ha, hxa⟩ := mem_space_iff.1 (hTK ▸ hxK)
    obtain ⟨b, hb, hxb⟩ := mem_space_iff.1 (f.toFun ⟨x, hxK⟩).2
    exact mem_iUnion.2 ⟨(⟨a, ha⟩, ⟨b, hb⟩), hxa, hxK, hxb⟩
  obtain ⟨g, hg⟩ := hf i i.2
  have hiK : convexHull ℝ (i : Set E) ⊆ K.space := hTK ▸ T.convexHull_subset_space i.2
  have hgi : InjOn g (convexHull ℝ (i : Set E)) := fun x hx y hy h => by
    rw [← hg ⟨x, hiK hx⟩ hx, ← hg ⟨y, hiK hy⟩ hy] at h
    exact congrArg Subtype.val (f.injective (Subtype.ext h))
  have hind := affineIndependent_comp_of_injOn hq (g := g) (hgi.mono
    (convexHull_min (range_subset_iff.2 fun k => (hqP k).2.1) (convex_convexHull ℝ _)))
  refine ⟨j, j.2, ?_⟩
  have hcard := AffineIndependent.card_le_card_of_subset_affineSpan (k := ℝ)
    (s := Finset.univ.image (g ∘ q)) (t := j)
    (hind.range.mono (s := (Finset.univ.image (g ∘ q) : Finset F))
      (by rw [Finset.coe_image, Finset.coe_univ, image_univ])) fun y hy => by
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      obtain ⟨-, hk, h, hj⟩ := hqP k
      exact (hg ⟨q k, h⟩ hk).subst (motive := (· ∈ affineSpan ℝ (j : Set F)))
        (convexHull_subset_affineSpan _ hj)
  rwa [Finset.card_image_of_injective _ hind.injective, Finset.card_univ, Fintype.card_fin] at hcard

/-- **Dimension of manifolds.**  The faces of a combinatorial `n`-manifold with boundary have at
most `n + 1` vertices. -/
theorem card_le_of_isCombinatorialManifoldWithBoundary [DecidableEq E] {K : SimplicialComplex ℝ E}
    {n : ℕ} (hK : K.IsCombinatorialManifoldWithBoundary n) {s : Finset E} (hs : s ∈ K.faces) :
    s.card ≤ n + 1 := by
  obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs
  rw [← Finset.card_erase_add_one hv, add_le_add_iff_right]
  obtain he | hne := (s.erase v).eq_empty_or_nonempty
  · simp [he]
  have hsv : s.erase v ∈ (K.link {v}).faces :=
    ⟨K.down_closed hs (Finset.erase_subset _ _) hne, by simp, by
      rwa [← Finset.insert_eq, Finset.insert_erase hv]⟩
  have hlink := hK.2 v (K.down_closed hs (Finset.singleton_subset_iff.2 hv) (by simp))
  match n with
  | 0 =>
    have hlink : (K.link {v}).faces = ∅ := hlink
    simp [hlink] at hsv
  | m + 1 =>
    rcases hlink with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
    · obtain ⟨t, ht, hst⟩ := exists_card_le f hsv
      obtain ⟨u, hu, rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp ht
      refine hst.trans (Finset.card_image_le.trans (Nat.lt_succ_iff.1 ?_))
      simpa using (Finset.card_lt_iff_ne_univ u).2 hu.2
    · obtain ⟨t, ht, hst⟩ := exists_card_le f hsv
      obtain ⟨u, hu, rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp ht
      refine hst.trans (Finset.card_image_le.trans ?_)
      simpa using Finset.card_le_univ u

end FurtherTheory.RegionGleam
