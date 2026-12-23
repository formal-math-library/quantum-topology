/-
The coordinates of the resolved conifold are the total space of two tautological lines.
-/
import Canon.Lemmas.Geometry.Conifold.Transition
import Canon.Lemmas.Geometry.Conifold.HolomorphicVolume
import Mathlib.LinearAlgebra.Projectivization.Basic

/-!
# The line model of the resolved conifold

The unit vectors of `ℝ³` are the lines of `ℂ²` by the fixed lines of their projections, so a point
`(n, W)` of the resolved conifold is a line with two vectors in it, a point of the total space of
`O(-1) ⊕ O(-1)`.  Forgetting the line collapses the zero section to the origin and is injective
elsewhere, with image the cone `det W = 0`; the transition is its inverse in the coordinates
`(q, p)`.

## Main results

* `ConifoldTransition.existsUnique_lineProjection_fixed`: a nonzero vector of `ℂ²` is fixed by
  the projection of exactly one unit vector.
* `ConifoldTransition.exists_equiv_projectivization`: the unit sphere is the projective line.
* `ConifoldTransition.mem_resolvedConifold_iff_columns_mem`: membership by the columns.
* `ConifoldTransition.image_snd_resolvedConifold`, `ConifoldTransition.injOn_snd_resolvedConifold`,
  `ConifoldTransition.mem_zeroSection_iff_snd_eq_zero`: the collapse onto the cone.
* `ConifoldTransition.bijOn_snd_comp_conifoldMap`: the transition followed by the collapse.
-/

open scoped Matrix LinearAlgebra.Projectivization
open Projectivization

noncomputable section

namespace ConifoldTransition

/-- Two copies of a vector give a point of the resolved conifold exactly over the unit vectors
whose projection fixes the vector. -/
theorem mem_resolvedConifold_column_iff (n : Fin 3 → ℝ) (v : Fin 2 → ℂ) :
    (n, fun i _ => v i) ∈ resolvedConifold ↔ n ⬝ᵥ n = 1 ∧ lineProjection n *ᵥ v = v := by
  refine and_congr Iff.rfl ⟨fun h => funext fun i => ?_, fun h => ?_⟩
  · simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (congrFun h i) 0
  · ext i j
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun h i

/-- A nonzero vector of `ℂ²` is fixed by the projection of exactly one unit vector. -/
theorem existsUnique_lineProjection_fixed {v : Fin 2 → ℂ} (hv : v ≠ 0) :
    ∃! n : Fin 3 → ℝ, n ⬝ᵥ n = 1 ∧ lineProjection n *ᵥ v = v := by
  have hW : (fun i _ => v i : Fin 2 → Fin 2 → ℂ) ≠ 0 := fun h =>
    hv (funext fun i => congrFun (congrFun h i) 0)
  refine ⟨columnLine fun i _ => v i, (mem_resolvedConifold_column_iff _ v).1
    (columnLine_mem (by ring) fun h => hW ?_), fun n hn =>
      (columnLine_eq ((mem_resolvedConifold_column_iff n v).2 hn) hW).symm⟩
  refine funext fun i => funext fun j => Complex.normSq_eq_zero.1 ?_
  exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg _).1
    ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      Complex.normSq_nonneg _).1 h i (Finset.mem_univ i)) j (Finset.mem_univ j)

/-- The unit sphere is the projective line: the line of a unit vector is the space fixed by its
projection. -/
theorem exists_equiv_projectivization :
    ∃ e : {n : Fin 3 → ℝ // n ⬝ᵥ n = 1} ≃ ℙ ℂ (Fin 2 → ℂ),
      ∀ n (v : Fin 2 → ℂ), v ∈ (e n).submodule ↔ lineProjection n.1 *ᵥ v = v := by
  have hex : ∀ n : {n : Fin 3 → ℝ // n ⬝ᵥ n = 1}, ∃ p : ℙ ℂ (Fin 2 → ℂ),
      ∀ v, v ∈ p.submodule ↔ lineProjection n.1 *ᵥ v = v := by
    intro n
    obtain ⟨e, α, hαe, hP⟩ := exists_lineProjection_eq n.2
    have hmul : ∀ v, lineProjection n.1 *ᵥ v = (α 0 * v 0 + α 1 * v 1) • e := fun v => by
      ext i
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hP]
      ring
    have he : e ≠ 0 := fun h => by simp [h] at hαe
    refine ⟨mk ℂ e he, fun v => ?_⟩
    rw [submodule_mk, Submodule.mem_span_singleton, hmul]
    refine ⟨?_, fun h => ⟨_, h⟩⟩
    rintro ⟨c, rfl⟩
    congr 1
    simp
    linear_combination c * hαe
  choose p hp using hex
  refine ⟨Equiv.ofBijective p ⟨fun n m h => ?_, fun q => ?_⟩, hp⟩
  · obtain ⟨w, -, hw⟩ := existsUnique_lineProjection_fixed (p n).rep_nonzero
    have hn := (hp n (p n).rep).1 (by rw [submodule_eq]; exact Submodule.mem_span_singleton_self _)
    have hm := (hp m (p n).rep).1 (by
      rw [← h, submodule_eq]; exact Submodule.mem_span_singleton_self _)
    exact Subtype.ext ((hw _ ⟨n.2, hn⟩).trans (hw _ ⟨m.2, hm⟩).symm)
  · obtain ⟨n, ⟨hn, hfix⟩, -⟩ := existsUnique_lineProjection_fixed q.rep_nonzero
    refine ⟨⟨n, hn⟩, ?_⟩
    have hmem := (hp ⟨n, hn⟩ q.rep).2 hfix
    rw [submodule_eq, Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    conv_rhs => rw [← mk_rep q]
    conv_lhs => rw [← mk_rep (p ⟨n, hn⟩)]
    exact ((mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨c, hc⟩).symm

/-- A point of the resolved conifold is a line with two vectors in it, the columns of the
matrix. -/
theorem mem_resolvedConifold_iff_columns_mem (x : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) :
    x ∈ resolvedConifold ↔
      x.1 ⬝ᵥ x.1 = 1 ∧ ∀ j, lineProjection x.1 *ᵥ (fun i => x.2 i j) = fun i => x.2 i j := by
  refine and_congr Iff.rfl ⟨fun h j => funext fun i => ?_, fun h => ?_⟩
  · simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (congrFun h i) j
  · ext i j
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (h j) i

/-- The collapse sends exactly the zero section to the origin. -/
theorem mem_zeroSection_iff_snd_eq_zero {x : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)}
    (hx : x ∈ resolvedConifold) : x ∈ zeroSection ↔ x.2 = 0 :=
  and_iff_right hx

/-- The collapse is injective off the zero section. -/
theorem injOn_snd_resolvedConifold :
    Set.InjOn (fun x : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) => x.2)
      (resolvedConifold \ zeroSection) := by
  rintro ⟨n, W⟩ ⟨hn, hn0⟩ ⟨m, W'⟩ ⟨hm, -⟩ (rfl : W = W')
  have hW : W ≠ 0 := fun h => hn0 ⟨hn, h⟩
  exact Prod.ext ((columnLine_eq hn hW).symm.trans (columnLine_eq hm hW)) rfl

/-- The collapse maps the resolved conifold onto the cone `det W = 0`. -/
theorem image_snd_resolvedConifold :
    Prod.snd '' resolvedConifold = {W : Fin 2 → Fin 2 → ℂ | (Matrix.of W).det = 0} := by
  ext W
  simp only [Set.mem_image, Set.mem_ofPred_eq, Matrix.det_fin_two, Matrix.of_apply]
  refine ⟨fun ⟨x, hx, hW⟩ => hW ▸ det_eq_zero hx, fun h => ?_⟩
  by_cases hW : W = 0
  · refine ⟨(![0, 0, 1], 0), ⟨by simp [dotProduct, Fin.sum_univ_three], ?_⟩, hW.symm⟩
    show lineProjection _ * (0 : Matrix (Fin 2) (Fin 2) ℂ) = 0
    rw [Matrix.mul_zero]
  · refine ⟨(columnLine W, W), columnLine_mem h fun e => hW (funext fun i => funext fun j =>
      Complex.normSq_eq_zero.1 ?_), rfl⟩
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg _).1
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        Complex.normSq_nonneg _).1 e i (Finset.mem_univ i)) j (Finset.mem_univ j)

/-- The transition followed by the collapse identifies `T^*S³ ∖ S³` with the cone without its
vertex. -/
theorem bijOn_snd_comp_conifoldMap :
    Set.BijOn (fun a => (conifoldMap a).2) {a | a ∈ cotangentSphere ∧ a.2 ≠ 0}
      {W : Fin 2 → Fin 2 → ℂ | (Matrix.of W).det = 0 ∧ W ≠ 0} := by
  have hmem : ∀ a ∈ cotangentSphere, a.2 ≠ 0 → conifoldMap a ∈ resolvedConifold \ zeroSection :=
    fun a ha h0 => conifoldMap_mem ha h0
  refine ⟨fun a ha => ⟨?_, fun h => (hmem a ha.1 ha.2).2 ⟨(hmem a ha.1 ha.2).1, h⟩⟩,
    fun a ha b hb h => ?_, fun W hW => ?_⟩
  · have := image_snd_resolvedConifold.subset ⟨_, (conifoldMap_mem ha.1 ha.2).1, rfl⟩
    simpa using this
  · exact injOn_conifoldMap ha hb
      (injOn_snd_resolvedConifold (hmem a ha.1 ha.2) (hmem b hb.1 hb.2) h)
  · obtain ⟨x, hx, rfl⟩ := image_snd_resolvedConifold.symm.subset hW.1
    obtain ⟨h1, h2, h3⟩ := conifoldMap_conifoldInverse (x := x) ⟨hx, fun h => hW.2 h.2⟩
    exact ⟨conifoldInverse x, ⟨h1, h2⟩, congrArg Prod.snd h3⟩

end ConifoldTransition
