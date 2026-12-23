import Canon.Topology.Knot.Khovanov.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Connected.Clopen

/-!
# Cubes over at most one crossing

Lemmas used by the one-crossing models of the cube of resolutions:

* `Khovanov.mk_eq_mk_of_isPreconnected`, `Khovanov.mk_ne_mk_of_isClosed`: when two points of a
  subset of a topological space lie in the same connected component of that subset;
* `Khovanov.isConnected_sphere_plane`: a sphere of the plane `ℝ × ℝ` is connected;
* `Khovanov.differential_lof`: the cube differential on a summand;
* `Khovanov.differential_comp_differential_of_subsingleton`: over at most one crossing the cube
  differential squares to zero, whatever the edge maps;
* `Khovanov.tprod_one_ne_zero_of_nontrivial`: the pure tensor of units is not zero over a
  nontrivial ring.
-/

open scoped TensorProduct

noncomputable section

universe u

namespace Khovanov

section Components

variable {E : Type*} [TopologicalSpace E]

/-- Two points of a preconnected subset `A` of `S` lie in the same connected component of
`S`. -/
theorem mk_eq_mk_of_isPreconnected {S A : Set E} (hA : IsPreconnected A) (hAS : A ⊆ S) {p q : S}
    (hp : (p : E) ∈ A) (hq : (q : E) ∈ A) :
    ConnectedComponents.mk p = ConnectedComponents.mk q := by
  rw [ConnectedComponents.coe_eq_coe']
  have h : IsPreconnected (Subtype.val ⁻¹' A : Set S) := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      Set.inter_eq_right.2 hAS]
    exact hA
  exact h.subset_connectedComponent hq hp

/-- For disjoint closed sets `A` and `B` and a subset `S` of `A ∪ B`, a point of `S` in `A` and
a point of `S` in `B` lie in different connected components of `S`. -/
theorem mk_ne_mk_of_isClosed {S A B : Set E} (hA : IsClosed A) (hB : IsClosed B)
    (hAB : Disjoint A B) (hS : S ⊆ A ∪ B) {p q : S} (hp : (p : E) ∈ A) (hq : (q : E) ∈ B) :
    ConnectedComponents.mk p ≠ ConnectedComponents.mk q := by
  intro h
  rw [ConnectedComponents.coe_eq_coe'] at h
  have hc : IsClopen (Subtype.val ⁻¹' B : Set S) := by
    refine ⟨hB.preimage continuous_subtype_val, ?_⟩
    have e : (Subtype.val ⁻¹' B : Set S) = (Subtype.val ⁻¹' A)ᶜ := by
      ext ⟨x, hx⟩
      simp only [Set.mem_preimage, Set.mem_compl_iff]
      exact ⟨fun hxB hxA => Set.disjoint_left.1 hAB hxA hxB, fun hxA => (hS hx).resolve_left hxA⟩
    rw [e]
    exact (hA.preimage continuous_subtype_val).isOpen_compl
  exact Set.disjoint_left.1 hAB hp (hc.connectedComponent_subset hq h)

/-- A sphere of the plane `ℝ × ℝ` (for its norm, the larger of the two absolute values: the
boundary of a square) is connected. -/
theorem isConnected_sphere_plane (p : ℝ × ℝ) {r : ℝ} (hr : 0 ≤ r) :
    IsConnected (Metric.sphere p r) :=
  isConnected_sphere
    (by
      have h : (1 : Cardinal) < 1 + 1 := by
        rw [one_add_one_eq_two]
        exact Cardinal.one_lt_two
      simpa using h) p hr

end Components

section Cube

variable (R : Type u) [CommRing R] {X : Type u} [Fintype X] [DecidableEq X]
  {res : (X → Bool) → Set (ℝ × ℝ)}

/-- Turning the crossing `x` of a vertex of degree `i` from `0` to `1` gives a vertex of degree
`i + 1`. -/
theorem card_update_sub {o i : ℤ} (J : Vertex X o i) {x : X} (h : J.1 x = false) :
    ((Finset.univ.filter fun y => Function.update J.1 x true y = true).card : ℤ) - o = i + 1 := by
  have hJ := J.2
  have e : (Finset.univ.filter fun y => Function.update J.1 x true y = true) =
      insert x (Finset.univ.filter fun y => J.1 y = true) := by
    ext y
    by_cases hy : y = x
    · simp [hy]
    · simp [hy]
  rw [e, Finset.card_insert_of_notMem (by simp [h])]
  push_cast
  omega

/-- The cube differential on the summand of a vertex `J`: the sum over the crossings `x` at `0`
of the signed edge maps into the summands of the vertices `J` with `x` turned to `1`. -/
theorem differential_lof (edge : ∀ J x, J x = false →
      CubeModule R res J →ₗ[R] CubeModule R res (Function.update J x true))
    (s : (X → Bool) → X → ℤˣ) (o i : ℤ) (J : Vertex X o i) (w : CubeModule R res J.1) :
    differential R edge s o i (DirectSum.lof R _ (fun J => CubeModule R res J.1) J w) =
      ∑ x : X, if h : J.1 x = false then
        (s J.1 x : ℤ) • DirectSum.lof R (Vertex X o (i + 1)) (fun J' => CubeModule R res J'.1)
          ⟨Function.update J.1 x true, card_update_sub J h⟩ (edge J.1 x h w)
      else 0 := by
  rw [differential, DirectSum.toModule_lof, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs with h
  · rfl
  · rfl

/-- Over at most one crossing the cube differential squares to zero, whatever the edge maps and
the signs: no vertex has two crossings to turn. -/
theorem differential_comp_differential_of_subsingleton [Subsingleton X]
    (edge : ∀ J x, J x = false →
      CubeModule R res J →ₗ[R] CubeModule R res (Function.update J x true))
    (s : (X → Bool) → X → ℤˣ) (o i : ℤ) :
    differential R edge s o (i + 1) ∘ₗ differential R edge s o i = 0 := by
  refine DirectSum.linearMap_ext R fun J => LinearMap.ext fun w => ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply]
  rw [differential_lof, map_sum]
  refine Finset.sum_eq_zero fun x _ => ?_
  split_ifs with h
  · have hx : ∀ y, ¬Function.update J.1 x true y = false := fun y => by
      rw [Subsingleton.elim y x]
      simp
    have key : differential R edge s o (i + 1) (DirectSum.lof R (Vertex X o (i + 1))
        (fun J' => CubeModule R res J'.1) ⟨Function.update J.1 x true, card_update_sub J h⟩
        (edge J.1 x h w)) = 0 := by
      rw [differential_lof]
      exact Finset.sum_eq_zero fun y _ => dif_neg (hx y)
    rw [map_zsmul, key, zsmul_zero]
  · exact map_zero _

end Cube

/-- Over a nontrivial ring the pure tensor of units `1 ⊗ ⋯ ⊗ 1` of dual numbers is not zero. -/
theorem tprod_one_ne_zero_of_nontrivial (R : Type*) [CommRing R] [Nontrivial R] (κ : Type*)
    [Fintype κ] : (⨂ₜ[R] _ : κ, (1 : DualNumber R)) ≠ 0 := by
  intro h
  have h1 := congrArg (PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra R κ R).compLinearMap
    fun _ => (TrivSqZeroExt.fstHom R R R).toLinearMap)) h
  rw [PiTensorProduct.lift.tprod, map_zero] at h1
  simp at h1

end Khovanov
