/-
Quasiconvexity of subgroups in terms of walks.
-/
import Canon.GroupTheory.QuasiconvexSubgroup
import Canon.Lemmas.GroupTheory.CayleyGraph
import Canon.Lemmas.Geometry.Hyperbolic.Graph.CentredOfSlim
import Canon.Lemmas.Geometry.Hyperbolic.Graph.MetricGraphSlim
import Mathlib.GroupTheory.Index

/-!
# Quasiconvexity and walks

* A quasiconvex subgroup is near every vertex of a geodesic walk between its elements.
* Conversely it suffices that it is near every vertex that lies within slack two of such a
  geodesic.
* Subgroups of finite index and finite subgroups are quasiconvex.
-/

open Set
open scoped ENNReal

namespace Subgroup

open SimpleGraph SimpleGraph.MetricGraph

variable {G : Type*} [Group G] {S : Set G} {H : Subgroup G}

/-- The vertices of geodesic walks between elements of a quasiconvex subgroup are uniformly close
to it. -/
theorem IsQuasiconvex.exists_dist_le (hS : Subgroup.closure S = ⊤) (h : H.IsQuasiconvex S) :
    ∃ k : ℕ, ∀ a ∈ H, ∀ b ∈ H, ∀ p : (mulCayley S).Walk a b,
      p.length = (mulCayley S).dist a b → ∀ v ∈ p.support,
        ∃ c ∈ H, (mulCayley S).dist v c ≤ k := by
  obtain ⟨κ, hκ⟩ := h
  refine ⟨⌈κ⌉₊, fun a ha b hb p hp v hv => ?_⟩
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hv
  obtain ⟨γ, hγ, hγi⟩ := exists_isGeodesic_through (connected_mulCayley hS) p hp hi
  obtain ⟨c, hc, hd⟩ := hκ a ha b hb γ _ hγ i ⟨Nat.cast_nonneg _, Nat.cast_le.2 hi⟩
  rw [hγi, edist_ofVertex (connected_mulCayley hS)] at hd
  refine ⟨c, hc, ?_⟩
  have := hd.trans (ENNReal.ofReal_le_ofReal (Nat.le_ceil κ))
  rw [ENNReal.ofReal_natCast] at this
  exact_mod_cast this

/-- A subgroup near every vertex within slack two of a geodesic between its elements is
quasiconvex. -/
theorem isQuasiconvex_of_forall_slack (hS : Subgroup.closure S = ⊤) {k : ℕ}
    (h : ∀ a ∈ H, ∀ b ∈ H, ∀ w,
      (mulCayley S).dist a w + (mulCayley S).dist w b ≤ (mulCayley S).dist a b + 2 →
        ∃ c ∈ H, (mulCayley S).dist w c ≤ k) : H.IsQuasiconvex S := by
  have hG := connected_mulCayley hS
  refine ⟨(k + 1 : ℕ), fun a ha b hb γ L hγ t ht => ?_⟩
  obtain ⟨hL, ha', hb', hiso⟩ := hγ
  obtain ⟨w, hw⟩ := exists_edist_ofVertex_le_one (γ t)
  have d0 := hiso 0 ⟨le_rfl, hL⟩ L ⟨hL, le_rfl⟩
  have d1 := hiso 0 ⟨le_rfl, hL⟩ t ht
  have d2 := hiso t ht L ⟨hL, le_rfl⟩
  rw [ha', hb', zero_sub, abs_neg, abs_of_nonneg hL] at d0
  rw [ha', zero_sub, abs_neg, abs_of_nonneg ht.1] at d1
  rw [hb', abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ht.2)] at d2
  have one : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
  have e0 : ((mulCayley S).dist a b : ℝ) = L := by
    rw [edist_ofVertex hG, ← ENNReal.ofReal_natCast,
      ENNReal.ofReal_eq_ofReal_iff (Nat.cast_nonneg _) hL] at d0
    exact d0
  have e1 : ((mulCayley S).dist a w : ℝ) ≤ t + 1 := by
    have := (PseudoEMetricSpace.edist_triangle (ofVertex a : MetricGraph (mulCayley S)) (γ t)
      (ofVertex w)).trans (add_le_add d1.le hw)
    rw [edist_ofVertex hG, ← ENNReal.ofReal_natCast, one, ← ENNReal.ofReal_add ht.1 zero_le_one,
      ENNReal.ofReal_le_ofReal_iff (by linarith [ht.1])] at this
    exact this
  have e2 : ((mulCayley S).dist w b : ℝ) ≤ L - t + 1 := by
    have hw' : EDist.edist (ofVertex w : MetricGraph (mulCayley S)) (γ t) ≤ 1 := by
      rwa [PseudoEMetricSpace.edist_comm]
    have := (PseudoEMetricSpace.edist_triangle (ofVertex w : MetricGraph (mulCayley S)) (γ t)
      (ofVertex b)).trans (add_le_add hw' d2.le)
    rw [edist_ofVertex hG, ← ENNReal.ofReal_natCast, one,
      ← ENNReal.ofReal_add zero_le_one (sub_nonneg.2 ht.2),
      ENNReal.ofReal_le_ofReal_iff (by linarith [ht.2])] at this
    linarith
  obtain ⟨c, hc, hd⟩ := h a ha b hb w (by
    exact_mod_cast (by linarith : ((mulCayley S).dist a w : ℝ) + (mulCayley S).dist w b ≤
      ((mulCayley S).dist a b : ℝ) + 2))
  refine ⟨c, hc, (PseudoEMetricSpace.edist_triangle _ (ofVertex w) _).trans ?_⟩
  rw [edist_ofVertex hG, ENNReal.ofReal_natCast]
  refine (add_le_add hw (Nat.cast_le.2 hd)).trans (le_of_eq ?_)
  rw [add_comm, Nat.cast_add, Nat.cast_one]

/-- A subgroup of finite index is quasiconvex for every generating set. -/
theorem isQuasiconvex_of_finiteIndex (hS : Subgroup.closure S = ⊤) [H.FiniteIndex] :
    H.IsQuasiconvex S := by
  have : Fintype (G ⧸ H) := Fintype.ofFinite _
  obtain ⟨k, hk⟩ := (Set.finite_range fun q : G ⧸ H =>
    (mulCayley S).dist (1 : G) q.out).bddAbove
  refine isQuasiconvex_of_forall_slack hS (k := k) fun a _ b _ w _ => ?_
  set q : G ⧸ H := QuotientGroup.mk w⁻¹ with hq
  obtain ⟨c, hc⟩ : ∃ c : H, q.out = w⁻¹ * c := QuotientGroup.mk_out_eq_mul H w⁻¹
  refine ⟨c, c.2, ?_⟩
  have e : (mulCayley S).dist w (c : G) = (mulCayley S).dist (1 : G) q.out := by
    obtain ⟨p, hp⟩ := (connected_mulCayley hS).exists_walk_length_eq_dist w (c : G)
    obtain ⟨p', hp'⟩ := (connected_mulCayley hS).exists_walk_length_eq_dist (1 : G) q.out
    let t : ∀ g : G, mulCayley S →g mulCayley S := fun g =>
      ⟨(g * ·), fun h => mulCayley_adj_mul_iff_right.2 h⟩
    refine le_antisymm ?_ ?_
    · have := dist_le ((p'.map (t w)).copy (show w * 1 = w from mul_one w)
        (show w * q.out = c by rw [hc, mul_inv_cancel_left]))
      simpa [hp'] using this
    · have := dist_le ((p.map (t w⁻¹)).copy (show w⁻¹ * w = 1 from inv_mul_cancel w)
        (show w⁻¹ * c = q.out from hc.symm))
      simpa [hp] using this
  rw [e]
  exact hk ⟨q, rfl⟩

/-- A finite subgroup is quasiconvex for every generating set. -/
theorem isQuasiconvex_of_finite (hS : Subgroup.closure S = ⊤) [Finite H] :
    H.IsQuasiconvex S := by
  obtain ⟨k, hk⟩ := (Set.finite_range fun x : H × H =>
    (mulCayley S).dist (x.1 : G) (x.2 : G)).bddAbove
  refine isQuasiconvex_of_forall_slack hS (k := k + 2) fun a ha b hb w hw => ⟨a, ha, ?_⟩
  have h : (mulCayley S).dist a b ≤ k := hk ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  rw [dist_comm]
  omega

end Subgroup
