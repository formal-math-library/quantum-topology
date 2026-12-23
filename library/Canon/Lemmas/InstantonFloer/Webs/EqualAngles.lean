/-
Four points of a sphere joined by six arcs that meet at equal angles.
-/
import Canon.Lemmas.InstantonFloer.Webs.OppositeArcs
import Canon.Lemmas.Supplements.FoamVertices.Inside

/-!
# Arcs at equal angles

Let four points of the sphere be joined by six arcs of great circles that do not cross.  If at each
point a positive combination of the middles of its three arcs lies in the line of the point, as for
arcs at equal angles, then no two of the points are opposite and the origin lies inside the
tetrahedron of the four points.

## Main result

* `InstantonWeb.zero_mem_interior_of_relations`
-/

open Set FurtherNotions.FoamSeams ConeMotion InstantonWeb InstantonWeb.StandardPosition

noncomputable section

namespace InstantonWeb

variable {v : Fin 4 → Space} {mid : Fin 4 → Fin 4 → Space}

/-- Two arcs at a point leave it in different directions. -/
private theorem ne_of_middle (h : IsTetrahedralData v mid) {i k l : Fin 4} (hik : i ≠ k)
    (hil : i ≠ l) (hkl : k ≠ l) {s t t' : ℝ} (ht : 0 < t) (ht' : 0 ≤ t') :
    t • middle mid i k ≠ s • v i + t' • middle mid i l := fun e => by
  have key (i k : Fin 4) (hik : i ≠ k) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
      (Pi.single (edge i i) s + Pi.single (edge i k) t : Fin 4 × Fin 4 → ℝ) ∈ coords halves := by
    refine ⟨add_nonneg (Pi.single_nonneg.2 hs) (Pi.single_nonneg.2 ht), _, ⟨i, k, hik, rfl⟩, ?_⟩
    exact (Function.support_add _ _).trans (union_subset
      (Pi.support_single_subset.trans (by simp)) (Pi.support_single_subset.trans (by simp)))
  have h1 := isEmbedded_corners h (key i k hik (abs_nonneg s) ht.le)
    (key i l hil (s := |s| + s) (by linarith [neg_abs_le s]) ht') (by
      simp only [sum_single, corners_self, corners_edge hik, corners_edge hil, e]
      module)
  have h2 := congrFun h1 (edge i k)
  have h3 : edge i k ≠ edge i i ∧ edge i k ≠ edge i l :=
    (by decide : ∀ i k l : Fin 4, i ≠ k → i ≠ l → k ≠ l → edge i k ≠ edge i i ∧
      edge i k ≠ edge i l) i k l hik hil hkl
  simp [h3.1, h3.2, ht.ne'] at h2

/-- **Arcs at equal angles.**  If at each of the four points a positive combination of the middles
of its arcs lies in the line of the point, then the origin lies inside the tetrahedron. -/
theorem zero_mem_interior_of_relations (h : IsTetrahedralData v mid)
    (hc : ∀ i, ∃ (c : Fin 3 → ℝ) (t : ℝ), (∀ l, 0 < c l) ∧
      ∑ l, c l • middle mid i (i.succAbove l) = t • v i) :
    0 ∈ interior (convexHull ℝ (range v)) := by
  choose c t hc ht using hc
  have hi (i : Fin 4) (l : Fin 3) : i ≠ i.succAbove l := (Fin.succAbove_ne i l).symm
  -- no two of the points are opposite
  have hne {k l : Fin 4} (hkl : k ≠ l) : v k + v l ≠ 0 := fun h0 => by
    obtain ⟨i, a, b, d, rfl, rfl, had, hbd, hs⟩ : ∃ (i : Fin 4) (a b d : Fin 3),
        i.succAbove a = k ∧ i.succAbove b = l ∧ a ≠ d ∧ b ≠ d ∧
          (Finset.univ : Finset (Fin 3)) = {a, b, d} := by
      clear * - hkl
      decide +revert
    have hab : a ≠ b := fun e => hkl (by rw [e])
    have h1 := ht i
    rw [hs, Finset.sum_insert (by simp [hab, had]), Finset.sum_pair hbd] at h1
    have key {a b : Fin 3} (h0 : v (i.succAbove a) + v (i.succAbove b) = 0) :
        0 < ‖v i + v (i.succAbove a)‖ := norm_pos_iff.2 fun h1 => hi i b (h.2.1 <|
          add_right_cancel (h1.trans ((add_comm _ _).trans h0).symm))
    have hna := key h0
    have hnb := key ((add_comm _ _).trans h0)
    have h2 : ‖v i + v (i.succAbove a)‖ • middle mid i (i.succAbove a) +
        ‖v i + v (i.succAbove b)‖ • middle mid i (i.succAbove b) = (2 : ℝ) • v i := by
      rw [(isArc h (hi i a)).eq_sub, (isArc h (hi i b)).eq_sub] at h0
      rw [← sub_eq_zero, ← h0]
      module
    obtain h3 | h3 := le_total (c i a * ‖v i + v (i.succAbove b)‖)
      (c i b * ‖v i + v (i.succAbove a)‖)
    · refine ne_of_middle h (hi i d) (hi i a) (fun e => had (Fin.succAbove_right_injective e).symm)
        (mul_pos hnb (hc i d)) (sub_nonneg.2 h3)
        (s := ‖v i + v (i.succAbove b)‖ * t i - 2 * c i b) ?_
      linear_combination (norm := module) ‖v i + v (i.succAbove b)‖ • h1 - c i b • h2
    · refine ne_of_middle h (hi i d) (hi i b) (fun e => hbd (Fin.succAbove_right_injective e).symm)
        (mul_pos hna (hc i d)) (sub_nonneg.2 h3)
        (s := ‖v i + v (i.succAbove a)‖ * t i - 2 * c i a) ?_
      linear_combination (norm := module) ‖v i + v (i.succAbove a)‖ • h1 - c i a • h2
  have hn {i k : Fin 4} (hik : i ≠ k) : 0 < ‖v i + v k‖ := norm_pos_iff.2 (hne hik)
  have hm {i k : Fin 4} (hik : i ≠ k) : middle mid i k = ‖v i + v k‖⁻¹ • (v i + v k) := by
    rw [eq_inv_smul_iff₀ (hn hik).ne']
    conv_rhs => rw [(isArc h hik).eq_sub]
    module
  -- the one relation between the points
  obtain ⟨a, i, ha, ha0, har⟩ := exists_relation (w := v) <| .of_subdivision
    (cone_halves (ρ := fun p => ‖v p.1 + v p.2‖) fun p => hn) <| by
      convert isEmbedded_corners h using 1
      ext1 ⟨i, k⟩
      by_cases hik : i = k
      · simp [corners, subdivision, hik, Pi.single_apply]
      · simp [corners, subdivision, hik, hm hik, mul_smul, add_smul, Pi.single_apply,
          Finset.sum_add_distrib]
  refine Supplements.FoamVertices.zero_mem_interior_of_relation (a := a) (fun j => ?_) ha0
    fun d hd => (har d hd).imp fun r hr j => by rw [hr, Pi.smul_apply, smul_eq_mul]
  obtain rfl | hj := eq_or_ne j i
  swap
  · exact ha j hj
  obtain ⟨i, l, m, rfl, hlm⟩ : ∃ (i : Fin 4) (l m : Fin 3), i.succAbove l = j ∧ l ≠ m := by
    clear * -
    decide +revert
  obtain ⟨r, hr⟩ := har (i.insertNth (α := fun _ => ℝ)
    (∑ l, c i l * ‖v i + v (i.succAbove l)‖⁻¹ - t i)
    fun l => c i l * ‖v i + v (i.succAbove l)‖⁻¹) <| by
      have h1 := ht i
      simp only [hm (hi i _), smul_smul, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul] at h1
      simp only [Fin.sum_univ_succAbove _ i, Fin.insertNth_apply_same,
        Fin.insertNth_apply_succAbove, sub_smul, ← h1]
      abel
  have h1 (l : Fin 3) : 0 < r * a (i.succAbove l) := by
    have h1 := congrFun hr (i.succAbove l)
    rw [Fin.insertNth_apply_succAbove] at h1
    exact (mul_pos (hc i l) (inv_pos.2 (hn (hi i l)))).trans_eq h1
  have h2 := ha (i.succAbove m) fun e => hlm (Fin.succAbove_right_injective e).symm
  exact (pos_iff_pos_of_mul_pos (h1 l)).1 ((pos_iff_pos_of_mul_pos (h1 m)).2 h2)

end InstantonWeb
