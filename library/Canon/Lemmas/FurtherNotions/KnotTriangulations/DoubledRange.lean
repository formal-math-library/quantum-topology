import Canon.Lemmas.Manifold.SphereConnected
import Canon.Lemmas.QuantumTeichmuller.DoubledTetrahedron
import Mathlib.Topology.Connected.Clopen

/-!
# The part of the 3-sphere that the double of a tetrahedron fills

Two tetrahedra glued along their boundaries fill the 3-sphere if none of their vertices is cut off.
If one is, a point of the sphere is left, so the part that they fill has a frontier.

## Main results

* `FurtherNotions.KnotTriangulations.range_doublePoint_eq_univ`
* `FurtherNotions.KnotTriangulations.frontier_range_doublePoint_nonempty_iff`
-/

noncomputable section

open QuantumTeichmuller.DoubledTetrahedron TuraevViro

namespace FurtherNotions.KnotTriangulations

variable {I : Fin 4 → Prop}

/-- With no vertex cut off the double of a tetrahedron fills the 3-sphere. -/
theorem range_doublePoint_eq_univ (hI : ∀ a, ¬ I a) : Set.range (doublePoint I) = Set.univ := by
  refine Set.eq_univ_of_forall fun ⟨v, hv⟩ => ?_
  rw [mem_sphere_zero_iff_norm] at hv
  set m : ℝ := (v 0 + v 1 + v 2 + v 3) / 4 with hm
  -- the points of the tetrahedron on the ray from the barycentre in the direction of `v`
  let x : ℝ → Fin 4 → ℝ := fun c i => 1 / 4 + c * (v i - m)
  have hsum : ∀ c, ∑ i, x c i = 1 := fun c => by
    simp only [x, Fin.sum_univ_four, hm]
    ring
  have hface : ∀ (y : Fin 4 → ℝ) (j : Fin 4), y j = 0 → height y = 0 := fun y j h => by
    fin_cases j <;> simp_all [height]
  have hx0 : height (x 0) = 1 / 256 := by
    simp [x, height]
    norm_num
  have hcont : Continuous fun c => height (x c) - c * |m| := by
    simp only [height, x]
    fun_prop
  obtain ⟨c, hc, hpos, hh⟩ : ∃ c : ℝ, 0 < c ∧ (∀ i, 0 ≤ x c i) ∧ height (x c) = c * |m| := by
    obtain ⟨c₁, h0, h1, h2⟩ : ∃ c₁ : ℝ, 0 ≤ c₁ ∧ (∀ c ∈ Set.Icc 0 c₁, ∀ i, 0 ≤ x c i) ∧
        height (x c₁) ≤ c₁ * |m| := by
      obtain ⟨j, hj⟩ := Finite.exists_min fun i => v i - m
      rcases lt_or_ge (v j - m) 0 with hneg | hge
      · refine ⟨-1 / (4 * (v j - m)), div_nonneg_of_nonpos (by norm_num) (by linarith),
          fun c hc i => ?_, ?_⟩
        · have h3 : c * (4 * (v j - m)) ≥ -1 := (le_div_iff_of_neg (by linarith)).1 hc.2
          have h4 := mul_le_mul_of_nonneg_left (hj i) hc.1
          simp only [x]
          linarith
        · have h3 : x (-1 / (4 * (v j - m))) j = 0 := by
            simp only [x]
            field_simp [hneg.ne]
            ring
          rw [hface _ j h3]
          exact mul_nonneg (div_nonneg_of_nonpos (by norm_num) (by linarith)) (abs_nonneg m)
      · have hz : ∀ i, v i = m := by
          have h4 : (v 0 - m) + (v 1 - m) + (v 2 - m) + (v 3 - m) = 0 := by rw [hm]; ring
          have h5 : ∀ i, 0 ≤ v i - m := fun i => hge.trans (hj i)
          intro i
          have := h5 0; have := h5 1; have := h5 2; have := h5 3
          fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
        have hm0 : 0 < |m| := abs_pos.2 fun h => by
          have : v = 0 := by
            ext i
            simp [hz i, h]
          simp [this] at hv
        have hxz : ∀ c, x c = x 0 := fun c => by
          funext i
          simp [x, hz i]
        refine ⟨1 / 256 / |m|, by positivity, fun c _ i => ?_, ?_⟩
        · rw [hxz]
          simp [x]
        · rw [hxz, hx0, div_mul_cancel₀ _ hm0.ne']
    obtain ⟨c, hc, hc'⟩ := intermediate_value_Icc' h0 hcont.continuousOn
      (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by linarith, by rw [hx0]; norm_num⟩)
    refine ⟨c, hc.1.lt_of_ne ?_, h1 c hc, by linarith⟩
    rintro rfl
    simp only [hx0] at hc'
    norm_num at hc'
  obtain ⟨t, ht⟩ : ∃ t : Fin 2, (![1, -1] : Fin 2 → ℝ) t * |m| = m := by
    rcases le_total 0 m with h | h
    · exact ⟨0, by simp [abs_of_nonneg h]⟩
    · exact ⟨1, by simp [abs_of_nonpos h]⟩
  refine ⟨Quot.mk _ ⟨t, x c, ⟨hpos, hsum c⟩, fun a ha => absurd ha (hI a)⟩, Subtype.ext ?_⟩
  have hl : liftPoint t (x c) = c • v := by
    ext i
    simp only [liftPoint, hh, PiLp.smul_apply, smul_eq_mul]
    rw [mul_left_comm, ht]
    simp only [x]
    ring
  change ‖liftPoint t (x c)‖⁻¹ • liftPoint t (x c) = v
  rw [hl, norm_smul, hv, mul_one, Real.norm_of_nonneg hc.le, inv_smul_smul₀ hc.ne']

/-- If a vertex is cut off, the double of a tetrahedron leaves a point of the 3-sphere. -/
theorem range_doublePoint_ne_univ {a : Fin 4} (ha : I a) :
    Set.range (doublePoint I) ≠ Set.univ := by
  intro h
  let p : Σ _ : Fin 2, truncatedTetrahedron fun _ => False :=
    ⟨0, Pi.single a 1, single_mem_stdSimplex ℝ a, fun _ h => h.elim⟩
  obtain ⟨z, hz⟩ := h ▸ Set.mem_univ (doublePoint (fun _ => False) (Quot.mk _ p))
  obtain ⟨⟨t, x⟩, rfl⟩ := Quot.exists_rep z
  have he := (coords_eq_of_doublePoint_eq p ⟨t, x.1, x.2.1, fun _ h => h.elim⟩ hz.symm).1
  have h1 : x.1 a = 1 := by
    rw [← he]
    exact Pi.single_eq_same a 1
  have h2 := x.2.2 a ha
  rw [h1] at h2
  norm_num at h2

/-- The part of the 3-sphere that the double of a tetrahedron fills has a frontier exactly if a
vertex is cut off. -/
theorem frontier_range_doublePoint_nonempty_iff :
    (frontier (Set.range (doublePoint I))).Nonempty ↔ ∃ a, I a := by
  have := Manifold.connectedSpace_sphere 3
  refine ⟨fun h => ?_, fun ⟨a, ha⟩ => nonempty_frontier_iff.2
    ⟨⟨_, Quot.mk _ ⟨0, fun _ => 1 / 4, ⟨fun _ => by norm_num, by simp⟩, fun _ _ => by norm_num⟩,
      rfl⟩, range_doublePoint_ne_univ ha⟩⟩
  by_contra hI
  rw [range_doublePoint_eq_univ (not_exists.1 hI), frontier_univ] at h
  exact h.ne_empty rfl

end FurtherNotions.KnotTriangulations

end
