/-
Products of matrices of counts of trajectories on the flat three-torus.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.Dimensions

/-!
# Products of matrices over the critical classes

A matrix that vanishes where there is no rigid reducible trajectory has few entries.  So the entries
of its square have two terms, one for each way round a square of the cube.  Its products with a
matrix that vanishes where no spinor turns have one term.

## Main results

* `TorusCube.finsum_mul_eq_add`: the two terms over a square.
* `TorusCube.finsum_mul_eq_zero`: the square of the matrix is zero if the two terms cancel.
* `TorusCube.finsum_mul_eq_mul`, `TorusCube.finsum_mul_comm`: the products with the other matrix.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open MonopoleFloer Set Manifold Manifold.FlatTorus MeasureTheory SeibergWitten Function

noncomputable section

namespace FurtherTheory.TorusCube

variable {ν : Fin 3 → ℝ} {β : ℝ}
  {n : CriticalClass isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) →
    CriticalClass isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) → ℤ}
  {a b c c' : CriticalClass isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)}

/-- A class is determined by each of its representatives. -/
theorem eq_of_isRepresentedBy {p : BlownUp (FlatTorus 3)} (ha : a.IsRepresentedBy _ _ _ p)
    (hb : b.IsRepresentedBy _ _ _ p) : a = b :=
  ha.choose_spec.symm.trans hb.choose_spec

variable (h0 : HasRates ν β)
include h0

/-- Every class has constant data. -/
theorem exists_isRepresentedBy
    (a : CriticalClass isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)) :
    ∃ (m : Fin 3 → ℝ) (s : ℝ) (p : ℍ[ℝ]), (∀ k, m k ^ 2 = 1) ∧ ‖p‖ = 1 ∧
      unitI * p * unitI = s • p ∧ a.IsRepresentedBy _ _ _ (cubePoint m 0 p) := by
  obtain ⟨⟨x, hx⟩, rfl⟩ := Quot.exists_rep a
  obtain ⟨m, s, p, hm, hp, hs, rfl⟩ := (isCriticalPoint_cube_iff h0).1 hx
  exact ⟨m, s, p, hm, hp, hs, hx, rfl⟩

omit h0 in
/-- The vertices of an edge. -/
theorem update_sq_eq_one {m : Fin 3 → ℝ} (hm : ∀ k, m k ^ 2 = 1) (k : Fin 3) {s : ℝ}
    (hs : s ^ 2 = 1) (j : Fin 3) : update m k s j ^ 2 = 1 := by
  rw [update_apply]
  split_ifs
  exacts [hs, hm j]

variable (hn : ∀ a b, rigidReducibleTrajectories isLocalFrameOn_torus (torusFrame 0)
  (cubePerturbation ν β) a b = ∅ → n a b = 0)
include hn

/-- **An entry of the square of the matrix** over a square of the cube. -/
theorem finsum_mul_eq_add {m : Fin 3 → ℝ} {k l : Fin 3} (hkl : k ≠ l) {p : ℍ[ℝ]} {s : ℝ}
    (hp : ‖p‖ = 1) (hs : unitI * p * unitI = s • p)
    (ha : a.IsRepresentedBy _ _ _ (cubePoint (update (update m l (-1)) k (-1)) 0 p))
    (hc : c.IsRepresentedBy _ _ _ (cubePoint (update (update m l (-1)) k 1) 0 p))
    (hc' : c'.IsRepresentedBy _ _ _ (cubePoint (update (update m l 1) k (-1)) 0 p))
    (hb : b.IsRepresentedBy _ _ _ (cubePoint (update (update m l 1) k 1) 0 p)) :
    ∑ᶠ e, n a e * n e b = n a c * n c b + n a c' * n c' b := by
  classical
  have h1 : c ≠ c' := by
    rintro rfl
    have h2 := congrFun (exists_phase_of_isRepresentedBy hp hc hc').1 k
    simp at h2
    norm_num at h2
  rw [finsum_eq_sum_of_support_subset (s := {c, c'}), Finset.sum_pair h1]
  intro e he
  obtain ⟨he, he'⟩ := mul_ne_zero_iff.1 (mem_support.1 he)
  obtain ⟨i, hi, he⟩ := exists_edge_of_nonempty h0 hp hs ha
    (nonempty_iff_ne_empty.2 fun h => he (hn _ _ h))
  obtain ⟨j, -, hj⟩ := exists_edge_of_nonempty h0 hp hs he
    (nonempty_iff_ne_empty.2 fun h => he' (hn _ _ h))
  have h2 := congrFun (exists_phase_of_isRepresentedBy hp hj hb).1 i
  have h3 : i = k ∨ i = l := by
    by_contra! h
    have h4 : update (update (update (update m l (-1)) k (-1)) i 1) j 1 i = 1 := by
      by_cases h : i = j <;> simp [h]
    rw [h4, update_of_ne h.1, update_of_ne h.2] at h2
    rw [update_of_ne h.1, update_of_ne h.2, h2] at hi
    norm_num at hi
  rcases h3 with rfl | rfl
  · rw [update_idem] at he
    simp [eq_of_isRepresentedBy he hc]
  · rw [update_comm hkl, update_idem] at he
    simp [eq_of_isRepresentedBy he hc']

/-- **The square of the matrix is zero** if the two terms over each square of the cube cancel. -/
theorem finsum_mul_eq_zero (h : ∀ {m : Fin 3 → ℝ} {k l : Fin 3} {p : ℍ[ℝ]} {s : ℝ}
      {a b c c' : CriticalClass isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)},
      k ≠ l → (∀ j, m j ^ 2 = 1) → ‖p‖ = 1 → unitI * p * unitI = s • p →
      a.IsRepresentedBy _ _ _ (cubePoint (update (update m l (-1)) k (-1)) 0 p) →
      c.IsRepresentedBy _ _ _ (cubePoint (update (update m l (-1)) k 1) 0 p) →
      c'.IsRepresentedBy _ _ _ (cubePoint (update (update m l 1) k (-1)) 0 p) →
      b.IsRepresentedBy _ _ _ (cubePoint (update (update m l 1) k 1) 0 p) →
      n a c * n c b + n a c' * n c' b = 0)
    (a b : CriticalClass isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)) :
    ∑ᶠ c, n a c * n c b = 0 := by
  by_cases h1 : ∀ c, n a c * n c b = 0
  · simp [h1]
  obtain ⟨c, hc⟩ := not_forall.1 h1
  obtain ⟨hc, hc'⟩ := mul_ne_zero_iff.1 hc
  obtain ⟨m, s, p, hm, hp, hs, ha⟩ := exists_isRepresentedBy h0 a
  obtain ⟨k, hk, hc1⟩ := exists_edge_of_nonempty h0 hp hs ha
    (nonempty_iff_ne_empty.2 fun h => hc (hn _ _ h))
  obtain ⟨l, hl, hb⟩ := exists_edge_of_nonempty h0 hp hs hc1
    (nonempty_iff_ne_empty.2 fun h => hc' (hn _ _ h))
  have hkl : k ≠ l := by
    rintro rfl
    rw [update_self] at hl
    norm_num at hl
  rw [update_of_ne hkl.symm] at hl
  have e1 : update m l (-1) = m := by rw [← hl, update_eq_self]
  have e2 : update m k (-1) = m := by rw [← hk, update_eq_self]
  obtain ⟨c', hc2⟩ := exists_class h0
    (update_sq_eq_one (update_sq_eq_one hm l (one_pow 2)) k (s := -1) (by norm_num)) hp hs
  rw [update_comm hkl] at hb
  rw [← e1] at hc1
  rw [← e2, ← e1] at ha
  exact (finsum_mul_eq_add h0 hn hkl hp hs ha hc1 hc2 hb).trans (h hkl hm hp hs ha hc1 hc2 hb)

section Cut

variable {w : CriticalClass isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) →
    CriticalClass isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) → ℤ}
  {x y : ℍ[ℝ]} (ex : unitI * x * unitI = x) (ey : unitI * y * unitI = -y) (hx : ‖x‖ = 1)
  (hy : ‖y‖ = 1) (hw : ∀ a b, cutReducibleTrajectories isLocalFrameOn_torus (torusFrame 0)
    (cubePerturbation ν β) (valueSection (x - y)) a b = ∅ → w a b = 0)
include ex ey hx hy hw

omit hn in
/-- **The entries of the two products** over an edge from `x` to `y`. -/
theorem finsum_mul_eq_mul {m : Fin 3 → ℝ} {k : Fin 3}
    (ha : a.IsRepresentedBy _ _ _ (cubePoint (update m k (-1)) 0 x))
    (hc : c.IsRepresentedBy _ _ _ (cubePoint (update m k 1) 0 x))
    (hc' : c'.IsRepresentedBy _ _ _ (cubePoint (update m k (-1)) 0 y))
    (hb : b.IsRepresentedBy _ _ _ (cubePoint (update m k 1) 0 y)) :
    ∑ᶠ e, n a e * w e b = n a c * w c b ∧ ∑ᶠ e, w a e * n e b = w a c' * n c' b := by
  constructor
  · refine finsum_eq_single _ _ fun e he => not_imp_comm.1 (fun h => ?_) he
    obtain ⟨-, h⟩ := mul_ne_zero_iff.1 h
    obtain ⟨m', -, h1, h2⟩ := exists_turn_of_nonempty ex ey hx hy h0
      (nonempty_iff_ne_empty.2 fun h' => h (hw _ _ h'))
    rw [(exists_phase_of_isRepresentedBy hy hb h2).1] at h1
    exact eq_of_isRepresentedBy h1 hc
  · refine finsum_eq_single _ _ fun e he => not_imp_comm.1 (fun h => ?_) he
    obtain ⟨h, -⟩ := mul_ne_zero_iff.1 h
    obtain ⟨m', -, h1, h2⟩ := exists_turn_of_nonempty ex ey hx hy h0
      (nonempty_iff_ne_empty.2 fun h' => h (hw _ _ h'))
    rw [(exists_phase_of_isRepresentedBy hx ha h1).1] at h2
    exact eq_of_isRepresentedBy h2 hc'

/-- **The matrices commute** if they do so over each edge. -/
theorem finsum_mul_comm (h : ∀ {m : Fin 3 → ℝ} {k : Fin 3}
      {a b c c' : CriticalClass isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)},
      (∀ j, m j ^ 2 = 1) → a.IsRepresentedBy _ _ _ (cubePoint (update m k (-1)) 0 x) →
      c.IsRepresentedBy _ _ _ (cubePoint (update m k 1) 0 x) →
      c'.IsRepresentedBy _ _ _ (cubePoint (update m k (-1)) 0 y) →
      b.IsRepresentedBy _ _ _ (cubePoint (update m k 1) 0 y) → n a c * w c b = w a c' * n c' b)
    (a b : CriticalClass isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)) :
    ∑ᶠ c, n a c * w c b = ∑ᶠ c, w a c * n c b := by
  by_cases h1 : ∃ m k, (∀ j, m j ^ 2 = 1) ∧
    a.IsRepresentedBy _ _ _ (cubePoint (update m k (-1)) 0 x) ∧
      b.IsRepresentedBy _ _ _ (cubePoint (update m k 1) 0 y)
  · obtain ⟨m, k, hm, ha, hb⟩ := h1
    obtain ⟨c, hc⟩ := exists_class h0 (update_sq_eq_one hm k (one_pow 2)) hx (s := 1)
      (by rw [ex, one_smul])
    obtain ⟨c', hc'⟩ := exists_class h0 (update_sq_eq_one hm k (s := -1) (by norm_num)) hy (s := -1)
      (by rw [ey, neg_one_smul])
    obtain ⟨h2, h3⟩ := finsum_mul_eq_mul h0 ex ey hx hy hw (n := n) ha hc hc' hb
    rw [h2, h3, h hm ha hc hc' hb]
  · refine (finsum_eq_zero_of_forall_eq_zero fun c => ?_).trans
      (finsum_eq_zero_of_forall_eq_zero fun c => ?_).symm
    · by_contra h2
      obtain ⟨h2, h3⟩ := mul_ne_zero_iff.1 h2
      obtain ⟨m', -, hc, hb⟩ := exists_turn_of_nonempty ex ey hx hy h0
        (nonempty_iff_ne_empty.2 fun h' => h3 (hw _ _ h'))
      obtain ⟨m, s, p, hm, hp, hs, ha⟩ := exists_isRepresentedBy h0 a
      obtain ⟨k, hk, hc'⟩ := exists_edge_of_nonempty h0 hp hs ha
        (nonempty_iff_ne_empty.2 fun h => h2 (hn _ _ h))
      obtain ⟨rfl, z, -, rfl⟩ := exists_phase_of_isRepresentedBy hp hc' hc
      refine h1 ⟨m, k, hm, ?_, hb⟩
      rw [← hk, update_eq_self]
      exact isRepresentedBy_of_eigenvalue h0 hp hx hs
        (by rw [unitI_mul_mul_phase, hs, smul_mul_assoc]) ha
    · by_contra h2
      obtain ⟨h2, h3⟩ := mul_ne_zero_iff.1 h2
      obtain ⟨m, hm, ha, hc⟩ := exists_turn_of_nonempty ex ey hx hy h0
        (nonempty_iff_ne_empty.2 fun h' => h2 (hw _ _ h'))
      obtain ⟨k, hk, hb⟩ := exists_edge_of_nonempty h0 hy (s := -1) (by rw [ey, neg_one_smul]) hc
        (nonempty_iff_ne_empty.2 fun h => h3 (hn _ _ h))
      refine h1 ⟨m, k, hm, ?_, hb⟩
      rwa [← hk, update_eq_self]

end Cut

end FurtherTheory.TorusCube
