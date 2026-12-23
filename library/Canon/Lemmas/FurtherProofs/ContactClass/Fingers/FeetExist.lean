/-
The feet of the legs at the nodes of a closed curve over a page.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.Feet
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.Glue
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.LegSystem
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.PeriodicGerm

/-!
# The feet exist

Near a node all points of a closed curve belong to one level of its leg system, so their legs end
along one arc of the binding.  The arcs of different nodes are disjoint, and phases that are given
over them continue to the binding.

## Main results

* `FurtherProofs.ContactClass.exists_level`: an interval belongs to one level.
* `FurtherProofs.ContactClass.exists_isFeet`: the feet with their phases.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {T : Knot.Tube L} {V : (x : M) → TangentSpace (𝓡 3) x}
  {Φ : ℝ → M → M} {q : ℝ → M} {t Θ W : ℝ → ℝ} {N m : ℕ} {l : ℕ → ℝ} {b ρ : ℤ → ℝ} {δ r s₀ : ℝ}
  {O : Set ℝ}

/-- An interval on which a function is near some levels belongs to one level. -/
theorem exists_level (hl : ∀ i < N, l i + 2 * δ < l (i + 1)) (hδ : 0 < δ) (ht : Continuous t)
    {c d : ℝ} (hcd : c ≤ d) (h : ∀ u ∈ Icc c d, ∃ i ≤ N, |t u - l i| ≤ δ) :
    ∃ i ≤ N, ∀ u ∈ Icc c d, |t u - l i| ≤ δ := by
  have hmono : ∀ k ≤ N, ∀ j ≤ k, l j ≤ l k := fun k => by
    induction k with
    | zero => exact fun _ j hj => by rw [Nat.le_zero.1 hj]
    | succ k ih =>
      intro hk j hj
      rcases hj.eq_or_lt with rfl | hj
      · exact le_rfl
      · linarith [ih (by omega) j (by omega), hl k (by omega)]
  -- the values between two levels are not taken
  have hgap : ∀ k < N, ∀ u ∈ Icc c d, ∀ v ∈ Icc c d, t u ≤ l k + δ → l (k + 1) - δ ≤ t v →
      False := by
    intro k hk u hu v hv hu1 hv1
    have h1 := hl k hk
    obtain ⟨x, hx, hxt⟩ := isPreconnected_Icc.intermediate_value hu hv ht.continuousOn
      (show (l k + l (k + 1)) / 2 ∈ Icc (t u) (t v) from ⟨by linarith, by linarith⟩)
    obtain ⟨j, hj, hjx⟩ := h x hx
    rw [abs_le] at hjx
    rcases le_or_gt j k with h2 | h2
    · linarith [hmono k hk.le j h2]
    · linarith [hmono j hj (k + 1) h2]
  obtain ⟨i, hi, hic⟩ := h c (left_mem_Icc.2 hcd)
  refine ⟨i, hi, fun u hu => ?_⟩
  obtain ⟨j, hj, hju⟩ := h u hu
  rcases lt_trichotomy i j with h1 | rfl | h1
  · refine (hgap i (by omega) c (left_mem_Icc.2 hcd) u hu ?_ ?_).elim
    · exact sub_le_iff_le_add'.1 (abs_le.1 hic).2
    · linarith [(abs_le.1 hju).1, hmono j hj (i + 1) h1]
  · exact hju
  · refine (hgap j (by omega) u hu c (left_mem_Icc.2 hcd) ?_ ?_).elim
    · exact sub_le_iff_le_add'.1 (abs_le.1 hju).2
    · linarith [(abs_le.1 hic).1, hmono i hi (j + 1) h1]

/-- **The feet of the legs at the nodes**, with phases along the binding. -/
theorem exists_isFeet (hL : IsLegSystem π T V Φ q t N l δ r s₀ O) (hδ : 0 < δ)
    (hN : IsNodes t {u | ∃ i ≤ N, |t u - l i| ≤ δ} m b ρ Θ W)
    (hinj : ∀ k k' u u', |u - b k| ≤ 5 * ρ k → |u' - b k'| ≤ 5 * ρ k' → ∀ i e w w',
      Φ s₀ (q u) = T i (e, w) → Φ s₀ (q u') = T i (e, w') → ∃ j : ℤ, u' = u + j * (2 * Real.pi)) :
    ∃ ι E R ψ, IsFeet T Φ q t Θ b ρ r s₀ ι E R ψ := by
  have hzone : ∀ k, ∃ (i : Fin n) (E R : ℝ → ℝ), ∀ u, |u - b k| ≤ 5 * ρ k →
      ContDiffAt ℝ ∞ E u ∧ ContDiffAt ℝ ∞ R u ∧ deriv E u * deriv t u < 0 ∧
        ∀ᶠ x in 𝓝 u, 0 < R x ∧ R x ≤ r ∧ Φ s₀ (q x) = T i (E x, -(R x : ℂ)) := fun k => by
    have h1 := hN.radius_pos k
    obtain ⟨i, hi, hik⟩ := exists_level hL.lt hδ hL.contDiff_height.continuous
      (show b k - 5 * ρ k ≤ b k + 5 * ρ k by linarith) fun u hu => hN.mem k u (abs_le.2
        ⟨le_sub_iff_add_le'.2 hu.1, sub_le_iff_le_add'.2 hu.2⟩)
    obtain ⟨ι, E, R, h2⟩ := hL.foot i hi _ _ (by linarith) hik
    exact ⟨ι, E, R, fun u hu => h2 u ⟨by linarith [(abs_le.1 hu).1], sub_le_iff_le_add'.1
        (abs_le.1 hu).2⟩⟩
  choose ι E R hE hR hEt hT using hzone
  have hsub : ∀ k u, |u - b k| ≤ 4 * ρ k → |u - b k| ≤ 5 * ρ k := fun k u hu =>
    hu.trans (mul_le_mul_of_nonneg_right (by norm_num) (hN.radius_pos k).le)
  have hIcc : ∀ k u, u ∈ Icc (b k - 4 * ρ k) (b k + 4 * ρ k) → |u - b k| ≤ 4 * ρ k := fun k u hu =>
    abs_le.2 ⟨le_sub_iff_add_le'.2 hu.1, sub_le_iff_le_add'.2 hu.2⟩
  -- the phases on the tubes
  have hψ : ∀ i, ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ e, ψ (e + 2 * Real.pi) = ψ e) ∧
      (∀ e, |ψ e| < 1 / 4) ∧ ∀ k : {k : Fin m // ι k = i},
        ∀ x ∈ Icc (b k - 4 * ρ k) (b k + 4 * ρ k),
          ∀ᶠ y in 𝓝 x, ψ (E k y) = Θ (2 * b k - y) := fun i => by
    refine exists_periodic_germ (κ := {k : Fin m // ι k = i}) (a := fun k => b k - 4 * ρ k)
      (b := fun k => b k + 4 * ρ k) (E := fun k => E k) (g := fun k y => Θ (2 * b k - y))
      (fun k x hx => ?_) (fun k x hx => ?_) (fun k k' x hx y hy he => ?_) (by norm_num)
      fun k x hx => hN.abs_phase_lt _
    · have h1 := hN.radius_pos k
      refine ⟨?_, left_ne_zero_of_mul (hEt k x (hsub k x (hIcc k x hx))).ne⟩
      filter_upwards [Ioo_mem_nhds (show b k - 5 * ρ k < x from
          (sub_lt_sub_left (mul_lt_mul_of_pos_right (by norm_num) h1) _).trans_le hx.1)
        (show x < b k + 5 * ρ k by linarith [hx.2])] with y hy
      exact hE k y (abs_le.2 ⟨le_sub_iff_add_le'.2 hy.1.le, sub_le_iff_le_add'.2 hy.2.le⟩)
    · exact .of_forall fun y => (hN.contDiff_phase.comp
        (contDiff_const.sub contDiff_id)).contDiffAt
    · obtain ⟨j, hj⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 he
      have hx1 := hsub k x (hIcc k x hx)
      have hy1 := hsub k' y (hIcc k' y hy)
      obtain ⟨-, -, h1⟩ := (hT k x hx1).self_of_nhds
      obtain ⟨-, -, h2⟩ := (hT k' y hy1).self_of_nhds
      rw [k.2, show E k x = E k' y + j * (2 * Real.pi) by linarith] at h1
      have h3 : Function.Periodic (fun e => T i (e, -(R k x : ℂ))) (2 * Real.pi) := fun e =>
        T.periodic i e _
      rw [k'.2] at h2
      obtain ⟨j', hj'⟩ := hinj k k' x y hx1 hy1 i _ _ _ (h1.trans ((h3.int_mul j) (E k' y))) h2
      have h4 : (k' : ℤ) = k + j' * m := by
        rw [← hN.nodeIndex_eq_of_abs_le hy1]
        refine hN.nodeIndex_eq_of_abs_le ?_
        rwa [(hN.add_mul k j').1, (hN.add_mul k j').2, hj', add_sub_add_right_eq_sub]
      have h5 : j' = 0 := by
        have h6 : ((k : Fin m) : ℤ) < m := by exact_mod_cast (k : Fin m).2
        have h7 : ((k' : Fin m) : ℤ) < m := by exact_mod_cast (k' : Fin m).2
        have h8 : (0 : ℤ) ≤ ((k : Fin m) : ℕ) := Int.natCast_nonneg _
        have h9 : (0 : ℤ) ≤ ((k' : Fin m) : ℕ) := Int.natCast_nonneg _
        by_contra h0
        rcases lt_or_gt_of_ne h0 with h0 | h0 <;> nlinarith
      rw [h5, zero_mul, add_zero] at h4
      exact ⟨Subtype.ext (Fin.ext (by exact_mod_cast h4.symm)), by rw [hj', h5]; simp⟩
  choose ψ hψs hψp hψ1 hψE using hψ
  refine ⟨ι, E, R, ψ,
    { contDiffAt_place := fun k u hu => hE k u (hsub k u hu)
      contDiffAt_dist := fun k u hu => hR k u (hsub k u hu)
      deriv_mul_neg := fun k u hu => hEt k u (hsub k u hu)
      eventually_eq := fun k u hu => hT k u (hsub k u hu)
      contDiff_phase := hψs
      phase_add := hψp
      abs_phase_lt := hψ1
      phase_eq := fun k u hu => ?_ }⟩
  have hm : (0 : ℤ) < m := by exact_mod_cast hN.pos
  obtain ⟨k₀, j, rfl⟩ : ∃ (k₀ : Fin m) (j : ℤ), k = k₀ + j * m := by
    refine ⟨⟨(k % m).toNat, by have := Int.emod_lt_of_pos k hm; omega⟩, k / m, ?_⟩
    rw [Int.toNat_of_nonneg (Int.emod_nonneg k hm.ne'), mul_comm]
    exact (Int.emod_add_mul_ediv k m).symm
  have hb := hN.add_mul k₀ j
  have hu₀ : |(u - j * (2 * Real.pi)) - b k₀| ≤ 4 * ρ k₀ := by
    rwa [hb.1, hb.2, add_comm, ← sub_sub] at hu
  have hlim : Tendsto (fun x => x - j * (2 * Real.pi)) (𝓝 u) (𝓝 (u - j * (2 * Real.pi))) :=
    tendsto_id.sub_const _
  have hqp : Function.Periodic q (2 * Real.pi) := hL.periodic
  have hΘp : Function.Periodic Θ (2 * Real.pi) := hN.phase_add
  filter_upwards [hlim.eventually (hT k₀ _ (hsub _ _ hu₀)), hT _ u (hsub _ _ hu),
    hlim.eventually (hψE (ι k₀) ⟨k₀, rfl⟩ _ (by
      rw [abs_le] at hu₀
      exact ⟨by linarith [hu₀.1], sub_le_iff_le_add'.1 hu₀.2⟩))] with x h1 h2 h3
  have h4 := h1.2.2.symm.trans ((congrArg (Φ s₀) (hqp.sub_int_mul_eq j)).trans h2.2.2)
  obtain ⟨h5, -, c, hc⟩ := T.injective h4
  have hψp' : Function.Periodic (ψ (ι k₀)) (2 * Real.pi) := hψp _
  rw [← h5, ← hψp'.int_mul c (E _ x), ← hc, add_sub_cancel, h3, hb.1]
  refine (congrArg Θ ?_).trans (hΘp.sub_int_mul_eq j)
  ring

end FurtherProofs.ContactClass
