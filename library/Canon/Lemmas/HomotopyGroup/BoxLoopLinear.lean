import Canon.Lemmas.HomotopyGroup.BoxLoopRegular
import Canon.Lemmas.Topology.LocalDegree

/-!
# The box loop of a map with one nondegenerate zero

The loop of an admissible pair `(A, q)` such that `q` has exactly one zero in `A`, at which it is
differentiable with an invertible derivative, is homotopic to the loop `ℓ` or to its reversal in
one coordinate: its class in the homotopy group is the class of `ℓ` or its inverse.

The pair is first replaced by a large multiple of `q` on a small cube about the zero, then by the
derivative there, then the cube is enlarged to the unit cube; the derivative is joined to the
identity or to the sign change of one coordinate through invertible matrices, and the resulting
affine map is moved to the map `z ↦ 2 z - 1`, whose loop is `ℓ`, or to its composite with the sign
change, whose loop is the reversal of `ℓ`.

## Main results

* `BoxLoop.isAdmissible_signed`: the affine maps `z ↦ c • ε * (z - z₀)` on the unit cube.
* `BoxLoop.homotopic_loop_signed`: their loops are homotopic to the one with `c = 2` and `z₀` the
  centre of the cube.
* `BoxLoop.homotopyClass_loop_mem_zpowers_of_zeros_eq_singleton`: the class of the loop of a
  regular pair with one zero is a power of the class of `ℓ`.
-/

open Set Metric
open scoped unitInterval Topology Topology.Homotopy

namespace BoxLoop

variable {k : ℕ}

/-- A point of the frontier of the unit cube has a coordinate equal to `0` or `1`. -/
theorem exists_apply_eq_of_mem_frontier_Icc {z : Fin k → ℝ}
    (hz : z ∈ frontier (Icc (0 : Fin k → ℝ) 1)) : ∃ i, z i = 0 ∨ z i = 1 := by
  have hcl : z ∈ Icc (0 : Fin k → ℝ) 1 := isClosed_Icc.frontier_subset hz
  by_contra hne
  push Not at hne
  refine hz.2 ?_
  have hint : interior (Icc (0 : Fin k → ℝ) 1) = univ.pi fun _ => Ioo (0 : ℝ) 1 := by
    rw [← pi_univ_Icc, interior_pi_set finite_univ]
    simp only [Pi.zero_apply, Pi.one_apply, interior_Icc]
  rw [hint]
  exact fun i _ => ⟨lt_of_le_of_ne (hcl.1 i) (hne i).1.symm, lt_of_le_of_ne (hcl.2 i) (hne i).2⟩

/-- The affine map `z ↦ c • ε * (z - z₀)`, for a vector of signs `ε`. -/
def signed (ε : Fin k → ℝ) (c : ℝ) (z₀ : Fin k → ℝ) (z : Fin k → ℝ) : Fin k → ℝ :=
  c • fun i => ε i * (z i - z₀ i)

/-- The affine map `signed ε c z₀` of `ℝ^k` is continuous. -/
theorem continuous_signed (ε : Fin k → ℝ) (c : ℝ) (z₀ : Fin k → ℝ) :
    Continuous (signed ε c z₀) := by
  unfold signed
  fun_prop

/-- The affine map `z ↦ c • ε * (z - z₀)` is admissible on the unit cube when the signs `ε i` are
`1` or `-1` and `c` times the distance of `z₀` to each face of the cube is at least one. -/
theorem isAdmissible_signed {ε : Fin k → ℝ} (hε : ∀ i, |ε i| = 1) {c : ℝ} {z₀ : Fin k → ℝ}
    (hc : ∀ i, 1 ≤ c * z₀ i ∧ 1 ≤ c * (1 - z₀ i)) :
    IsAdmissible (Icc (0 : Fin k → ℝ) 1) (signed ε c z₀) where
  isClosed := isClosed_Icc
  subset := subset_rfl
  continuous := continuous_signed ε c z₀
  one_le_norm z hz := by
    obtain ⟨i, hi⟩ := exists_apply_eq_of_mem_frontier_Icc hz
    refine le_trans ?_ (norm_le_pi_norm _ i)
    have e : signed ε c z₀ z i = c * (ε i * (z i - z₀ i)) := rfl
    rw [e, Real.norm_eq_abs, abs_mul, abs_mul, hε i, one_mul]
    rcases hi with hi | hi
    · rw [hi, zero_sub, abs_neg, ← abs_mul]
      exact (hc i).1.trans (le_abs_self _)
    · rw [hi, ← abs_mul]
      exact (hc i).2.trans (le_abs_self _)

variable {T : Type*} [TopologicalSpace T] {y : T}

/-- The loops of the affine maps `z ↦ c • ε * (z - z₀)` on the unit cube are all homotopic to the
one with `c = 2` and `z₀` the centre of the cube. -/
theorem homotopic_loop_signed (ℓ : Ω^ (Fin k) T y) {ε : Fin k → ℝ} (hε : ∀ i, |ε i| = 1) {c : ℝ}
    {z₀ : Fin k → ℝ} (hc : ∀ i, 1 ≤ c * z₀ i ∧ 1 ≤ c * (1 - z₀ i)) :
    GenLoop.Homotopic (loop ℓ (isAdmissible_signed hε hc))
      (loop ℓ (isAdmissible_signed (c := 2) (z₀ := fun _ => 1 / 2) hε
        fun _ => ⟨by norm_num, by norm_num⟩)) := by
  refine homotopic_loop ℓ _ _
    (fun t => signed ε ((1 - t) * c + t * 2) fun i => (1 - t) * z₀ i + t * (1 / 2)) ?_ ?_ ?_ ?_
  · refine (((continuous_const.sub continuous_fst).mul continuous_const).add
      (continuous_fst.mul continuous_const)).smul (continuous_pi fun i => continuous_const.mul ?_)
    exact ((continuous_apply i).comp continuous_snd).sub
      (((continuous_const.sub continuous_fst).mul continuous_const).add
        (continuous_fst.mul continuous_const))
  · simp
  · simp
  · intro t ht z hz
    refine (isAdmissible_signed hε fun i => ?_).one_le_norm z hz
    have hc1 := (hc i).1
    have hc2 := (hc i).2
    have hcpos : 0 < c := by
      by_contra hneg
      nlinarith [not_lt.1 hneg]
    have hz0 : 0 < z₀ i := by
      by_contra hneg
      nlinarith [not_lt.1 hneg]
    have hz1 : 0 < 1 - z₀ i := by
      by_contra hneg
      nlinarith [not_lt.1 hneg]
    have key : ∀ b : ℝ, 0 < b → 1 ≤ c * b →
        1 ≤ ((1 - t) * c + t * 2) * ((1 - t) * b + t * (1 / 2)) := by
      intro b hb hcb
      have h2 : 2 ≤ c / 2 + 2 * b := by
        nlinarith [sq_nonneg (c / 2 - 2 * b), sq_nonneg (c / 2 + 2 * b - 2)]
      have e : ((1 - t) * c + t * 2) * ((1 - t) * b + t * (1 / 2)) =
          (1 - t) ^ 2 * (c * b) + (1 - t) * t * (c / 2 + 2 * b) + t ^ 2 := by ring
      rw [e]
      nlinarith [ht.1, ht.2, mul_nonneg (sub_nonneg.2 ht.2) ht.1, sq_nonneg (1 - t)]
    refine ⟨key (z₀ i) hz0 hc1, ?_⟩
    have e : 1 - ((1 - t) * z₀ i + t * (1 / 2)) = (1 - t) * (1 - z₀ i) + t * (1 / 2) := by ring
    rw [e]
    exact key (1 - z₀ i) hz1 hc2

/-- The loop of the map `z ↦ 2 z - 1` on the unit cube is `ℓ`. -/
theorem loop_signed_one (ℓ : Ω^ (Fin k) T y) (hε : ∀ i : Fin k, |(fun _ => (1 : ℝ)) i| = 1)
    (hc : ∀ i : Fin k, 1 ≤ (2 : ℝ) * (fun _ => (1 / 2 : ℝ)) i ∧
      1 ≤ (2 : ℝ) * (1 - (fun _ => (1 / 2 : ℝ)) i)) :
    loop ℓ (isAdmissible_signed hε hc) = ℓ := by
  refine GenLoop.ext _ _ fun x => ?_
  have hx : (fun i => (x i : ℝ)) ∈ Icc (0 : Fin k → ℝ) 1 :=
    ⟨fun i => (x i).2.1, fun i => (x i).2.2⟩
  have e : signed (fun _ => 1) 2 (fun _ => 1 / 2) (fun i => (x i : ℝ)) =
      fun i => 2 * (x i : ℝ) - 1 := by
    funext i
    simp only [signed, Pi.smul_apply, smul_eq_mul]
    ring
  rw [loop_apply, map_of_mem ℓ hx, e, squash_centre]

/-- The loop of the map `z ↦ 2 z - 1` on the unit cube composed with the sign change of the
coordinate `i₀` is the reversal of `ℓ` along that coordinate. -/
theorem loop_signed_update (ℓ : Ω^ (Fin k) T y) (i₀ : Fin k)
    (hε : ∀ i : Fin k, |Function.update (fun _ => (1 : ℝ)) i₀ (-1) i| = 1)
    (hc : ∀ i : Fin k, 1 ≤ (2 : ℝ) * (fun _ => (1 / 2 : ℝ)) i ∧
      1 ≤ (2 : ℝ) * (1 - (fun _ => (1 / 2 : ℝ)) i)) :
    loop ℓ (isAdmissible_signed hε hc) = GenLoop.symmAt i₀ ℓ := by
  refine GenLoop.ext _ _ fun x => ?_
  have hx : (fun i => (x i : ℝ)) ∈ Icc (0 : Fin k → ℝ) 1 :=
    ⟨fun i => (x i).2.1, fun i => (x i).2.2⟩
  rw [loop_apply, map_of_mem ℓ hx]
  simp only [GenLoop.symmAt, GenLoop.coe_copy]
  congr 1
  funext j
  by_cases hj : j = i₀
  · subst hj
    have e : (signed (Function.update (fun _ => (1 : ℝ)) j (-1)) 2 (fun _ => 1 / 2)
        (fun i => (x i : ℝ)) j + 1) / 2 = 1 - (x j : ℝ) := by
      simp only [signed, Pi.smul_apply, smul_eq_mul, Function.update_self]
      ring
    rw [squash, e, if_pos rfl]
    exact Subtype.ext (by
      rw [projIcc_of_mem zero_le_one ⟨by linarith [(x j).2.2], by linarith [(x j).2.1]⟩]
      rfl)
  · have e : (signed (Function.update (fun _ => (1 : ℝ)) i₀ (-1)) 2 (fun _ => 1 / 2)
        (fun i => (x i : ℝ)) j + 1) / 2 = (x j : ℝ) := by
      simp only [signed, Pi.smul_apply, smul_eq_mul, Function.update_of_ne hj]
      ring
    rw [squash, e, if_neg hj, projIcc_of_mem zero_le_one (x j).2]

/-- A continuous path of invertible matrices is uniformly bounded below on the unit interval. -/
theorem exists_pos_forall_mul_norm_le_mulVec [Nonempty (Fin k)]
    {N : ℝ → Matrix (Fin k) (Fin k) ℝ} (hN : Continuous N)
    (hdet : ∀ t ∈ Icc (0 : ℝ) 1, (N t).det ≠ 0) :
    ∃ m : ℝ, 0 < m ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ v : Fin k → ℝ, m * ‖v‖ ≤ ‖(N t).mulVec v‖ := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ sphere (0 : Fin k → ℝ) 1) :=
    isCompact_Icc.prod (isCompact_sphere 0 1)
  have hne : (Icc (0 : ℝ) 1 ×ˢ sphere (0 : Fin k → ℝ) 1).Nonempty :=
    ⟨(0, fun _ => 1), left_mem_Icc.2 zero_le_one, by
      rw [mem_sphere_zero_iff_norm, pi_norm_const, norm_one]⟩
  have hf : Continuous fun p : ℝ × (Fin k → ℝ) => ‖(N p.1).mulVec p.2‖ :=
    ((hN.comp continuous_fst).matrix_mulVec continuous_snd).norm
  obtain ⟨p₀, hp₀, hmin⟩ := hK.exists_isMinOn hne hf.continuousOn
  refine ⟨‖(N p₀.1).mulVec p₀.2‖, norm_pos_iff.2 fun h0 => ?_, fun t ht v => ?_⟩
  · have hv := Matrix.eq_zero_of_mulVec_eq_zero (hdet p₀.1 hp₀.1) h0
    have h1 : ‖p₀.2‖ = 1 := mem_sphere_zero_iff_norm.1 hp₀.2
    rw [hv, norm_zero] at h1
    exact zero_ne_one h1
  · by_cases hv : v = 0
    · rw [hv, norm_zero, mul_zero]
      exact norm_nonneg _
    · have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
      have hu : (t, ‖v‖⁻¹ • v) ∈ Icc (0 : ℝ) 1 ×ˢ sphere (0 : Fin k → ℝ) 1 :=
        ⟨ht, by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hvn.ne']⟩
      have h1 : ‖(N p₀.1).mulVec p₀.2‖ ≤ ‖(N t).mulVec (‖v‖⁻¹ • v)‖ := hmin hu
      rw [Matrix.mulVec_smul, norm_smul, norm_inv, norm_norm] at h1
      calc ‖(N p₀.1).mulVec p₀.2‖ * ‖v‖ ≤ ‖v‖⁻¹ * ‖(N t).mulVec v‖ * ‖v‖ :=
            mul_le_mul_of_nonneg_right h1 hvn.le
        _ = ‖(N t).mulVec v‖ := by field_simp

/-- An invertible real matrix is joined, through invertible matrices, to the identity matrix or to
the matrix of the sign change of one coordinate; along the path the matrices are uniformly bounded
below. -/
theorem exists_path_to_signed [Nonempty (Fin k)] (M : Matrix (Fin k) (Fin k) ℝ)
    (hM : M.det ≠ 0) :
    ∃ (N : ℝ → Matrix (Fin k) (Fin k) ℝ) (ε : Fin k → ℝ) (m : ℝ), Continuous N ∧ N 0 = M ∧
      N 1 = Matrix.diagonal ε ∧
      ((ε = fun _ => 1) ∨ ∃ i₀, ε = Function.update (fun _ => (1 : ℝ)) i₀ (-1)) ∧ 0 < m ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ v : Fin k → ℝ, m * ‖v‖ ≤ ‖(N t).mulVec v‖ := by
  rcases lt_or_gt_of_ne hM with hneg | hpos
  · let i₀ : Fin k := Classical.arbitrary _
    let B : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal (Function.update (fun _ => (1 : ℝ)) i₀ (-1))
    have hBdet : B.det = -1 := by
      rw [Matrix.det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ i₀)]
      simp
    have hBB : B * B = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext j
      by_cases hj : j = i₀
      · subst hj
        simp
      · simp [Function.update_of_ne hj]
    have hdet : 0 < (M * B).det := by
      rw [Matrix.det_mul, hBdet]
      linarith
    obtain ⟨γ, hγ, h0, h1, hd⟩ := Matrix.isJoinedOne_of_det_pos hdet
    have hNc : Continuous fun t => γ t * B := hγ.mul continuous_const
    obtain ⟨m, hm, hb⟩ := exists_pos_forall_mul_norm_le_mulVec hNc fun t _ => by
      rw [Matrix.det_mul, hBdet]
      exact mul_ne_zero (hd t) (by norm_num)
    refine ⟨fun t => γ t * B, _, m, hNc, ?_, ?_, Or.inr ⟨i₀, rfl⟩, hm, hb⟩
    · change γ 0 * B = M
      rw [h0, Matrix.mul_assoc, hBB, Matrix.mul_one]
    · change γ 1 * B = B
      rw [h1, Matrix.one_mul]
  · obtain ⟨γ, hγ, h0, h1, hd⟩ := Matrix.isJoinedOne_of_det_pos hpos
    obtain ⟨m, hm, hb⟩ := exists_pos_forall_mul_norm_le_mulVec hγ fun t _ => hd t
    exact ⟨γ, _, m, hγ, h0, h1.trans Matrix.diagonal_one.symm, Or.inl rfl, hm, hb⟩

/-- **One nondegenerate zero.** If the map `q` of a regular admissible pair `(A, q)` has exactly
one zero in `A`, then the class of the loop of the pair is the class of `ℓ` or its inverse: it
lies in the subgroup generated by the class of `ℓ`. -/
theorem homotopyClass_loop_mem_zpowers_of_zeros_eq_singleton [Nonempty (Fin k)]
    (ℓ : Ω^ (Fin k) T y) {A : Set (Fin k → ℝ)} {q : (Fin k → ℝ) → Fin k → ℝ}
    (h : IsAdmissible A q) (hreg : IsRegular A q) {z₀ : Fin k → ℝ}
    (hz : A ∩ q ⁻¹' {0} = {z₀}) :
    GenLoop.homotopyClass (loop ℓ h) ∈ Subgroup.zpowers (GenLoop.homotopyClass ℓ) := by
  have hz₀ : z₀ ∈ A ∧ q z₀ = 0 := by
    have h1 : z₀ ∈ A ∩ q ⁻¹' {0} := hz ▸ mem_singleton z₀
    exact h1
  have huniq : ∀ z ∈ A, q z = 0 → z = z₀ := fun z hzA hq => by
    have h1 : z ∈ A ∩ q ⁻¹' {0} := ⟨hzA, hq⟩
    rw [hz] at h1
    exact h1
  obtain ⟨D, hD, hdet⟩ := hreg z₀ hz₀.1 hz₀.2
  obtain ⟨N, ε, m, hN, hN0, hN1, hεcases, hm, hbound⟩ :=
    exists_path_to_signed (LinearMap.toMatrix' (D : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ)))
      (by rw [LinearMap.det_toMatrix']; exact hdet)
  have hMv : ∀ v, (N 0).mulVec v = D v := fun v => by
    rw [hN0]
    exact LinearMap.toMatrix'_mulVec _ v
  have hε : ∀ i, |ε i| = 1 := by
    rcases hεcases with rfl | ⟨i₀, rfl⟩
    · exact fun _ => abs_one
    · intro i
      by_cases hi : i = i₀
      · subst hi
        rw [Function.update_self, abs_neg, abs_one]
      · rw [Function.update_of_ne hi, abs_one]
  have hDm : ∀ v, m * ‖v‖ ≤ ‖D v‖ := fun v => by
    rw [← hMv]
    exact hbound 0 (left_mem_Icc.2 zero_le_one) v
  -- the zero is an interior point of `A`
  have hint : z₀ ∈ interior A := by
    by_contra hni
    have h1 := h.one_le_norm z₀ ⟨subset_closure hz₀.1, hni⟩
    rw [hz₀.2, norm_zero] at h1
    exact absurd h1 (by norm_num)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior z₀ hint
  -- the linear approximation near the zero
  obtain ⟨δ, hδ, hlin⟩ := Metric.eventually_nhds_iff.1 (hD.isLittleO.def (half_pos hm))
  obtain ⟨s, hs0, hsδ, hsr⟩ : ∃ s : ℝ, 0 < s ∧ s < δ ∧ s < r :=
    ⟨min δ r / 2, by positivity, by
      have := min_le_left δ r
      have : 0 < min δ r := lt_min hδ hr
      linarith, by
      have := min_le_right δ r
      have : 0 < min δ r := lt_min hδ hr
      linarith⟩
  have hcb : closedBall z₀ s ⊆ A := fun z hz =>
    interior_subset (hball (lt_of_le_of_lt (mem_closedBall.1 hz) hsr))
  have hbA : ball z₀ s ⊆ interior (Icc (0 : Fin k → ℝ) 1) :=
    interior_maximal ((ball_subset_closedBall.trans hcb).trans h.subset) isOpen_ball
  -- a lower bound for `q` away from the zero
  obtain ⟨η, hη0, hηle⟩ : ∃ η : ℝ, 0 < η ∧ ∀ z ∈ A \ ball z₀ s, η ≤ ‖q z‖ := by
    have hK : IsCompact (A \ ball z₀ s) :=
      (isCompact_Icc.of_isClosed_subset h.isClosed h.subset).diff isOpen_ball
    rcases (A \ ball z₀ s).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun z hz => by rw [he] at hz; exact absurd hz (notMem_empty z)⟩
    · obtain ⟨w, hw, hmin⟩ := hK.exists_isMinOn hne h.continuous.norm.continuousOn
      refine ⟨‖q w‖, norm_pos_iff.2 fun hq0 => ?_, fun z hz => hmin hz⟩
      have h1 := huniq w hw.1 hq0
      rw [h1] at hw
      exact hw.2 (mem_ball_self hs0)
  -- the scaling factor
  obtain ⟨c, hc1, hcη, hcm, hcs⟩ :
      ∃ c : ℝ, 1 ≤ c ∧ 1 ≤ c * η ∧ 2 ≤ c * (m * s) ∧ 1 ≤ c * s := by
    have hms : 0 < m * s := mul_pos hm hs0
    refine ⟨max (max 1 (1 / η)) (max (2 / (m * s)) (1 / s)), ?_, ?_, ?_, ?_⟩
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · have h1 : 1 / η ≤ max (max 1 (1 / η)) (max (2 / (m * s)) (1 / s)) :=
        (le_max_right _ _).trans (le_max_left _ _)
      calc 1 = 1 / η * η := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right h1 hη0.le
    · have h1 : 2 / (m * s) ≤ max (max 1 (1 / η)) (max (2 / (m * s)) (1 / s)) :=
        (le_max_left _ _).trans (le_max_right _ _)
      calc 2 = 2 / (m * s) * (m * s) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right h1 hms.le
    · have h1 : 1 / s ≤ max (max 1 (1 / η)) (max (2 / (m * s)) (1 / s)) :=
        (le_max_right _ _).trans (le_max_right _ _)
      calc 1 = 1 / s * s := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right h1 hs0.le
  have hc0 : 0 ≤ c := zero_le_one.trans hc1
  -- step 1: multiply by the factor
  have e1 : GenLoop.Homotopic (loop ℓ h) (loop ℓ (h.smul hc1)) := homotopic_loop_smul ℓ h hc1
  -- step 2: shrink the set to the small cube
  have hfar2 : ∀ z ∈ A \ closedBall z₀ s, 1 ≤ ‖c • q z‖ := fun z hz => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
    exact hcη.trans (mul_le_mul_of_nonneg_left
      (hηle z ⟨hz.1, fun hb => hz.2 (ball_subset_closedBall hb)⟩) hc0)
  have e2 := loop_mono ℓ (h.smul hc1) isClosed_closedBall hcb hfar2
  -- step 3: replace the map by its derivative
  have hDfar : ∀ z : Fin k → ℝ, s ≤ ‖z - z₀‖ → 1 ≤ ‖c • D (z - z₀)‖ := fun z hz => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
    have h1 : m * s ≤ ‖D (z - z₀)‖ := (mul_le_mul_of_nonneg_left hz hm.le).trans (hDm _)
    nlinarith
  have hLc : Continuous fun z : Fin k → ℝ => c • D (z - z₀) :=
    (D.continuous.comp (continuous_id.sub continuous_const)).const_smul c
  have h3 : IsAdmissible (closedBall z₀ s) fun z => c • D (z - z₀) :=
    { isClosed := isClosed_closedBall
      subset := hcb.trans h.subset
      continuous := hLc
      one_le_norm := fun z hz => by
        rw [frontier_closedBall z₀ hs0.ne', mem_sphere_iff_norm] at hz
        exact hDfar z hz.ge }
  have e3 : GenLoop.Homotopic (loop ℓ ((h.smul hc1).mono isClosed_closedBall hcb hfar2))
      (loop ℓ h3) := by
    refine homotopic_loop_lerp ℓ _ h3 fun t ht z hz => ?_
    rw [frontier_closedBall z₀ hs0.ne', mem_sphere_iff_norm] at hz
    have hl := hlin (show dist z z₀ < δ by rw [dist_eq_norm, hz]; exact hsδ)
    rw [hz₀.2, sub_zero, hz] at hl
    have hb : m * s ≤ ‖D (z - z₀)‖ := by
      have := hDm (z - z₀)
      rwa [hz] at this
    have e : (1 - t) • c • q z + t • c • D (z - z₀) =
        c • (D (z - z₀) + (1 - t) • (q z - D (z - z₀))) := by
      module
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
    have h1 : ‖(1 - t) • (q z - D (z - z₀))‖ ≤ m / 2 * s := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 ht.2)]
      calc (1 - t) * ‖q z - D (z - z₀)‖ ≤ 1 * (m / 2 * s) :=
            mul_le_mul (by linarith [ht.1]) hl (norm_nonneg _) zero_le_one
        _ = m / 2 * s := one_mul _
    have h2 : m * s - m / 2 * s ≤ ‖D (z - z₀) + (1 - t) • (q z - D (z - z₀))‖ := by
      have := norm_sub_norm_le (D (z - z₀)) (-((1 - t) • (q z - D (z - z₀))))
      rw [sub_neg_eq_add, norm_neg] at this
      linarith
    nlinarith
  -- step 4: enlarge the set to the unit cube
  have hfr : ∀ z ∈ frontier (Icc (0 : Fin k → ℝ) 1), s ≤ ‖z - z₀‖ := fun z hz => by
    by_contra hlt
    exact hz.2 (hbA (by rw [mem_ball, dist_eq_norm]; exact not_le.1 hlt))
  have h4 : IsAdmissible (Icc (0 : Fin k → ℝ) 1) fun z => c • D (z - z₀) :=
    { isClosed := isClosed_Icc
      subset := subset_rfl
      continuous := hLc
      one_le_norm := fun z hz => hDfar z (hfr z hz) }
  have e4 : loop ℓ h3 = loop ℓ h4 :=
    loop_mono ℓ h4 isClosed_closedBall (hcb.trans h.subset) fun z hz =>
      hDfar z (by
        have := hz.2
        rw [mem_closedBall, dist_eq_norm, not_le] at this
        exact this.le)
  -- step 5: move the derivative to a sign change
  have hcube : ∀ i, 1 ≤ c * z₀ i ∧ 1 ≤ c * (1 - z₀ i) := by
    intro i
    have hmem : ∀ u : ℝ, |u| ≤ s → Function.update z₀ i (z₀ i + u) ∈ Icc (0 : Fin k → ℝ) 1 := by
      intro u hu
      refine h.subset (hcb ?_)
      rw [mem_closedBall, dist_pi_le_iff hs0.le]
      intro j
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self, Real.dist_eq, add_sub_cancel_left]
        exact hu
      · rw [Function.update_of_ne hj, dist_self]
        exact hs0.le
    have h1 := (hmem (-s) (by rw [abs_neg, abs_of_pos hs0])).1 i
    have h2 := (hmem s (by rw [abs_of_pos hs0])).2 i
    rw [Function.update_self] at h1 h2
    have h1' : s ≤ z₀ i := by
      have : (0 : ℝ) ≤ z₀ i + -s := h1
      linarith
    have h2' : s ≤ 1 - z₀ i := by
      have : z₀ i + s ≤ (1 : ℝ) := h2
      linarith
    exact ⟨hcs.trans (mul_le_mul_of_nonneg_left h1' hc0),
      hcs.trans (mul_le_mul_of_nonneg_left h2' hc0)⟩
  have e5 : GenLoop.Homotopic (loop ℓ h4) (loop ℓ (isAdmissible_signed hε hcube)) := by
    refine homotopic_loop ℓ h4 _ (fun t z => c • (N t).mulVec (z - z₀)) ?_ ?_ ?_ ?_
    · exact ((hN.comp continuous_fst).matrix_mulVec
        (continuous_snd.sub continuous_const)).const_smul c
    · funext z
      rw [hMv]
    · funext z
      rw [hN1]
      funext i
      simp only [signed, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal, Pi.sub_apply]
    · intro t ht z hz
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
      have h1 : m * s ≤ ‖(N t).mulVec (z - z₀)‖ :=
        (mul_le_mul_of_nonneg_left (hfr z hz) hm.le).trans (hbound t ht _)
      nlinarith
  -- step 6: move the affine map to the standard one
  have e6 := homotopic_loop_signed ℓ hε hcube
  have hclass : GenLoop.homotopyClass (loop ℓ h) = GenLoop.homotopyClass
      (loop ℓ (isAdmissible_signed (c := 2) (z₀ := fun _ => 1 / 2) hε
        fun _ => ⟨by norm_num, by norm_num⟩)) := by
    rw [e1.homotopyClass_eq, ← e2, e3.homotopyClass_eq, e4, e5.homotopyClass_eq,
      e6.homotopyClass_eq]
  rw [hclass]
  rcases hεcases with rfl | ⟨i₀, rfl⟩
  · rw [loop_signed_one ℓ hε fun _ => ⟨by norm_num, by norm_num⟩]
    exact Subgroup.mem_zpowers _
  · rw [loop_signed_update ℓ i₀ hε fun _ => ⟨by norm_num, by norm_num⟩,
      GenLoop.homotopyClass_symmAt]
    exact Subgroup.inv_mem _ (Subgroup.mem_zpowers _)

end BoxLoop
