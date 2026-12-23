/-
Lemmas only: two-sided sets of cubes from sampling a height.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.TameSplit
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.Coordinates
import Canon.Lemmas.FloerLinks.Detection.Sampling.Crossing
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.LayeredSigns

/-!
# Sampling a height

A set of cubes that is unate at every vertex is two-sided.  For a smooth height that is positive
far away, a small tilt and a fine mesh make the cubes of non-positive height such a set, and across
its boundary the height falls by no more than the tilt allows.

## Main results

* `FloerLinks.Lattice.isTwoSided_of_forall_isUnateAt`
* `FloerLinks.Lattice.exists_sampled_isTwoSided`
-/

noncomputable section

open Set Metric Grid.Cubical
open FloerLinks.Detection (outerFaces mem_outerFaces)
open FloerLinks.Sampling (point sampled tilt badTilts exists_goodTilt)
open scoped ContDiff

namespace FloerLinks.Lattice

/-- **A set that is unate at every vertex is two-sided.** -/
theorem isTwoSided_of_forall_isUnateAt {P : Finset Vertex}
    (h : ∀ v, IsUnateAt (↑P : Set Vertex) v) : IsTwoSided P := by
  have hn : ∀ v o p, ¬IsExposed (∅ : Set Square) v o p := fun v o p h => h
  have hall : ∀ v o o', SameSector (∅ : Set Square) v o o' := fun v o o' => by
    obtain ⟨a, b, c⟩ := o
    obtain ⟨a', b', c'⟩ := o'
    have h₁ : SameSector (∅ : Set Square) v (a, b, c) (a', b, c) := by
      by_cases e : a' = a
      · rw [e]; exact .refl
      · have := SameSector.flip (hn v (a, b, c) .yz)
        rwa [show Octant.flip (a, b, c) .yz = (a', b, c) by
          cases a <;> cases a' <;> first | exact absurd rfl e | rfl] at this
    have h₂ : SameSector (∅ : Set Square) v (a', b, c) (a', b', c) := by
      by_cases e : b' = b
      · rw [e]; exact .refl
      · have := SameSector.flip (hn v (a', b, c) .xz)
        rwa [show Octant.flip (a', b, c) .xz = (a', b', c) by
          cases b <;> cases b' <;> first | exact absurd rfl e | rfl] at this
    have h₃ : SameSector (∅ : Set Square) v (a', b', c) (a', b', c') := by
      by_cases e : c' = c
      · rw [e]; exact .refl
      · have := SameSector.flip (hn v (a', b', c) .xy)
        rwa [show Octant.flip (a', b', c) .xy = (a', b', c') by
          cases c <;> cases c' <;> first | exact absurd rfl e | rfl] at this
    exact (h₁.trans h₂).trans h₃
  classical
  have hsplit : ∀ v, IsSplitAt (∅ : Set Square) (↑(outerFaces P) : Set Square) v
      fun o => decide (octantCube v o ∈ P) := fun v o p => by
    simp only [hn, false_or, ne_eq, decide_eq_decide]
    refine ⟨fun he => by rw [mem_iff_of_isExposed he]; tauto, fun he => ?_⟩
    rw [IsExposed, Finset.mem_coe, mem_outerFaces]
    have e₁ := cubeOn_octantFace v o p
    have e₂ := cubeOn_octantFace_not v o p
    cases hs : o.side p <;> rw [hs] at e₁ e₂ <;> simp only [Bool.not_false, Bool.not_true] at e₂ <;>
      rw [e₁, e₂] <;> tauto
  have htame : ∀ v, IsTameColouring (∅ : Set Square) v fun o => decide (octantCube v o ∈ P) :=
    fun v => isTameColouring_of_isUnateAt (fun _ _ p _ h _ => absurd h (hn v _ p))
      (fun o => ⟨_, h v, fun a _ => by simp⟩) fun o p h => absurd h (hn v o p)
  exact ⟨fun v => (htame v).isAcuteAt (hsplit v), fun v o o' => by
    rw [(htame v).sameSector_iff (hsplit v), and_iff_right (hall v o o'), decide_eq_decide]
    exact iff_comm⟩

/-- A centre is the point of the lattice of its mesh. -/
theorem latticeSpace_point_one (N : ℕ) (c : Vertex) :
    latticeSpace N (point 1 c) = latticeSpace 1 (point (N : ℝ)⁻¹ c) := by
  ext i
  fin_cases i <;> simp [latticeSpace, point, div_eq_inv_mul]

/-- **A smooth height samples to two-sided sets.**  Positive beyond a radius, for every fine enough
mesh it has a two-sided set of cubes in a fixed ball, where it is at most `η`; off the set it is
at least `-η`, and across a boundary square it falls at most `η` times the mesh. -/
theorem exists_sampled_isTwoSided {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) {R : ℝ}
    (hpos : ∀ y, R ≤ ‖y‖ → 0 < f y) {η : ℝ} (hη : 0 < η) :
    ∃ N₀, ∀ N, N₀ ≤ N → ∃ P : Finset Vertex, IsTwoSided P ∧
      (∀ c ∈ P, f (latticeSpace N (point 1 c)) ≤ η ∧
        ‖latticeSpace N (point 1 c)‖ ≤ 3 * (|R| + 1)) ∧
      (∀ c ∉ P, -η ≤ f (latticeSpace N (point 1 c))) ∧
      ∀ c ∈ P, ∀ d ∉ P, ‖point 1 d - point 1 c‖ ≤ 1 →
        -(η / N) ≤ f (latticeSpace N (point 1 d)) - f (latticeSpace N (point 1 c)) := by
  classical
  set F : ℝ × ℝ × ℝ → ℝ := fun x => f (latticeSpace 1 x)
  have hF : ContDiff ℝ ∞ F := hf.comp (contDiff_latticeSpace (N := 1))
  have hco : ∀ x m, |Sampling.coords x m| ≤ ‖x‖ := Sampling.abs_coords_le
  have hnorm : ∀ x, ‖latticeSpace 1 x‖ ≤ 3 * ‖x‖ ∧ ‖x‖ ≤ ‖latticeSpace 1 x‖ := fun x => by
    refine ⟨?_, ?_⟩
    · rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_three]
      have h₀ := hco x 0
      have h₁ := hco x 1
      have h₂ := hco x 2
      simp [latticeSpace, Sampling.coords] at h₀ h₁ h₂ ⊢
      nlinarith [sq_abs x.1, sq_abs x.2.1, sq_abs x.2.2, abs_nonneg x.1, abs_nonneg x.2.1,
        abs_nonneg x.2.2, norm_nonneg x]
    · have h₀ := PiLp.norm_apply_le (latticeSpace 1 x) 0
      have h₁ := PiLp.norm_apply_le (latticeSpace 1 x) 1
      have h₂ := PiLp.norm_apply_le (latticeSpace 1 x) 2
      simp [latticeSpace, Real.norm_eq_abs] at h₀ h₁ h₂
      simp only [Prod.norm_def, Real.norm_eq_abs]
      refine le_trans (max_le h₁ (max_le h₀ h₂)) (le_of_eq ?_)
      simp [latticeSpace]
  set ρ := |R| + 4 with hρ
  -- the height is bounded below on a shell
  obtain ⟨δ, hδ, hshell⟩ : ∃ δ, 0 < δ ∧ ∀ x, |R| ≤ ‖x‖ → ‖x‖ ≤ ρ → δ ≤ F x := by
    have hK : IsCompact ({x : ℝ × ℝ × ℝ | |R| ≤ ‖x‖} ∩ closedBall 0 ρ) :=
      (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const continuous_norm)
    have hin : ∀ x, |R| ≤ ‖x‖ → 0 < F x := fun x hx =>
      hpos _ ((le_abs_self R).trans (hx.trans (hnorm x).2))
    obtain he | hne := ({x : ℝ × ℝ × ℝ | |R| ≤ ‖x‖} ∩ closedBall 0 ρ).eq_empty_or_nonempty
    · exact ⟨1, one_pos, fun x h₁ h₂ =>
        Set.notMem_empty x (he.subset ⟨h₁, mem_closedBall_zero_iff.2 h₂⟩) |>.elim⟩
    · obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne hF.continuous.continuousOn
      exact ⟨F x₀, hin x₀ hx₀.1, fun x h₁ h₂ => hmin ⟨h₁, mem_closedBall_zero_iff.2 h₂⟩⟩
  set ε := min (η / 4) (min δ η / (2 * (1 + 3 * ρ)))
  have hρ0 : 0 < ρ := by positivity
  have hε : 0 < ε := lt_min (by positivity) (div_pos (lt_min hδ hη) (by positivity))
  obtain ⟨h₀, hh₀, hgood⟩ := exists_goodTilt isOpen_univ
    (hF.of_le (WithTop.coe_le_coe.2 le_top)).contDiffOn (isCompact_closedBall 0 ρ)
    (subset_univ _) hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max (1 / h₀) 1)
  refine ⟨N₀, fun N hN => ?_⟩
  have hN' : (max (1 / h₀) 1 : ℝ) < N := hN₀.trans_le (by exact_mod_cast hN)
  have hN1 : (1 : ℝ) < N := (le_max_right _ _).trans_lt hN'
  set h : ℝ := (N : ℝ)⁻¹
  have hh : 0 < h := inv_pos.2 (zero_lt_one.trans hN1)
  have hh1 : h < 1 := inv_lt_one_of_one_lt₀ hN1
  have hhh₀ : h < h₀ := by
    rw [inv_lt_comm₀ (zero_lt_one.trans hN1) hh₀, ← one_div]
    exact (le_max_left _ _).trans_lt hN'
  obtain ⟨l, -, hl, hl₁, hl₂⟩ := hgood h ⟨hh, hhh₀⟩ ∅ (by simp)
  set g : ℝ × ℝ × ℝ → ℝ := fun x => F x + tilt l x
  have htilt : ∀ x, ‖x‖ ≤ ρ → |tilt l x| ≤ min δ η / 2 := fun x hx => by
    refine (abs_add_le _ _).trans ((add_le_add hl₁
      (Sampling.abs_sum_mul_le hl₂ fun m => (hco x m).trans hx)).trans ?_)
    have : ε * (2 * (1 + 3 * ρ)) ≤ min δ η :=
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    linarith
  obtain ⟨S, hS, -⟩ := Sampling.exists_cubes_of_norm_le (R := |R| + 1) hh hh1.le (by positivity)
  set P : Finset Vertex := S.filter fun c => ‖point h c‖ ≤ |R| + 1 ∧ g (point h c) ≤ 0
  have hmem : ∀ c, c ∈ P ↔ ‖point h c‖ ≤ |R| + 1 ∧ g (point h c) ≤ 0 := fun c => by
    simp only [P, Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hc => hS c hc.1
  have hnotmem : ∀ c ∉ P, ‖point h c‖ ≤ ρ → 0 < g (point h c) := fun c hc hcρ => by
    rcases not_and_or.1 ((hmem c).not.1 hc) with h' | h'
    · have := hshell _ (by linarith) hcρ
      have := neg_le_of_abs_le (htilt _ hcρ)
      have := min_le_left δ η
      simp only [g]
      linarith
    · exact not_le.1 h'
  have hpt : ∀ c d, point h d - point h c = h • (point 1 d - point 1 c) := fun c d => by
    simp [point, smul_sub]
  have hval : ∀ c, f (latticeSpace N (point 1 c)) = F (point h c) := fun c => by
    rw [latticeSpace_point_one]
  refine ⟨P, isTwoSided_of_forall_isUnateAt fun v => ?_, fun c hc => ?_, fun c hc => ?_,
    fun c hc d hd hcd => ?_⟩
  · by_cases hv : ‖h • Sampling.vertexVector v‖ ≤ |R| + 2
    · have hu : IsUnateAt (sampled g h) v := by
        by_contra hu
        exact hl (Or.inl ⟨v, mem_closedBall_zero_iff.2 (hv.trans (by linarith)), hu⟩)
      have hiff : ∀ c, HasCorner c v → (c ∈ (↑P : Set Vertex) ↔ c ∈ (sampled g h)ᶜ) :=
          fun c hc => by
        have hcρ : ‖point h c‖ ≤ ρ := by
          have := norm_le_norm_add_norm_sub' (point h c) (h • Sampling.vertexVector v)
          have := Sampling.norm_point_sub_vertex_le hh.le hc
          linarith
        rw [Finset.mem_coe, mem_compl_iff]
        simp only [sampled, mem_ofPred_eq, not_lt]
        exact ⟨fun h' => ((hmem c).1 h').2, fun h' => by_contra fun hn =>
            (hnotmem c hn hcρ).not_ge h'⟩
      intro p c d hc hc' hd hd' h₁ h₂ h₃ h₄
      exact hu.compl p c d hc hc' hd hd' ((hiff c hc).1 h₁) ((hiff _ hc').not.1 h₂)
        ((hiff d hd).not.1 h₃) ((hiff _ hd').1 h₄)
    · intro p c d hc _ _ _ h₁ _ _ _
      refine hv ?_
      have := norm_le_norm_add_norm_sub' (h • Sampling.vertexVector v) (point h c)
      have := Sampling.norm_point_sub_vertex_le hh.le hc
      rw [norm_sub_rev] at this
      have := ((hmem c).1 (Finset.mem_coe.1 h₁)).1
      linarith
  · obtain ⟨hc₁, hc₂⟩ := (hmem c).1 hc
    refine ⟨?_, ?_⟩
    · have := neg_le_of_abs_le (htilt _ (hc₁.trans (by linarith)))
      have := min_le_right δ η
      rw [hval]
      simp only [g] at hc₂
      linarith
    · rw [latticeSpace_point_one]
      exact ((hnorm _).1).trans (mul_le_mul_of_nonneg_left hc₁ (by norm_num))
  · rw [hval]
    by_cases hcρ : ‖point h c‖ ≤ ρ
    · have h' := hnotmem c hc hcρ
      have := le_of_abs_le (htilt _ hcρ)
      have := min_le_right δ η
      simp only [g] at h'
      linarith
    · exact (neg_nonpos.2 hη.le).trans (hpos _ ((le_abs_self R).trans
        ((by linarith : |R| ≤ ‖point h c‖).trans (hnorm _).2))).le
  · obtain ⟨hc₁, hc₂⟩ := (hmem c).1 hc
    have hsub : ‖point h d - point h c‖ ≤ h := by
      rw [hpt, norm_smul, Real.norm_of_nonneg hh.le]
      exact mul_le_of_le_one_right hh.le hcd
    have hd₁ := hnotmem d hd (by
      have := norm_le_norm_add_norm_sub' (point h d) (point h c)
      linarith)
    have := (abs_le.1 (Sampling.abs_sum_mul_le hl₂
      fun m => (hco (point h d - point h c) m).trans hsub)).2
    rw [← Sampling.tiltDeriv_apply, ← Sampling.tilt_sub] at this
    have hεη : 3 * ε * h ≤ η / N := by
      rw [div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_right ?_ hh.le
      linarith [min_le_left (η / 4) (min δ η / (2 * (1 + 3 * ρ)))]
    rw [hval, hval]
    simp only [g] at hc₂ hd₁
    linarith

end FloerLinks.Lattice

end
