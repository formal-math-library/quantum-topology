/-
A straight angle on the cylinder of a handle is turned to end at odd multiples of pi.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.SheetCollapse

/-!
# The ends of a straight angle

A sheet is a straight angle of the scaled level near the middle of the cylinder of a handle and has
levels there.  Then it is turned near the middle, without a change of the levels, until the angle
goes from `π` to `π` and some full turns.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_endTurn`
-/

noncomputable section

open Set Filter Function Topology Metric Canon Canon.Sutured
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

/-- An increasing change of the angles that takes two ends to odd multiples of `π` and is the
identity near the even ones. -/
private theorem exists_angleChange {k : ℕ} (hk : k ≠ 0) {α β : ℝ} (hα : α ∈ Ioo 0 (2 * π))
    (hβ : β - 2 * π * k ∈ Ioo 0 (2 * π)) :
    ∃ (h : ℝ → ℝ) (I : Set ℝ), ContDiff ℝ ∞ h ∧ (∀ t, 0 < deriv h t) ∧ h α = π ∧
      h β = π + 2 * π * k ∧ IsClosed I ∧ (∀ t ∉ I, h t = t) ∧
      ∀ t ∈ I ∩ Icc α β, ∃ n : ℤ, t - n * (2 * π) ∈ Ioo 0 (2 * π) ∧
        h t - n * (2 * π) ∈ Ioo 0 (2 * π) := by
  have hπ := Real.pi_pos
  have hk1 : (1 : ℝ) ≤ k := mod_cast Nat.one_le_iff_ne_zero.2 hk
  have hk2 : 2 * π ≤ 2 * π * k := by nlinarith
  obtain ⟨b, hb, hb2⟩ := exists_between (max_lt hα.2 (by linarith : π < 2 * π))
  obtain ⟨hαb, hπb⟩ := max_lt_iff.1 hb
  obtain ⟨a, ha, ha2⟩ := exists_between
    (lt_min (by linarith [hβ.1]) (by linarith) : 2 * π * k < min β (π + 2 * π * k))
  obtain ⟨haβ, haπ⟩ := lt_min_iff.1 ha2
  obtain ⟨f, hfm, hfd, hfa, hfb, -⟩ := SmoothReparam.exists_diffeomorph_eq_affine (a := α) (b := b)
    (α₀ := 1) (β₀ := π - α) (α₁ := 1) (β₁ := 0) hαb one_pos one_pos (by linarith)
  obtain ⟨g, hgm, hgd, hga, hgb, -⟩ := SmoothReparam.exists_diffeomorph_eq_affine (a := a) (b := β)
    (α₀ := 1) (β₀ := 0) (α₁ := 1) (β₁ := π + 2 * π * k - β) haβ one_pos one_pos (by linarith)
  have hfα : f α = π := by rw [hfa α le_rfl]; ring
  have hgβ : g β = π + 2 * π * k := by rw [hgb β le_rfl]; ring
  have hfid (t : ℝ) (ht : b ≤ t) : f t = t := by rw [hfb t ht]; ring
  have hgid (t : ℝ) (ht : t ≤ a) : g t = t := by rw [hga t ht]; ring
  refine ⟨g ∘ f, Iic b ∪ Ici a, g.contMDiff.contDiff.comp f.contMDiff.contDiff, fun t => ?_, ?_, ?_,
    isClosed_Iic.union isClosed_Ici, fun t ht => ?_, fun t ht => ?_⟩
  · rw [((g.contMDiff.contDiff.differentiable (by simp) (f t)).hasDerivAt.comp t
      (f.contMDiff.contDiff.differentiable (by simp) t).hasDerivAt).deriv]
    exact mul_pos (hgd _) (hfd _)
  · rw [comp_apply, hfα, hgid π (by linarith)]
  · rw [comp_apply, hfid β (by linarith), hgβ]
  · rw [mem_union, mem_Iic, mem_Ici, not_or, not_le, not_le] at ht
    rw [comp_apply, hfid t ht.1.le, hgid t ht.2.le]
  · obtain ⟨ht | ht, ht₁, ht₂⟩ := ht
    · rw [mem_Iic] at ht
      have h₁ : f t ∈ Icc π b := ⟨hfα ▸ hfm.monotone ht₁, hfid b le_rfl ▸ hfm.monotone ht⟩
      refine ⟨0, ?_, ?_⟩
      · rw [Int.cast_zero, zero_mul, sub_zero]
        exact ⟨hα.1.trans_le ht₁, ht.trans_lt hb2⟩
      · rw [Int.cast_zero, zero_mul, sub_zero, comp_apply, hgid _ (by linarith [h₁.2])]
        exact ⟨hπ.trans_le h₁.1, h₁.2.trans_lt hb2⟩
    · rw [mem_Ici] at ht
      have h₁ : g t ∈ Icc a (π + 2 * π * k) := ⟨hgid a le_rfl ▸ hgm.monotone ht,
        hgβ ▸ hgm.monotone ht₂⟩
      refine ⟨k, ?_, ?_⟩
      · rw [Int.cast_natCast]
        exact ⟨by linarith, by linarith [hβ.2]⟩
      · rw [comp_apply, hfid t (by linarith), Int.cast_natCast]
        exact ⟨by linarith [h₁.1], by linarith [h₁.2]⟩

variable {N M : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {ι : N → M} {P : Piece N} {φ : N → ℂ} {x : N} {e : ℂ × ℝ → M}
  {E : OpenPartialHomeomorph (ℂ × ℝ) N}

/-- A sheet that is a straight angle of the scaled level near the middle of the cylinder of a handle
and has levels there is turned near the middle until the angle ends at odd multiples of `π`.  The
levels stay. -/
theorem exists_endTurn (hE : IsCollarChart ι P x e E) (hφ : P.IsSheet φ) {θ : ℝ → ℝ}
    (hθ : IsStraightAngle θ) {l ρ : ℝ} (hl : l ∈ Ioo (0 : ℝ) 1) (hρ : 0 < ρ)
    (hst : ∀ p ∈ E.source, 1 ≤ ‖p.1‖ → ‖p.1‖ ^ 2 ≤ 1 + ρ → |p.2| ≤ 2 * l →
      φ (E p) = Circle.exp (θ (p.2 / l))) {k : ℕ} (hk : k ≠ 0)
    (hθl : θ (-(1 / 2)) ∈ Ioo 0 (2 * π)) (hθr : θ (1 / 2) - 2 * π * k ∈ Ioo 0 (2 * π)) :
    ∃ (θ' : ℝ → ℝ) (D : N → ℝ) (ρ' : ℝ), IsStraightAngle θ' ∧ θ' (-(1 / 2)) = π ∧
      θ' (1 / 2) = π + 2 * π * k ∧ 0 < ρ' ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ D ∧
      (∀ y ∉ E '' (E.source ∩ univ ×ˢ Ioo (-(2 * l)) (2 * l)), D =ᶠ[𝓝 y] 0) ∧
      (∀ v ∈ Icc (0 : ℝ) 1, P.IsSheet fun y => φ y * (Circle.exp (v * D y) : ℂ)) ∧
      (∀ p ∈ E.source, 1 ≤ ‖p.1‖ → ‖p.1‖ ^ 2 ≤ 1 + ρ' → |p.2| ≤ l →
        φ (E p) * (Circle.exp (D (E p)) : ℂ) = Circle.exp (θ' (p.2 / l))) ∧
      ∀ y ∈ P.side, φ y * (Circle.exp (D y) : ℂ) = 1 → φ y = 1 := by
  obtain ⟨h, I, hh, hd, hα, hβ, hI, hid, hII⟩ := exists_angleChange hk hθl hθr
  have hm : Monotone θ := hθ.monotone
  have hθI (t : ℝ) : θ t ∈ Icc (θ (-(1 / 2))) (θ (1 / 2)) := by
    obtain h | h := le_total t (-(1 / 2))
    · rw [hθ.eq_of_le t h]
      exact ⟨le_rfl, hm (by norm_num)⟩
    obtain h' | h' := le_total t (1 / 2)
    · exact ⟨hm h, hm h'⟩
    · rw [hθ.eq_of_ge t h']
      exact ⟨hm (by norm_num), le_rfl⟩
  have hexp {t : ℝ} {n : ℤ} (ht : t - n * (2 * π) ∈ Ioo 0 (2 * π)) : Circle.exp t ≠ 1 := by
    rw [show Circle.exp t = Circle.exp (t - n * (2 * π)) from
      Circle.exp_eq_exp.2 ⟨n, by ring⟩]
    exact exp_ne_one_of_mem_Ioo ht
  have hθ' : IsStraightAngle (h ∘ θ) := by
    refine ⟨hh.comp hθ.contDiff, fun t ht => ?_, fun t ht => congrArg h (hθ.eq_of_le t ht),
      fun t ht => congrArg h (hθ.eq_of_ge t ht), ?_⟩
    · rw [((hh.differentiable (by simp) (θ t)).hasDerivAt.comp t
        (hθ.contDiff.differentiable (by simp) t).hasDerivAt).deriv]
      exact mul_pos (hd _) (hθ.deriv_pos t ht)
    · have key (t : ℝ) (ht : Circle.exp (θ t) ≠ 1) : Circle.exp ((h ∘ θ) t) ≠ 1 := by
        by_cases hi : θ t ∈ I
        · obtain ⟨n, -, hn⟩ := hII _ ⟨hi, hθI t⟩
          exact hexp hn
        · rwa [comp_apply, hid _ hi]
      exact ⟨key _ hθ.ne_one.1, key _ hθ.ne_one.2.1, key _ hθ.ne_one.2.2⟩
  -- the cutoff about the middle
  set Z := sphere (0 : ℂ) 1 ×ˢ Icc (-l) l
  have hZs : Z ⊆ E.source := fun p hp => hE.mem_source_of_norm_eq_one
    (mem_sphere_zero_iff_norm.1 hp.1) ⟨by linarith [hp.2.1, hl.2], by linarith [hp.2.2, hl.2]⟩
  set G : Set (ℂ × ℝ) := E.source ∩ {z : ℂ | ‖z‖ ^ 2 < 1 + ρ} ×ˢ Ioo (-(2 * l)) (2 * l)
  have hG : IsOpen G := E.open_source.inter
    ((isOpen_lt (by fun_prop) continuous_const).prod isOpen_Ioo)
  have hZG : Z ⊆ G := fun p hp => ⟨hZs hp, by simp [mem_sphere_zero_iff_norm.1 hp.1, hρ],
    by linarith [hp.2.1, hl.1], by linarith [hp.2.2, hl.1]⟩
  obtain ⟨χ, O, hχs, hO, hZO, hχ1, hχG, hχI⟩ := exists_cutoff_of_isCompact
    (E := EuclideanSpace ℝ (Fin 3)) ((((isCompact_sphere _ _).prod
      isCompact_Icc).image_of_continuousOn (E.continuousOn.mono hZs)) : IsCompact (E '' Z))
      (E.isOpen_image_of_subset_source hG inter_subset_left) (image_mono hZG)
  set u : N → ℝ := fun y => θ ((E.symm y).2 / l)
  set D : N → ℝ := fun y => χ y * (h (u y) - u y)
  have hGt {y : N} (hy : y ∈ tsupport χ) : y ∈ E.target ∧ E.symm y ∈ G := by
    obtain ⟨p, hp, rfl⟩ := hχG hy
    exact ⟨E.map_source hp.1, by rwa [E.left_inv hp.1]⟩
  have huc : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ u E.target :=
    hθ.contDiff.contMDiff.comp_contMDiffOn
      ((contDiff_snd.div_const l).contMDiff.comp_contMDiffOn hE.contMDiffOn_symm)
  have hDs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ D := contMDiff_of_tsupport fun y hy => by
    have hyt := E.open_target.mem_nhds (hGt (closure_mono (support_mul_subset_left _ _) hy)).1
    have huy := huc.contMDiffAt hyt
    exact hχs.contMDiffAt.mul ((hh.contMDiff.contMDiffAt.comp y huy).sub huy)
  -- the sheet is turned off its levels
  set K := tsupport χ ∩ u ⁻¹' I
  have hK : IsClosed K := (huc.continuousOn.mono fun y hy =>
    (hGt hy).1).preimage_isClosed_of_isClosed (isClosed_tsupport χ) hI
  have hDK (y : N) (hy : y ∉ K) : D y = 0 := by
    by_cases h : y ∈ tsupport χ
    · simp only [D, hid _ fun h' => hy ⟨h, h'⟩, sub_self, mul_zero]
    · simp only [D, image_eq_zero_of_notMem_tsupport h, zero_mul]
  have hφu {y : N} (hy : y ∈ tsupport χ) (hyP : y ∈ P.side) : φ y = Circle.exp (u y) := by
    obtain ⟨hyt, hyG⟩ := hGt hy
    have hy1 : 1 ≤ ‖(E.symm y).1‖ := (hE.mem_side _ hyG.1).1 (by rwa [E.right_inv hyt])
    have := hst _ hyG.1 hy1 hyG.2.1.le (abs_lt.2 hyG.2.2).le
    rwa [E.right_inv hyt] at this
  have hKne (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) (y : N) (hy : y ∈ K) (hyP : y ∈ P.side) :
      φ y * (Circle.exp (v * D y) : ℂ) ≠ 1 := by
    obtain ⟨n, h₁, h₂⟩ := hII _ ⟨hy.2, hθI _⟩
    rw [hφu hy.1 hyP, ← Circle.coe_mul, ← Circle.exp_add, ne_eq, Circle.coe_eq_one]
    refine hexp (n := n) ?_
    convert convex_Ioo (0 : ℝ) (2 * π) h₂ h₁ (mul_nonneg hv.1 (hχI y).1)
      (sub_nonneg.2 (mul_le_one₀ hv.2 (hχI y).1 (hχI y).2)) (add_sub_cancel _ _) using 1
    simp only [smul_eq_mul, D]
    ring
  obtain ⟨ρ', hρ', hρO⟩ : ∃ ρ' ∈ Ioo (0 : ℝ) 1, ∀ p ∈ E.source, |‖p.1‖ ^ 2 - 1| ≤ ρ' →
      |p.2| ≤ l → E p ∈ O := by
    obtain ⟨a, b, ha, -, hsa, htb, hab⟩ := generalized_tube_lemma (isCompact_sphere (0 : ℂ) 1)
      (isCompact_Icc (a := -l) (b := l)) (E.continuousOn.isOpen_inter_preimage E.open_source hO)
      fun p hp => ⟨hZs hp, hZO (mem_image_of_mem E hp)⟩
    obtain ⟨ρ', hρ', hρa⟩ := exists_norm_sq_margin ha hsa
    exact ⟨ρ', hρ', fun p _ hp₁ hp₂ => (hab (a := p) ⟨hρa _ hp₁, htb (abs_le.1 hp₂)⟩).2⟩
  refine ⟨h ∘ θ, D, min ρ ρ', hθ', hα, hβ, lt_min hρ hρ'.1, hDs, fun y hy => ?_, fun v hv =>
    isSheet_turn hφ (contMDiff_const.mul hDs) hK (fun y hy => by rw [hDK y hy, mul_zero])
      (hKne v hv), fun p hp h1 h2 h3 => ?_, fun y hy h1 => ?_⟩
  · filter_upwards [hK.isOpen_compl.mem_nhds fun h => hy <| by
      obtain ⟨p, hp, rfl⟩ := hχG h.1
      exact ⟨p, ⟨hp.1, trivial, hp.2.2⟩, rfl⟩] with z hz using hDK z hz
  · have hpO := hρO p hp (by rw [abs_of_nonneg (by nlinarith)]; linarith [min_le_right ρ ρ']) h3
    simp only [D, u, hχ1 _ hpO, one_mul, E.left_inv hp]
    rw [hst p hp h1 (h2.trans (by linarith [min_le_left ρ ρ'])) (by linarith [hl.1]),
      ← Circle.coe_mul, ← Circle.exp_add, add_sub_cancel, comp_apply]
  · have hyK : y ∉ K := fun h => hKne 1 (by norm_num) y h hy (by rwa [one_mul])
    rwa [hDK y hyK, Circle.exp_zero, Circle.coe_one, mul_one] at h1

end FurtherTheorems.ZeroSurgery

end
