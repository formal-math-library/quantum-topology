/-
The level sheet of a tight pair moved near the edge.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.LevelClip
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.MovedCopies

/-!
# The level sheet of a tight pair, moved near the edge

The levels between of a tight pair make one sheet.  On the edge their function is changed to the
clipped lift, which depends on the suture function alone; on the way every stage is transversal, as
the lift climbs where the levels are.

## Main definitions

* `FurtherTheorems.ZeroSurgery.IsLevelPath`

## Main results

* `FurtherTheorems.ZeroSurgery.IsTightPair.exists_isLevelPath`
-/

noncomputable section

open Set Function Topology Filter Canon Canon.Sutured
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

/-- A mixture of the clips of two numbers that lie on the same sides of all whole numbers is a
whole number and a half only if the second number is between zero and `n`. -/
private theorem mem_Ioo_of_mixture {n : ℕ} {a b s : ℝ} (h1 : ∀ m : ℤ, b ≤ m → a ≤ m)
    (h2 : ∀ m : ℤ, m ≤ b → m ≤ a) {i : ℤ}
    (h : (1 - s) * levelClip n a + s * levelClip n b = i + 1 / 2) : b ∈ Ioo (0 : ℝ) n := by
  have hne : ∀ m : ℤ, (m : ℝ) ≠ i + 1 / 2 := fun m hm => by
    have h3 : (2 * m : ℝ) = 2 * i + 1 := by linarith
    have h4 : 2 * m = 2 * i + 1 := by exact_mod_cast h3
    omega
  by_contra hb
  rcases not_and_or.1 hb with hb | hb
  · have hb' := not_lt.1 hb
    rw [levelClip_of_nonpos n hb', levelClip_of_nonpos n (by exact_mod_cast h1 0 (by simpa))] at h
    exact hne 0 (by simpa using h)
  · have hb' := not_lt.1 hb
    rw [levelClip_of_le hb', levelClip_of_le (by exact_mod_cast h2 n (by simpa))] at h
    exact hne n (by rw [← h]; push_cast; ring)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- A path of sheets from the one of the clipped function `U` to the exponential of a function that
is on the edge the clipped function `v`. -/
structure IsLevelPath (P : Piece N) (n : ℕ) (U v : N → ℝ) (Φ : ℝ → N → ℂ) (u : N → ℝ) : Prop where
  isSheetPath : P.IsSheetPath Φ
  zero_eq : Φ 0 = levelMap fun x => levelClip n (U x)
  continuousOn : ContinuousOn u P.side
  one_eq : ∀ x ∈ P.side, Φ 1 x = levelMap u x
  edge_eq : ∀ x ∈ P.edge, u x = levelClip n (v x)
  mem_Ioo_of_rim : ∀ t, ∀ x ∈ P.rim (Φ t), v x ∈ Ioo (0 : ℝ) n

variable {P : Piece N} {δ : ℝ} {o : N → ℝ} {e : N × ℝ → N} {k l : ℕ} {ζ η : ℝ} {φ₀ ψ₀ φ ψ : N → ℂ}
  {v : N → ℝ} {V : Set N}

/-- On the sutures the lift is not between zero and the number of copies. -/
theorem IsTightPair.notMem_Ioo_of_suture (h : IsTightPair P δ o e k l ζ η φ₀ ψ₀ φ ψ v V) {x : N}
    (hx : x ∈ P.sutures) : v x ∉ Ioo (0 : ℝ) (k + l) := by
  have hδ := h.isCountPair.left.isBanded.pos
  rw [h.isTurnedEdge.lift x hx.1, hx.2]
  rcases h.isCountPair.isSideChoice.eq_zero_or_one hx.1 (by rw [hx.2, abs_zero]; exact hδ.le)
    with ho | ho
  · exact fun hv => hv.1.not_ge (edgeLift_nonpos hδ h.turn_mem.1.le h.shift_mem.2.le k l (.inl ho)
      (by simp [ho]))
  · exact fun hv => hv.2.not_ge (le_edgeLift hδ h.turn_mem.1.le h.shift_mem.1.le k l (.inr ho)
      (by simp [ho]))

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- **The moved level sheet.**  A path of sheets leads from the sheet of the levels between of a
tight pair to one that is, on the edge, the exponential of the clipped lift. -/
theorem IsTightPair.exists_isLevelPath (h : IsTightPair P δ o e k l ζ η φ₀ ψ₀ φ ψ v V) :
    ∃ w₀ > (0 : ℝ), ∀ w ∈ Ioo 0 w₀, ∃ Φ u, IsLevelPath P (k + l) (levelFun w v φ ψ) v Φ u := by
  obtain ⟨w₀, hw₀, hlev⟩ := h.exists_levels
  refine ⟨min w₀ (1 / 4), by positivity, fun w hw => ?_⟩
  have hw4 : w ≤ 1 / 4 := (hw.2.trans_le (min_le_right _ _)).le
  have ht := (hlev w ⟨hw.1, hw.2.trans_le (min_le_left _ _)⟩).1
  have hd := h.isLiftedPair
  set n := k + l
  set U := levelFun w v φ ψ
  have hU : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ U := hd.contMDiff_levelFun hw.1 hw4
  have hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (levelClip n) := (contDiff_levelClip n).contMDiff
  set W : N → ℝ := fun x => levelClip n (U x)
  have hW : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ W := hc.comp hU
  -- the stages of the move
  set S : ℝ → N → ℝ := fun s x => (1 - s) * W x + s * levelClip n (v x)
  have hS : ∀ s, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (S s) := fun s =>
    (contMDiff_const.mul hW).add (contMDiff_const.mul (hc.comp hd.contMDiff))
  have hbetween : ∀ {s x}, x ∈ P.side → levelMap (S s) x = 1 → v x ∈ Ioo (0 : ℝ) n :=
    fun {s x} hx h1 => by
      obtain ⟨i, hi⟩ := levelMap_eq_one_iff.1 h1
      have hxV := hd.side_subset hx
      exact mem_Ioo_of_mixture (fun m hm => levelFun_le hd ⟨hw.1, hw4⟩ hxV hm)
        (fun m hm => le_levelFun hd ⟨hw.1, hw4⟩ hxV hm) hi
  have hsut : ∀ {s x}, x ∈ P.sutures → levelMap (S s) x ≠ 1 := fun {s x} hx h1 => by
    have := hbetween (show x ∈ P.side from (show P.height x = 0 from hx.1).ge) h1
    exact h.notMem_Ioo_of_suture hx (by simpa [n] using this)
  have hS0 : S 0 = W := funext fun x => by simp [S]
  have hsheet : P.IsSheet (levelMap W) :=
    isSheet_levelMap hW (areLevelsTransversal_levelClip ht hU.continuous)
      fun x hx => hS0 ▸ hsut hx
  set D : ℝ × N → ℝ := fun p => 2 * π * (p.1 * (levelClip n (v p.2) - W p.2))
  have hD : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ D := contMDiff_const.mul
    (contMDiff_fst.mul (((hc.comp hd.contMDiff).sub hW).comp contMDiff_snd))
  have hD0 : ∀ x, D (0, x) = 0 := fun x => by simp [D]
  have hDS : ∀ s x, levelMap W x * (Circle.exp (D (s, x)) : ℂ) = levelMap (S s) x := fun s x => by
    rw [levelMap, levelMap, neg_mul, ← Circle.coe_mul, ← Circle.exp_add]
    simp only [D, S]
    ring_nf
  have hrim : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, P.height x = 0 →
      levelMap W x * (Circle.exp (D (s, x)) : ℂ) = 1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
        (fun y => (P.height y, (levelMap W y * (Circle.exp (D (s, y)) : ℂ)).im)) x) ∧
      (P.sign x = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun y => (P.height y, P.sign y, (levelMap W y * (Circle.exp (D (s, y)) : ℂ)).im)) x)) := by
    intro s hs x hx h1
    rw [hDS] at h1
    refine ⟨?_, fun h0 => (hsut ⟨hx, h0⟩ h1).elim⟩
    rw [show (fun y => (P.height y, (levelMap W y * (Circle.exp (D (s, y)) : ℂ)).im)) =
      fun y => (P.height y, (levelMap (S s) y).im) from funext fun y => by rw [hDS]]
    rcases hs.1.eq_or_lt with rfl | hs0
    · rw [hS0] at h1 ⊢
      exact hsheet.transverse x hx h1
    have hvx := hbetween (show x ∈ P.side from hx.ge) h1
    obtain ⟨z, hz1, -, hz3, hz4⟩ := h.isCountPair.exists_rising_vector hd h.turn_mem.1
      h.isTurnedEdge hx (h.isCountPair.abs_sign_lt h.turn_mem.1
        (Ioo_subset_Icc_self h.shift_mem) h.isTurnedEdge hx (by simpa [n] using hvx))
    have hmd : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x :=
      fun hf => (hf x).mdifferentiableAt (by simp)
    obtain ⟨c, hc0, -, hcd⟩ := exists_curve_hasDerivAt x z
    have hcl : ∀ t, HasDerivAt (levelClip n) (deriv (levelClip n) t) t := fun t =>
      ((contDiff_levelClip n).differentiable (by simp) t).hasDerivAt
    have h2 := ((hcl (U x)).comp_of_eq 0 (hcd U (hmd hU)) (by simp [hc0])).const_mul (1 - s)
    have h3 := ((hcl (v x)).comp_of_eq 0 (hcd v (hmd hd.contMDiff)) (by simp [hc0])).const_mul s
    have h4 : (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (S s) x z) = _ :=
      (hcd (S s) (hmd (hS s))).unique (h2.add h3)
    have h5 : 0 < (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (S s) x z) := by
      rw [h4]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hs.2)
        (mul_nonneg (monotone_levelClip n).deriv_nonneg (hz4 w ⟨hw.1, hw4⟩)))
        (mul_pos hs0 (mul_pos (deriv_levelClip_pos hvx) hz3))
    have hLs := contMDiff_levelMap (hS s)
    refine surjective_mfderiv_pair (hmd P.isCompactSide.contMDiff)
      (hmd (Complex.imCLM.contDiff.contMDiff.comp hLs)) (P.isCompactSide.regular x hx) hz1 ?_
    have h6 := mfderiv_im_apply hLs (hS s) h1 (Eventually.of_forall fun y => by
      rw [norm_levelMap]; simp) z
    exact fun h0 => (mul_pos Real.two_pi_pos h5).ne' (h6.symm.trans h0)
  have hfilled : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ P.filled,
      levelMap W x * (Circle.exp (D (s, x)) : ℂ) ≠ 1 := fun s _ x hx => by
    rw [hDS]
    exact hsut (P.filled_subset hx)
  obtain ⟨Φ, hΦ, hΦ0, hΦe, -⟩ :=
    hsheet.exists_turned hD hD0 hrim hfilled isOpen_univ (subset_univ _)
  obtain ⟨F, hF, hΦF, hFe⟩ := exists_angle_of_isSheetPath hΦ hD.continuous hD0
    fun s x hx => by rw [hΦe s x hx, hΦ0]
  refine ⟨Φ, fun x => W x + F x / (2 * π), hΦ, hΦ0, hW.continuous.continuousOn.add
    (hF.div_const _), fun x hx => ?_, fun x hx => ?_, fun t x hx => ?_⟩
  · rw [hΦF x hx, hΦ0, levelMap, levelMap, neg_mul, ← Circle.coe_mul, ← Circle.exp_add, mul_add,
      mul_div_cancel₀ _ Real.two_pi_pos.ne']
  · simp only [hFe x hx, D, one_mul, mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
    ring
  · exact hbetween (s := t) hx.1.ge (by rw [← hDS, ← hΦe t x hx.1, hx.2])

end FurtherTheorems.ZeroSurgery

end
