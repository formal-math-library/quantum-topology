import Canon.Lemmas.FurtherProofs.PLTopology.Proofs.Lens

/-!
# Levels around a lens

Pushing a manifold inwards along a lens at its boundary moves it above a level of a function whose
sublevels are balls.

## Main results

* `PLTopology.BoundaryChart.exists_isAbove_lens`
-/

open Set Filter Topology PLBlob
open DefectTQFT (IsPiecewiseAffine)
open scoped Manifold

noncomputable section

namespace PLTopology

variable {k : ℕ}

/-- The sum of the distance from the axis and of twice the height, cut off at one. -/
def lensLevel (u : Fin (k + 1) → ℝ) : ℝ := min (‖side u‖ + 2 * u 0) 1

theorem isPiecewiseAffine_lensLevel : IsPiecewiseAffine (lensLevel (k := k)) :=
  ((isPiecewiseAffine_norm.comp isPiecewiseAffine_side).add
    ((IsPiecewiseAffine.id.apply 0).const_mul 2)).min (.const 1)

/-- A point of the half box below a level less than one. -/
theorem lensLevel_le_iff {u : Fin (k + 1) → ℝ} {t : ℝ} (ht : t < 1) :
    lensLevel u ≤ t ↔ ‖side u‖ + 2 * u 0 ≤ t := by
  rw [lensLevel, min_le_iff, or_iff_left ht.not_ge]

@[simp] theorem side_cons (s : ℝ) (y : Fin k → ℝ) : side (Fin.cons s y : Fin (k + 1) → ℝ) = y :=
  rfl

theorem cons_mem_halfBox {s : ℝ} {y : Fin k → ℝ} (h0 : 0 ≤ s) (hs : s ≤ 1) (hy : ‖y‖ ≤ 1) :
    (Fin.cons s y : Fin (k + 1) → ℝ) ∈ (halfBox k).carrier :=
  mem_halfBox_iff.2 ⟨h0, (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦
    Fin.cases ((abs_of_nonneg h0).trans_le hs) (fun j ↦ (norm_le_pi_norm y j).trans hy) i⟩

namespace BoundaryChart

variable {V : Manifold (k + 1)} (C : BoundaryChart V)

/-- **Levels around lenses.** -/
theorem exists_isAbove_lens : ∃ h : V → ℝ, PL.IsPLMap 𝓘(ℝ, ℝ) h ∧ Ico 0 1 ⊆ range h ∧
    (∀ (c : ℝ) (hc : 0 < c) (hc1 : c < 1), 2 * c < 1 → (C.lens hc hc1).IsAbove h c (2 * c)) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, ∃ (L : Manifold (k + 1)) (i : L → V), L.IsBall ∧
        IsPiece i {v | h v ≤ t} := by
  have hclosed : IsClosed {v | ∀ u, C.toFun u = v → 1 ≤ ‖(u : Fin (k + 1) → ℝ)‖} := by
    convert (isClosed_le continuous_const C.continuous_radius : IsClosed {v | 1 ≤ C.radius v})
      using 1
    ext v
    refine ⟨fun hv ↦ ?_, ?_⟩
    · by_contra h
      obtain ⟨u, rfl⟩ := C.mem_range_of_radius_ne (ne_of_lt (not_le.1 h))
      exact h ((hv u rfl).trans_eq (C.radius_apply u).symm)
    · rintro hv u rfl
      exact hv.trans_eq (C.radius_apply u)
  obtain ⟨h, hh, h1, h2⟩ := exists_extend_one C.isPL_toFun C.injective hclosed
    isPiecewiseAffine_lensLevel fun u hu ↦ by
      have h0 := (mem_halfBox_iff.1 u.2).1
      refine min_eq_right (hu.trans ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_))
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · rw [Real.norm_of_nonneg h0]
        linarith [norm_nonneg (side u.1)]
      · exact (norm_le_pi_norm (side u.1) j).trans (by linarith)
  have h3 {v : V} {t : ℝ} (ht : t < 1) (hv : h v ≤ t) :
      ∃ u, C.toFun u = v ∧ ‖side u.1‖ + 2 * u.1 0 ≤ t := by
    by_cases hv' : v ∈ range C.toFun
    · obtain ⟨u, rfl⟩ := hv'
      exact ⟨u, rfl, (lensLevel_le_iff ht).1 (h1 u ▸ hv)⟩
    · exact absurd (h2 v hv' ▸ hv) ht.not_ge
  refine ⟨h, hh, fun t ht ↦ ?_, fun c hc hc1 h2c ↦ ?_, fun t ht ↦ ?_⟩
  · refine ⟨C.toFun ⟨_, cons_mem_halfBox (y := 0) (div_nonneg ht.1 zero_le_two) (by linarith [ht.2])
      (by simp)⟩, (h1 _).trans ?_⟩
    simp [lensLevel, mul_div_cancel₀, ht.2.le]
  · have hlens (d : lensSet k c) := h1 ⟨d, mem_halfBox_of_mem_lensSet hc1 d.2⟩
    refine ⟨fun {m} ↦ ?_, fun {m} ↦ ?_, fun {m} hm ↦ ?_, fun d ↦ ?_⟩
    · rw [HalfBicollar.mem_range_push_iff]
      refine ⟨fun hm ↦ le_of_not_gt fun hlt ↦ ?_, ?_⟩
      · obtain ⟨u, rfl, hu⟩ := h3 (by linarith) hlt.le
        have h0 := (mem_halfBox_iff.1 u.2).1
        have := hm (⟨u, h0, by linarith⟩ : lensSet k c) rfl
        change c - ‖side u.1‖ ≤ 2 * u.1 0 at this
        rw [h1, lensLevel, min_lt_iff] at hlt
        rcases hlt with h | h <;> linarith
      · rintro hm d rfl
        exact sub_le_iff_le_add'.2 ((hm.trans_eq (hlens d)).trans (min_le_left _ _))
    · rw [HalfBicollar.mem_range_collar_iff]
      refine ⟨?_, fun hm ↦ ?_⟩
      · rintro ⟨d, rfl, hd⟩
        exact (hlens d).trans_le ((min_le_left _ _).trans (le_sub_iff_add_le'.1 hd))
      · obtain ⟨u, rfl, hu⟩ := h3 (by linarith) hm
        have h0 := (mem_halfBox_iff.1 u.2).1
        exact ⟨(⟨u, h0, by linarith⟩ : lensSet k c), rfl, le_sub_iff_add_le'.2 hu⟩
    · by_cases hm' : m ∈ range (C.lens hc hc1).incl
      · obtain ⟨d, rfl⟩ := hm'
        refine HalfBicollar.push_of_eq _ (le_antisymm (HalfBicollar.level_mem _ d).2 ?_)
        have h4 (d : lensSet k c) (hd : 2 * c ≤ ‖side d.1‖ + 2 * d.1 0) :
            c ≤ d.1 0 + ‖side d.1‖ := by linarith [norm_nonneg (side d.1)]
        exact sub_le_iff_le_add.2 (h4 d ((hm.trans_eq (hlens d)).trans (min_le_left _ _)))
      · exact HalfBicollar.push_of_notMem _ hm'
    · have h4 := d.2.2
      have h5 := norm_nonneg (side d.1)
      exact (hlens d).trans_le ((min_le_left _ _).trans (by linarith))
  · have h4 (u : lensSet k t) : (Fin.cons (u.1 0 / 2) (side u.1) : Fin (k + 1) → ℝ) ∈
        (halfBox k).carrier := by
      have h5 := (norm_le_of_mem_lensSet u.2).trans ht.2.le
      have h6 := (le_abs_self _).trans ((norm_le_pi_norm u.1 0).trans h5)
      exact cons_mem_halfBox (div_nonneg u.2.1 zero_le_two) (by linarith [u.2.1])
        ((norm_side_le u.1).trans h5)
    have hpa : IsPiecewiseAffine fun u : Fin (k + 1) → ℝ ↦
        (Fin.cons (u 0 / 2) (side u) : Fin (k + 1) → ℝ) :=
      isPiecewiseAffine_cons (by simpa only [div_eq_inv_mul] using
        (IsPiecewiseAffine.id.apply 0).const_mul 2⁻¹) isPiecewiseAffine_side
    refine ⟨lensManifold k ht.1, fun u ↦ C.toFun ⟨_, h4 u⟩,
      (isPolytope_lensSet k t).nonempty_plHomeo_cube ⟨Fin.cons 0 0, le_rfl, by simpa using ht.1.le⟩
        (finrank_vectorSpan_lensSet ht.1),
      C.isPL_toFun.comp (isPL_of_isPiecewiseAffine hpa fun u hu ↦ h4 ⟨u, hu⟩), fun u v huv ↦ ?_, ?_⟩
    · have h5 := congrArg Subtype.val (C.injective huv)
      refine Subtype.ext (funext fun i ↦ Fin.cases ?_ (fun j ↦ ?_) i)
      · have := congrFun h5 0
        simp only [Fin.cons_zero] at this
        linarith
      · exact congrFun h5 j.succ
    · ext v
      constructor
      · rintro ⟨u, rfl⟩
        refine (h1 _).trans_le ((lensLevel_le_iff ht.2).2 ?_)
        simpa [mul_div_cancel₀] using u.2.2
      · intro hv
        obtain ⟨u, rfl, hu⟩ := h3 ht.2 hv
        refine ⟨⟨Fin.cons (2 * u.1 0) (side u.1), ?_, by simpa using hu⟩,
          congrArg C.toFun (Subtype.ext ?_)⟩
        · simpa using (mem_halfBox_iff.1 u.2).1
        · exact funext fun i ↦ Fin.cases (by simp) (fun j ↦ rfl) i

end BoundaryChart

end PLTopology

end
