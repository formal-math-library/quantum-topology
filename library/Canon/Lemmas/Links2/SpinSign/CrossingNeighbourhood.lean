/-
A crossing of a framed link has a parallelizable neighbourhood.
-/
import Canon.Lemmas.Links2.SpinSign.BallNeighbourhood
import Canon.Lemmas.Skein.ChebyshevFrobenius.SmoothingPieces
import Canon.Lemmas.Skein.LinkingSign.CutCores

/-!
# Parallelizable neighbourhoods of crossings

The components of a framed link which cross each other in a coordinate ball are, outside the ball,
two strips which begin and end on it.  So the ball and these components lie in a connected open
subset with a parallelization, and the other components stay away from them.

## Main result

* `Published2.Links.FrameSign.exists_opens_crossing`
-/

open Module Set TopologicalSpace Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published2.Links.FrameSign

open Skein Skein.FrameSign Skein.KauffmanSphere Skein.KCF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section Cut

variable {φ : EuclideanSpace ℝ (Fin 3) → M} {m : ℕ} {bZ : Fin m → ℝ × ℝ → M}
  {Λ : Fin 2 → ℝ × ℝ → M} {len lS lE : Fin 2 → ℝ} {dS dE : Fin 2 → Fin 4}

/-- The two flat ends of a strip of a cut are disjoint. -/
theorem half_lS_lt (hcut : IsCrossingCutM I φ bZ Λ len lS lE dS dE) (hinj : InjOn φ standardBall)
    (k : Fin 2) : lS k / 2 < len k - lE k / 2 := by
  by_contra! hle
  have hS := hcut.lS_pos k
  have hE := hcut.lE_pos k
  have hlen := hcut.half_lS_le_len hinj k
  have h1 := hcut.start k (lS k / 2) 0 (abs_of_pos (half_pos hS)).le (by simp)
  have h2 := hcut.finish k (len k - lS k / 2) 0
    (by rw [abs_of_nonneg (sub_nonneg.2 hlen)]; linarith) (by simp)
  have h3 : 0 ≤ (len k - lS k / 2) / lE k := div_nonneg (sub_nonneg.2 hlen) hE.le
  have h4 : (len k - lS k / 2) / lE k ≤ 1 / 2 := by
    rw [div_le_iff₀ hE]
    linarith
  have h5 : lS k / 2 / lS k = 1 / 2 := by field_simp
  rw [sub_sub_cancel, h1, neg_zero, h5] at h2
  have h6 := hinj (flatEnd_mem_standardBall _ (by norm_num) (by simp))
    (flatEnd_mem_standardBall _ (by rw [abs_of_pos (by linarith)]; linarith) (by simp)) h2
  rw [← eq_of_flatEnd_axis_zero_eq (by norm_num) (by linarith) h6] at h6
  exact hcut.start_ne_finish k k (flatEnd_inj (by norm_num) (by simp) (by simp) h6).1

/-- Between the box and the ball a crossing consists of the flat ends of the strips of its cut. -/
theorem exists_apply_eq_of_mem_crossingTangle (hcut : IsCrossingCutM I φ bZ Λ len lS lE dS dE)
    (hinj : InjOn φ standardBall) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ crossingTangle ∩ standardBall) (hbox : q ∉ crossBox) :
    ∃ (k : Fin 2) (x t : ℝ), 0 ≤ x ∧ x ≤ len k ∧ |t| ≤ 1 ∧
      (x ≤ lS k / 2 ∨ len k - lE k / 2 ≤ x) ∧ Λ k (x, t) = φ q := by
  obtain ⟨d, r, t, hr, hr3, ht, rfl⟩ := exists_eq_flatEnd_of_mem_flatCross hq.2 hbox
    ((mem_crossingTangle_iff_of_notMem_crossBox hbox).1 hq.1)
  rcases hcut.mem_range_or d with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hl := hcut.lS_pos k
    have hx0 : 0 ≤ (r - 5 / 2) * lS k := mul_nonneg (by linarith) hl.le
    have hx1 : (r - 5 / 2) * lS k ≤ lS k / 2 := by nlinarith
    refine ⟨k, (r - 5 / 2) * lS k, t, hx0, hx1.trans (hcut.half_lS_le_len hinj k), ht,
      Or.inl hx1, ?_⟩
    rw [hcut.start k _ t (by rwa [abs_of_nonneg hx0]) ht, mul_div_cancel_right₀ _ hl.ne',
      add_sub_cancel]
  · have hl := hcut.lE_pos k
    have hx0 : 0 ≤ (r - 5 / 2) * lE k := mul_nonneg (by linarith) hl.le
    have hx1 : (r - 5 / 2) * lE k ≤ lE k / 2 := by nlinarith
    have hlen := hcut.half_lE_le_len hinj k
    refine ⟨k, len k - (r - 5 / 2) * lE k, -t, by linarith, by linarith, by rwa [abs_neg],
      Or.inr (by linarith), ?_⟩
    rw [hcut.finish k _ (-t) (by rwa [abs_of_nonneg hx0]) (by rwa [abs_neg]), neg_neg,
      mul_div_cancel_right₀ _ hl.ne', add_sub_cancel]

end Cut

variable [IsManifold I ∞ M] {o : Manifold.Orientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M}
  {n : ℕ} {b : Fin n → ℝ × ℝ → M} {i₁ i₂ : Fin n} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ}
  {Lp L0 Li : FramedLink I M}

/-- **Parallelizable neighbourhoods of crossings.**  The framed link `L₊` of a skein triple lies in
two disjoint closed sets: the one contains the ball of the crossing and has a connected open
neighbourhood with a parallelization. -/
theorem exists_opens_crossing [T2Space M] (h : 3 = finrank ℝ E)
    (ht : IsSkeinTripleAt o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ Lp L0 Li) :
    ∃ (S C : Set M) (V : Opens M) (τ : TangentBundle I V → Fin 3 → ℝ), IsClosed S ∧ IsClosed C ∧
      Disjoint S C ∧ (Lp : Set M) ⊆ S ∪ C ∧ φ '' standardBall ⊆ C ∧ C ⊆ V ∧ ConnectedSpace V ∧
      IsParallelization I τ := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (h ▸ three_pos)
  have hinj : InjOn φ standardBall := ht.ball.2.2
  have hinter := ht.coe_eq ▸ ht.inter_crossing
  obtain ⟨m, bZ, Λ, len, lS, lE, dS, dE, hcut, hset, -, -⟩ :=
    exists_isCrossingCutM ht.bands ht.ball.1.continuous hinj
      (fun p _ => StripSurgery.isInteriorPoint_of_isOrientedBall ht.ball p) ht.speed_over
      ht.speed_under ht.side_over ht.side_under ht.over ht.under hinter
      fun hi => by subst hi; exact ht.mul_mul_mul_neg
  -- a point of the cut in the ball lies on a flat end of a strip
  have key : ∀ x ∈ bandSet bZ ∪ ⋃ k, Λ k '' (Ioo 0 (len k) ×ˢ Icc (-1) 1), x ∈ φ '' standardBall →
      ∃ (k : Fin 2) (y t : ℝ), 0 ≤ y ∧ y ≤ len k ∧ |t| ≤ 1 ∧
        (y ≤ lS k / 2 ∨ len k - lE k / 2 ≤ y) ∧ Λ k (y, t) = x := by
    intro x hx hxb
    rw [← hset] at hx
    obtain ⟨q, hq, rfl⟩ := hinter.subset ⟨hx.1, hxb⟩
    exact exists_apply_eq_of_mem_crossingTangle hcut hinj hq fun hbox => hx.2 ⟨q, hbox, rfl⟩
  have hw := half_lS_lt hcut hinj
  have hS := fun k => half_pos (hcut.lS_pos k)
  have hE := fun k => half_pos (hcut.lE_pos k)
  have htw : ∀ t : unitInterval, |2 * (t : ℝ) - 1| ≤ 1 := fun t =>
    abs_le.2 ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
  -- the strips between the flat ends
  let Γ (k : Fin 2) (r : ℝ) : ℝ := lS k / 2 + r * (len k - lE k / 2 - lS k / 2)
  have hΓ0 : ∀ k, ∀ r : unitInterval, lS k / 2 ≤ Γ k r := fun k r =>
    le_add_of_nonneg_right (mul_nonneg r.2.1 (sub_pos.2 (hw k)).le)
  have hΓ1 : ∀ k, ∀ r : unitInterval, Γ k r ≤ len k - lE k / 2 := fun k r => by
    have := mul_le_mul_of_nonneg_right r.2.2 (sub_pos.2 (hw k)).le
    simp only [Γ]
    linarith
  let Λ' (k : Fin 2) : C(unitInterval × unitInterval, M) :=
    ⟨fun z => Λ k (Γ k z.1, 2 * z.2 - 1), (hcut.contMDiff k).continuous.comp (by fun_prop)⟩
  have hΓpos : ∀ k, ∀ r : unitInterval, 0 < Γ k r := fun k r => (hS k).trans_le (hΓ0 k r)
  have hΓlt : ∀ k, ∀ r : unitInterval, Γ k r < len k := fun k r =>
    (hΓ1 k r).trans_lt (sub_lt_self _ (hE k))
  have hflat : ∀ d : Fin 4, ∀ t : ℝ, |t| ≤ 1 → flatEnd (axis d) 3 t ∈ standardBall :=
    fun d t ht => flatEnd_mem_standardBall d (by norm_num) ht
  have hcont : ∀ d : Fin 4, Continuous (flatEnd (axis d) 3) := fun d => by
    unfold flatEnd
    fun_prop
  have hstart : ∀ k, ∀ t : ℝ, |t| ≤ 1 → Λ k (lS k / 2, t) = φ (flatEnd (axis (dS k)) 3 t) :=
    fun k t ht => by
      rw [hcut.start k _ t (abs_of_pos (hS k)).le ht, div_right_comm, div_self (hcut.lS_pos k).ne']
      norm_num
  have hfinish : ∀ k, ∀ t : ℝ, |t| ≤ 1 →
      Λ k (len k - lE k / 2, t) = φ (flatEnd (axis (dE k)) 3 (-t)) := fun k t ht => by
    rw [hcut.finish k _ t (abs_of_pos (hE k)).le ht, div_right_comm, div_self (hcut.lE_pos k).ne']
    norm_num
  have hΛinj : ∀ k k' z z', Λ' k z = Λ' k' z' → k = k' ∧ z = z' := by
    intro k k' z z' hz
    obtain ⟨rfl, h1, h2⟩ := hcut.inj k k' _ _ _ _ (hΓpos k z.1).le (hΓlt k z.1).le
      (hΓpos k' z'.1).le (hΓlt k' z'.1).le (htw z.2) (htw z'.2) hz
    refine ⟨rfl, Prod.ext (Subtype.ext ?_) (Subtype.ext (by linarith))⟩
    exact mul_right_cancel₀ (sub_pos.2 (hw k)).ne' (add_left_cancel h1)
  have hΛball : ∀ k z, Λ' k z ∈ φ '' standardBall → z.1 = 0 ∨ z.1 = 1 := by
    intro k z hz
    obtain ⟨k', y, t, hy0, hy, ht, hor, hyz⟩ := key _ (Or.inr (mem_iUnion.2
      ⟨k, (Γ k z.1, 2 * z.2 - 1), ⟨⟨hΓpos k z.1, hΓlt k z.1⟩, abs_le.1 (htw z.2)⟩, rfl⟩)) hz
    obtain ⟨rfl, rfl, -⟩ := hcut.inj k' k _ _ _ _ hy0 hy (hΓpos k z.1).le (hΓlt k z.1).le ht
      (htw z.2) hyz
    have hw' := sub_pos.2 (hw k')
    refine hor.imp (fun h1 => Subtype.ext ?_) fun h1 => Subtype.ext ?_
    · have h2 : (z.1 : ℝ) * (len k' - lE k' / 2 - lS k' / 2) ≤ 0 := by
        simp only [Γ] at h1
        linarith
      exact le_antisymm (by_contra fun h3 => absurd h2 (mul_pos (not_le.1 h3) hw').not_ge) z.1.2.1
    · have h2 : len k' - lE k' / 2 - lS k' / 2 ≤ z.1 * (len k' - lE k' / 2 - lS k' / 2) := by
        simp only [Γ] at h1
        linarith
      exact le_antisymm z.1.2.2 (le_of_mul_le_mul_right ((one_mul _).trans_le h2) hw')
  obtain ⟨V, τ, hball, hstrip, hV, hτ⟩ := exists_opens_ball_strips h ht.ball (Λ := Λ')
    (a := fun k => ⟨fun t => flatEnd (axis (dS k)) 3 (2 * t - 1), (hcont _).comp (by fun_prop)⟩)
    (c := fun k => ⟨fun t => flatEnd (axis (dE k)) 3 (-(2 * t - 1)), (hcont _).comp (by fun_prop)⟩)
    (fun k t => hflat _ _ (htw t)) (fun k t => hflat _ _ ((abs_neg _).trans_le (htw t)))
    (fun k t => (congrArg (fun r => Λ k (r, 2 * t - 1)) (by simp [Γ])).trans (hstart k _ (htw t)))
    (fun k t => (congrArg (fun r => Λ k (r, 2 * t - 1)) (by simp [Γ])).trans (hfinish k _ (htw t)))
    hΛinj hΛball fun k z =>
      hcut.isInteriorPoint k _ _ (hΓpos k z.1).le (hΓlt k z.1).le (htw z.2)
  refine ⟨bandSet bZ, φ '' standardBall ∪ ⋃ k, range (Λ' k), V, τ,
    (FramedLink.isCompact_coe (⟨bandSet bZ, m, bZ, hcut.isBandFamily, rfl⟩ :
      FramedLink I M)).isClosed,
    ((isCompact_standardBall.image ht.ball.1.continuous).union
      (isCompact_iUnion fun k => isCompact_range (Λ' k).continuous)).isClosed,
    Set.disjoint_left.2 ?_, ?_, subset_union_left, union_subset hball (iUnion_subset fun k =>
      range_subset_iff.2 (hstrip k)), hV, hτ⟩
  · rintro x hx (hxb | hxs)
    · obtain ⟨k, y, t, hy0, hy, ht, -, rfl⟩ := key x (Or.inl hx) hxb
      obtain ⟨j, s, t', ht', he⟩ := hx
      exact hcut.ne_band k y t j s t' hy0 hy ht ht' he.symm
    · obtain ⟨k, z, rfl⟩ := mem_iUnion.1 hxs
      obtain ⟨j, s, t', ht', he⟩ := hx
      exact hcut.ne_band k _ _ j s t' (hΓpos k z.1).le (hΓlt k z.1).le (htw z.2) ht' he.symm
  · intro x hx
    by_cases hxb : x ∈ φ '' crossBox
    · exact Or.inr (Or.inl (image_mono crossBox_subset_standardBall hxb))
    obtain hxZ | hxΛ := hset.subset ⟨ht.coe_eq.subset hx, hxb⟩
    · exact Or.inl hxZ
    refine Or.inr ?_
    obtain ⟨k, ⟨y, t⟩, ⟨hy, ht⟩, rfl⟩ := mem_iUnion.1 hxΛ
    have hl : ∀ {a l : ℝ}, 0 < l → 0 ≤ a → a ≤ l / 2 → |5 / 2 + a / l| ≤ 3 := fun hl h0 h1 => by
      have h2 := (div_le_div_iff_of_pos_right hl).2 h1
      rw [div_right_comm, div_self hl.ne'] at h2
      rw [abs_of_nonneg (by positivity)]
      linarith
    rcases le_total y (lS k / 2) with h1 | h1
    · exact Or.inl ⟨_, flatEnd_mem_standardBall _ (hl (hcut.lS_pos k) hy.1.le h1) (abs_le.2 ht),
        (hcut.start k y t ((abs_of_pos hy.1).trans_le h1) (abs_le.2 ht)).symm⟩
    rcases le_total (len k - lE k / 2) y with h2 | h2
    · have h3 := hcut.finish k (len k - y) t
        (by rw [abs_of_pos (sub_pos.2 hy.2)]; linarith) (abs_le.2 ht)
      rw [sub_sub_cancel] at h3
      exact Or.inl ⟨_, flatEnd_mem_standardBall _ (hl (hcut.lE_pos k) (sub_pos.2 hy.2).le
        (by linarith)) ((abs_neg t).trans_le (abs_le.2 ht)), h3.symm⟩
    have hw' := sub_pos.2 (hw k)
    refine Or.inr (mem_iUnion.2 ⟨k, (⟨(y - lS k / 2) / (len k - lE k / 2 - lS k / 2),
      div_nonneg (sub_nonneg.2 h1) hw'.le, (div_le_one hw').2 (by linarith)⟩,
      ⟨(t + 1) / 2, by linarith [ht.1], by linarith [ht.2]⟩), congrArg (Λ k) (Prod.ext ?_ ?_)⟩)
    · simp only [Γ]
      rw [div_mul_cancel₀ _ hw'.ne', add_sub_cancel]
    · show 2 * ((t + 1) / 2) - 1 = t
      ring

end Published2.Links.FrameSign
