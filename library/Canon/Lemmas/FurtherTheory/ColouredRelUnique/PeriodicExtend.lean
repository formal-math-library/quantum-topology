/-
Periodic extensions of maps of the unit rectangle.
-/
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.Reading

/-!
# Periodic extensions

A family on the unit rectangle which agrees near both ends with one family about the base
extends, squeezed, to a family of period one on the plane.

## Main results

* `FurtherTheory.ColouredRelUnique.contDiff_fract_comp`,
  `FurtherTheory.ColouredRelUnique.exists_periodicExtension`.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace FurtherTheory.ColouredRelUnique

/-- Near a point the fractional part is a translation or the point is whole. -/
theorem eventually_fract (s : ℝ) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) :
    (∀ᶠ r : ℝ in 𝓝 s, r - (⌊s⌋ : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ Int.fract r = r - ⌊s⌋) ∨
      ∃ z : ℤ, s = z ∧ ∀ᶠ r : ℝ in 𝓝 s, |r - z| < η ∧
        (Int.fract r = r - z ∧ r - z < η ∨ Int.fract r = r - z + 1 ∧ -η < r - z) := by
  rcases (Int.floor_le s).eq_or_lt with h | h
  · refine .inr ⟨⌊s⌋, h.symm, ?_⟩
    filter_upwards [Ioo_mem_nhds (show (⌊s⌋ : ℝ) - η < s by linarith)
      (show s < ⌊s⌋ + η by linarith)] with r hr
    have ha : |r - ⌊s⌋| < η := abs_lt.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩
    refine ⟨ha, ?_⟩
    rcases le_or_gt (⌊s⌋ : ℝ) r with h' | h'
    · refine .inl ⟨Int.fract_eq_iff.2 ⟨by linarith, by linarith [hr.2], ⌊s⌋, by ring⟩, ?_⟩
      linarith [hr.2]
    · refine .inr ⟨Int.fract_eq_iff.2 ⟨by linarith [hr.1], by linarith, ⌊s⌋ - 1, ?_⟩, ?_⟩
      · push_cast; ring
      · linarith [hr.1]
  · refine .inl ?_
    filter_upwards [Ioo_mem_nhds h (Int.lt_floor_add_one s)] with r hr
    exact ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩,
      Int.fract_eq_iff.2 ⟨by linarith [hr.1], by linarith [hr.2], ⌊s⌋, by ring⟩⟩

/-- A function which vanishes near both ends of the unit interval extends periodically. -/
theorem contDiff_fract_comp {κ : ℝ → ℝ} (hκ : ContDiff ℝ ∞ κ) {η : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1 / 2) (h0 : ∀ s, s ≤ η ∨ 1 - η ≤ s → κ s = 0) :
    ContDiff ℝ ∞ fun s => κ (Int.fract s) := by
  refine contDiff_iff_contDiffAt.2 fun s => ?_
  rcases eventually_fract s hη hη1 with h | ⟨z, -, h⟩
  · refine ((hκ.comp (contDiff_id.sub (contDiff_const (c := (⌊s⌋ : ℝ))))).contDiffAt
      (x := s)).congr_of_eventuallyEq ?_
    filter_upwards [h] with r hr
    simp [hr.2]
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [h] with r hr
    replace hr := hr.2
    rcases hr with ⟨he, hlt⟩ | ⟨he, hlt⟩ <;> rw [he]
    · exact h0 _ (.inl hlt.le)
    · exact h0 _ (.inr (by linarith))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Periodic extension of a family.** -/
theorem exists_periodicExtension {f Z : ℝ × ℝ × ℝ → M} {δ η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2)
    (hηδ : η ≤ δ)
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ f (Icc 0 1 ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1)))
    (hZ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ Z (Icc 0 1 ×ˢ (Icc (-δ) δ ×ˢ Icc (-1) 1)))
    (h0 : ∀ u ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, q.1 ≤ η →
      f (u, q) = Z (u, q))
    (h1 : ∀ u ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, 1 - η ≤ q.1 →
      f (u, q) = Z (u, q.1 - 1, q.2)) :
    ∃ g : ℝ × ℝ × ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ g (Icc 0 1 ×ˢ univ) ∧
      (∀ u s t, g (u, s + 1, t) = g (u, s, t)) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, g (u, s, t) = f (u, Int.fract s, squeeze 1 t) ∧
        (s ∈ Icc (0 : ℝ) 1 → g (u, s, t) = f (u, s, squeeze 1 t)) := by
  have hsq : ∀ t, squeeze 1 t ∈ Icc (-1 : ℝ) 1 := fun t =>
    abs_le.1 (by simpa using abs_squeeze_le_inv one_pos t)
  have hfr : ∀ s, Int.fract s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
  refine ⟨fun x => f (x.1, Int.fract x.2.1, squeeze 1 x.2.2), fun x hx => ?_,
    fun u s t => by simp, fun u hu s t => ⟨rfl, fun hs => ?_⟩⟩
  · have hmap : ∀ c : ℝ, ContDiff ℝ ∞ fun y : ℝ × ℝ × ℝ => (y.1, y.2.1 - c, squeeze 1 y.2.2) :=
      fun c => contDiff_fst.prodMk ((contDiff_snd.fst.sub contDiff_const).prodMk
        (contDiff_squeeze.comp (contDiff_const.prodMk contDiff_snd.snd)))
    rcases eventually_fract x.2.1 hη hη1 with h | ⟨z, hz, h⟩
    · have hat : (x.1, x.2.1 - ⌊x.2.1⌋, squeeze 1 x.2.2) ∈
          Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
        ⟨hx.1, Ioo_subset_Icc_self h.self_of_nhds.1, hsq _⟩
      refine (ContMDiffWithinAt.comp x
        (f := fun y : ℝ × ℝ × ℝ => (y.1, y.2.1 - (⌊x.2.1⌋ : ℝ), squeeze 1 y.2.2))
        (s := (Icc (0 : ℝ) 1 ×ˢ univ) ∩ {y | y.2.1 - (⌊x.2.1⌋ : ℝ) ∈ Ioo (0 : ℝ) 1}) (hf _ hat)
        ((hmap ⌊x.2.1⌋).contMDiff x).contMDiffWithinAt
        fun y hy => ⟨hy.1.1, Ioo_subset_Icc_self hy.2, hsq _⟩).congr_of_eventuallyEq ?_ ?_
          |>.mono_of_mem_nhdsWithin ?_
      · refine eventually_nhdsWithin_of_eventually_nhds ?_
        filter_upwards [(continuous_snd.fst.tendsto x).eventually h] with y hy
        simp [hy.2]
      · exact congrArg (fun r => f (x.1, r, squeeze 1 x.2.2)) h.self_of_nhds.2
      · refine inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds ?_)
        exact (continuous_snd.fst.tendsto x).eventually (h.mono fun r hr => hr.1)
    · have hat : (x.1, x.2.1 - z, squeeze 1 x.2.2) ∈
          Icc (0 : ℝ) 1 ×ˢ (Icc (-δ) δ ×ˢ Icc (-1 : ℝ) 1) :=
        ⟨hx.1, by rw [hz, sub_self]; constructor <;> linarith, hsq _⟩
      have hev : ∀ᶠ y : ℝ × ℝ × ℝ in 𝓝 x, |y.2.1 - z| < η ∧
          (Int.fract y.2.1 = y.2.1 - z ∧ y.2.1 - z < η ∨
            Int.fract y.2.1 = y.2.1 - z + 1 ∧ -η < y.2.1 - z) :=
        (continuous_snd.fst.tendsto x).eventually h
      have heq : ∀ y : ℝ × ℝ × ℝ, y.1 ∈ Icc (0 : ℝ) 1 → (|y.2.1 - z| < η ∧
          (Int.fract y.2.1 = y.2.1 - z ∧ y.2.1 - z < η ∨
            Int.fract y.2.1 = y.2.1 - z + 1 ∧ -η < y.2.1 - z)) →
          f (y.1, Int.fract y.2.1, squeeze 1 y.2.2) = Z (y.1, y.2.1 - z, squeeze 1 y.2.2) := by
        rintro y hy ⟨-, ⟨he, hlt⟩ | ⟨he, hlt⟩⟩
        · rw [← he]
          exact h0 y.1 hy (Int.fract y.2.1, squeeze 1 y.2.2) ⟨hfr _, hsq _⟩
            (show Int.fract y.2.1 ≤ η by rw [he]; exact hlt.le)
        · rw [h1 y.1 hy (Int.fract y.2.1, squeeze 1 y.2.2) ⟨hfr _, hsq _⟩
            (show 1 - η ≤ Int.fract y.2.1 by rw [he]; linarith)]
          show Z (y.1, Int.fract y.2.1 - 1, _) = _
          rw [he, add_sub_cancel_right]
      refine (ContMDiffWithinAt.comp x
        (f := fun y : ℝ × ℝ × ℝ => (y.1, y.2.1 - (z : ℝ), squeeze 1 y.2.2))
        (s := (Icc (0 : ℝ) 1 ×ˢ univ) ∩ {y | |y.2.1 - (z : ℝ)| < η}) (hZ _ hat)
        ((hmap z).contMDiff x).contMDiffWithinAt
        fun y hy => ⟨hy.1.1, abs_le.1 (le_trans (le_of_lt hy.2) hηδ), hsq _⟩).congr_of_eventuallyEq
          ?_ ?_ |>.mono_of_mem_nhdsWithin ?_
      · filter_upwards [eventually_nhdsWithin_of_eventually_nhds hev, self_mem_nhdsWithin] with y hy hy'
          using heq y hy'.1.1 hy
      · exact heq x hx.1 hev.self_of_nhds
      · exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hev.mono fun y hy => hy.1))
  · rcases hs.2.lt_or_eq with h | rfl
    · show f (u, Int.fract s, _) = _
      rw [Int.fract_eq_self.2 ⟨hs.1, h⟩]
    · show f (u, Int.fract (1 : ℝ), _) = _
      rw [Int.fract_one, h1 u hu (1, squeeze 1 t) ⟨hs, hsq t⟩ (by show 1 - η ≤ (1 : ℝ); linarith),
        h0 u hu (0, squeeze 1 t) ⟨⟨le_rfl, zero_le_one⟩, hsq t⟩ hη.le]
      simp

end FurtherTheory.ColouredRelUnique
