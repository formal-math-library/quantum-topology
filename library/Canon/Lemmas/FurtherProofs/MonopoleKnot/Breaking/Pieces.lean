/-
The pieces of a broken limit of monopole trajectories fit together.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Breaking
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.FieldLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Trace

/-!
# The pieces of a broken limit

The limits near the times where the energy concentrates converge to the monopoles between them.

## Main results

* `FurtherProofs.MonopoleKnot.TendsToPath.fieldNorm_sub_le`: bounds pass to the limit.
* `FurtherProofs.MonopoleKnot.TendsToBroken.tendsToField`: the ends of the pieces.
-/

open scoped Manifold ContDiff
open Set Filter MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- Times which move apart are eventually far from each other. -/
theorem eventually_add_le {N : ℕ} {τ : Fin N → ℕ → ℝ}
    (h : ∀ i j, i < j → Tendsto (fun n => τ j n - τ i n) atTop atTop) (c : ℝ) :
    ∀ᶠ n in atTop, ∀ i j, i < j → τ i n + c ≤ τ j n := by
  simp only [eventually_all]
  exact fun i j hij => ((h i j hij).eventually_ge_atTop c).mono fun n hn => by linarith

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
include he

/-- The distance to a pair passes to the limit of paths. -/
theorem TendsToPath.fieldNorm_sub_le {J : Set ℝ} {z : ℕ → ℝ → MonopoleFloer.Field Y}
    {w : ℝ → MonopoleFloer.Field Y} (h : TendsToPath e J z w) (hz : ∀ n, IsSmoothFamily (z n))
    (hw : IsSmoothFamily w) {a b t : ℝ} (ha : a ∈ J) (hb : b ∈ J) (hab : a + 1 ≤ b)
    (ht : t ∈ Icc a b) {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) {k : ℕ} {ε : ℝ}
    (hε : ∀ᶠ n in atTop, fieldNorm e k (z n t - x) ≤ ε) : fieldNorm e k (w t - x) ≤ ε := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨n, h1, h2⟩ := (hε.and (h.eventually_fieldNorm_le he hz hw ha hb hab k hη)).exists
  have h3 := isSmoothField_slice (hz n) t
  have h4 := isSmoothField_slice hw t
  have h5 : IsSmoothField (z n t - w t) := ⟨h3.1.sub h4.1, h3.2.sub h4.2⟩
  have h6 := fieldNorm_add_le he k (x := z n t - x) ⟨h3.1.sub hx.1, h3.2.sub hx.2⟩
    (isSmoothField_smul h5 (-1))
  rw [fieldNorm_smul he k h5, neg_one_smul, neg_sub, sub_add_sub_comm, add_comm x,
    add_sub_add_left_eq_sub, abs_neg, abs_one, one_mul] at h6
  exact h6.trans (add_le_add h1 (h2 t ht))

/-- **The pieces of a broken limit** tend to the pairs between them. -/
theorem TendsToBroken.tendsToField {N : ℕ} {I : ℕ → Set ℝ} {τ : Fin N → ℕ → ℝ}
    {z : ℕ → ℝ → MonopoleFloer.Field Y} {w : Fin N → ℝ → MonopoleFloer.Field Y}
    {x : Fin (N + 1) → MonopoleFloer.Field Y} (h : TendsToBroken e I τ z w x)
    (hz : ∀ n, IsSmoothFamily (z n)) (hw : ∀ i, IsSmoothFamily (w i))
    (hx : ∀ i, IsSmoothField (x i)) (i : Fin N) :
    ((∀ s ≥ (0 : ℝ), ∀ᶠ n in atTop, τ i n + s ∈ I n) → TendsToField e atTop (w i) (x i.succ)) ∧
      ((∀ s ≤ (0 : ℝ), ∀ᶠ n in atTop, τ i n + s ∈ I n) →
        TendsToField e atBot (w i) (x i.castSucc)) := by
  have hτ := eventually_add_le h.tendsto_sub
  have hs (n : ℕ) : IsSmoothFamily fun s => z n (τ i n + s) := by
    simpa only [add_comm] using isSmoothFamily_shift (hz n) (τ i n)
  refine ⟨fun hI => tendsToField_of_eventually_le he (isSmoothField_slice (hw i)) (hx _)
    fun k ε hε => ?_, fun hI => tendsToField_of_eventually_le he (isSmoothField_slice (hw i)) (hx _)
    fun k ε hε => ?_⟩ <;> obtain ⟨R, hR⟩ := h.tendsto_between k ε hε
  · filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop R] with s hs0 hsR
    refine (h.tendsToPath i).fieldNorm_sub_le he hs (hw i) (hI s hs0) (hI (s + 1) (by linarith))
      le_rfl ⟨le_rfl, by linarith⟩ (hx _) ?_
    filter_upwards [hR, hI s hs0, hτ (s + |R|)] with n h1 h2 h3
    refine h1 _ _ h2 (fun j hj => ?_) fun j hj => ?_
    · rcases (Fin.castSucc_lt_succ_iff.1 hj).eq_or_lt with rfl | hj
      · linarith
      · linarith [h3 j i hj, le_abs_self R]
    · linarith [h3 i j (Fin.succ_le_castSucc_iff.1 hj), le_abs_self R]
  · filter_upwards [eventually_le_atBot 0, eventually_le_atBot (-R)] with s hs0 hsR
    refine (h.tendsToPath i).fieldNorm_sub_le he hs (hw i) (hI (s - 1) (by linarith)) (hI s hs0)
      (by linarith) ⟨by linarith, le_rfl⟩ (hx _) ?_
    filter_upwards [hR, hI s hs0, hτ (|R| - s)] with n h1 h2 h3
    refine h1 _ _ h2 (fun j hj => ?_) fun j hj => ?_
    · linarith [h3 j i (Fin.castSucc_lt_castSucc_iff.1 hj), le_abs_self R]
    · rcases (Fin.castSucc_le_castSucc_iff.1 hj).eq_or_lt with rfl | hj
      · linarith
      · linarith [h3 i j hj, le_abs_self R]

end FurtherProofs.MonopoleKnot
