/-
Trajectories on half lines which stay near a pair.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.HalfLine
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.Morse
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.Regular
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.FunctionalLimit

/-!
# Trajectories on half lines

For regular data on a slice a trajectory on a half line along which the functional is bounded tends
to a zero of the gradient.  The half line may be run backwards: then the times are multiplied by the
sign `-1`.

## Main results

* `FurtherProofs.MonopoleKnot.TendsToField.eq`: limits of pairs are unique.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsRegular.exists_tendsToField`: the limit exists.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsRegular.isStationary_of_tendsToField`: limits of
  trajectories are zeros of the gradient.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsRegular.exists_tendsto_limits`: trajectories which stay
  near a pair.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

section Limits

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} {l : Filter ℝ} {z : ℝ → MonopoleFloer.Field Y}
  {x y : MonopoleFloer.Field Y} (h : TendsToField e l z x)
include h

/-- **Limits of pairs are unique.** -/
theorem TendsToField.eq [l.NeBot] (h' : TendsToField e l z y) : x = y :=
  Prod.ext
    (funext fun p => tendsto_nhds_unique (tendsto_of_tendsSmoothly h.1 p)
      (tendsto_of_tendsSmoothly h'.1 p))
    (funext fun p => tendsto_nhds_unique (tendsto_of_tendsSmoothly h.2 p)
      (tendsto_of_tendsSmoothly h'.2 p))

/-- Paths with other times have the same limit. -/
theorem TendsToField.comp {l' : Filter ℝ} {f : ℝ → ℝ} (hf : Tendsto f l' l) :
    TendsToField e l' (fun t => z (f t)) x :=
  ⟨fun w ε hε => hf.eventually (h.1 w ε hε), fun w ε hε => hf.eventually (h.2 w ε hε)⟩

end Limits

namespace SliceDatum.IsRegular

variable {D : SliceDatum} (hD : D.IsRegular)
include hD

variable {σ T : ℝ} (hσ : σ * σ = 1) {z : ℝ → MonopoleFloer.Field D.Slice}
  (hz : IsFlowOn D.isLocalFrameOn D.field (fun _ => D.perturbation) {t | T ≤ σ * t}
    fun t => z (σ * t))
include hσ hz

/-- **A trajectory along which the functional is bounded** tends to a zero of the gradient. -/
theorem exists_tendsToField {B : ℝ} (hB : ∀ t ≥ T, |D.functional (z t)| ≤ B) :
    ∃ x, IsStationary D.isLocalFrameOn D.field D.perturbation x ∧
      TendsToField D.frame atTop z x := by
  have h1 (a b : ℝ) (hab : a ≤ b) (ha : T ≤ σ * a) (hb : T ≤ σ * b) :
      IsFlowIn D.isLocalFrameOn D.field D.perturbation univ (Icc a b) (fun t => z (σ * t)) ∧
        ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 (fun t => z (σ * t)) t) ^ 2 ≤ 8 * B := by
    have h2 : IsFlowOn D.isLocalFrameOn D.field (fun _ => D.perturbation) (Icc a b)
        fun t => z (σ * t) := ⟨hz.1, fun t ht => hz.2 t (by
      rcases mul_self_eq_one_iff.1 hσ with rfl | rfl <;> simp only [mem_ofPred_eq] <;>
        linarith [ht.1, ht.2])⟩
    refine ⟨h2.isFlowIn, (integral_fieldNorm_sq_le hab h2).trans ?_⟩
    linarith [(abs_le.1 (hB _ ha)).2, (abs_le.1 (hB _ hb)).1]
  rcases mul_self_eq_one_iff.1 hσ with rfl | rfl
  · obtain ⟨_, -, h2⟩ := hD.isMorse.exists_tendsToField_atTop D.contMDiff_field D.field_ne_zero
      D.isTame
    obtain ⟨x, hx, hzx, -⟩ := h2 _ T (8 * B) fun b hb => h1 T b hb (by simp) (by simpa using hb)
    exact ⟨x, hx, by simpa using hzx⟩
  · obtain ⟨_, -, h2⟩ := hD.isMorse.exists_tendsToField_atBot D.contMDiff_field D.field_ne_zero
      D.isTame
    obtain ⟨x, hx, hzx, -⟩ := h2 _ (-T) (8 * B) fun a ha => h1 a (-T) ha (by linarith) (by simp)
    exact ⟨x, hx, by simpa using hzx.comp tendsto_neg_atTop_atBot⟩

/-- **Limits of trajectories are zeros of the gradient.** -/
theorem isStationary_of_tendsToField {x : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x)
    (h : TendsToField D.frame atTop z x) :
    IsStationary D.isLocalFrameOn D.field D.perturbation x := by
  have hs (t : ℝ) : IsSmoothField (z t) := by
    have h1 := isSmoothField_slice hz.1 (σ * t)
    rwa [← mul_assoc, hσ, one_mul] at h1
  obtain ⟨T', hT'⟩ := eventually_atTop.1 ((D.tendsto_functional hs hx
    ((tendsToField_iff D.isLocalFrameOn hs hx).1 h)).abs.eventually_le_const (lt_add_one _))
  obtain ⟨y, hy, hzy⟩ := hD.exists_tendsToField hσ (T := max T T')
    ⟨hz.1, fun t ht => hz.2 t (show T ≤ σ * t from (le_max_left _ _).trans ht)⟩
    fun t ht => hT' t ((le_max_right _ _).trans ht)
  exact h.eq hzy ▸ hy

omit hz in
/-- **Trajectories which stay near a pair** tend to zeros of the gradient near it. -/
theorem exists_tendsto_limits {z : ℕ → ℝ → MonopoleFloer.Field D.Slice} {T : ℕ → ℝ}
    (hz : ∀ n, IsFlowOn D.isLocalFrameOn D.field (fun _ => D.perturbation) {t | T n ≤ σ * t}
      fun t => z n (σ * t)) {x : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x)
    (h : ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∃ R ≥ 0, ∀ᶠ n in atTop, ∀ t ≥ T n + R,
      fieldNorm D.frame k (z n t - x) ≤ ε) :
    ∃ y : ℕ → MonopoleFloer.Field D.Slice,
      (∀ n, IsStationary D.isLocalFrameOn D.field D.perturbation (y n)) ∧
      (∀ᶠ n in atTop, TendsToField D.frame atTop (z n) (y n)) ∧
      ∀ k, Tendsto (fun n => fieldNorm D.frame k (y n - x)) atTop (𝓝 0) := by
  have hs (n : ℕ) (t : ℝ) : IsSmoothField (z n t) := by
    have h1 := isSmoothField_slice (hz n).1 (σ * t)
    rwa [← mul_assoc, hσ, one_mul] at h1
  have h1 : ∀ᶠ n in atTop, ∃ y, IsStationary D.isLocalFrameOn D.field D.perturbation y ∧
      TendsToField D.frame atTop (z n) y := by
    obtain ⟨δ, hδ, h1⟩ := exists_abs_functional_sub_le_of_near hx one_pos
    obtain ⟨R, hR, h2⟩ := h 3 δ hδ
    filter_upwards [h2] with n hn
    refine hD.exists_tendsToField hσ (T := T n + R) (B := |D.functional x| + 1)
      ⟨(hz n).1, fun t ht => (hz n).2 t
        (show T n ≤ σ * t from (le_add_of_nonneg_right hR).trans ht)⟩ fun t ht => ?_
    linarith [h1 _ (hs n t) (hn t ht), abs_sub_abs_le_abs_sub (D.functional (z n t))
      (D.functional x)]
  have h2 (n : ℕ) : ∃ y, IsStationary D.isLocalFrameOn D.field D.perturbation y ∧
      ((∃ y, IsStationary D.isLocalFrameOn D.field D.perturbation y ∧
        TendsToField D.frame atTop (z n) y) → TendsToField D.frame atTop (z n) y) := by
    by_cases h2 : ∃ y, IsStationary D.isLocalFrameOn D.field D.perturbation y ∧
      TendsToField D.frame atTop (z n) y
    · exact h2.imp fun y hy => ⟨hy.1, fun _ => hy.2⟩
    · obtain ⟨_, y, hy⟩ := h1.exists
      exact ⟨y, hy.1, fun h => (h2 h).elim⟩
  choose y hm hy using h2
  replace hy := h1.mono hy
  refine ⟨y, hm, hy, fun k => tendsto_fieldNorm_zero fun ε hε => ?_⟩
  obtain ⟨R, -, h2⟩ := h k (ε / 2) (half_pos hε)
  filter_upwards [hy, h2] with n hn h3
  obtain ⟨t, ht, ht'⟩ := (((((tendsToField_iff D.isLocalFrameOn (hs n) (hm n).smooth).1 hn
    k).eventually_le_const (half_pos hε))).and (eventually_ge_atTop (T n + R))).exists
  have h4 := fieldNorm_sub_le D.isLocalFrameOn (hm n).smooth (hs n t) hx k
  rw [fieldNorm_sub_comm D.isLocalFrameOn (hm n).smooth (hs n t)] at h4
  linarith [h3 t ht']

end SliceDatum.IsRegular

end FurtherProofs.MonopoleKnot
