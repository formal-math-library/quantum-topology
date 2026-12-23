/-
Gauge transformations on the halves of a long neck which fit together.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.GluedJets
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.Gauge
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.NeckGauge

/-!
# Glued gauge transformations

Gauge transformations on the halves of a manifold with a long neck which agree in the middle of the
neck are one gauge transformation of the manifold.  It carries a glued pair to the pair which is
glued from the transforms.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.exists_gauge`: the gauge transformation of the manifold.
* `FurtherProofs.MonopoleKnot.exists_gauge_glue`: glued pairs.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold

noncomputable section

namespace FurtherProofs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L]
  [ChartedSpace H' L] [IsManifold I' ∞ L] {E'' : Type} [NormedAddCommGroup E'']
  [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
  {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R] [IsManifold I'' ∞ R] {s : L → ℝ}
  {s' : R → ℝ} {r : ℝ} {f : L → ℂ} {g : R → ℂ}

namespace InstantonKnot.LongNeck

variable {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' L n} {T'' : MetricFrame I'' R n}
  (X : LongNeck T' s T'' s' T r)

/-- Functions which agree in the middle of the neck are glued to a function with their values. -/
private theorem glue_left_eq (h : ∀ x, r / 2 ≤ s x → s x ≤ 3 / 2 * r →
    f x = g (X.right.symm (X.left x))) {x : L} (hx : s x ≤ 3 / 2 * r) :
    X.glue f g (X.left x) = f x := by
  have h1 : s x < 2 * r := by linarith [X.pos]
  have h2 := X.left_symm_left h1
  rcases le_total (r / 2) (s x) with h3 | h3
  · have h4 := X.glue_sub f g (X.left x)
    rwa [h2, ← h x h3 hx, sub_self, smul_zero, sub_eq_zero] at h4
  · rw [X.glue_eq f g (by rw [X.isNeckHalf_left.apply_eq x h1]; linarith), h2]

/-- The agreement seen from the right half. -/
private theorem agree_swap (h : ∀ x, r / 2 ≤ s x → s x ≤ 3 / 2 * r →
    f x = g (X.right.symm (X.left x))) (x : R) (hx : r / 2 ≤ s' x) (hx' : s' x ≤ 3 / 2 * r) :
    g x = f (X.left.symm (X.right x)) := by
  have h0 := X.pos
  have h1 : s (X.left.symm (X.right x)) = 2 * r - s' x :=
    X.swap.time_right_symm_left (by linarith) (by linarith)
  have h2 : X.left (X.left.symm (X.right x)) = X.right x := X.left.right_inv (by
    rw [X.isNeckHalf_left.target_eq]
    have h3 : -X.time (X.right x) = s' x - r := X.isNeckHalf_right.apply_eq x (by linarith)
    show X.time (X.right x) < r
    linarith)
  rw [h _ (by linarith) (by linarith), h2]
  exact congrArg g (X.swap.left_symm_left (by linarith)).symm

/-- Points before the end of the neck are points of the left half. -/
theorem left_symm_eq {y : M} (hy : X.time y < r) :
    X.left (X.left.symm y) = y ∧ s (X.left.symm y) = X.time y + r := by
  have h1 : y ∈ X.left.target := X.isNeckHalf_left.target_eq ▸ hy
  have h2 := X.left.map_target h1
  rw [X.isNeckHalf_left.source_eq] at h2
  have h3 := X.isNeckHalf_left.apply_eq _ h2
  rw [X.left.right_inv h1] at h3
  exact ⟨X.left.right_inv h1, by linarith⟩

/-- **Gauge transformations of the halves** which agree in the middle of the neck are one gauge
transformation of the manifold. -/
theorem exists_gauge (hf : ContMDiff I' 𝓘(ℝ, ℂ) ∞ f ∧ ∀ x, ‖f x‖ = 1)
    (hg : ContMDiff I'' 𝓘(ℝ, ℂ) ∞ g ∧ ∀ x, ‖g x‖ = 1)
    (h : ∀ x, r / 2 ≤ s x → s x ≤ 3 / 2 * r → f x = g (X.right.symm (X.left x))) :
    ∃ G : M → ℂ, (ContMDiff I 𝓘(ℝ, ℂ) ∞ G ∧ ∀ y, ‖G y‖ = 1) ∧
      (∀ x, s x ≤ 3 / 2 * r → G (X.left x) = f x) ∧
      ∀ x, s' x ≤ 3 / 2 * r → G (X.right x) = g x := by
  have h2 := X.isNeckHalf_left.toIsIdentification.trivial (V := ℂ)
  have h3 := X.isNeckHalf_right.toIsIdentification.trivial (V := ℂ)
  have h4 (x : L) (hx : s x ≤ 3 / 2 * r) : X.glue f g (X.left x) = f x := X.glue_left_eq h hx
  have h5 (x : R) (hx : s' x ≤ 3 / 2 * r) : X.glue f g (X.right x) = g x := by
    rw [← X.swap_glue]
    exact X.swap.glue_left_eq (X.agree_swap h) hx
  refine ⟨X.glue f g, ⟨MetricBundle.isSmooth_trivial.1 (X.isSmooth_glue h2 h3
    (MetricBundle.isSmooth_trivial.2 hf.1) (MetricBundle.isSmooth_trivial.2 hg.1)), fun y => ?_⟩,
      h4, h5⟩
  have hr := X.pos
  rcases le_total (X.time y) 0 with hy | hy
  · obtain ⟨h6, h7⟩ := X.left_symm_eq (hy.trans_lt hr)
    rw [← h6, h4 _ (by linarith), hf.2]
  · obtain ⟨h6, h7⟩ := X.swap.left_symm_eq (y := y) ((neg_nonpos.2 hy).trans_lt hr)
    rw [swap_time] at h7
    change X.right (X.right.symm y) = y at h6
    change s' (X.right.symm y) = _ at h7
    rw [← h6, h5 _ (by linarith), hg.2]

end InstantonKnot.LongNeck

namespace MonopoleKnot

open InstantonKnot

variable {T : MetricFrame I M 4} {T' : MetricFrame I' L 4} {T'' : MetricFrame I'' R 4}
  (X : LongNeck T' s T'' s' T r)

/-- A gauge transformation acts on mean values. -/
private theorem gauge_mean (G : M → ℂ) (y : M) {p q : ℝ} (h : p + q = 1) (a b : PairSpace) :
    gauge T G (fun _ => p • a + q • b) y =
      p • gauge T G (fun _ => a) y + q • gauge T G (fun _ => b) y := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · show p • a.fst + q • b.fst - gaugeForm T G y =
      p • (a.fst - gaugeForm T G y) + q • (b.fst - gaugeForm T G y)
    obtain rfl := eq_sub_of_add_eq h
    module
  · show phase (G y) (p • a.snd + q • b.snd) = p • phase (G y) a.snd + q • phase (G y) b.snd
    rw [map_add, map_smul, map_smul]

/-- The transform on the left half. -/
private theorem gauge_left {G : M → ℂ} (hG : ContMDiff I 𝓘(ℝ, ℂ) ∞ G)
    (h : ∀ x, s x ≤ 3 / 2 * r → G (X.left x) = f x) (u : L → PairSpace) {y : M}
    (hy : X.time y < r / 2) :
    gauge T' f u (X.left.symm y) = gauge T G (fun _ => u (X.left.symm y)) y := by
  obtain ⟨h1, h2⟩ := X.left_symm_eq (y := y) (by linarith [X.pos])
  set x := X.left.symm y
  have hx : x ∈ X.left.source := by
    rw [X.isNeckHalf_left.source_eq]
    show s x < 2 * r
    linarith [X.pos]
  have h3 : G ∘ X.left =ᶠ[𝓝 x] f := by
    filter_upwards [(isOpen_lt X.isNeckTime_left.contMDiff.continuous continuous_const).mem_nhds
      (show s x < 3 / 2 * r by linarith)] with z hz using h z (le_of_lt hz)
  have h4 := gauge_comp X.isNeckHalf_left.toIsIdentification hx (hG.mdifferentiableAt (by simp))
    fun _ => u x
  rw [h1] at h4
  rw [← h4, ← gauge_congr h3]
  simp only [gauge, Function.comp_apply]

/-- **Glued pairs.**  Gauge transformations of the halves which agree in the middle of the neck are
one gauge transformation of the manifold.  It carries glued pairs to glued pairs. -/
theorem exists_gauge_glue (hf : ContMDiff I' 𝓘(ℝ, ℂ) ∞ f ∧ ∀ x, ‖f x‖ = 1)
    (hg : ContMDiff I'' 𝓘(ℝ, ℂ) ∞ g ∧ ∀ x, ‖g x‖ = 1)
    (h : ∀ x, r / 2 ≤ s x → s x ≤ 3 / 2 * r → f x = g (X.right.symm (X.left x))) :
    ∃ G : M → ℂ, (ContMDiff I 𝓘(ℝ, ℂ) ∞ G ∧ ∀ y, ‖G y‖ = 1) ∧
      (∀ x, s x ≤ 3 / 2 * r → G (X.left x) = f x) ∧
      (∀ x, s' x ≤ 3 / 2 * r → G (X.right x) = g x) ∧
      ∀ u v, gauge T G (X.glue u v) = X.glue (gauge T' f u) (gauge T'' g v) := by
  obtain ⟨G, hG, h1, h2⟩ := X.exists_gauge hf hg h
  refine ⟨G, hG, h1, h2, fun u v => funext fun y => ?_⟩
  have h3 : gauge T G (X.glue u v) y = gauge T G (fun _ => X.weight y • u (X.left.symm y) +
    X.swap.weight y • v (X.right.symm y)) y := rfl
  rw [h3, gauge_mean G y (X.weight_add y)]
  refine congrArg₂ (· + ·) ?_ ?_
  · rcases lt_or_ge (X.time y) (r / 2) with hy | hy
    · rw [gauge_left X hG.1 h1 u hy]
    · rw [X.weight_eq_zero hy, zero_smul, zero_smul]
  · rcases lt_or_ge (X.swap.time y) (r / 2) with hy | hy
    · exact congrArg _ (gauge_left X.swap hG.1 h2 v hy).symm
    · rw [X.swap.weight_eq_zero hy, zero_smul, zero_smul]

end MonopoleKnot

end FurtherProofs
