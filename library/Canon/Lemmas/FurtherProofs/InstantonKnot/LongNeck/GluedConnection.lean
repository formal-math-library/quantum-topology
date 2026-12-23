/-
Glued connections on long necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ImaginaryForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.GluedJets
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Symbol

/-!
# Glued connections

Let two connections over the halves of a manifold with a long neck have the same limit on the neck.
Then the glued connection is close to each of them on its half, and it tends to them as the neck
grows.

## Main definitions

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsAsymptotic s a₀ a`: the connection `a` tends to
  `a₀` on the end with the time `s`.
* `FurtherProofs.InstantonKnot.LongNeck.IsNear X A a δ ε`: on the left half the connection `A` is
  close to `a`.

## Main result

* `FurtherProofs.InstantonKnot.LongNeck.exists_isNear_glue`: the glued connection.
-/

open scoped Manifold ContDiff Topology ENNReal Quaternion
open MeasureTheory Set Filter Manifold
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] [MeasurableSpace L] [BorelSpace L] {T' : MetricFrame I' L 4} {s : L → ℝ}
  {F' : QuaternionBundle T'} {a₀ a : L → FormSpace}

/-- On the end with the time `s` the connection `a` tends to `a₀`. -/
structure QuaternionBundle.IsAsymptotic (F' : QuaternionBundle T') (s : L → ℝ)
    (a₀ a : L → FormSpace) : Prop where
  exists_isJet : ∃ (J : F'.imaginaryForms.jets) (u : L → ImaginaryForm 4) (c : ℝ),
    F'.imaginaryForms.IsJet J.1 u ∧ ∀ x, c ≤ s x → a x = a₀ x + toForm (u x)
  exists_norm_le {ε : ℝ} : 0 < ε → ∃ c, ∀ x, c ≤ s x → ‖a x - a₀ x‖ ≤ ε

namespace LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] {T'' : MetricFrame I'' R 4} {s' : R → ℝ}

/-- On the left half the connection `A` is the sum of `a` and of a form on the neck, which is at
most `ε` and has the pair `δ`. -/
def IsNear {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {T : MetricFrame I M 4} {r : ℝ} (X : LongNeck T' s T'' s' T r) (A : M → FormSpace)
    (a : L → FormSpace) (δ : F'.imaginaryForms.jets) (ε : ℝ) : Prop :=
  ∃ d, F'.imaginaryForms.IsJet δ.1 d ∧ (∀ x, s x < r / 2 → d x = 0) ∧ (∀ x, ‖d x‖ ≤ ε) ∧
    ∀ x, s x < 7 / 4 * r → A (X.left x) = a x + toForm (d x)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I' L]
  [SigmaCompactSpace L] [T2Space L]
  [FiniteDimensional ℝ E''] [MeasurableSpace E''] [BorelSpace E''] [MeasurableSpace R]
  [BorelSpace R] [BoundarylessManifold I'' R] [SigmaCompactSpace R] [T2Space R]
  {F'' : QuaternionBundle T''} {b₀ b : R → FormSpace}
  {ι : Type*} {l : Filter ι} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] [∀ i, BoundarylessManifold I (M i)] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, T2Space (M i)] {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)}
  {r : ι → ℝ}

/-- **Glued connections tend to their parts** as the necks grow. -/
theorem exists_isNear_glue (X : ∀ i, LongNeck T' s T'' s' (T i) (r i)) (hr : Tendsto r l atTop)
    (hF' : ∀ i, F'.toMetricBundle.IsIdentification (F i).toMetricBundle (X i).left)
    (hF'' : ∀ i, F''.toMetricBundle.IsIdentification (F i).toMetricBundle (X i).right)
    (ha : F'.IsAsymptotic s a₀ a) (hb : F''.IsAsymptotic s' b₀ b)
    (hab : ∀ i x, r i / 4 ≤ s x → s x ≤ 7 / 4 * r i →
      b₀ ((X i).right.symm ((X i).left x)) = a₀ x) :
    ∃ δ : ι → F'.imaginaryForms.jets, Tendsto δ l (𝓝 0) ∧
      ∀ ε > 0, ∀ᶠ i in l, (X i).IsNear ((X i).glue a b) a (δ i) ε := by
  obtain ⟨J, u, c, hJ, hu⟩ := ha.exists_isJet
  obtain ⟨K, v, c', hK, hv⟩ := hb.exists_isJet
  have hF₁ i : F'.imaginaryForms.IsIdentification (F i).imaginaryForms (X i).left :=
    (hF' i).forms.restrict _ _
  have hF₂ i : F''.imaginaryForms.IsIdentification (F i).imaginaryForms (X i).right :=
    (hF'' i).forms.restrict _ _
  refine ⟨fun i => (X i).defect (hF₁ i) (hF₂ i) (J, K), tendsto_defect X hr hF₁ hF₂ (J, K),
    fun ε hε => ?_⟩
  obtain ⟨d, hd⟩ := ha.exists_norm_le (half_pos hε)
  obtain ⟨d', hd'⟩ := hb.exists_norm_le (half_pos hε)
  filter_upwards [(hr.atTop_div_const (r := 8) (by norm_num)).eventually_ge_atTop
    (max (max c c') (max d d'))] with i hi
  have hri := (X i).pos
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ : (c ≤ r i / 8 ∧ c' ≤ r i / 8) ∧ d ≤ r i / 8 ∧ d' ≤ r i / 8 := by
    simpa only [max_le_iff] using hi
  refine ⟨(X i).sectionDefect u v, (X i).isJet_defect (hF₁ i) (hF₂ i) hJ hK,
    fun x => (X i).sectionDefect_eq_zero, fun x => ?_, fun x hx => ?_⟩
  · refine ((X i).norm_sectionDefect_le (ε := ε / 2) (fun x hx => ?_) (fun x hx => ?_)
      (half_pos hε).le x).trans (by linarith)
    · have h5 := hd x (by linarith)
      rwa [hu x (by linarith), add_sub_cancel_left, toForm.norm_map] at h5
    · have h5 := hd' x (by linarith)
      rwa [hv x (by linarith), add_sub_cancel_left, toForm.norm_map] at h5
  · have h5 := (X i).glue_sub a b ((X i).left x)
    rw [(X i).left_symm_left (by linarith)] at h5
    rw [← sub_eq_iff_eq_add', h5, (X i).sectionDefect_eq hx, map_smul]
    rcases lt_or_ge (r i / 2) (s x) with h6 | h6
    · have h7 := (X i).time_right_symm_left (by linarith) (by linarith : s x < 2 * r i)
      rw [hv _ (by linarith), hu x (by linarith), hab i x (by linarith) hx.le, map_sub,
        add_sub_add_left_eq_sub]
    · have h7 : (X i).time ((X i).left x) = s x - r i :=
        (X i).isNeckHalf_left.apply_eq x (by linarith)
      rw [(X i).swap.weight_eq_zero, zero_smul, zero_smul]
      show r i / 2 ≤ -(X i).time ((X i).left x)
      linarith

end LongNeck

end FurtherProofs.InstantonKnot
