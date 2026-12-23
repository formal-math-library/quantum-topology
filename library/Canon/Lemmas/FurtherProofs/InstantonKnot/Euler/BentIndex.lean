/-
The index of real one-forms on bent cylinders.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Model
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Shift
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.SliceIso
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.DetectForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.ParallelUnit
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.SlopeChange
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleMap

/-!
# The index of real one-forms on bent cylinders

## Main result

* `FurtherProofs.InstantonKnot.SliceIso.intCast_eq_harmonicRank`: the index modulo two.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **The index of real one-forms** on the cylinder with both ends coming in. -/
theorem SliceIso.intCast_eq_harmonicRank {K N : FloerSlice} (e : SliceIso K N)
    (he : e.HasSign false) {i : ℤ} (hi : (e.evaluation he).toBordism.HasFormIndex i) :
    (i : ZMod 2) = K.frame.harmonicRank := by
  let X := (e.evaluation he).toBordism
  let _ := borel X.Space
  have : BorelSpace X.Space := ⟨rfl⟩
  obtain ⟨m⟩ := X.nonempty_model
  have h0 (k) : ∃ t, 0 < (m.endAt (.inl k)).sign * t ∧ ∀ q, DetectsForms (𝓡 3)
      (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun y => (m.endAt (.inl k)).map (t, y)) q := by
    obtain ⟨r, hr⟩ := m.exists_incoming k
    refine ⟨-(|r| + 1), ?_, fun q => ?_⟩
    · show 0 < -1 * (-(|r| + 1))
      linarith [abs_nonneg r]
    have h2 (y) : (m.endAt (.inl k)).map (-(|r| + 1), y) = X.incoming k (-(|r| + 1), y) :=
      hr _ (by show -(|r| + 1) < -r; linarith [le_abs_self r])
    simp only [h2]
    exact detectsForms_level ((e.evaluation he).incoming k).map
      ((e.evaluation he).time.incoming _ (-(|r| + 1))) q
  choose t ht h0 using h0
  have : ConnectedSpace X.Space := inferInstanceAs (ConnectedSpace (ℝ × N.Space))
  have hs (k) : (m.endAt (.inl k)).sign = -1 := rfl
  have h := HasFormIndex.eq_add (hi m) m.ends.isEndSystem (p := .inl (.inr ()))
    (q := .inl (.inl ())) (by simp) (by rintro ((_ | _) | (k | k)) <;> first | exact k.elim | simp)
    (by
      rintro ((_ | _) | (k | k))
      exacts [inferInstanceAs (ConnectedSpace N.Space), inferInstanceAs (ConnectedSpace K.Space),
        k.elim, k.elim])
    ((m.endAt _).detectsOneForms (ht _) (h0 _ 1)) ((m.endAt _).detectsTwoForms (ht _) (h0 _ 2))
  rw [if_pos (hs _), if_neg (by rw [hs]; norm_num), add_zero] at h
  exact h

/-- **Sections of imaginary units** on the product of the line with a slice. -/
theorem LineData.exists_isUnitSection {N : FloerSlice} {ι κ : Type} {A : ι → FloerSlice}
    {B : κ → FloerSlice} (X : LineData N A B) : ∃ s, X.toBordism.bundle.IsUnitSection s := by
  obtain ⟨P, hP⟩ := Official.exists_isLineOf N.marked.orientation N.marked.isTransverseCurve
  obtain ⟨s, hs⟩ := (N.isOfLine hP).exists_isUnitSection
  refine ⟨fun x => X.turn x (s x.2), (MetricBundle.isSmooth_regauge ..).2
    (MetricBundle.isSmooth_iff.2 fun x => ContMDiffAt.comp x (hs.isSmooth.isSmoothAt x.2)
      contMDiffAt_snd), fun x => ?_, fun x => ?_⟩
  · rw [LinearIsometryEquiv.norm_map, hs.norm_eq_one]
  · rw [re_apply_of_map_mul (X.turn_mul x), hs.re_eq_zero]

end FurtherProofs.InstantonKnot
