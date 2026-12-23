/-
The cores of a handle slide outside the box.
-/
import Canon.Lemmas.FurtherNotions.KirbyPair.Picture
import Canon.Lemmas.FurtherNotions.KirbySlide.BoxFrames
import Canon.Lemmas.FurtherNotions.KirbySlide.SlideParts
import Canon.Lemmas.FurtherNotions.KirbySlide.StraightSlide

/-!
# The cores of a handle slide outside the box

After a handle slide the strand that has slid consists of the strand before the slide and of a
parallel of the circle over which it slides, except in a box.

## Main definitions

* `FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide.parallel`: the parallels of the circle.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide.beside`: the other bands.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide.boxPoints`: the box.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide.isFrame_iff`: the cores before the
  slide.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide.exists_isFrame_of_slid`,
  `FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide.exists_isFrame_slid`: outside the box
  the cores after the slide are the cores before the slide and a parallel.
-/

open Set Filter Skein
open FurtherNotions.KirbySlide
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- A band which is part of a band of another family has frames of this family. -/
theorem Region.isFrame_of_eq {R : Region} {f : Space → Space} {n : ℕ} {g : Fin n → ℝ × ℝ → R.Front}
    {G : ℝ × ℝ → R.Front} {s a b : ℝ} {k : ℝ × ℝ → Space} (i : Fin n) (ha : a ≠ 0)
    (hk : ContDiffAt ℝ ∞ k (s, 0)) (hf : ∀ᶠ q in 𝓝 (s, 0), f (k q) ∈ R.trace {G q})
    (h : ∀ᶠ q in 𝓝 (s, 0), G q = g i (a * q.1 + b, q.2)) :
    R.IsFrame f g (k (s, 0)) (a⁻¹ • fderiv ℝ k (s, 0) (1, 0)) (fderiv ℝ k (s, 0) (0, 1)) := by
  let A : ℝ × ℝ → ℝ × ℝ := fun q => (a⁻¹ * (q.1 - b), q.2)
  have hA0 : A (a * s + b, 0) = (s, 0) := by simp [A, ha]
  have hA : HasFDerivAt A ((a⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ)) (a * s + b, 0) :=
    ((hasFDerivAt_fst.sub_const b).const_mul a⁻¹).prodMk hasFDerivAt_snd
  rw [← hA0] at hk hf h
  have hd := ((hk.differentiableAt (by simp)).hasFDerivAt.comp _ hA).fderiv
  refine ⟨i, a * s + b, k ∘ A, hk.comp _ (by fun_prop), ?_, ?_, ?_, ?_⟩
  · filter_upwards [hA.continuousAt.eventually hf, hA.continuousAt.eventually h] with q h1 h2
    rwa [h2, show (a * (A q).1 + b, (A q).2) = q by simp [A, ha]] at h1
  · rw [Function.comp_apply, hA0]
  · rw [hd, ContinuousLinearMap.comp_apply, hA0, ← map_smul]
    simp
  · rw [hd, ContinuousLinearMap.comp_apply, hA0]
    simp

namespace OneHandlebody.StraightSlide

variable {s t : ℕ} {V : OneHandlebody s t} (S : V.StraightSlide)

/-- The band over a curve in the piece of a handle slide. -/
def bandOver (c : ℝ → ℂ) (_ : Fin 1) (q : ℝ × ℝ) : V.region.Front :=
  S.piece (c q.1, q.2)

/-- The parallel at the place `x` of the tube of a handle slide, run through in the direction of
the core for `σ = 1` and against it for `σ = -1`. -/
def parallel (x σ : ℝ) : Fin 1 → ℝ × ℝ → V.region.Front :=
  S.bandOver fun s => slideTube (σ * s, x)

/-- The bands beside the tube: the other components and the one that slides. -/
def beside : Fin (S.count + 1) → ℝ × ℝ → V.region.Front :=
  Fin.append S.bands fun _ => uprightBand S.piece slideStrand

/-- The points of the front boundary in the box of a handle slide. -/
def boxPoints : Set V.region.Front :=
  (fun q => S.piece (slidePlane q, q.1 - 1 / 2)) '' Icc 0 1

variable {S} {f : Space → Space} {p τ ν : Space}

/-- The frames of upright bands are those of the bands over their curves. -/
theorem isFrame_upright_iff {n : ℕ} {c : Fin n → ℝ → ℂ} :
    V.region.IsFrame f (fun i => uprightBand S.piece (c i)) p τ ν ↔
      ∃ i, V.region.IsFrame f (S.bandOver (c i)) p τ ν := by
  have h1 : ∀ x : ℝ, ∀ᶠ q : ℝ × ℝ in 𝓝 (x, 0), |q.2| < 1 := fun x =>
    (continuous_snd.abs.tendsto (x, (0 : ℝ))).eventually (isOpen_Iio.mem_nhds (by simp))
  have h2 : ∀ i x, ∀ᶠ q in 𝓝 (x, (0 : ℝ)), uprightBand S.piece (c i) q = S.bandOver (c i) 0 q :=
    fun i x => (h1 x).mono fun q hq => by
      rw [uprightBand, widthClamp_of_abs_le one_pos (by linarith), bandOver]
  constructor
  · rintro ⟨i, x, k, hk, hf, h⟩
    exact ⟨i, 0, x, k, hk, (hf.and (h2 i x)).mono fun q hq => by rw [← hq.2]; exact hq.1, h⟩
  · rintro ⟨i, j, x, k, hk, hf, h⟩
    rw [Subsingleton.elim j 0] at hf
    exact ⟨i, x, k, hk, (hf.and (h2 i x)).mono fun q hq => by simpa only [hq.2] using hq.1, h⟩

/-- The points over the box of the slide lie in the box. -/
theorem mem_boxPoints {z : ℂ} (h : z ∈ capBox) : S.piece (z, 0) ∈ S.boxPoints := by
  obtain ⟨h1, h2⟩ := abs_le.1 h.1
  obtain ⟨h3, h4⟩ := abs_le.1 h.2
  refine ⟨(1 / 2, z.re + 1 / 2, 20 / 11 * z.im + 1 / 2), ⟨⟨by norm_num, ?_, ?_⟩,
    ⟨by norm_num, ?_, ?_⟩⟩, ?_⟩
  iterate 4 · simp; linarith
  · simp only [slidePlane, sub_self]
    congr 2
    exact Complex.ext (by simp) (by simp; ring)

/-- The frames of a band over a curve that outside the box is part of other curves. -/
theorem exists_isFrame_bandOver {c : ℝ → ℂ} {C : Set (ℝ → ℂ)} {a : ℝ} (ha : a ≠ 0)
    (hc : ∀ x, c x ∈ capBox ∨ ∃ c' ∈ C, ∃ b, ∀ᶠ y in 𝓝 x, c y = c' (a * y + b))
    (hp : f p ∉ V.region.trace S.boxPoints) (h : V.region.IsFrame f (S.bandOver c) p τ ν) :
    ∃ c' ∈ C, V.region.IsFrame f (S.bandOver c') p (a⁻¹ • τ) ν := by
  obtain ⟨i, x, k, hk, hf, rfl, rfl, rfl⟩ := h
  obtain h1 | ⟨c', hc', b, h1⟩ := hc x
  · obtain ⟨h2, h3⟩ := hf.self_of_nhds
    refine absurd ⟨h2, ?_⟩ hp
    rw [mem_singleton_iff.1 h3]
    exact mem_boxPoints h1
  · refine ⟨c', hc', Region.isFrame_of_eq 0 ha hk hf (b := b) ?_⟩
    filter_upwards [(continuous_fst.tendsto (x, (0 : ℝ))).eventually h1] with q h2
    rw [bandOver, bandOver, h2]

/-- Before the slide the cores are the ones beside the tube and the core of the tube. -/
theorem isFrame_iff : V.region.IsFrame f (Fin.append S.bands fun i =>
      uprightBand S.piece (slideCurves i)) p τ ν ↔
    V.region.IsFrame f S.beside p τ ν ∨ V.region.IsFrame f (S.parallel 0 1) p τ ν := by
  rw [beside, parallel, Region.isFrame_append_iff, Region.isFrame_append_iff, or_assoc,
    isFrame_upright_iff, isFrame_upright_iff (c := fun _ => slideStrand), Fin.exists_fin_two]
  simp [slideCurves]

/-- After the slide the cores are the ones before the slide and, outside the box, a parallel. -/
theorem exists_isFrame_of_slid (hp : f p ∉ V.region.trace S.boxPoints)
    (h : V.region.IsFrame f (Fin.append S.bands fun i =>
      uprightBand S.piece (slidCurves i)) p τ ν) :
    ∃ m > (0 : ℝ), V.region.IsFrame f S.beside p (m • τ) ν ∨
      V.region.IsFrame f (S.parallel 0 1) p (m • τ) ν ∨
      V.region.IsFrame f (S.parallel (1 / 2) (-1)) p (m • τ) ν := by
  rw [Region.isFrame_append_iff, isFrame_upright_iff, Fin.exists_fin_two] at h
  simp only [beside, Region.isFrame_append_iff, isFrame_upright_iff (c := fun _ => slideStrand)]
  obtain h | h | h := h
  · exact ⟨1, one_pos, .inl (.inl (by rwa [one_smul]))⟩
  · have h1 : ∀ x, slideLoop x ∈ capBox ∨
        ∃ c ∈ ({slideStrand, fun s => slideTube (-1 * s, 1 / 2)} : Set (ℝ → ℂ)), ∃ b,
          ∀ᶠ y in 𝓝 x, slideLoop y = c (7 / 4 * y + b) := fun x => by
      obtain h2 | ⟨b, h2⟩ | ⟨b, h2⟩ := slideLoop_cases x
      · exact .inl h2
      · exact .inr ⟨_, .inr rfl, b, by simpa using h2⟩
      · exact .inr ⟨_, .inl rfl, b, h2⟩
    obtain ⟨c, rfl | rfl, h2⟩ := exists_isFrame_bandOver (by norm_num) h1 hp h
    · exact ⟨_, by positivity, .inl (.inr ⟨0, h2⟩)⟩
    · exact ⟨_, by positivity, .inr (.inr h2)⟩
  · refine ⟨1, one_pos, .inr (.inl ?_)⟩
    rw [one_smul]
    simpa [parallel, slidCurves] using h

/-- Outside the box the cores before the slide and a parallel are cores after the slide. -/
theorem exists_isFrame_slid (hp : f p ∉ V.region.trace S.boxPoints)
    (h : V.region.IsFrame f S.beside p τ ν ∨ V.region.IsFrame f (S.parallel 0 1) p τ ν ∨
      V.region.IsFrame f (S.parallel (1 / 2) (-1)) p τ ν) :
    ∃ m > (0 : ℝ), V.region.IsFrame f (Fin.append S.bands fun i =>
      uprightBand S.piece (slidCurves i)) p (m • τ) ν := by
  simp only [beside, Region.isFrame_append_iff, isFrame_upright_iff (c := fun _ => slideStrand)]
    at h
  simp only [Region.isFrame_append_iff, isFrame_upright_iff, Fin.exists_fin_two]
  have key : ∀ {c : ℝ → ℂ}, V.region.IsFrame f (S.bandOver c) p τ ν →
      (∀ x, c x ∈ capBox ∨ ∃ b, ∀ᶠ y in 𝓝 x, c y = slideLoop (4 / 7 * y + b)) →
      ∃ m > (0 : ℝ), V.region.IsFrame f (S.bandOver slideLoop) p (m • τ) ν := fun h1 h2 => by
    obtain ⟨c, rfl, h3⟩ := exists_isFrame_bandOver (a := 4 / 7) (C := {slideLoop}) (by norm_num)
      (fun x => (h2 x).imp_right fun h3 => ⟨_, rfl, h3⟩) hp h1
    exact ⟨_, by positivity, h3⟩
  obtain (h | ⟨-, h⟩) | h | h := h
  · exact ⟨1, one_pos, .inl (by rwa [one_smul])⟩
  · obtain ⟨m, hm, h1⟩ := key h slideStrand_cases
    exact ⟨m, hm, .inr (.inl h1)⟩
  · refine ⟨1, one_pos, .inr (.inr ?_)⟩
    rw [one_smul]
    simpa [parallel, slidCurves] using h
  · obtain ⟨m, hm, h1⟩ := key h fun x => by simpa using parallel_cases x
    exact ⟨m, hm, .inr (.inl h1)⟩

end OneHandlebody.StraightSlide

end FurtherNotions.RelativeHandlebody

end
