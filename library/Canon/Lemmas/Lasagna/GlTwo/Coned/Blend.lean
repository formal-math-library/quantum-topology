/-
Two setups for one frame joined over a line of parameters.
-/
import Canon.Lemmas.Lasagna.GlTwo.Coned.Restrict
import Canon.Lemmas.Lasagna.GlTwo.Reading.Transfer

/-!
# Joining setups

Widths and radii that serve may be lowered, so two setups for a frame and twists are joined by a
setup over the product of the parameters with a line, which is the first below `0` and the second
above `1`.  Its reading restricts to those of the two setups.

## Main definitions and results

* `IsCollarWidth.of_le`, `IsStraightRadius.of_le`: lowering.
* `ConeSetup.blend`: the joining setup, with `ConeSetup.coneMap_blend_of_nonpos`,
  `ConeSetup.coneMap_blend_of_one_le`.
* `ConeSetup.blendReading`: its reading, with `ConeSetup.comap_blendReading_of_nonpos`,
  `ConeSetup.comap_blendReading_of_one_le`.
* `ConeSetup.toReading_comap`: the reading of a pulled back setup.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric

noncomputable section

namespace Lasagna.GlTwo

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {ι : Type} [Finite ι] {L : ι → SphereLink} {T : SphereLink} {D : Lasagna.Diagram L T}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A width below one of two widths that serve serves. -/
theorem IsCollarWidth.of_le {F : BallFrame P D} {w₀ w₁ w : P → ℝ} (h₀ : IsCollarWidth F w₀)
    (h₁ : IsCollarWidth F w₁) (hpos : ∀ p, 0 < w p) (hw : ContDiff ℝ ∞ w)
    (hle : ∀ p, w p ≤ max (w₀ p) (w₁ p)) : IsCollarWidth F w := by
  refine ⟨hpos, hw, fun i p q hq => ?_, fun i j p q q' hij hq hq' => ?_⟩
  · rcases le_max_iff.1 (hle p) with h | h
    exacts [h₀.mem i p q (by linarith), h₁.mem i p q (by linarith)]
  · rcases le_max_iff.1 (hle p) with h | h
    exacts [h₀.apart i j p q q' hij (by linarith) (by linarith),
      h₁.apart i j p q q' hij (by linarith) (by linarith)]

/-- A radius below one of two radii that serve serves. -/
theorem IsStraightRadius.of_le {G : P × E4 → E4} {O : Set (P × E4)} {ρ₀ ρ₁ ρ : P → ℝ}
    (h₀ : IsStraightRadius G O ρ₀) (h₁ : IsStraightRadius G O ρ₁) (hpos : ∀ p, 0 < ρ p)
    (hρ : ContDiff ℝ ∞ ρ) (hle : ∀ p, ρ p ≤ max (ρ₀ p) (ρ₁ p)) : IsStraightRadius G O ρ := by
  refine ⟨hpos, hρ, fun p v hv => ?_, fun p v hv => ?_, fun p => ?_⟩
  · rcases le_max_iff.1 (hle p) with h | h
    exacts [h₀.mem p v (hv.trans h), h₁.mem p v (hv.trans h)]
  · rcases le_max_iff.1 (hle p) with h | h
    exacts [h₀.small p v (hv.trans h), h₁.small p v (hv.trans h)]
  · rcases le_max_iff.1 (hle p) with h | h
    · obtain ⟨m, hm, hA, hn⟩ := h₀.near p
      exact ⟨m, hm, hA, fun v hv => hn v (hv.trans h)⟩
    · obtain ⟨m, hm, hA, hn⟩ := h₁.near p
      exact ⟨m, hm, hA, fun v hv => hn v (hv.trans h)⟩

/-- From the first function below time `0` to the second above time `1`. -/
def blendFun (f₀ f₁ : P → ℝ) (q : P × ℝ) : ℝ :=
  f₀ q.1 + Real.smoothTransition q.2 * (f₁ q.1 - f₀ q.1)

theorem contDiff_blendFun {f₀ f₁ : P → ℝ} (h₀ : ContDiff ℝ ∞ f₀) (h₁ : ContDiff ℝ ∞ f₁) :
    ContDiff ℝ ∞ (blendFun f₀ f₁) :=
  (h₀.comp contDiff_fst).add ((Real.smoothTransition.contDiff.comp contDiff_snd).mul
    ((h₁.comp contDiff_fst).sub (h₀.comp contDiff_fst)))

omit [NormedSpace ℝ P] [NormedAddCommGroup P] in
theorem blendFun_pos {f₀ f₁ : P → ℝ} (h₀ : ∀ p, 0 < f₀ p) (h₁ : ∀ p, 0 < f₁ p) (q : P × ℝ) :
    0 < blendFun f₀ f₁ q := by
  have hs := Real.smoothTransition.nonneg q.2
  have hs' := Real.smoothTransition.le_one q.2
  rcases le_total (f₀ q.1) (f₁ q.1) with h | h
  · nlinarith [h₀ q.1, mul_nonneg hs (sub_nonneg.2 h), show blendFun f₀ f₁ q = f₀ q.1 +
      Real.smoothTransition q.2 * (f₁ q.1 - f₀ q.1) from rfl]
  · nlinarith [h₁ q.1, mul_nonneg (sub_nonneg.2 hs') (sub_nonneg.2 h), show blendFun f₀ f₁ q =
      f₀ q.1 + Real.smoothTransition q.2 * (f₁ q.1 - f₀ q.1) from rfl]

omit [NormedSpace ℝ P] [NormedAddCommGroup P] in
theorem blendFun_le (f₀ f₁ : P → ℝ) (q : P × ℝ) :
    blendFun f₀ f₁ q ≤ max (f₀ q.1) (f₁ q.1) := by
  have hs := Real.smoothTransition.nonneg q.2
  have hs' := Real.smoothTransition.le_one q.2
  simp only [blendFun]
  rcases le_total (f₀ q.1) (f₁ q.1) with h | h
  · rw [max_eq_right h]
    nlinarith [mul_nonneg (sub_nonneg.2 hs') (sub_nonneg.2 h)]
  · rw [max_eq_left h]
    nlinarith [mul_nonneg hs (sub_nonneg.2 h)]

omit [NormedSpace ℝ P] [NormedAddCommGroup P] in
theorem blendFun_of_nonpos (f₀ f₁ : P → ℝ) (p : P) {s : ℝ} (hs : s ≤ 0) :
    blendFun f₀ f₁ (p, s) = f₀ p := by
  simp [blendFun, Real.smoothTransition.zero_of_nonpos hs]

omit [NormedSpace ℝ P] [NormedAddCommGroup P] in
theorem blendFun_of_one_le (f₀ f₁ : P → ℝ) (p : P) {s : ℝ} (hs : 1 ≤ s) :
    blendFun f₀ f₁ (p, s) = f₁ p := by
  simp [blendFun, Real.smoothTransition.one_of_one_le hs]

namespace ConeSetup

variable {F : BallFrame P D} {Tw : ι → Twist P} (X₀ X₁ : ConeSetup F Tw)

/-- **The setup joining two setups.** -/
def blend : ConeSetup (F.comap (φ := Prod.fst (α := P) (β := ℝ)) contDiff_fst)
    fun i => (Tw i).comap contDiff_fst where
  width := blendFun X₀.width X₁.width
  isWidth' := IsCollarWidth.of_le (X₀.comap contDiff_fst).isWidth' (X₁.comap contDiff_fst).isWidth'
    (blendFun_pos X₀.isWidth'.pos X₁.isWidth'.pos)
    (contDiff_blendFun X₀.isWidth'.contDiff X₁.isWidth'.contDiff) (blendFun_le _ _)
  radius i := blendFun (X₀.radius i) (X₁.radius i)
  isRadius' i := IsStraightRadius.of_le ((X₀.comap contDiff_fst).isRadius' i)
    ((X₁.comap contDiff_fst).isRadius' i)
    (blendFun_pos (X₀.isRadius' i).pos (X₁.isRadius' i).pos)
    (contDiff_blendFun (X₀.isRadius' i).contDiff (X₁.isRadius' i).contDiff) (blendFun_le _ _)

theorem coneMap_blend_of_nonpos (p : P) {s : ℝ} (hs : s ≤ 0) (z : R3 × ℝ) :
    (X₀.blend X₁).coneMap ((p, s), z) = X₀.coneMap (p, z) :=
  X₀.coneMap_eq_of_eq (X₀.blend X₁) (p := (p, s)) (blendFun_of_nonpos _ _ p hs)
    (fun _ => blendFun_of_nonpos _ _ p hs) z

theorem coneMap_blend_of_one_le (p : P) {s : ℝ} (hs : 1 ≤ s) (z : R3 × ℝ) :
    (X₀.blend X₁).coneMap ((p, s), z) = X₁.coneMap (p, z) :=
  X₁.coneMap_eq_of_eq (X₀.blend X₁) (p := (p, s)) (blendFun_of_one_le _ _ p hs)
    (fun _ => blendFun_of_one_le _ _ p hs) z

variable (hfit : ∀ i p, (Tw i).Fits p (F.coneDir i p ⁻¹' (L i).carrier))
  (hpole : ∀ p, F.view.output p Pole.pole ∉ T.carrier)

/-- The reading of the joining setup. -/
def blendReading : Reading (P × ℝ) D :=
  (X₀.blend X₁).toReading (fun i q => Twist.fits_comap contDiff_fst (hfit i q.1))
    fun q => hpole q.1

theorem toFun_blendReading_of_nonpos (p : P) {s : ℝ} (hs : s ≤ 0) (z : R3 × ℝ) :
    (X₀.blendReading X₁ hfit hpole).toFun ((p, s), z) = (X₀.toReading hfit hpole).toFun (p, z) :=
  X₀.coneMap_blend_of_nonpos X₁ p hs z

theorem toFun_blendReading_of_one_le (p : P) {s : ℝ} (hs : 1 ≤ s) (z : R3 × ℝ) :
    (X₀.blendReading X₁ hfit hpole).toFun ((p, s), z) = (X₁.toReading hfit hpole).toFun (p, z) :=
  X₀.coneMap_blend_of_one_le X₁ p hs z

theorem ballRadius_blend_of_nonpos (p : P) {s : ℝ} (hs : s ≤ 0) :
    (X₀.blend X₁).ballRadius (p, s) = X₀.ballRadius p := by
  simp only [ballRadius, blend, blendFun_of_nonpos _ _ p hs, BallFrame.place_comap]

theorem ballRadius_blend_of_one_le (p : P) {s : ℝ} (hs : 1 ≤ s) :
    (X₀.blend X₁).ballRadius (p, s) = X₁.ballRadius p := by
  simp only [ballRadius, blend, blendFun_of_one_le _ _ p hs, BallFrame.place_comap]

/-- **The reading of a pulled back setup is the pulled back reading.** -/
theorem toReading_comap {P' : Type*} [NormedAddCommGroup P'] [NormedSpace ℝ P'] {φ : P' → P}
    (hφ : ContDiff ℝ ∞ φ) :
    (X₀.comap hφ).toReading (fun i p => Twist.fits_comap hφ (hfit i (φ p)))
      (fun p => hpole (φ p)) = (X₀.toReading hfit hpole).comap hφ := by
  unfold toReading Reading.comap
  congr 1
  funext q
  exact X₀.coneMap_comap q.1 q.2

/-- **Below time `0` it restricts to the first reading.** -/
theorem comap_blendReading_of_nonpos {s : ℝ} (hs : s ≤ 0) :
    (X₀.blendReading X₁ hfit hpole).comap (φ := fun p : P => (p, s))
      (contDiff_id.prodMk contDiff_const) = X₀.toReading hfit hpole := by
  unfold blendReading toReading Reading.comap
  congr 1
  · funext q
    exact X₀.coneMap_blend_of_nonpos X₁ q.1 hs q.2
  · funext p
    exact X₀.ballRadius_blend_of_nonpos X₁ p hs

/-- **Above time `1` it restricts to the second reading.** -/
theorem comap_blendReading_of_one_le {s : ℝ} (hs : 1 ≤ s) :
    (X₀.blendReading X₁ hfit hpole).comap (φ := fun p : P => (p, s))
      (contDiff_id.prodMk contDiff_const) = X₁.toReading hfit hpole := by
  unfold blendReading toReading Reading.comap
  congr 1
  · funext q
    exact X₀.coneMap_blend_of_one_le X₁ q.1 hs q.2
  · funext p
    exact X₀.ballRadius_blend_of_one_le X₁ p hs

end ConeSetup

end Lasagna.GlTwo

end
