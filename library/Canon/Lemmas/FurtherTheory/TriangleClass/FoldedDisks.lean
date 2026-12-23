/-
Disks in the plane and in its symmetric square that meet a divisor with both signs, tangentially
or in a double point.
-/
import Canon.Lemmas.FloerAnalysis.TRI.DiscWinding
import Canon.Lemmas.FloerAnalysis.Triangle.PlaneSym

/-!
# Folded disks

The fold `x + i y ↦ x² + i y` of the closed disk passes twice, with opposite signs, through the
points between the imaginary axis and a parabola, which carries its boundary, and touches the
axis.  The disk `z ↦ {z, conj z}` of the symmetric square contains the point `0` only as a double
point.

## Main results

* `FurtherTheory.FoldedDisks.foldDisk`, `FurtherTheory.FoldedDisks.conjPair`: the two disks.
* `FurtherTheory.FoldedDisks.hasDiscWinding_foldDisk`,
  `FurtherTheory.FoldedDisks.hasDiscWinding_conjPair`: they do not wind about the divisors.
-/

noncomputable section

open Complex Metric Set HeegaardFloer FloerAnalysis FloerAnalysis.TriangleModel
open scoped Topology ComplexConjugate

namespace FurtherTheory.FoldedDisks

/-- The fold of the closed disk along the imaginary axis. -/
def foldDisk : C(closedBall (0 : ℂ) 1, ℂ) :=
  ⟨fun z => (((z : ℂ).re ^ 2 : ℝ) : ℂ) + (z : ℂ).im * I, by fun_prop⟩

/-- The parabola that carries the boundary of the fold. -/
def parabola : Set ℂ := {w | w.re + w.im ^ 2 = 1}

/-- The coordinates of the fold. -/
theorem foldDisk_re_im (z : closedBall (0 : ℂ) 1) :
    (foldDisk z).re = (z : ℂ).re ^ 2 ∧ (foldDisk z).im = (z : ℂ).im := by
  constructor <;> simp [foldDisk, -ofReal_pow]

/-- The fold takes a value at the points over it. -/
theorem foldDisk_eq_iff {z : closedBall (0 : ℂ) 1} {w : ℂ} :
    foldDisk z = w ↔ (z : ℂ).re ^ 2 = w.re ∧ (z : ℂ).im = w.im := by
  obtain ⟨h1, h2⟩ := foldDisk_re_im z
  rw [Complex.ext_iff, h1, h2]

/-- The fold carries the circle to the parabola. -/
theorem foldDisk_mem_parabola {z : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ = 1) :
    foldDisk z ∈ parabola := by
  obtain ⟨h1, h2⟩ := foldDisk_re_im z
  have h := Complex.sq_norm (z : ℂ)
  rw [hz, Complex.normSq_apply] at h
  show (foldDisk z).re + (foldDisk z).im ^ 2 = 1
  rw [h1, h2]
  linarith

/-- The extension of the fold on the disk. -/
theorem diskExtension_foldDisk {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    diskExtension foldDisk z = ((z.re ^ 2 : ℝ) : ℂ) + z.im * I := by
  rw [diskExtension, dif_pos hz]
  rfl

/-- The derivative of the fold at a point of the open disk, with its determinant. -/
theorem hasFDerivAt_foldDisk {z₀ : ℂ} (hz₀ : ‖z₀‖ < 1) :
    ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt (diskExtension foldDisk) L z₀ ∧ L.det = 2 * z₀.re := by
  have h1 : HasFDerivAt (fun z : ℂ => z.re ^ 2) ((2 * z₀.re) • reCLM) z₀ := by
    simpa using (reCLM.hasFDerivAt (x := z₀)).pow 2
  have h2 : HasFDerivAt (fun z : ℂ => (((z.re ^ 2 : ℝ) : ℂ) + z.im * I))
      (ofRealCLM.comp ((2 * z₀.re) • reCLM) + (I • ofRealCLM.comp imCLM)) z₀ := by
    have h3 := (ofRealCLM.hasFDerivAt (x := z₀.re ^ 2)).comp z₀ h1
    have h4 := ((ofRealCLM.hasFDerivAt (x := z₀.im)).comp z₀
      (imCLM.hasFDerivAt (x := z₀))).const_mul I
    refine (h3.add h4).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
    simp [mul_comm]
  refine ⟨_, h2.congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz₀)] with z hz
    exact diskExtension_foldDisk (ball_subset_closedBall hz)
  · rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]

/-- A disk of the plane crosses the divisor of a value transversally, in the first symmetric
product, where its derivative is invertible. -/
theorem isTransverseCrossing_symDisk {u : C(closedBall (0 : ℂ) 1, ℂ)} {w z₀ : ℂ} {L : ℂ →L[ℝ] ℂ}
    {ε : ℤ} (h0 : diskExtension u z₀ = w) (hL : HasFDerivAt (diskExtension u) L z₀)
    (hε : ε = 1 ∨ ε = -1) (hdet : 0 < ε * L.det) :
    IsTransverseCrossing SymmetricProductSpace.mk w (symDisk u) z₀ ε := by
  have key : ∀ z, diskExtension (symDisk u) z = pt (diskExtension u z) := fun z => by
    unfold diskExtension
    split_ifs <;> exact symDisk_apply u _
  refine ⟨fun p hp => ⟨0, ?_, fun k _ => Subsingleton.elim k 0⟩, diskExtension u, L, h0,
    hL.continuousAt, Filter.Eventually.of_forall fun z => ⟨_, (key z).symm, 0, rfl⟩, hL, hε, hdet⟩
  rw [key] at hp
  exact (congrFun (HeegaardFloer.TorusModel.mk_injective hp) 0).trans h0

/-- A value is on a disk of the first symmetric product exactly when the disk takes it. -/
theorem exists_mk_eq_symDisk_iff {u : C(closedBall (0 : ℂ) 1, ℂ)} {w z : ℂ} :
    (∃ p, SymmetricProductSpace.mk p = diskExtension (symDisk u) z ∧ ∃ k, p k = w) ↔
      diskExtension u z = w := by
  have key : diskExtension (symDisk u) z = pt (diskExtension u z) := by
    unfold diskExtension
    split_ifs <;> exact symDisk_apply u _
  rw [key]
  constructor
  · rintro ⟨p, hp, k, rfl⟩
    exact (congrFun (HeegaardFloer.TorusModel.mk_injective hp) k).symm
  · rintro rfl
    exact ⟨_, rfl, 0, rfl⟩

/-- The pair of a point of the disk and its conjugate, in the symmetric square. -/
def conjPair : C(closedBall (0 : ℂ) 1, SymmetricProductSpace ℂ 2) :=
  ⟨fun z => SymmetricProductSpace.mk ![(z : ℂ), conj (z : ℂ)],
    SymmetricProductSpace.mk.continuous.comp (continuous_pi fun k => by
      fin_cases k <;> simp <;> fun_prop)⟩

/-- A disk that a homotopy, constant on the boundary, moves off the divisor of a point does not
wind about it. -/
theorem hasDiscWinding_zero_of_homotopy {d : ℕ} {w : ℂ} {F : ℝ × ℂ → SymmetricProductSpace ℂ d}
    (hF : ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ closedBall 0 1))
    (h0 : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ p, SymmetricProductSpace.mk p = F (0, z) → ∀ k, p k ≠ w)
    (hbd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ sphere (0 : ℂ) 1, F (s, z) = F (0, z))
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace ℂ d)}
    (hu : ∀ z ∈ closedBall (0 : ℂ) 1, F (1, z) = diskExtension u z) :
    HasDiscWinding SymmetricProductSpace.mk w (diskExtension u) 0 := by
  refine (HasDiscWinding.of_homotopy SymmetricProductSpace.isQuotientMap_mk
    SymmetricProductSpace.mk_eq_mk_iff hF (fun s hs z hz p hp => ?_)
    (hasDiscWinding_zero_of_forall_ne SymmetricProductSpace.isQuotientMap_mk
      SymmetricProductSpace.mk_eq_mk_iff (hF.comp (by fun_prop) fun z hz =>
        ⟨left_mem_Icc.2 zero_le_one, hz⟩) h0)).congr hu
  exact h0 z (sphere_subset_closedBall hz) p (hp.trans (hbd s hs z hz))

/-- The fold winds about no point off the parabola. -/
theorem hasDiscWinding_foldDisk {w : ℂ} (hw : w ∉ parabola) :
    HasDiscWinding SymmetricProductSpace.mk w (diskExtension (symDisk foldDisk)) 0 := by
  refine hasDiscWinding_zero_of_homotopy (F := fun a => pt
    (((a.1 * a.2.re ^ 2 + (1 - a.1) * (1 - a.2.im ^ 2) : ℝ) : ℂ) + a.2.im * I)) ?_ ?_ ?_ ?_
  · exact (SymmetricProductSpace.mk.continuous.comp (by fun_prop)).continuousOn
  · rintro z _ p hp k rfl
    have h := congrFun (HeegaardFloer.TorusModel.mk_injective hp) k
    refine hw ?_
    rw [h]
    show Complex.re _ + Complex.im _ ^ 2 = 1
    simp only [add_re, add_im, ofReal_re, ofReal_im, re_ofReal_mul, im_ofReal_mul, I_re, I_im]
    ring
  · intro s _ z hz
    have h := Complex.sq_norm z
    rw [mem_sphere_zero_iff_norm.1 hz, Complex.normSq_apply] at h
    refine congrArg pt (congrArg (fun r : ℝ => (r : ℂ) + z.im * I) ?_)
    rw [show 1 - z.im ^ 2 = z.re ^ 2 by linarith]
    ring
  · intro z hz
    rw [diskExtension, dif_pos hz, symDisk_apply]
    refine congrArg pt ?_
    simp [foldDisk]

/-- The pair of conjugate points does not wind about zero. -/
theorem hasDiscWinding_conjPair :
    HasDiscWinding SymmetricProductSpace.mk (0 : ℂ) (diskExtension conjPair) 0 := by
  let r : ℝ × ℂ → ℂ := fun a =>
    a.2.re + ((a.1 * |a.2.im| + (1 - a.1) * Real.sqrt (1 - a.2.re ^ 2) : ℝ) : ℂ) * I
  refine hasDiscWinding_zero_of_homotopy
    (F := fun a => SymmetricProductSpace.mk ![r a, conj (r a)]) ?_ ?_ ?_ ?_
  · refine (SymmetricProductSpace.mk.continuous.comp (continuous_pi fun k => ?_)).continuousOn
    have hr : Continuous r := by fun_prop
    fin_cases k
    · exact hr
    · exact Complex.continuous_conj.comp hr
  · intro z hz p hp k hk
    obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 hp.symm
    have h0 : r (0, z) = 0 := by
      have h : (![r (0, z), conj (r (0, z))] : Fin 2 → ℂ) (σ k) = 0 := hk
      generalize σ k = j at h
      fin_cases j
      · exact h
      · exact (map_eq_zero _).1 h
    have h1 := congrArg Complex.re h0
    have h2 := congrArg Complex.im h0
    simp [r] at h1 h2
    rw [h1] at h2
    simp at h2
  · intro s _ z hz
    have h := Complex.sq_norm z
    rw [mem_sphere_zero_iff_norm.1 hz, Complex.normSq_apply] at h
    have e : Real.sqrt (1 - z.re ^ 2) = |z.im| := by
      rw [← Real.sqrt_sq_eq_abs]
      congr 1
      linarith
    have : r (s, z) = r (0, z) := by
      simp only [r, e]
      congr 3
      ring
    simp only [this]
  · intro z hz
    rw [diskExtension, dif_pos hz]
    have hr : r (1, z) = z.re + ((|z.im| : ℝ) : ℂ) * I := by simp [r]
    have hz' : z = z.re + z.im * I := (re_add_im z).symm
    rcases abs_choice z.im with h | h <;> rw [h] at hr
    · rw [hr, ← hz']
      rfl
    · have h' : r (1, z) = conj z := by
        rw [hr]
        apply Complex.ext <;> simp
      rw [h', conj_conj]
      refine (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨Equiv.swap 0 1, funext fun k => ?_⟩
      fin_cases k <;> simp

end FurtherTheory.FoldedDisks
