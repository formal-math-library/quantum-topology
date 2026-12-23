/-
The product of a torus with two marked points and a line as a part of a three-manifold.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SaddleChart
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Descend
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.RimmedDiscs

/-!
# The domain of the pleated surfaces

The pleated surfaces lie in the product of a line and a torus with a hole and two marked points.  They
are moved in a compact part of it.

## Main definitions

* `FurtherProofs.PropertyP.pleatDomain`: the domain of the coordinates.
* `FurtherProofs.PropertyP.pleatCore`: the compact part.

## Main results

* `FurtherProofs.PropertyP.isCompact_pleatCore`, `FurtherProofs.PropertyP.pleatCore_subset`
* `FurtherProofs.PropertyP.IsRimmed.abs_foldedPleat_lt`: the angle of the first surface.
* `FurtherProofs.PropertyP.IsMarkedTorus.exists_descend_pleat`: functions on the torus times the
  line are functions on the three-manifold.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace FurtherProofs.PropertyP

/-- The part of the torus with a hole where the pleated surfaces are moved. -/
theorem mem_markedPlane {z : ℂ} (h : saddleDist z ≤ 17 / 10)
    (h' : 1 / 3000 ≤ 1 - saddleLevel z ^ 2) : z ∈ markedPlane := by
  have hcos : ∀ (x : ℝ) (m : ℤ), |x - m| ≤ 1 / 8 → 7071 / 10000 ≤ Real.cos (2 * Real.pi * x) :=
    fun x m hx => by
      have h1 : Real.cos (2 * Real.pi * x) = Real.cos |2 * Real.pi * (x - m)| := by
        rw [Real.cos_abs, show 2 * Real.pi * x = 2 * Real.pi * (x - m) + m * (2 * Real.pi) by ring,
          Real.cos_add_int_mul_two_pi]
      have h2 : |2 * Real.pi * (x - m)| ≤ Real.pi / 4 := by
        rw [abs_mul, abs_of_pos Real.two_pi_pos]
        nlinarith [Real.pi_pos]
      have h3 := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (2 * Real.pi * (x - m)))
        (by linarith [Real.pi_pos]) h2
      have h4 : (7071 / 5000 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
      rw [Real.cos_pi_div_four] at h3
      rw [h1]
      linarith
  refine ⟨fun m n => ?_, fun m n => ⟨?_, ?_⟩⟩
  · by_contra! h1
    have h2 := hcos _ m h1.1
    have h3 := hcos _ n h1.2
    rw [saddleDist] at h
    linarith
  · rintro rfl
    have h1 : saddleLevel ⟨m + 1 / 2, n⟩ = -1 := by
      have h2 : 2 * Real.pi * (m + 1 / 2) = Real.pi + m * (2 * Real.pi) := by ring
      have h3 : 2 * Real.pi * n = n * (2 * Real.pi) := by ring
      simp only [saddleLevel, h2, h3, Real.cos_add_int_mul_two_pi, Real.cos_pi,
        Real.cos_int_mul_two_pi]
      norm_num
    rw [h1] at h'
    norm_num at h'
  · rintro rfl
    have h1 : saddleLevel ⟨m, n + 1 / 2⟩ = 1 := by
      have h2 : 2 * Real.pi * (n + 1 / 2) = Real.pi + n * (2 * Real.pi) := by ring
      have h3 : 2 * Real.pi * m = m * (2 * Real.pi) := by ring
      simp only [saddleLevel, h2, h3, Real.cos_add_int_mul_two_pi, Real.cos_pi,
        Real.cos_int_mul_two_pi]
      norm_num
    rw [h1] at h'
    norm_num at h'

/-- The domain of the coordinates of the product of the torus and the line. -/
def pleatDomain : Set (ℂ × ℝ) := {q | q.1 ∈ markedPlane ∧ |q.2| < 2 * Real.pi}

/-- The part of the domain where the surfaces are moved. -/
def pleatCore : Set (ℂ × ℝ) := ((Icc 0 1 ×ℂ Icc 0 1) ×ˢ Icc (-6) 6) ∩
  {q | saddleDist q.1 ≤ 17 / 10 ∧ 1 / 3000 ≤ 1 - saddleLevel q.1 ^ 2}

theorem isOpen_pleatDomain : IsOpen pleatDomain :=
  (isOpen_markedPlane.preimage continuous_fst).inter
    (isOpen_lt (f := fun q : ℂ × ℝ => |q.2|) (by fun_prop) continuous_const)

theorem isCompact_pleatCore : IsCompact pleatCore :=
  ((isCompact_Icc.reProdIm isCompact_Icc).prod isCompact_Icc).inter_right
    ((isClosed_le (contDiff_saddleDist.continuous.comp continuous_fst) continuous_const).inter
      (isClosed_le continuous_const (continuous_const.sub
        ((contDiff_saddleLevel.continuous.comp continuous_fst).pow 2))))

theorem pleatCore_subset : pleatCore ⊆ pleatDomain := fun q hq =>
  ⟨mem_markedPlane hq.2.1 hq.2.2, (abs_le.2 hq.1.2).trans_lt (by linarith [Real.pi_gt_three])⟩

theorem IsRimmed.abs_le_pi {c : ℂ → ℝ} (hc : IsRimmed c) {z : ℂ} (hz : z ∈ markedPlane) :
    |c z| ≤ Real.pi := by
  have h1 : ∀ s, |rimAngle s| ≤ Real.pi := fun s => by
    have h2 : 0 ≤ Real.arctan (16 * √(1 - s)) := Real.arctan_nonneg.2 (by positivity)
    have h3 := Real.arctan_lt_pi_div_two (16 * √(1 - s))
    rw [rimAngle]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  rcases le_or_gt |saddleLevel z| (63 / 64) with h2 | h2
  · exact (hc.abs_lt hz h2).le.trans (by linarith [Real.pi_gt_three])
  · rcases lt_abs.1 h2 with h3 | h3
    · rw [hc.eq_right hz h3]
      exact h1 _
    · rw [hc.eq_left hz (by linarith), abs_neg]
      exact h1 _

theorem abs_sub_quickAngle_lt {t : ℝ} (ht : |t| < 2 * Real.pi) : |t - quickAngle t| < Real.pi := by
  have h1 : ∀ t, 0 ≤ t → t < 2 * Real.pi → |t - quickAngle t| < Real.pi := fun t h0 h1 => by
    have h2 := abs_le.1 (abs_quickAngle_le t)
    have h3 := Real.pi_gt_three
    rcases h0.eq_or_lt with rfl | h0
    · simpa [quickAngle_zero] using Real.pi_pos
    · refine abs_lt.2 ⟨by linarith, ?_⟩
      rcases le_total 1 t with h4 | h4
      · rw [quickAngle_eq_pi h4]
        linarith
      · linarith [quickAngle_pos h0]
  rcases le_total 0 t with h2 | h2
  · exact h1 t h2 (by rwa [abs_of_nonneg h2] at ht)
  · have h3 := h1 (-t) (by linarith) (by rwa [abs_of_nonpos h2] at ht)
    rwa [quickAngle_neg, ← neg_sub', abs_neg] at h3

/-- The angle of the first surface. -/
theorem IsRimmed.abs_foldedPleat_lt {c : ℂ → ℝ} (hc : IsRimmed c) {q : ℂ × ℝ}
    (hq : q ∈ pleatDomain) : |foldedPleat c q| < 2 * Real.pi := by
  refine (abs_add_le _ _).trans_lt ?_
  linarith [hc.abs_le_pi hq.1, abs_sub_quickAngle_lt hq.2]

section Torus

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {J : S × ℝ → N} {p : ℂ → S} {ρ : ℝ} {g : S → ℂ} {B E : N → ℂ}

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
theorem IsMarkedTorus.collarChart_add (hp : IsMarkedTorus p) (J : S × ℝ → N) {z : ℂ}
    (hz : z ∈ markedPlane) (m n : ℤ) (t : ℝ) :
    collarChart J p (z + ⟨m, n⟩, t) = collarChart J p (z, t) := by
  rw [collarChart, collarChart, (hp.eq_iff hz (add_mem_markedPlane hz m n)).2 ⟨m, n, rfl⟩]

theorem IsMarkedTorus.exists_eq_add (hp : IsMarkedTorus p) (hJ : IsSheetPair ρ g J B E)
    (hρ : 2 * Real.pi ≤ ρ) {q q' : ℂ × ℝ} (hq : q ∈ pleatDomain) (hq' : q' ∈ pleatDomain)
    (h : collarChart J p q = collarChart J p q') :
    ∃ m n : ℤ, q'.1 = q.1 + ⟨m, n⟩ ∧ q'.2 = q.2 := by
  have h1 := hJ.injOn ⟨mem_univ _, abs_lt.1 (hq.2.trans_le hρ)⟩
    ⟨mem_univ _, abs_lt.1 (hq'.2.trans_le hρ)⟩ h
  obtain ⟨m, n, h2⟩ := (hp.eq_iff hq.1 hq'.1).1 (congrArg Prod.fst h1)
  exact ⟨m, n, h2, (congrArg Prod.snd h1).symm⟩

/-- A function on the torus times the line is a function on the three-manifold. -/
theorem IsMarkedTorus.exists_descend_pleat (hp : IsMarkedTorus p) (hJ : IsSheetPair ρ g J B E)
    (hρ : 2 * Real.pi ≤ ρ) {f : ℂ × ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f {q | q.1 ∈ markedPlane})
    (hf' : ∀ {z : ℂ}, z ∈ markedPlane → ∀ (m n : ℤ) t, f (z + ⟨m, n⟩, t) = f (z, t)) :
    ∃ φ : N → ℝ, (∀ q ∈ pleatDomain, φ (collarChart J p q) = f q) ∧
      ∀ q ∈ pleatDomain, ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ φ (collarChart J p q) := by
  obtain ⟨φ, h1, -, h2⟩ := exists_descend (K := 𝓘(ℝ)) isOpen_pleatDomain
    (fun q hq => hp.isLocalDiffeomorphAt_collarChart hJ hq.1 (abs_lt.1 (hq.2.trans_le hρ)))
    (hf.contMDiffOn.mono fun q hq => hq.1) (fun q hq q' hq' h => by
      obtain ⟨m, n, h3, h4⟩ := hp.exists_eq_add hJ hρ hq hq' h
      rw [show q' = (q.1 + ⟨m, n⟩, q.2) from Prod.ext h3 h4, hf' hq.1]) 0
  exact ⟨φ, h1, h2⟩

end Torus

end FurtherProofs.PropertyP
