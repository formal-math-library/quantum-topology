/-
Discs in a row in the 3-sphere.
-/
import Canon.Lemmas.InstantonFloer.GreatDisk
import Canon.Lemmas.FurtherProofs.SplitCircles.Basic
import Canon.Lemmas.FurtherProofs.SplitCircles.SpherePoint

/-!
# Discs in a row in the 3-sphere

The places of `n` discs in the torus times the line, and these discs in the 3-sphere with one more
disc, whose boundary is a great circle.

## Main definitions and results

* `FurtherProofs.SplitCircles.rowCentres`, `FurtherProofs.SplitCircles.isRow_rowCentres`: the
  centres.
* `FurtherProofs.SplitCircles.rowDisc`: the discs in the 3-sphere.
-/

open scoped Manifold ContDiff
open Set Metric Lasagna.SphereSquare

noncomputable section

namespace FurtherProofs.SplitCircles

/-- Half the distance of the centres. -/
def rowGap (n : ℕ) : ℝ := Real.pi / (n + 1)

/-- The centres of `n` discs in a row and of those that repeat them. -/
def rowCentres (n : ℕ) : Set ℝ :=
  {c | ∃ k : ℤ, ¬((n + 1 : ℕ) : ℤ) ∣ k ∧ k * (2 * rowGap n) = c}

variable {n : ℕ}

/-- The gap is positive. -/
theorem rowGap_pos : 0 < rowGap n := div_pos Real.pi_pos (by positivity)

/-- A turn consists of `n + 1` steps. -/
theorem mul_rowGap : (n + 1 : ℕ) * (2 * rowGap n) = 2 * Real.pi := by
  rw [rowGap]
  push_cast
  field_simp

/-- Distinct multiples have a distance of two gaps at least. -/
theorem two_mul_rowGap_le {k l : ℤ} (h : k ≠ l) :
    2 * rowGap n ≤ |k * (2 * rowGap n) - l * (2 * rowGap n)| := by
  have h1 : (1 : ℝ) ≤ |(k - l : ℤ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.2 h)
  have h0 := rowGap_pos (n := n)
  rw [← sub_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * rowGap n)]
  push_cast at h1
  nlinarith

/-- The centres are a row. -/
theorem isRow_rowCentres (n : ℕ) : IsRow (rowCentres n) (rowGap n / 2) (rowGap n) where
  pos := half_pos rowGap_pos
  lt := half_lt_self rowGap_pos
  le := by
    rintro _ _ ⟨k, -, rfl⟩ ⟨l, -, rfl⟩ h
    exact two_mul_rowGap_le fun h1 => h (by rw [h1])
  add_mem_iff {c} := by
    have h0 := mul_rowGap (n := n)
    constructor
    · rintro ⟨k, hk, h⟩
      refine ⟨k - (n + 1 : ℕ), (dvd_sub_self_right).not.2 hk, ?_⟩
      push_cast at h0 ⊢
      linarith
    · rintro ⟨k, hk, rfl⟩
      refine ⟨k + (n + 1 : ℕ), (dvd_add_self_right).not.2 hk, ?_⟩
      push_cast at h0 ⊢
      linarith

/-- The centres are not near zero. -/
theorem le_abs_of_mem_rowCentres {c : ℝ} (hc : c ∈ rowCentres n) : 2 * rowGap n ≤ |c| := by
  obtain ⟨k, hk, rfl⟩ := hc
  have h := two_mul_rowGap_le (n := n) (k := k) (l := 0) fun h => hk (h ▸ dvd_zero _)
  simpa using h

/-- There are `n` centres in one turn. -/
theorem ncard_rowCentres (n : ℕ) : (rowCentres n ∩ Ico 0 (2 * Real.pi)).ncard = n := by
  have h0 : 0 < 2 * rowGap n := mul_pos two_pos rowGap_pos
  have h1 : rowCentres n ∩ Ico 0 (2 * Real.pi) =
      (fun k : ℕ => (k : ℝ) * (2 * rowGap n)) '' (Finset.Icc 1 n : Finset ℕ) := by
    ext c
    rw [← mul_rowGap (n := n)]
    constructor
    · rintro ⟨⟨k, hk, rfl⟩, h2, h3⟩
      have h4 : (0 : ℝ) ≤ k := nonneg_of_mul_nonneg_left h2 h0
      have h5 : (k : ℝ) < (n + 1 : ℕ) := lt_of_mul_lt_mul_right h3 h0.le
      obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (by exact_mod_cast h4 : (0 : ℤ) ≤ k)
      refine ⟨k, Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨?_, ?_⟩), by simp⟩
      · exact Nat.one_le_iff_ne_zero.2 fun h => hk (by simp [h])
      · exact Nat.lt_succ_iff.1 (by exact_mod_cast h5)
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨h2, h3⟩ := Finset.mem_Icc.1 (Finset.mem_coe.1 hk)
      refine ⟨⟨k, fun h => ?_, by simp⟩, by positivity, ?_⟩
      · exact (Nat.le_of_dvd h2 (Int.natCast_dvd_natCast.1 h)).not_gt (by omega)
      · exact mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_iff.2 h3) h0
  rw [h1, ncard_image_of_injective _ fun k l h => by simpa [h0.ne'] using h, ncard_coe_finset,
    Nat.card_Icc, Nat.add_sub_cancel]

/-- The points of the disc about a centre, with the unit disc as parameters. -/
def rowPlace (j : Fin n) (w : ℂ) : ℝ × ℝ :=
  ((j + 1 : ℕ) * (2 * rowGap n) + rowGap n / 2 * w.re, rowGap n / 2 * w.im)

/-- The parameters in the 3-sphere are determined. -/
theorem eq_of_spherePoint_rowPlace_eq {j j' : Fin n} {w w' : ℂ} (hw : ‖w‖ ≤ 1) (hw' : ‖w'‖ ≤ 1)
    (h : spherePoint (0, rowPlace j w) = spherePoint (0, rowPlace j' w')) : j = j' ∧ w = w' := by
  have h0 := rowGap_pos (n := n)
  obtain ⟨k, l, h1⟩ := spherePoint_eq_iff.1 h
  have h2 : rowGap n / 2 * w'.im = rowGap n / 2 * w.im :=
    (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h1).trans (add_zero _)
  have h3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h1
  simp only [rowPlace, Prod.snd_add, Prod.fst_add, ← mul_rowGap (n := n)] at h3
  have h4 := abs_le.1 ((Complex.abs_re_le_norm w).trans hw)
  have h5 := abs_le.1 ((Complex.abs_re_le_norm w').trans hw')
  set m : ℤ := j' - j - l * (n + 1 : ℕ) with hm
  have h6 : (m : ℝ) * 4 = w.re - w'.re := by
    refine mul_left_cancel₀ h0.ne' ?_
    rw [hm]
    push_cast at h3 ⊢
    linarith
  have h7 : (m : ℝ) < 1 := by linarith
  have h8 : (-1 : ℝ) < m := by linarith
  norm_cast at h7 h8
  obtain h9 : m = 0 := by omega
  rw [h9, Int.cast_zero, zero_mul] at h6
  have h10 : (j' : ℤ) - j = 0 := Int.eq_zero_of_abs_lt_dvd (m := (n + 1 : ℕ)) ⟨l, by linarith⟩
    (abs_lt.2 ⟨by omega, by omega⟩)
  exact ⟨Fin.ext (by omega), Complex.ext (by linarith)
    (mul_left_cancel₀ (half_pos h0).ne' h2).symm⟩

/-- The derivative of the parameters of a disc. -/
theorem hasFDerivAt_rowPlace (j : Fin n) (w : ℂ) : HasFDerivAt (rowPlace j)
    ((rowGap n / 2) • Complex.reCLM.prod Complex.imCLM) w :=
  ((Complex.reCLM.hasFDerivAt.const_mul _).const_add _).prodMk
    (Complex.imCLM.hasFDerivAt.const_mul _)

/-- The parameters of a disc are smooth. -/
theorem contDiff_rowPlace (j : Fin n) : ContDiff ℝ ∞ (rowPlace j) :=
  (contDiff_const.add (contDiff_const.mul Complex.reCLM.contDiff)).prodMk
    (contDiff_const.mul Complex.imCLM.contDiff)

/-- The discs in the 3-sphere: the disc of a great circle and those in the row. -/
def rowDisc (n : ℕ) : Fin (n + 1) → ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Fin.cons (fun w => Knot.stereoInv (SingularInstanton.diskPlane w))
    fun j w => spherePoint (0, rowPlace j w)

/-- The discs are smooth. -/
theorem contMDiff_rowDisc (i : Fin (n + 1)) : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ (rowDisc n i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact Knot.contMDiff_stereoInv.comp SingularInstanton.diskPlane.contDiff.contMDiff
  · exact contMDiff_spherePoint.comp (contDiff_const.prodMk (contDiff_rowPlace j)).contMDiff

/-- The discs are embedded. -/
theorem injOn_rowDisc (i : Fin (n + 1)) : InjOn (rowDisc n i) (closedBall 0 1) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact (Knot.stereoInv_injective.comp SingularInstanton.diskPlane_injective).injOn
  · exact fun w hw w' hw' h => (eq_of_spherePoint_rowPlace_eq (mem_closedBall_zero_iff.1 hw)
      (mem_closedBall_zero_iff.1 hw') h).2

/-- The discs are immersed. -/
theorem injective_mfderiv_rowDisc (i : Fin (n + 1)) (w : ℂ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (rowDisc n i) w) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · have h := mfderiv_comp w (Knot.contMDiff_stereoInv.mdifferentiableAt (by simp))
      SingularInstanton.diskPlane.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, SingularInstanton.diskPlane.fderiv] at h
    refine (congrArg (fun L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) => Function.Injective L) h).mpr ?_
    exact (Knot.mfderiv_stereoInv_injective _).comp SingularInstanton.diskPlane_injective
  · have h1 : HasFDerivAt (fun w => ((0 : ℝ), rowPlace j w)) _ w :=
      (hasFDerivAt_const (0 : ℝ) w).prodMk (hasFDerivAt_rowPlace j w)
    have h := mfderiv_comp w (contMDiff_spherePoint.mdifferentiableAt (by simp))
      h1.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, h1.fderiv] at h
    refine (congrArg (fun L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) => Function.Injective L) h).mpr ?_
    refine ((isLocalDiffeomorph_spherePoint _).mfderivToContinuousLinearEquiv
      (by simp)).injective.comp fun u v huv => ?_
    have h2 := smul_right_injective _ (half_pos (rowGap_pos (n := n))).ne' (congrArg Prod.snd huv)
    exact Complex.ext (congrArg Prod.fst h2) (congrArg Prod.snd h2)

/-- The disc of the great circle misses the points with first angle zero. -/
theorem stereoInv_diskPlane_ne_spherePoint (w : ℂ) (x : ℝ × ℝ) :
    Knot.stereoInv (SingularInstanton.diskPlane w) ≠ spherePoint (0, x) := by
  intro h
  obtain ⟨c, hc, h1⟩ := complexCoords_spherePoint (0, x)
  have h2 : (Knot.stereoInv (SingularInstanton.diskPlane w) : EuclideanSpace ℝ (Fin 4)) 2 =
      c * Real.exp x.2 := by
    rw [h]
    exact (congrArg (fun z : ℂ × ℂ => z.2.re) h1).trans (by simp [Complex.exp_ofReal_re])
  rw [Knot.stereoInv_apply, SingularInstanton.diskPlane_apply] at h2
  simp [hc.ne'] at h2

/-- The discs are disjoint. -/
theorem disjoint_rowDisc {i i' : Fin (n + 1)} (h : i ≠ i') :
    Disjoint (rowDisc n i '' closedBall 0 1) (rowDisc n i' '' closedBall 0 1) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨w, hw, rfl⟩ ⟨w', hw', e⟩
  revert h e
  refine Fin.cases ?_ (fun j => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) i'
  · exact fun h => absurd rfl h
  · exact fun _ e => stereoInv_diskPlane_ne_spherePoint _ _ e.symm
  · exact fun _ e => stereoInv_diskPlane_ne_spherePoint _ _ e
  · exact fun h e => h (congrArg Fin.succ (eq_of_spherePoint_rowPlace_eq
      (mem_closedBall_zero_iff.1 hw') (mem_closedBall_zero_iff.1 hw) e).1.symm)

end FurtherProofs.SplitCircles
