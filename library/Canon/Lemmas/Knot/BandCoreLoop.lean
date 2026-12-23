/-
A smooth closed curve through the core of the band of a Seifert surface in band position.
-/
import Canon.Lemmas.Knot.BandPosition
import Canon.Knot.SeifertMatrix
import Canon.Knot.Complement
import Canon.Lemmas.Knot.SeifertSmoothPath
import Canon.Lemmas.Knot.SeifertInteriorConnected
import Canon.Lemmas.Skein.RelKauffman.ArcFunction
import Canon.Lemmas.Surface.TypeCompact

/-!
# The loop through the core of the band

Let `F` be a Seifert surface of a link `L` in band position (`Knot.IsBandPosition`): in a cube
about the origin it is the two half-planes `z = 0`, `|y| ≥ 1`.  This file constructs a smooth
closed curve `c` that crosses the gap along the segment `(0, t, 0)`, `|t| ≤ 1`, the core of the
band to be glued in, and returns through `F`: the surface without its boundary is path
connected, a path from `(0, 5/2, 0)` to `(0, -5/2, 0)` in it is made smooth and constant near
its ends, and the straight part and the return path are glued and made periodic.

## Main definitions and results

* `Knot.coreParam`: a smooth function that is the identity on `[-2, 2]` and constant far out.
* `Knot.IsBandPosition.exists_coreLoop`: the loop.
-/

open scoped ContDiff Topology Manifold
open Set

noncomputable section

namespace Knot

/-- A smooth function that is the identity on `[-2, 2]` and is constant, equal to `5/2` and to
`-5/2`, on `[29/10, ∞)` and on `(-∞, -29/10]`. -/
def coreParam (t : ℝ) : ℝ :=
  t + Real.smoothTransition ((t - 2) * (10 / 9)) * (5 / 2 - t) +
    Real.smoothTransition ((-t - 2) * (10 / 9)) * (-(5 / 2) - t)

/-- The function `Knot.coreParam` is smooth. -/
theorem contDiff_coreParam : ContDiff ℝ ∞ coreParam := by
  have h1 : ContDiff ℝ ∞ fun t : ℝ => Real.smoothTransition ((t - 2) * (10 / 9)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).mul contDiff_const)
  have h2 : ContDiff ℝ ∞ fun t : ℝ => Real.smoothTransition ((-t - 2) * (10 / 9)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.neg.sub contDiff_const).mul contDiff_const)
  exact (contDiff_id.add (h1.mul (contDiff_const.sub contDiff_id))).add
    (h2.mul (contDiff_const.sub contDiff_id))

/-- The function `Knot.coreParam` is the identity on `[-2, 2]`. -/
theorem coreParam_of_mem {t : ℝ} (ht : t ∈ Icc (-2 : ℝ) 2) : coreParam t = t := by
  unfold coreParam
  rw [Real.smoothTransition.zero_of_nonpos (x := (t - 2) * (10 / 9)) (by nlinarith [ht.2]),
    Real.smoothTransition.zero_of_nonpos (x := (-t - 2) * (10 / 9)) (by nlinarith [ht.1])]
  ring

/-- The function `Knot.coreParam` is `5/2` on `[29/10, ∞)`. -/
theorem coreParam_of_ge {t : ℝ} (ht : 29 / 10 ≤ t) : coreParam t = 5 / 2 := by
  unfold coreParam
  rw [Real.smoothTransition.one_of_one_le (x := (t - 2) * (10 / 9)) (by nlinarith),
    Real.smoothTransition.zero_of_nonpos (x := (-t - 2) * (10 / 9)) (by nlinarith)]
  ring

/-- The function `Knot.coreParam` is `-5/2` on `(-∞, -29/10]`. -/
theorem coreParam_of_le {t : ℝ} (ht : t ≤ -(29 / 10)) : coreParam t = -(5 / 2) := by
  unfold coreParam
  rw [Real.smoothTransition.zero_of_nonpos (x := (t - 2) * (10 / 9)) (by nlinarith),
    Real.smoothTransition.one_of_one_le (x := (-t - 2) * (10 / 9)) (by nlinarith)]
  ring

/-- The function `Knot.coreParam` has values in `[2, 3]` on `[2, ∞)`. -/
theorem coreParam_mem_of_ge {t : ℝ} (ht : 2 ≤ t) : coreParam t ∈ Icc (2 : ℝ) 3 := by
  rcases le_total t (29 / 10) with h | h
  · unfold coreParam
    rw [Real.smoothTransition.zero_of_nonpos (x := (-t - 2) * (10 / 9)) (by nlinarith)]
    have h0 := Real.smoothTransition.nonneg ((t - 2) * (10 / 9))
    have h1 := Real.smoothTransition.le_one ((t - 2) * (10 / 9))
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 ht)]
    · nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h)]
  · rw [coreParam_of_ge h]
    constructor <;> norm_num

/-- The function `Knot.coreParam` has values in `[-3, -2]` on `(-∞, -2]`. -/
theorem coreParam_mem_of_le {t : ℝ} (ht : t ≤ -2) : coreParam t ∈ Icc (-3 : ℝ) (-2) := by
  rcases le_total (-(29 / 10)) t with h | h
  · unfold coreParam
    rw [Real.smoothTransition.zero_of_nonpos (x := (t - 2) * (10 / 9)) (by nlinarith)]
    have h0 := Real.smoothTransition.nonneg ((-t - 2) * (10 / 9))
    have h1 := Real.smoothTransition.le_one ((-t - 2) * (10 / 9))
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h)]
    · nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 ht)]
  · rw [coreParam_of_le h]
    constructor <;> norm_num

variable {n : ℕ}

/-- **The loop through the core of the band.**  For a Seifert surface `F` in band position there
is a smooth closed curve `c`, of period `2π`, that runs along the straight core
`c t = (0, t, 0)` for `t ∈ [-2, 2]`, lies in `F` for `t ∈ [1, 2π - 1]` and in `F` off the link,
hence off the closed core `(0, y, 0)`, `|y| ≤ 1`, for `t ∈ [2, 2π - 2]`. -/
theorem IsBandPosition.exists_coreLoop {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {i j : Fin n}
    (hpos : IsBandPosition L F i j) (hF : IsSeifertMatrix.IsOrientedSurface L F ν) :
    ∃ c : ℝ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ c ∧ Function.Periodic c (2 * Real.pi) ∧
      (∀ t ∈ Icc (-2 : ℝ) 2, c t = !₂[0, t, 0]) ∧
      (∀ t ∈ Icc (1 : ℝ) (2 * Real.pi - 1), c t ∈ F) ∧
      (∀ t ∈ Icc (2 : ℝ) (2 * Real.pi - 2), c t ∈ F \ L.carrier) ∧
      ∀ s ∈ Icc (2 : ℝ) (2 * Real.pi - 2), ∀ y : ℝ, |y| ≤ 1 → c s ≠ !₂[0, y, 0] := by
  obtain ⟨⟨g, hg⟩, hint, hedge, -, -, -⟩ := hF
  have hconn : IsConnected F := isConnected_iff_connectedSpace.2 hg.connectedSpace
  have hcube : ∀ y : ℝ, |y| ≤ 7 → ∀ k : Fin 3,
      |(!₂[0, y, 0] : EuclideanSpace ℝ (Fin 3)) k| ≤ 7 := by
    intro y h7 k
    fin_cases k
    · simp
    · exact h7
    · simp
  -- the points of the line `x = 0`, `z = 0`
  have hflat : ∀ y : ℝ, 1 ≤ |y| → |y| ≤ 7 → (!₂[0, y, 0] : EuclideanSpace ℝ (Fin 3)) ∈ F := by
    intro y h1 h7
    have hmem : (!₂[0, y, 0] : EuclideanSpace ℝ (Fin 3)) ∈
        {p : EuclideanSpace ℝ (Fin 3) | p 2 = 0 ∧ 1 ≤ |p 1| ∧ ∀ k, |p k| ≤ 7} :=
      ⟨rfl, h1, hcube y h7⟩
    rw [← hpos.surface] at hmem
    exact hmem.1
  have hoff : ∀ y : ℝ, |y| ≠ 1 → |y| ≤ 7 →
      (!₂[0, y, 0] : EuclideanSpace ℝ (Fin 3)) ∉ L.carrier := by
    intro y h1 h7 hmem
    have hmem' : (!₂[0, y, 0] : EuclideanSpace ℝ (Fin 3)) ∈
        L.carrier ∩ {p | ∀ k, |p k| ≤ 7} := ⟨hmem, hcube y h7⟩
    rw [hpos.carrier] at hmem'
    exact h1 hmem'.2.1
  have hgood : ∀ y : ℝ, 2 ≤ |y| → |y| ≤ 3 →
      (!₂[0, y, 0] : EuclideanSpace ℝ (Fin 3)) ∈ F \ L.carrier := fun y h2 h3 =>
    ⟨hflat y (by linarith) (by linarith), hoff y (by linarith) (by linarith)⟩
  -- the return path
  have hP : (!₂[0, 5 / 2, 0] : EuclideanSpace ℝ (Fin 3)) ∈ F \ L.carrier :=
    hgood _ (by rw [abs_of_pos] <;> norm_num) (by rw [abs_of_pos] <;> norm_num)
  have hQ : (!₂[0, -(5 / 2), 0] : EuclideanSpace ℝ (Fin 3)) ∈ F \ L.carrier :=
    hgood _ (by rw [abs_neg, abs_of_pos] <;> norm_num) (by rw [abs_neg, abs_of_pos] <;> norm_num)
  have hpc := isPathConnected_diff_of_isSurfaceWithEdgeAt hconn hint hedge
  have : PathConnectedSpace ↥(F \ L.carrier) := isPathConnected_iff_pathConnectedSpace.1 hpc
  obtain ⟨γ', f, -, hf, hfγ, hf0, hf1, -⟩ := exists_smooth_path L.isClosed_carrier hint
    (PathConnectedSpace.somePath (⟨_, hP⟩ : ↥(F \ L.carrier)) ⟨_, hQ⟩) one_pos
  have hfmem : ∀ t, f t ∈ F \ L.carrier := by
    intro t
    rcases le_or_gt t 0 with h0 | h0
    · rw [hf0 t (by linarith)]
      exact hP
    rcases le_or_gt t 1 with h1 | h1
    · have h := hfγ ⟨t, h0.le, h1⟩
      have h' : f t = (γ' ⟨t, h0.le, h1⟩ : EuclideanSpace ℝ (Fin 3)) := h
      rw [h']
      exact (γ' _).2
    · rw [hf1 t (by linarith)]
      exact hQ
  -- the curve on one period
  have hπ := Real.pi_gt_three
  set κ : ℝ := 2 * Real.pi - 6 with hκ
  have hκ0 : 0 < κ := by linarith
  set c₁ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t =>
    coreParam t • (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) + f ((t - 3) / κ) -
      (!₂[0, 5 / 2, 0] : EuclideanSpace ℝ (Fin 3)) with hc₁
  have hc₁sm : ContDiff ℝ ∞ c₁ :=
    ((contDiff_coreParam.smul contDiff_const).add
      (hf.comp ((contDiff_id.sub contDiff_const).div_const κ))).sub contDiff_const
  have hvec : ∀ y : ℝ, y • (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) = !₂[0, y, 0] := by
    intro y
    ext k
    fin_cases k <;> simp
  have hA : ∀ t : ℝ, t ≤ 3 → c₁ t = !₂[0, coreParam t, 0] := by
    intro t ht
    have h3 : (t - 3) / κ ≤ 1 / 3 :=
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hκ0.le).trans (by norm_num)
    simp only [hc₁]
    rw [hf0 _ h3, add_sub_cancel_right, hvec]
  have hB : ∀ t : ℝ, 29 / 10 ≤ t → c₁ t = f ((t - 3) / κ) := by
    intro t ht
    simp only [hc₁]
    rw [coreParam_of_ge ht, hvec, add_sub_cancel_left]
  -- the periodisation
  have hd0 : ∀ s : ℝ, s ≤ -(29 / 10) / (2 * Real.pi) ∨ -(29 / 10) / (2 * Real.pi) + 1 ≤ s →
      c₁ (2 * Real.pi * s) - (!₂[0, -(5 / 2), 0] : EuclideanSpace ℝ (Fin 3)) = 0 := by
    have h2π : 0 < 2 * Real.pi := by linarith
    rintro s (hs | hs)
    · have ht : 2 * Real.pi * s ≤ -(29 / 10) := by
        rw [le_div_iff₀ h2π] at hs
        linarith
      rw [hA _ (by linarith), coreParam_of_le ht, sub_self]
    · have ht : 2 * Real.pi - 29 / 10 ≤ 2 * Real.pi * s := by
        have h3 : -(29 / 10) / (2 * Real.pi) + 1 = (2 * Real.pi - 29 / 10) / (2 * Real.pi) := by
          field_simp
          ring
        rw [h3, div_le_iff₀ h2π] at hs
        linarith
      have h4 : 2 / 3 ≤ (2 * Real.pi * s - 3) / κ := by
        rw [le_div_iff₀ hκ0]
        simp only [hκ]
        linarith
      rw [hB _ (by linarith), hf1 _ h4, sub_self]
  obtain ⟨μ, hμ, hμp, hμeq, -⟩ := Skein.RelKauffmanCylinder.exists_periodic_eq_of_eq_zero
    (f := fun s : ℝ => c₁ (2 * Real.pi * s) -
      (!₂[0, -(5 / 2), 0] : EuclideanSpace ℝ (Fin 3)))
    ((hc₁sm.comp (contDiff_const.mul contDiff_id)).sub contDiff_const) (le_refl 1) hd0
  have h2π : 0 < 2 * Real.pi := by linarith
  have key : ∀ (t : ℝ) (m : ℤ), -(29 / 10) ≤ t + 2 * Real.pi * m →
      t + 2 * Real.pi * m ≤ 2 * Real.pi - 29 / 10 →
      (!₂[0, -(5 / 2), 0] : EuclideanSpace ℝ (Fin 3)) + μ (t / (2 * Real.pi)) =
        c₁ (t + 2 * Real.pi * m) := by
    intro t m h1 h2
    have e1 : t / (2 * Real.pi) + m = (t + 2 * Real.pi * m) / (2 * Real.pi) := by
      field_simp
    have h3 : -(29 / 10) / (2 * Real.pi) ≤ t / (2 * Real.pi) + m := by
      rw [e1]
      exact div_le_div_of_nonneg_right h1 h2π.le
    have h4 : t / (2 * Real.pi) + m ≤ -(29 / 10) / (2 * Real.pi) + 1 := by
      have h5 : -(29 / 10) / (2 * Real.pi) + 1 = (2 * Real.pi - 29 / 10) / (2 * Real.pi) := by
        field_simp
        ring
      rw [e1, h5]
      exact div_le_div_of_nonneg_right h2 h2π.le
    rw [hμeq _ m h3 h4]
    have e2 : 2 * Real.pi * (t / (2 * Real.pi) + m) = t + 2 * Real.pi * m := by
      field_simp
    rw [e2, add_sub_cancel]
  have key0 : ∀ t : ℝ, -(29 / 10) ≤ t → t ≤ 2 * Real.pi - 29 / 10 →
      (!₂[0, -(5 / 2), 0] : EuclideanSpace ℝ (Fin 3)) + μ (t / (2 * Real.pi)) = c₁ t := by
    intro t h1 h2
    have h := key t 0 (by simpa using h1) (by simpa using h2)
    simpa using h
  have key1 : ∀ t : ℝ, 2 * Real.pi - 29 / 10 ≤ t → t ≤ 4 * Real.pi - 29 / 10 →
      (!₂[0, -(5 / 2), 0] : EuclideanSpace ℝ (Fin 3)) + μ (t / (2 * Real.pi)) =
        c₁ (t - 2 * Real.pi) := by
    intro t h1 h2
    have h := key t (-1) (by push_cast; linarith) (by push_cast; linarith)
    rw [h]
    congr 1
    push_cast
    ring
  -- the part off the link
  have hoffL : ∀ t ∈ Icc (2 : ℝ) (2 * Real.pi - 2),
      (!₂[0, -(5 / 2), 0] : EuclideanSpace ℝ (Fin 3)) + μ (t / (2 * Real.pi)) ∈
        F \ L.carrier := by
    intro t ht
    rcases le_total t (29 / 10) with h1 | h1
    · rw [key0 t (by linarith [ht.1]) (by linarith), hA t (by linarith)]
      obtain ⟨h2, h3⟩ := coreParam_mem_of_ge ht.1
      exact hgood _ (by rw [abs_of_nonneg (by linarith)]; exact h2)
        (by rw [abs_of_nonneg (by linarith)]; exact h3)
    rcases le_total t (2 * Real.pi - 29 / 10) with h2 | h2
    · rw [key0 t (by linarith) h2, hB t h1]
      exact hfmem _
    · rw [key1 t h2 (by linarith [ht.2]), hA _ (by linarith [ht.2])]
      obtain ⟨h3, h4⟩ := coreParam_mem_of_le (t := t - 2 * Real.pi) (by linarith [ht.2])
      exact hgood _ (by rw [abs_of_nonpos (by linarith)]; linarith)
        (by rw [abs_of_nonpos (by linarith)]; linarith)
  refine ⟨fun t => (!₂[0, -(5 / 2), 0] : EuclideanSpace ℝ (Fin 3)) + μ (t / (2 * Real.pi)),
    contDiff_const.add (hμ.comp (contDiff_id.div_const _)), fun t => ?_, fun t ht => ?_,
    fun t ht => ?_, hoffL, fun s hs y hy hsy => ?_⟩
  · show (!₂[0, -(5 / 2), 0] : EuclideanSpace ℝ (Fin 3)) + μ ((t + 2 * Real.pi) / (2 * Real.pi)) =
      (!₂[0, -(5 / 2), 0] : EuclideanSpace ℝ (Fin 3)) + μ (t / (2 * Real.pi))
    have e : (t + 2 * Real.pi) / (2 * Real.pi) = t / (2 * Real.pi) + 1 := by
      field_simp
    rw [e, hμp]
  · show (!₂[0, -(5 / 2), 0] : EuclideanSpace ℝ (Fin 3)) + μ (t / (2 * Real.pi)) = !₂[0, t, 0]
    rw [key0 t (by linarith [ht.1]) (by linarith [ht.2]), hA t (by linarith [ht.2]),
      coreParam_of_mem ht]
  · show (!₂[0, -(5 / 2), 0] : EuclideanSpace ℝ (Fin 3)) + μ (t / (2 * Real.pi)) ∈ F
    rcases le_total t 2 with h1 | h1
    · rw [key0 t (by linarith [ht.1]) (by linarith), hA t (by linarith),
        coreParam_of_mem ⟨by linarith [ht.1], h1⟩]
      exact hflat t (by rw [abs_of_nonneg (by linarith [ht.1])]; exact ht.1)
        (by rw [abs_of_nonneg (by linarith [ht.1])]; linarith)
    rcases le_total t (2 * Real.pi - 2) with h2 | h2
    · exact (hoffL t ⟨h1, h2⟩).1
    · rw [key1 t (by linarith) (by linarith [ht.2]), hA _ (by linarith [ht.2]),
        coreParam_of_mem ⟨by linarith, by linarith [ht.2]⟩]
      exact hflat _ (by rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2])
        (by rw [abs_of_nonpos (by linarith [ht.2])]; linarith)
  · have hmem := hoffL s hs
    have hsy' : (!₂[0, -(5 / 2), 0] : EuclideanSpace ℝ (Fin 3)) + μ (s / (2 * Real.pi)) =
        !₂[0, y, 0] := hsy
    rw [hsy'] at hmem
    rcases hy.lt_or_eq with h1 | h1
    · have hmem' : (!₂[0, y, 0] : EuclideanSpace ℝ (Fin 3)) ∈ F ∩ {p | ∀ k, |p k| ≤ 7} :=
        ⟨hmem.1, hcube y (by linarith)⟩
      rw [hpos.surface] at hmem'
      exact absurd hmem'.2.1 (not_le.2 h1)
    · have hmem' : (!₂[0, y, 0] : EuclideanSpace ℝ (Fin 3)) ∈
          {p : EuclideanSpace ℝ (Fin 3) | p 2 = 0 ∧ |p 1| = 1 ∧ ∀ k, |p k| ≤ 7} :=
        ⟨rfl, h1, hcube y (by linarith)⟩
      rw [← hpos.carrier] at hmem'
      exact hmem.2 hmem'.1

end Knot
