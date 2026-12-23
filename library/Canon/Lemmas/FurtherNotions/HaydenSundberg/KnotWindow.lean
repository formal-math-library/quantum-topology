/-
The two bands on one rounding of the polygon of the knot of Hayden and Sundberg.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.WindowFrame
import Canon.Lemmas.FurtherNotions.HaydenSundberg.KnotDrawing

/-!
# The windows of the two bands

A knot close to the polygon `FurtherNotions.HaydenSundberg.knotPoint`, with the corners rounded, has
two antiparallel strands in the window of each of the two bands.

## Main definitions and results

* `FurtherNotions.HaydenSundberg.bandMap`: the window of a band in the plane.
* `FurtherNotions.HaydenSundberg.isBandPair_placedLink`: the strands.
-/

open Set Diagram Diagram.IntPolygons FarFloer.HaydenSundberg TopologicalFour.BallSurfaces

open scoped Manifold

noncomputable section

namespace FurtherNotions.HaydenSundberg

/-- The directions of the window number `i`. -/
def bandLinear (i : Fin 2) : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := ![!₂[7 * v 0, 2 * v 1], !₂[-(2 * v 1), 7 * v 0]] i
  invFun v := ![!₂[v 0 / 7, v 1 / 2], !₂[v 1 / 7, -v 0 / 2]] i
  map_add' v w := by
    fin_cases i <;> ext k <;> fin_cases k <;> simp <;> ring
  map_smul' a v := by
    fin_cases i <;> ext k <;> fin_cases k <;> simp <;> ring
  left_inv v := by
    fin_cases i <;> ext k <;> fin_cases k <;> simp
  right_inv v := by
    fin_cases i <;> ext k <;> fin_cases k <;> simp <;> ring

/-- The window number `i`: the square `[-1, 1]²` is mapped around the band. -/
def bandMap (i : Fin 2) : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (bandLinear i).toAffineEquiv.trans (AffineEquiv.constVAdd ℝ _ !₂[18, 22])

/-- The coordinates of a point of space in the window number `i`. -/
theorem windowPlacement_symm_bandMap (i : Fin 2) (z : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    windowPlacement (bandMap i).symm (-z) x = point (![x 0 - 18, x 1 - 22] i / 7)
      (![x 1 - 22, 18 - x 0] i / 2) (x 2 - z) := by
  have h : (bandMap i).symm (vertProj x) = (bandLinear i).symm (vertProj x - !₂[18, 22]) := by
    rw [AffineEquiv.symm_apply_eq]
    simp [bandMap]
  show pointOver ((bandMap i).symm (vertProj x)) (x 2 + -z) = _
  rw [h, ← sub_eq_add_neg, pointOver]
  fin_cases i <;> simp [bandLinear, vertProj]

/-- A link moved back to the window and placed again. -/
theorem placedLink_placedLink_symm (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (z : ℝ) {n : ℕ} (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    placedLink e z (placedLink e.symm (-z) L) = L := by
  refine Knot.Link.ext fun i t => ?_
  rw [placedLink_apply, placedLink_apply]
  conv_rhs => rw [← (windowPlacement e z).apply_symm_apply (L i t)]
  congr 1

/-- The coordinates of a point of the polygon in the window number `i`. -/
theorem bandCoords_polygonPoint (i : Fin 2) (j : Fin 86) (x : ℝ) :
    let P := polygonPoint (vertices 1 knotPoint) (⟨0, j⟩, x)
    ![P 0 - 18, P 1 - 22] i = (1 - x) * bandAcross i (knotPoint 0 j) +
        x * bandAcross i (knotPoint 0 (j + 1)) ∧
      ![P 1 - 22, 18 - P 0] i = (1 - x) * bandAlong i (knotPoint 0 j) +
        x * bandAlong i (knotPoint 0 (j + 1)) ∧
      P 2 = (1 - x) * (knotPoint 0 j).2.2 + x * (knotPoint 0 (j + 1)).2.2 := by
  intro P
  obtain ⟨h0, h1, h2⟩ := point_eq (s := 1) (u := knotPoint) ⟨0, j⟩ x
  have e0 : P 0 = 1 * ((1 - x) * (knotPoint 0 j).1 + x * (knotPoint 0 (j + 1)).1) := h0
  have e1 : P 1 = 1 * ((1 - x) * (knotPoint 0 j).2.1 + x * (knotPoint 0 (j + 1)).2.1) := h1
  have e2 : P 2 = 1 * ((1 - x) * (knotPoint 0 j).2.2 + x * (knotPoint 0 (j + 1)).2.2) := h2
  rw [e0, e1, e2, one_mul, one_mul, one_mul]
  refine ⟨?_, ?_, rfl⟩ <;> fin_cases i <;> simp [bandAcross, bandAlong] <;> ring

/-- **The two strands at a band.** -/
theorem isBandPair_placedLink (i : Fin 2)
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} {r : ℝ}
    (hL : IsRounding (vertices 1 knotPoint) L r)
    (hn : ∀ j t, ‖L j t - polygonLoop (vertices 1 knotPoint j) t‖ ≤ 1 / 4) :
    IsBandPair (placedLink (bandMap i).symm (-(bandHeight i : ℝ)) L) (6 / 7)
      (polygonAngle 85 ((bandEdge i 0 : ℕ) + 1 / 2)) (polygonAngle 85 ((bandEdge i 1 : ℕ) + 1 / 2))
      (215 / Real.pi) (215 / Real.pi) := by
  have hπ := Real.pi_pos
  -- the points of the two edges
  have hpt : ∀ k : Fin 2, ∀ x : ℝ,
      let P := polygonPoint (vertices 1 knotPoint) (⟨0, bandEdge i k⟩, x)
      windowPlacement (bandMap i).symm (-(bandHeight i : ℝ)) P =
        point (![6 / 7, -(6 / 7)] k) (![5 * (x - 1 / 2), -(5 * (x - 1 / 2))] k) 0 := by
    intro k x P
    obtain ⟨h0, h1, h2⟩ := bandCoords_polygonPoint i (bandEdge i k) x
    obtain ⟨⟨a0, a1, a2⟩, b0, b1, b2⟩ := bandEdge_spec i k
    rw [windowPlacement_symm_bandMap, h0, h1, h2, a0, a1, a2, b0, b1, b2]
    fin_cases k <;> ext l <;> fin_cases l <;> simp <;> ring
  have hstr : ∀ k : Fin 2, ∀ x ∈ Icc (1 / 8 : ℝ) (7 / 8),
      placedLink (bandMap i).symm (-(bandHeight i : ℝ)) L 0
          (polygonAngle 85 ((bandEdge i k : ℕ) + x)) =
        point (![6 / 7, -(6 / 7)] k) (![5 * (x - 1 / 2), -(5 * (x - 1 / 2))] k) 0 := by
    intro k x hx
    have := hL.apply_polygonPlace (p := (⟨0, bandEdge i k⟩, x))
      ⟨by linarith [hL.lt, hx.1], by linarith [hL.lt, hx.2]⟩
    rw [← hpt, placedLink_apply]
    exact congrArg _ this
  have hang : ∀ (k : Fin 2) (s : ℝ), polygonAngle 85 ((bandEdge i k : ℕ) + 1 / 2) + s =
      polygonAngle 85 ((bandEdge i k : ℕ) + (1 / 2 + 43 * s / Real.pi)) := by
    intro k s
    unfold polygonAngle
    field_simp
    ring
  have hs : ∀ s : ℝ, |215 / Real.pi * s| ≤ 3 / 2 →
      1 / 2 + 43 * s / Real.pi ∈ Icc (1 / 8 : ℝ) (7 / 8) ∧
        5 * (1 / 2 + 43 * s / Real.pi - 1 / 2) = 215 / Real.pi * s := by
    intro s hs
    have e : 215 / Real.pi * s = 5 * (43 * s / Real.pi) := by ring
    rw [e] at hs ⊢
    obtain ⟨h1, h2⟩ := abs_le.1 hs
    exact ⟨⟨by linarith, by linarith⟩, by ring⟩
  refine ⟨by norm_num, by norm_num, by positivity, by positivity, fun s h => ?_, fun s h => ?_,
    fun x hx h0 h1 => ?_, ?_, ?_⟩
  · rw [hang, hstr 0 _ (hs s h).1]
    simp only [Matrix.cons_val_zero]
    rw [(hs s h).2]
  · rw [hang, hstr 1 _ (hs s h).1]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [(hs s h).2]
  · obtain ⟨i', θ, rfl⟩ := (TopologicalFour.BallSurfaces.mem_carrier_iff _).1 hx
    obtain rfl := Subsingleton.elim i' 0
    obtain ⟨t, rfl⟩ : ∃ t, polygonAngle 85 t = θ := ⟨_, polygonAngle_mul_div 85 θ⟩
    have hnear := hn 0 (polygonAngle 85 t)
    rw [show polygonLoop (vertices 1 knotPoint 0) (polygonAngle 85 t) =
      polygonPoint (vertices 1 knotPoint) (⟨0, polygonEdgeAt 85 t⟩, Int.fract t) from
        polygonLoop_polygonAngle_eq_polygonPoint (m := knotSize) _ 0 t] at hnear
    have hstraight : Int.fract t ∈ Icc (1 / 8 : ℝ) (7 / 8) → L 0 (polygonAngle 85 t) =
        polygonPoint (vertices 1 knotPoint) (⟨0, polygonEdgeAt 85 t⟩, Int.fract t) := fun h =>
      hL.apply_eq_polygonPoint 0 ⟨by linarith [hL.lt, h.1], by linarith [hL.lt, h.2]⟩
    have hf0 := Int.fract_nonneg t
    have hf1 := (Int.fract_lt_one t).le
    generalize polygonEdgeAt 85 t = j at *
    generalize Int.fract t = f at *
    obtain ⟨c0, c1, -⟩ := bandCoords_polygonPoint i j f
    rw [placedLink_apply] at h0 h1 ⊢
    generalize hPdef : polygonPoint (vertices 1 knotPoint) (⟨0, j⟩, f) = P at *
    generalize L 0 (polygonAngle 85 t) = q at *
    have hco : ∀ l : Fin 3, |q l - P l| ≤ 1 / 4 := fun l =>
      (PiLp.norm_apply_le (q - P) l).trans hnear
    have h2 := abs_le.1 (hco 0)
    have h3 := abs_le.1 (hco 1)
    have hAB : |![P 0 - 18, P 1 - 22] i| < 8 ∧ |![P 1 - 22, 18 - P 0] i| ≤ 13 / 4 := by
      rw [windowPlacement_symm_bandMap] at h0 h1
      have h0' := abs_le.1 h0
      have h1' := abs_le.1 h1
      fin_cases i <;> simp at h0' h1' ⊢ <;> rw [abs_lt, abs_le] <;>
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    rw [c0, c1] at hAB
    obtain ⟨hA, hB⟩ := hAB
    have hA' := abs_lt.1 hA
    have hB' := abs_le.1 hB
    have hedge : ∀ k, j = bandEdge i k →
        windowPlacement (bandMap i).symm (-(bandHeight i : ℝ)) q 2 = 0 ∧
          |windowPlacement (bandMap i).symm (-(bandHeight i : ℝ)) q 0| = 6 / 7 := by
      rintro k rfl
      obtain ⟨⟨-, a1, -⟩, -, b1, -⟩ := bandEdge_spec i k
      rw [a1, b1] at hB'
      rw [hstraight, ← hPdef, hpt]
      · fin_cases k <;> simp [abs_of_pos]
      · fin_cases k <;> simp at hB' <;> constructor <;> linarith
    rcases bandEdge_apart i j with h | h | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact hedge 0 h
    · exact hedge 1 h
    all_goals
      refine absurd ?_ (lt_irrefl (0 : ℝ))
      have h4 := (Int.cast_le (R := ℝ)).2 h
      have h5 := (Int.cast_le (R := ℝ)).2 h'
      push_cast at h4 h5
      nlinarith
  · have h1 : ((bandEdge i 0 : ℕ) : ℝ) + 1 ≤ (bandEdge i 1 : ℕ) := by
      exact_mod_cast (by decide : ∀ i, (bandEdge i 0 : ℕ) + 1 ≤ bandEdge i 1) i
    unfold polygonAngle
    rw [← sub_nonneg]
    have e : 2 * Real.pi * (((bandEdge i 1 : ℕ) : ℝ) + 1 / 2) / ((85 : ℕ) + 1) -
        3 / 2 / (215 / Real.pi) - (2 * Real.pi * (((bandEdge i 0 : ℕ) : ℝ) + 1 / 2) /
          ((85 : ℕ) + 1) + 3 / 2 / (215 / Real.pi)) =
        Real.pi / 43 * (((bandEdge i 1 : ℕ) : ℝ) - (bandEdge i 0 : ℕ) - 3 / 5) := by
      field_simp
      ring
    rw [e]
    exact mul_nonneg (by positivity) (by linarith)
  · have h1 : ((bandEdge i 1 : ℕ) : ℝ) ≤ (bandEdge i 0 : ℕ) + 85 := by
      exact_mod_cast (by decide : ∀ i, (bandEdge i 1 : ℕ) ≤ bandEdge i 0 + 85) i
    unfold polygonAngle
    rw [← sub_nonneg]
    have e : 2 * Real.pi * (((bandEdge i 0 : ℕ) : ℝ) + 1 / 2) / ((85 : ℕ) + 1) + 2 * Real.pi -
        3 / 2 / (215 / Real.pi) - (2 * Real.pi * (((bandEdge i 1 : ℕ) : ℝ) + 1 / 2) /
          ((85 : ℕ) + 1) + 3 / 2 / (215 / Real.pi)) =
        Real.pi / 43 * (((bandEdge i 0 : ℕ) : ℝ) + 85 + 2 / 5 - (bandEdge i 1 : ℕ)) := by
      field_simp
      ring
    rw [e]
    exact mul_nonneg (by positivity) (by linarith)

end FurtherNotions.HaydenSundberg

end
