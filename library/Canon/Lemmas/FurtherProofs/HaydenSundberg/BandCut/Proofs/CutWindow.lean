/-
The window in which the band of the fused knot is cut.
-/
import Canon.Lemmas.FurtherProofs.HaydenSundberg.BandCut.Proofs.CutLink

/-!
# The window of the cut

Over a neighbourhood of the window the fused knot consists of two parallel segments with opposite
directions.  So it has a band there, and the top of the band is the knot with its band cut.

## Main results

* `FurtherProofs.HaydenSundberg.hasStrands_ringedKnot`: the two strands.
* `FurtherProofs.HaydenSundberg.isCut_placedLink`: the top of the band.
-/

noncomputable section

open Set Knot Diagram FarFloer.HaydenSundberg TopologicalFour.BallSurfaces
open scoped Manifold InnerProductSpace Topology

namespace FurtherProofs.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Near the window the knot is on one of the two long rows of the band. -/
theorem exists_row_time {τ : ℝ}
    (h0 : |windowCoord cutWindow (knotAt τ 0, knotAt τ 1) 0| ≤ 9 / 8)
    (h1 : |windowCoord cutWindow (knotAt τ 0, knotAt τ 1) 1| ≤ 13 / 8) :
    ∃ k : ℕ, (k = 43 ∨ k = 63) ∧ ∃ σ ∈ Icc (1 / 10 : ℝ) (9 / 10), ∃ z : ℤ, τ = k + σ + z * 68 := by
  obtain ⟨e0, e1⟩ := windowCoord_cutWindow (knotAt τ 0, knotAt τ 1)
  rw [e0, abs_le] at h0
  rw [e1, abs_le] at h1
  obtain ⟨z, k, σ, hk, hσ, rfl⟩ : ∃ (z : ℤ) (k : ℕ) (σ : ℝ), k < 68 ∧ σ ∈ Ico (0 : ℝ) 1 ∧
      τ = k + σ + z * 68 := by
    have h2 := Int.sub_floor_div_mul_nonneg τ (show (0 : ℝ) < 68 by norm_num)
    have h3 := Int.sub_floor_div_mul_lt τ (show (0 : ℝ) < 68 by norm_num)
    refine ⟨⌊τ / 68⌋, _, _, (Nat.floor_lt h2).2 (by exact_mod_cast h3), ⟨?_, ?_⟩,
      (eq_add_of_sub_eq (add_sub_cancel _ _).symm)⟩
    · exact sub_nonneg.2 (Nat.floor_le h2)
    · linarith [Nat.lt_floor_add_one (τ - ⌊τ / 68⌋ * 68)]
  rw [periodic_knotAt.int_mul z] at h0 h1
  have hσ' : σ ∈ Icc (-(1 / 500) : ℝ) (1 + 1 / 500) := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  obtain ⟨ρ, hρ, hd, hn⟩ := exists_norm_knotAt_sub_le k hσ'
  rw [Int.cast_natCast] at hn
  have hn := abs_le.1 ((PiLp.norm_apply_le _ 0).trans hn)
  rw [abs_le] at hd
  rcases knotAt_misses hk hσ' with rfl | rfl | hm
  · refine ⟨43, .inl rfl, σ, ?_, z, rfl⟩
    rw [(lineMap_row ρ).1] at hn
    simp at hn
    constructor <;> linarith
  · refine ⟨63, .inr rfl, σ, ?_, z, rfl⟩
    rw [(lineMap_row ρ).2] at hn
    simp at hn
    constructor <;> linarith
  · rcases hm with h | h | h | h <;> linarith

/-- Near the window the knot runs along one of two parallel lines, in opposite directions. -/
theorem exists_row {θ : ℝ}
    (h0 : |windowCoord cutWindow (ringedKnot 0 θ 0, ringedKnot 0 θ 1) 0| ≤ 9 / 8)
    (h1 : |windowCoord cutWindow (ringedKnot 0 θ 0, ringedKnot 0 θ 1) 1| ≤ 13 / 8) :
    ∃ s x a : ℝ, |s| = 1 ∧ 0 < a ∧ ringedKnot 0 θ = !₂[x, 19 + s, 0] ∧
      deriv (ringedKnot 0) θ = a • !₂[-s, 0, 0] := by
  obtain ⟨τ, rfl⟩ : ∃ τ, polygonAngle 67 τ = θ := ⟨_, polygonAngle_mul_div 67 θ⟩
  obtain ⟨k, hk, σ, hσ, z, rfl⟩ := exists_row_time h0 h1
  have hσ' : σ ∈ Ioo (1 / 1000 : ℝ) (999 / 1000) := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hper := periodic_knotAt.int_mul z
  have hd : deriv knotAt (k + σ + z * 68) = deriv knotAt (k + σ) := by
    rw [← deriv_comp_add_const]
    exact congrArg (deriv · _) (funext hper)
  have hval : ringedKnot 0 (polygonAngle 67 (k + σ + z * 68)) = knotAt (k + σ) := hper _
  have hπ := Real.two_pi_pos
  have hv : deriv (ringedKnot 0) (polygonAngle 67 (k + σ + z * 68)) = (2 * Real.pi / 68)⁻¹ •
      (AffineMap.lineMap (fusedPoint k) (fusedPoint (k + 1)) (1 : ℝ) -
        AffineMap.lineMap (fusedPoint k) (fusedPoint (k + 1)) (0 : ℝ)) := by
    rw [AffineMap.lineMap_apply_one, AffineMap.lineMap_apply_zero,
      eq_inv_smul_iff₀ (by positivity), ← deriv_knotAt, hd]
    exact deriv_knotAt_edge k hσ'
  have hrow := knotAt_row (Ioo_subset_Icc_self hσ')
  rcases hk with rfl | rfl
  · refine ⟨-1, -4 + 50 * σ, (2 * Real.pi / 68)⁻¹ * 50, by simp, by positivity, hval.trans ?_,
      hv.trans ?_⟩
    · exact hrow.1.trans (by norm_num)
    · rw [(lineMap_row 1).1, (lineMap_row 0).1, mul_smul]
      congr 1
      ext i
      fin_cases i <;> simp
  · refine ⟨1, 48 - 54 * σ, (2 * Real.pi / 68)⁻¹ * 54, by simp, by positivity, hval.trans ?_,
      hv.trans ?_⟩
    · exact hrow.2.trans (by norm_num)
    · rw [(lineMap_row 1).2, (lineMap_row 0).2, mul_smul]
      congr 1
      ext i
      fin_cases i <;> simp

/-- The points of these lines are on the knot. -/
theorem mem_carrier_of_row {s x : ℝ} (hs : |s| = 1) (hx : |35 - x| ≤ 3) :
    (!₂[x, 19 + s, 0] : E3) ∈ ringedKnot.carrier := by
  rw [abs_le] at hx
  rcases eq_or_eq_neg_of_abs_eq hs with rfl | rfl
  · have := (knotAt_row (σ := (48 - x) / 54) ⟨by linarith, by linarith⟩).2
    rw [show (!₂[x, 19 + 1, 0] : E3) = knotAt ((63 : ℕ) + (48 - x) / 54) by
      rw [this]; norm_num; ring]
    exact ringedKnot.apply_mem_carrier _ _
  · have := (knotAt_row (σ := (x + 4) / 50) ⟨by linarith, by linarith⟩).1
    rw [show (!₂[x, 19 + -1, 0] : E3) = knotAt ((43 : ℕ) + (x + 4) / 50) by
      rw [this]; norm_num; ring]
    exact ringedKnot.apply_mem_carrier _ _

/-- **The knot has two strands in the window.** -/
theorem hasStrands_ringedKnot : HasStrands ringedKnot cutWindow 0 (1 / 2) ∅ where
  c_pos := by norm_num
  c_lt := by norm_num
  window p hp h0 h1 := by
    obtain ⟨i, θ, rfl⟩ := mem_iUnion.1 hp
    obtain rfl := Subsingleton.elim i 0
    obtain ⟨s, x, -, hs, -, hx, -⟩ := exists_row (h0.trans (by norm_num)) (h1.trans (by norm_num))
    right
    rw [hx, (windowCoord_cutWindow _).1]
    simp [abs_div, hs]
  mem p h1 h0 h2 := by
    rw [(windowCoord_cutWindow _).1, abs_div] at h0
    rw [(windowCoord_cutWindow _).2, abs_div] at h1
    norm_num at h0 h1
    have := mem_carrier_of_row (s := p 1 - 19) (x := p 0) (by linarith) (by linarith)
    convert this using 1
    ext i
    fin_cases i <;> simp [h2]
  velocity i θ h0 h1 h2 := by
    obtain rfl := Subsingleton.elim i 0
    obtain ⟨s, x, a, hs, ha, hx, hd⟩ := exists_row (h0.trans_le (by norm_num))
      (h1.trans (by norm_num))
    refine ⟨a / 2, by positivity, by simp [hd], ?_⟩
    rw [hd, hx, (windowCoord_cutWindow _).1]
    ext i
    fin_cases i <;> simp [vertProj, cutWindow, windowAffine]
    ring

/-- Off the places of the band the placed top of a band is the placed link. -/
theorem sameOff_placedLink {n m : ℕ} {c z : ℝ}
    {e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)} {K₀ L : Link (𝓡 3) E3 n}
    {K : Link (𝓡 3) E3 m} (hL : IsBandWindow L c) (hK : IsWindowTop L c K)
    (hF : ∀ i t, K₀ i t = windowPlacement e z (L i t)) :
    SameOff (placedLink e z K) K₀ (bandPlaces e c) := by
  have hout : ∀ p : E3, (p 0, p 1) ∉ bandPlaces e c →
      c < |(windowPlacement e z).symm p 0| ∨ 3 / 5 < |(windowPlacement e z).symm p 1| := by
    intro p hp
    rw [(symm_windowPlacement_apply p).1, (symm_windowPlacement_apply p).2]
    by_contra h
    rw [not_or, not_lt, not_lt] at h
    exact hp h
  refine ⟨fun x hx => ?_, fun k s i θ hks hs => ?_⟩
  · rw [← symm_mem_carrier_iff (L := K) (fun i t => placedLink_apply e z K i t),
      hK.mem_carrier, hL.mem_windowCarrier_iff_of_outside (p := (_, 1)) (hout x hx),
      symm_mem_carrier_iff hF]
  · obtain ⟨a, ha, had⟩ := hK.outside k s i θ (by simpa [placedLink_apply, hF] using hks) (by
      simpa [placedLink_apply] using hout _ hs)
    refine ⟨a, ha, ?_⟩
    show deriv (fun t => windowPlacement e z (K k t)) s = _
    rw [show (K₀ i : ℝ → E3) = fun t => windowPlacement e z (L i t) from funext (hF i),
      deriv_windowPlacement_comp e z (((L.contDiff i).differentiable (by simp)) θ),
      deriv_windowPlacement_comp e z (((K.contDiff k).differentiable (by simp)) s), had,
      show K k s = L i θ by simpa [placedLink_apply, hF] using hks, map_smul]

/-- **The top of the band in the window is the knot with its band cut.** -/
theorem isCut_placedLink {n : ℕ} {L : Link (𝓡 3) E3 1} {T : Link (𝓡 3) E3 n}
    (hL : IsBandWindow L (1 / 2)) (hT : IsWindowTop L (1 / 2) T)
    (hK : ∀ i t, ringedKnot i t = windowPlacement cutWindow 0 (L i t)) :
    IsCut (placedLink cutWindow 0 T) where
  off := sameOff_placedLink hL hT hK
  turns := hT.hasTurns hL (placedLink_apply _ _ _) _

end FurtherProofs.HaydenSundberg

end
