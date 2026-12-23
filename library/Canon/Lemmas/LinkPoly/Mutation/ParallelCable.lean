/-
Cables of diagrams as diagrams of parallels of knots of the 3-sphere.
-/
import Canon.Lemmas.Diagram.CableMarking
import Canon.Lemmas.Diagram.CableWrithe
import Canon.Lemmas.Knot.PushoffCable
import Canon.Lemmas.Knot.SatelliteFramedTube

/-!
# Cables of diagrams and parallels of knots

In a thin tube along the blackboard framing of a diagram of writhe `f` the parallel pattern with
framing `f` becomes a family of constant points of the band, so the parallel is the blackboard
cable.

## Main results

* `Diagram.PD.IsDiagramOfSphere.cable_of_isParallelLink`: the cable of a diagram with `k` copies
  is a diagram of the parallels of the knot with framing the writhe.
-/

open scoped Manifold ContDiff

namespace Diagram.PD

/-- Turned back `f` times, the parallel pattern with framing `f` consists of constant points. -/
theorem twistMap_neg_parallelPattern (k : ℕ) (f : ℤ) (j : Fin k) (t : ℝ) :
    Knot.Tube.twistMap (-f) (Knot.parallelPattern k f j t) = (t, ((j : ℕ) : ℂ) / k) := by
  simp only [Knot.Tube.twistMap, Knot.parallelPattern]
  refine Prod.ext rfl ?_
  show Complex.exp _ * (_ * Complex.exp _) = _
  rw [mul_left_comm, ← Complex.exp_add]
  push_cast
  rw [show -(f : ℂ) * t * Complex.I + f * t * Complex.I = 0 by ring, Complex.exp_zero, mul_one]

/-- **The cable of a diagram is a diagram of the parallel framed by the writhe.**  Let the code
`P` be a diagram of the knot `K` of the 3-sphere.  The cable of `P` with `k` copies, directed
along `P`, is a diagram of every `k`-parallel of `K` with framing the writhe of `P`. -/
theorem IsDiagramOfSphere.cable_of_isParallelLink {P : PD} {o : P.Orientation}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hP : P.IsDiagramOfSphere o K) {k : ℕ} {oE : (P.cable fun _ => k).Orientation}
    (hoE : ∀ x, oE.out x = o.out ((P.cableTriple (fun _ => k) x.1).1, x.2))
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    (hL : Knot.IsParallelLink (Manifold.sphereOrientation 3) (P.writhe o) K L) :
    (P.cable fun _ => k).IsDiagramOfSphere oE L := by
  obtain ⟨N, hKN, D, hPD, M, hM, hD⟩ := hP
  have hw : P.writhe o = D.writhe := hPD.writhe_eq
  obtain ⟨ε₁, hε₁, h1⟩ := hPD.exists_isDiagramOf_cable hD k hoE
  obtain ⟨ε₂, hε₂, h2⟩ := (horizontalFramed M hD.deriv_horizontal).exists_pos_isPushoffCable k
  obtain ⟨ε₃, hε₃, h3⟩ := Knot.IsSatelliteLink.exists_blackboard_tube hD
  have hc : ∀ i, ContDiff ℝ 1 (M i) := fun i => (M.contDiff i).of_le (by exact_mod_cast le_top)
  have hv : ∀ i, ContDiff ℝ 1 fun t => leftNormal (deriv (M i) t) := fun i =>
    (contDiff_leftNormal (contDiff_infty_iff_deriv.1 (M.contDiff i)).2).of_le
      (by exact_mod_cast le_top)
  obtain ⟨δ, hδ, hinj, hind⟩ := NormalBand.exists_pos_band (c := fun i => M i)
    (v := fun i t => leftNormal (deriv (M i) t)) Real.two_pi_pos hc hv
    (fun i => M.periodic i) (fun i t => congrArg leftNormal (periodic_deriv_link M i t))
    (fun i j s t h => M.injective h)
    (fun i t => (LinearIndependent.pair_iff' (M.deriv_ne_zero i t)).2
      fun a h => leftNormal_ne_smul (hD.deriv_horizontal i t) a h.symm)
  obtain ⟨ε, hε, hle1, hle2, hle3, hleδ⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₁ ∧ ε ≤ ε₂ ∧ ε ≤ ε₃ ∧
      ε * (k + 1) ≤ δ := by
    refine ⟨min (min ε₁ ε₂) (min ε₃ (δ / (k + 1))), by positivity,
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), ?_⟩
    rw [← le_div_iff₀ (by positivity)]
    exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨C, hC⟩ := h2 ε hε hle2
  obtain ⟨C', hC', hLC'⟩ := h3 ε hε hle3 hL (hKN.trans hM.toSphere)
  refine ⟨C', hLC', (h1 ε hε hle1 C hC).of_isotopic ?_⟩
  -- the levels `ε (j + 1)` slide to the levels `ε j / k` inside the band
  set a : ℝ → Fin k → ℝ := fun u j => ε * ((1 - u) * ((j : ℝ) + 1) + u * ((j : ℝ) / k)) with ha
  have hk : ∀ j : Fin k, (0 : ℝ) < k := fun j => Nat.cast_pos.2 j.pos
  have hamem : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ j : Fin k, |a u j| ≤ δ := by
    intro u hu j
    have hj1 : (j : ℝ) + 1 ≤ (k : ℝ) + 1 := by
      have : (j : ℝ) ≤ k := by exact_mod_cast j.isLt.le
      linarith
    have hj2 : (j : ℝ) / k ≤ (k : ℝ) + 1 := by
      have : (j : ℝ) / k ≤ 1 := (div_le_one (hk j)).2 (by exact_mod_cast j.isLt.le)
      linarith
    have h0 : 0 ≤ (1 - u) * ((j : ℝ) + 1) + u * ((j : ℝ) / k) :=
      add_nonneg (mul_nonneg (by linarith [hu.2]) (by positivity))
        (mul_nonneg hu.1 (by positivity))
    simp only [ha]
    rw [abs_of_nonneg (mul_nonneg hε.le h0)]
    refine (mul_le_mul_of_nonneg_left ?_ hε.le).trans hleδ
    nlinarith [hu.1, hu.2]
  have hainj : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i j : Fin k, a u i = a u j → i = j := by
    intro u hu i j h
    have h' : ((i : ℝ) - j) * ((1 - u) + u / k) = 0 := by
      have := mul_left_cancel₀ hε.ne' h
      linear_combination this
    have hpos : 0 < (1 - u) + u / (k : ℝ) := by
      rcases hu.1.eq_or_lt with rfl | h0
      · norm_num
      · exact add_pos_of_nonneg_of_pos (by linarith [hu.2]) (div_pos h0 (hk i))
    have h3 : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) :=
      sub_eq_zero.1 ((mul_eq_zero.1 h').resolve_right hpos.ne')
    exact Fin.ext (by exact_mod_cast h3)
  refine Knot.Link.isotopic_of_curveFamily C C'
    (fun u j t => M 0 t + a u j • leftNormal (deriv (M 0) t)) (fun j => ?_) (fun u _ j t => ?_)
    (fun u hu j t => ?_) (fun u hu i j s t h => ?_) (fun j t => ?_) (fun j t => ?_)
  · exact ((M.contDiff 0).comp contDiff_snd).add
      ((contDiff_const.mul (((contDiff_const.sub contDiff_fst).mul contDiff_const).add
        (contDiff_fst.mul contDiff_const))).smul
        ((contDiff_leftNormal (contDiff_infty_iff_deriv.1 (M.contDiff 0)).2).comp contDiff_snd))
  · show M 0 (t + 2 * Real.pi) + _ • leftNormal (deriv (M 0) (t + 2 * Real.pi)) = _
    rw [M.periodic 0 t, periodic_deriv_link M 0 t]
  · rw [Knot.FramedLink.deriv_add_const_smul_field (M.contDiff 0)
      (contDiff_leftNormal (contDiff_infty_iff_deriv.1 (M.contDiff 0)).2)]
    simpa using (hind 0 t _ (hamem u hu j)).ne_zero 0
  · obtain ⟨-, hl, hn⟩ := hinj 0 0 s t _ _ (hamem u hu i) (hamem u hu j) h
    exact ⟨hainj u hu i j hl, hn⟩
  · rw [hC j t]
    simp [ha]
  · rw [hC' j t, ← hw, twistMap_neg_parallelPattern]
    simp [ha, Knot.parallelPattern]

end Diagram.PD
