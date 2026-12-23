/-
The gauge of a turned rectangle.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.EndRates
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.Ends
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.ShiftedGauge
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# The gauge of a turned rectangle

A gauge of a rectangle of the dual height with the shift `n`, followed by `n` whole turns, read
through the turn in a chart family of the turned rectangle, is a gauge of the turned quadruple
with the same shift: the turn permutes the edges and the ends cyclically and in the coordinates of
the ends tends to affine maps of the abscissa.

## Main results

* `FloerTheory.RectangleSigns.exists_turnEndMap_chart`: the turn deep in each end.
* `FloerTheory.RectangleSigns.IsRectangleGauge.turned`: **the turned gauge**.
-/

open Complex (equivRealProdCLM)
open Set Filter Metric HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open FloerAnalysis.IndexBridge FloerAnalysis.GLUB FarFloer.Signs
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {k : ℝ}

/-- Where the variable of an end is small the turn is smooth in the coordinate. -/
theorem contDiffOn_turnEndMap (k : ℝ) (j : Fin 4) :
    ContDiffOn ℝ ∞ (holoMap (turnEndMap k j))
      {w | ‖turnEndVar k j (equivRealProdCLM.symm w)‖ < 1} := by
  have hc : Continuous (turnEndVar k j) := by
    fin_cases j <;> simp [turnEndVar] <;> (try unfold cornerExp) <;> fun_prop
  have hd : DifferentiableOn ℂ (turnEndMap k j) {z | ‖turnEndVar k j z‖ < 1} := fun z hz =>
    (hasDerivAt_turnEndMap j hz).differentiableAt.differentiableWithinAt
  exact equivRealProdCLM.contDiff.comp_contDiffOn
    (((hd.contDiffOn (isOpen_lt hc.norm continuous_const)).restrict_scalars ℝ).comp
      equivRealProdCLM.symm.contDiff.contDiffOn fun w hw => hw)

/-- A set deep in an end holds all times beyond a bound. -/
theorem exists_rectangleEndTimes_subset {S : Set ℝ} {j : Fin 4} (hS : S ∈ rectangleEndFilter j) :
    ∃ M, rectangleEndTimes M j ⊆ S := by
  have hb : S ∈ (atBot : Filter ℝ) → ∃ M, Iio (-M) ⊆ S := fun h => by
    obtain ⟨a, ha⟩ := mem_atBot_sets.1 h
    exact ⟨-a, fun t ht => ha t (by simpa using le_of_lt (by simpa using ht))⟩
  fin_cases j
  · exact hb hS
  · exact hb hS
  · exact hb hS
  · obtain ⟨a, ha⟩ := mem_atTop_sets.1 (show S ∈ (atTop : Filter ℝ) from hS)
    exact ⟨a, fun t ht => ha t (le_of_lt ht)⟩

/-- **The turn deep in each end**: a smooth map of the coordinates that tends, with its
derivative, to the affine map of the abscissa. -/
theorem exists_turnEndMap_chart (hk : 0 < k) (j : Fin 4) :
    ∃ U : Set ℝ, IsOpen U ∧ U ∈ rectangleEndFilter j ∧
      (∀ w ∈ Icc (0 : ℝ) 1 ×ˢ U, (holoMap (turnEndMap k j) w).1 ∈ Icc (0 : ℝ) 1 ∧
        holoMap (turnStrip k) (rectangleEndLine k j w) =
          rectangleEndLine (dualHeight k) (j + 1) (holoMap (turnEndMap k j) w)) ∧
      ContDiffOn ℝ ∞ (holoMap (turnEndMap k j)) (Icc (0 : ℝ) 1 ×ˢ U) ∧
      ∀ s ∈ Icc (0 : ℝ) 1,
        Tendsto (holoMap (turnEndMap k j)) (rectangleEndNhds j s)
          (rectangleEndNhds (j + 1) (turnEndSign j * s + turnEndConst j)) ∧
        Tendsto (fderivWithin ℝ (holoMap (turnEndMap k j)) strip) (rectangleEndNhds j s)
          (𝓝 (planeMul (turnEndSign j : ℂ))) := by
  have hK : Tendsto (fun _ : Unit => k) (pure ()) (𝓝 k) := tendsto_const_nhds
  have hu : ∀ m : Filter (ℝ × ℝ),
      Tendsto (fun w : ℝ × ℝ => ((), w)) m ((pure () : Filter Unit) ×ˢ m) := fun m =>
    (tendsto_pure.2 (Eventually.of_forall fun _ => rfl)).prodMk tendsto_id
  obtain ⟨P, hP, S, hS, hPS⟩ := eventually_prod_iff.1
    ((hu _).eventually (eventually_turnEndVar_lt (n := 𝓟 (Icc (0 : ℝ) 1)) hK hk j))
  obtain ⟨M, hM⟩ := exists_rectangleEndTimes_subset hS
  obtain ⟨hUo, hUl, -⟩ := rectangleEndTimes_mem M j
  have hv : ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ rectangleEndTimes M j,
      ‖turnEndVar k j (equivRealProdCLM.symm w)‖ < 1 - Real.exp (-(π * k)) := fun w hw =>
    (hPS (eventually_principal.1 hP w.1 hw.1) (hM hw.2)).2
  have hv1 : ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ rectangleEndTimes M j,
      ‖turnEndVar k j (equivRealProdCLM.symm w)‖ < 1 := fun w hw =>
    (hv w hw).trans (by linarith [Real.exp_pos (-(π * k))])
  have hline := fun w (hw : w ∈ Icc (0 : ℝ) 1 ×ˢ rectangleEndTimes M j) =>
    turnEndMap_line hk j hw.1 (hv w hw)
  refine ⟨_, hUo, hUl, hline, (contDiffOn_turnEndMap k j).mono hv1, fun s hs => ?_⟩
  have hin : ∀ᶠ w in rectangleEndNhds j s, w ∈ Icc (0 : ℝ) 1 ×ˢ rectangleEndTimes M j :=
    prod_mem_prod self_mem_nhdsWithin hUl
  obtain ⟨him, hre⟩ := tendsto_turnEndMap (n := 𝓝[Icc (0 : ℝ) 1] s) hK hk j
  refine ⟨Tendsto.prodMk ?_ (him.comp (hu _) |>.congr fun w => rfl), ?_⟩
  · refine tendsto_nhdsWithin_iff.2 ⟨?_, hin.mono fun w hw => (hline w hw).1⟩
    have h1 : Tendsto (fun w : ℝ × ℝ => w.1) (rectangleEndNhds j s) (𝓝 s) :=
      tendsto_fst.mono_right nhdsWithin_le_nhds
    have := (hre.comp (hu _)).add ((h1.const_mul (turnEndSign j)).add_const (turnEndConst j))
    rw [zero_add] at this
    exact this.congr fun w => by simp
  · refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ =>
      norm_nonneg _) ?_ (by simpa [rectangleEndNhds] using (tendsto_iff_norm_sub_tendsto_zero.1
        ((tendsto_turnEndRate (n := 𝓝[Icc (0 : ℝ) 1] s) hK j).comp (hu _))).const_mul (2 : ℝ)))
    filter_upwards [hin] with w hw
    rw [(hasFDerivAt_holoMap (hasDerivAt_turnEndMap j (hv1 w hw))).hasFDerivWithinAt
      (s := strip) |>.fderivWithin
      (((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ) w ⟨hw.1, trivial⟩)]
    rw [show planeMul (turnEndRate k j (equivRealProdCLM.symm w)) - planeMul (turnEndSign j : ℂ) =
      planeMul (turnEndRate k j (equivRealProdCLM.symm w) - turnEndSign j) from
        ContinuousLinearMap.ext fun u => Prod.ext
          (by simp [planeMul_apply]; ring) (by simp [planeMul_apply]; ring)]
    exact Punctured.norm_planeMul_le _

/-- **The turn moves each edge to the next one.** -/
theorem isRectangleEdge_turn (hk : 0 < k) {i : Fin 4} {p : ℝ × ℝ} (hp : IsRectangleEdge k i p) :
    IsRectangleEdge (dualHeight k) (i + 1) (holoMap (turnStrip k) p) := by
  have hm := rectangleStrip_eq k ▸ (hp.mem hk).1
  obtain ⟨s, t⟩ := p
  fin_cases i <;> simp [IsRectangleEdge] at hp ⊢
  · subst hp
    exact (turnStrip_edges hk).1
  all_goals obtain ⟨rfl, ht⟩ := hp
  · obtain ⟨h1, -, -⟩ := (turnStrip_edges hk).2 hm
    exact h1 ht
  · obtain ⟨-, h2, -⟩ := (turnStrip_edges hk).2 hm
    exact h2 ht.1 ht.2
  · obtain ⟨-, -, h3⟩ := (turnStrip_edges hk).2 hm
    exact h3 ht

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Ta Tb Tc Td : Set X}

/-- Frames in the other order at a common point, the negated angle read backwards. -/
theorem reversed_rotation (G : FramedTori (d := d) Ta Tb) {q : X} (hq : q ∈ Ta ∩ Tb) (t : ℝ) :
    (G.frameα q).restrictScalars ℝ * TR.endRotation (-G.angle q) t =
      (G.frameβ q).restrictScalars ℝ * TR.endRotation (G.angle q) (-1 * t + 1) := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [mul_apply_eq_comp, ContinuousLinearMap.coe_restrictScalars', G.rotation q hq]
  congr 1
  ext i
  simp only [TR.endRotation_apply, Pi.neg_apply, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

variable {x y z v : X} {Φ Φ' : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ Ψ' : (ℝ × ℝ) × X → Fin d → ℂ}
  {V V' : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W W' : Set ((ℝ × ℝ) × X)} {ρ ρ' R R' : ℝ}
  {F : FramedQuadruple (d := d) Ta Tb Tc Td} {n : ℤ} {f f' : ℝ × ℝ → Fin d → ℂ}
  {G : ℝ × ℝ → RealLinearMaps d}

/-- The turned quadruple has the frame of the next edge. -/
theorem edgeFrame_turned (F : FramedQuadruple (d := d) Ta Tb Tc Td) {i : Fin 4} {q : X}
    (hq : q ∈ ![Tb, Tc, Td, Ta] i) : F.turned.edgeFrame i q = F.edgeFrame (i + 1) q := by
  fin_cases i
  exacts [F.abc.frame_β q hq, F.abc.frame_γ q hq, F.frame_d q hq, rfl]

/-- **The turned gauge.** -/
theorem IsRectangleGauge.turned (hk : 1 / 5 ≤ k) (hk' : 1 / 5 ≤ dualHeight k)
    (hG : IsRectangleGauge F (dualHeight k) Φ x y z v n f G)
    (H : IsRectangleChart Ta Tb Tc Td (dualHeight k) x y z v Φ Ψ V W ρ R)
    (H' : IsRectangleChart Tb Tc Td Ta k y z v x Φ' Ψ' V' W' ρ' R')
    (hx : x ∈ Ta ∩ Tb) (hv : v ∈ Ta ∩ Td)
    (hf : ∀ p ∈ rectangleStrip (dualHeight k), f p ∈ ball (0 : Fin d → ℂ) ρ)
    (hf' : ∀ p ∈ rectangleStrip k, f' p ∈ ball (0 : Fin d → ℂ) ρ')
    (hfr' : ∀ p ∈ rectangleStrip k, p.1 = 0 ∨ p.1 = 1 → f' p ∈ realVectors d)
    (hfs : ContDiffOn ℝ ∞ f (rectangleStrip (dualHeight k))) {K κ : ℝ} (hκ : 0 < κ)
    (hfd : Punctured.HasPuncturedDecay ({0, dualHeight k} : Finset ℝ) K κ f)
    (he : ∀ p ∈ rectangleStrip k,
      Φ' (p, f' p) = Φ (holoMap (turnStrip k) p, f (holoMap (turnStrip k) p))) :
    IsRectangleGauge F.turned k Φ' y z v x n f' fun p =>
      turnField Φ Ψ' ((p, holoMap (turnStrip k) p), f (holoMap (turnStrip k) p)) *
        (G (holoMap (turnStrip k) p) * rotationField d n (holoMap (turnStrip k) p)) := by
  have hk0 : 0 < k := pos_of_fifth_le hk
  obtain ⟨O, g, hO, hsub, hg, hge⟩ := exists_extension_turnStrip k
  refine IsRectangleGauge.read_change (T := holoMap (turnStrip k)) (σ := fun i => i + 1)
    (e := fun j => j + 1) (a := turnEndSign) (c := turnEndConst) H H'
    (hG.mul_rotationField hk' H) hf hf' hfs hκ hfd ?_ ?_ he (fun i p hi => ?_)
    (fun j => by fin_cases j <;> rfl) (fun j t ht => ?_) (fun j t => ?_) fun j => ?_
  · rw [rectangleStrip_eq]
    exact (hg.mono hsub).congr fun p hp => (hge hp).symm
  · rw [rectangleStrip_eq, rectangleStrip_eq]
    exact mapsTo_turnStrip_puncturedStrip hk0
  · refine ⟨isRectangleEdge_turn hk0 hi, ?_⟩
    obtain ⟨hp, hpe⟩ := hi.mem hk0
    rw [(F.frames_shifted (-n) x y z v).1]
    exact edgeFrame_turned F (mem_of_isRectangleEdge H' hi (hf' p hp) (hfr' p hp hpe))
  · fin_cases j <;> simp [turnEndSign, turnEndConst] <;> constructor <;> linarith [ht.1, ht.2]
  · rw [(F.frames_shifted (-n) x y z v).2, FramedQuadruple.angles_shifted,
      FramedQuadruple.angles_turned]
    fin_cases j
    · simp [turnEndSign, turnEndConst, FramedQuadruple.endFrames]
      rfl
    · simp [turnEndSign, turnEndConst, FramedQuadruple.endFrames]
      rfl
    · have h0 : shiftEnd 0 (F.acd.ac.angle v) = F.acd.ac.angle v := by
        funext i
        simp [shiftEnd]
      simp [turnEndSign, turnEndConst, FramedQuadruple.endFrames, h0]
      exact reversed_rotation F.acd.ac hv t |>.trans (by simp)
    · have h0 : shiftEnd n (-F.abc.ab.angle x) = -shiftEnd (-n) (F.abc.ab.angle x) := by
        funext i
        simp only [shiftEnd, Pi.neg_apply]
        split_ifs <;> push_cast <;> ring
      simp [turnEndSign, turnEndConst, FramedQuadruple.endFrames, h0]
      exact reversed_rotation (shiftAngle F.abc.ab (-n)) hx t |>.trans (by simp [shiftAngle])
  · obtain ⟨U, hUo, hUl, hline, hQs, hQ⟩ := exists_turnEndMap_chart hk0 j
    exact ⟨_, U, planeMul (turnEndSign j : ℂ), hUo, hUl, hline, hQs,
      fun u => by simp [planeMul_apply, mul_comm], hQ⟩

end FloerTheory.RectangleSigns

end
