/-
The gauge of a rectangle turned twice.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.CornerRotation
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.DoubleTurn
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.Potential
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.TurnedGauge

/-!
# The gauge of a rectangle turned twice

Two turns exchange the two infinite ends with the two punctures, so the upper end becomes the end
at the origin.  A gauge with the shift `n`, followed by the rotation between the origin and the
upper end, has the shift at the origin and none at the upper end; read through the double turn it
is a gauge of the quadruple turned twice with the shift `n` again.

## Main definitions

* `FloerTheory.RectangleSigns.FramedQuadruple.middleShifted`: the angle at the origin shifted.

## Main results

* `FloerTheory.RectangleSigns.exists_doubleTurnEndMap_chart`: two turns deep in each end.
* `FloerTheory.RectangleSigns.IsRectangleGauge.doubleTurned`: **the gauge turned twice**.
-/

open Complex (equivRealProdCLM)
open Set Filter Metric HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open FloerAnalysis.IndexBridge FloerAnalysis.GLUB FarFloer.Signs
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {H : ℝ}

/-- The sign of the derivative of two turns in each end. -/
def doubleEndSign : Fin 4 → ℝ :=
  ![1, -1, 1, -1]

/-- The constant of the abscissa of two turns in each end. -/
def doubleEndConst : Fin 4 → ℝ :=
  ![0, 1, 0, 1]

/-- Two affine maps of the abscissas compose to that of two turns. -/
theorem turnEndSign_comp (j : Fin 4) (s : ℝ) :
    turnEndSign (j + 1) * turnEndSign j = doubleEndSign j ∧
      turnEndSign (j + 1) * (turnEndSign j * s + turnEndConst j) + turnEndConst (j + 1) =
        doubleEndSign j * s + doubleEndConst j := by
  fin_cases j <;> simp [turnEndSign, turnEndConst, doubleEndSign, doubleEndConst]

/-- **Two turns deep in each end**: a smooth map of the coordinates to those of the opposite end
that tends, with its derivative, to the affine map of the abscissa. -/
theorem exists_doubleTurnEndMap_chart (hH : 0 < H) (j : Fin 4) :
    ∃ (Q : ℝ × ℝ → ℝ × ℝ) (U : Set ℝ), IsOpen U ∧ U ∈ rectangleEndFilter j ∧
      (∀ w ∈ Icc (0 : ℝ) 1 ×ˢ U, (Q w).1 ∈ Icc (0 : ℝ) 1 ∧
        holoMap (doubleTurn H) (rectangleEndLine H j w) = rectangleEndLine H (j + 2) (Q w)) ∧
      ContDiffOn ℝ ∞ Q (Icc (0 : ℝ) 1 ×ˢ U) ∧
      ∀ s ∈ Icc (0 : ℝ) 1,
        Tendsto Q (rectangleEndNhds j s)
          (rectangleEndNhds (j + 2) (doubleEndSign j * s + doubleEndConst j)) ∧
        Tendsto (fderivWithin ℝ Q strip) (rectangleEndNhds j s)
          (𝓝 (planeMul (doubleEndSign j : ℂ))) := by
  have hD := dualHeight_pos hH
  obtain ⟨U₁, hU₁o, hU₁, hl₁, hs₁, ht₁⟩ := exists_turnEndMap_chart hH j
  obtain ⟨U₂, hU₂o, hU₂, hl₂, hs₂, ht₂⟩ := exists_turnEndMap_chart hD (j + 1)
  rw [dualHeight_dualHeight hH, show j + 1 + 1 = j + 2 by fin_cases j <;> rfl] at hl₂
  rw [show j + 1 + 1 = j + 2 by fin_cases j <;> rfl] at ht₂
  set Q₁ := holoMap (turnEndMap H j) with hQ₁
  set Q₂ := holoMap (turnEndMap (dualHeight H) (j + 1)) with hQ₂
  have hU₂' : ∀ᶠ w in 𝓟 (Icc (0 : ℝ) 1) ×ˢ rectangleEndFilter j, (Q₁ w).2 ∈ U₂ :=
    (tendsto_principal_prod_of_forall (A := fun w => (Q₁ w).2) (y := rectangleEndFilter (j + 1))
      fun s hs => tendsto_snd.comp (ht₁ s hs).1).eventually hU₂
  obtain ⟨A, hA, S, hS, hAS⟩ := eventually_prod_iff.1 hU₂'
  obtain ⟨M, hM⟩ := exists_rectangleEndTimes_subset hS
  obtain ⟨hMo, hMl, -⟩ := rectangleEndTimes_mem M j
  set U := U₁ ∩ rectangleEndTimes M j
  have hm : ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ U,
      w ∈ Icc (0 : ℝ) 1 ×ˢ U₁ ∧ Q₁ w ∈ Icc (0 : ℝ) 1 ×ˢ U₂ := fun w hw =>
    ⟨⟨hw.1, hw.2.1⟩, (hl₁ w ⟨hw.1, hw.2.1⟩).1,
      hAS (eventually_principal.1 hA w.1 hw.1) (hM hw.2.2)⟩
  refine ⟨fun w => Q₂ (Q₁ w), U, hU₁o.inter hMo, inter_mem hU₁ hMl, fun w hw => ?_,
    hs₂.comp (hs₁.mono fun w hw => (hm w hw).1) fun w hw => (hm w hw).2, fun s hs => ?_⟩
  · obtain ⟨h1, h2⟩ := hm w hw
    refine ⟨(hl₂ _ h2).1, ?_⟩
    rw [holoMap_doubleTurn, (hl₁ w h1).2, (hl₂ _ h2).2]
  have hs' : turnEndSign j * s + turnEndConst j ∈ Icc (0 : ℝ) 1 := by
    fin_cases j <;> simp [turnEndSign, turnEndConst] <;> constructor <;> linarith [hs.1, hs.2]
  obtain ⟨hQ₁t, hQ₁d⟩ := ht₁ s hs
  obtain ⟨hQ₂t, hQ₂d⟩ := ht₂ _ hs'
  rw [(turnEndSign_comp j s).2] at hQ₂t
  refine ⟨hQ₂t.comp hQ₁t, ?_⟩
  have hn : ∀ {i : Fin 4} {W : Set ℝ} {w : ℝ × ℝ}, IsOpen W → w ∈ Icc (0 : ℝ) 1 ×ˢ W →
      Icc (0 : ℝ) 1 ×ˢ W ∈ 𝓝[strip] w := fun {i W w} hW hw =>
    mem_of_superset (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds
      ((hW.preimage continuous_snd).mem_nhds hw.2))) fun u hu => ⟨hu.1.1, hu.2⟩
  have hU : ∀ᶠ w in rectangleEndNhds j s, w ∈ Icc (0 : ℝ) 1 ×ˢ U :=
    prod_mem_prod self_mem_nhdsWithin (inter_mem hU₁ hMl)
  have h := (tendsto_fderivWithin_comp hQ₁t hQ₂d hQ₁d (hU.mono fun w hw => ⟨⟨hw.1, trivial⟩,
    (hs₁.differentiableOn (by simp) w (hm w hw).1).mono_of_mem_nhdsWithin
      (hn (i := j) hU₁o (hm w hw).1),
    (hs₂.differentiableOn (by simp) _ (hm w hw).2).mono_of_mem_nhdsWithin
      (hn (i := j) hU₂o (hm w hw).2),
    eventually_of_mem (hn (i := j) hU₁o (hm w hw).1) fun u hu =>
      ⟨(hl₁ u hu).1, trivial⟩⟩)).2
  rw [← (turnEndSign_comp j s).1, Complex.ofReal_mul]
  refine h.trans (le_of_eq (congrArg 𝓝 ?_))
  refine ContinuousLinearMap.ext fun u => ?_
  simp [planeMul_apply]
  constructor <;> ring

/-- **Two turns move each edge to the opposite one.** -/
theorem isRectangleEdge_doubleTurn (hH : 0 < H) {i : Fin 4} {p : ℝ × ℝ}
    (hp : IsRectangleEdge H i p) :
    IsRectangleEdge H (i + 2) (holoMap (doubleTurn H) p) := by
  have h := isRectangleEdge_turn (dualHeight_pos hH) (isRectangleEdge_turn hH hp)
  rw [dualHeight_dualHeight hH, show i + 1 + 1 = i + 2 by fin_cases i <;> rfl] at h
  rwa [holoMap_doubleTurn]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Ta Tb Tc Td : Set X}

namespace FramedQuadruple

/-- The first angle at the origin shifted by `n` whole turns, with the same frames. -/
def middleShifted (F : FramedQuadruple (d := d) Ta Tb Tc Td) (n : ℤ) :
    FramedQuadruple (d := d) Ta Tb Tc Td where
  abc := { F.abc with bc := shiftAngle F.abc.bc n }
  acd := F.acd
  bd := F.bd
  ac_eq := F.ac_eq
  frame_b := F.frame_b
  frame_d := F.frame_d

/-- The shifted quadruple has the same frames on the edges and at the ends. -/
theorem frames_middleShifted (F : FramedQuadruple (d := d) Ta Tb Tc Td) (n : ℤ) (x y z v : X) :
    (F.middleShifted n).edgeFrame = F.edgeFrame ∧
      (F.middleShifted n).endFrames x y z v = F.endFrames x y z v :=
  ⟨rfl, rfl⟩

/-- The angles of the quadruple turned twice. -/
theorem angles_turned_turned (F : FramedQuadruple (d := d) Ta Tb Tc Td) (x y z v : X) (k : ℤ) :
    F.turned.turned.angles z v x y k =
      ![F.acd.bc.angle z, -F.acd.ac.angle v, F.abc.ab.angle x,
        shiftEnd k (-F.abc.bc.angle y)] := by
  rw [angles_turned]
  show ![F.acd.bc.angle z, -F.acd.ac.angle v, - -F.abc.ab.angle x,
    shiftEnd k (-F.abc.bc.angle y)] = _
  rw [neg_neg]

end FramedQuadruple

/-- The angles without shift of the quadruple shifted at the origin. -/
theorem angles_middleShifted_zero (F : FramedQuadruple (d := d) Ta Tb Tc Td) (x y z v : X)
    (n : ℤ) :
    (F.middleShifted (-n)).angles x y z v 0 =
      ![F.abc.ab.angle x, shiftEnd (-n) (F.abc.bc.angle y), F.acd.bc.angle z,
        F.acd.ac.angle v] := by
  have h0 : shiftEnd 0 (F.acd.ac.angle v) = F.acd.ac.angle v := by
    funext i
    simp [shiftEnd]
  show ![_, _, _, shiftEnd 0 (F.acd.ac.angle v)] = _
  rw [h0]
  rfl

variable {x y z v : X} {Φ Φ' : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ Ψ' : (ℝ × ℝ) × X → Fin d → ℂ}
  {V V' : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W W' : Set ((ℝ × ℝ) × X)} {ρ ρ' R R' : ℝ}
  {F : FramedQuadruple (d := d) Ta Tb Tc Td} {n : ℤ} {f f' : ℝ × ℝ → Fin d → ℂ}
  {G : ℝ × ℝ → RealLinearMaps d}

/-- The gauge followed by the rotation between the origin and the upper end. -/
theorem IsRectangleGauge.mul_cornerRotation (hh : 1 / 5 ≤ H)
    (hG : IsRectangleGauge F H Φ x y z v n f G)
    (HC : IsRectangleChart Ta Tb Tc Td H x y z v Φ Ψ V W ρ R) :
    IsRectangleGauge (F.middleShifted (-n)) H Φ x y z v 0 f
      fun p => G p * cornerRotation d n p := by
  have hm := fun p (hp : p ∈ rectangleStrip H) => (mem_triangleStrip_of_rectangleStrip hp).1
  refine hG.mul_field HC (F.frames_middleShifted (-n) x y z v).1
    (F.frames_middleShifted (-n) x y z v).2
    ((contDiffOn_cornerRotation n).mono hm)
    (fun p _ => ⟨isUnit_zeroRotation _ _, commute_endRotation _ _⟩)
    (fun p hp he => cornerRotation_edge n (hm p hp) he) (m := ![0, n, 0, n]) (fun j s => ?_)
    (tendsto_cornerRotation_end hh n)
  rw [← endRotation_add, angles_middleShifted_zero]
  congr 1
  funext i
  fin_cases j <;> simp [FramedQuadruple.angles, shiftEnd]
  all_goals split <;> simp [*]

/-- **The gauge turned twice.** -/
theorem IsRectangleGauge.doubleTurned (hh : 1 / 5 ≤ H)
    (hG : IsRectangleGauge F H Φ x y z v n f G)
    (HC : IsRectangleChart Ta Tb Tc Td H x y z v Φ Ψ V W ρ R)
    (HC' : IsRectangleChart Tc Td Ta Tb H z v x y Φ' Ψ' V' W' ρ' R')
    (hy : y ∈ Tb ∩ Tc) (hv : v ∈ Ta ∩ Td)
    (hf : ∀ p ∈ rectangleStrip H, f p ∈ ball (0 : Fin d → ℂ) ρ)
    (hf' : ∀ p ∈ rectangleStrip H, f' p ∈ ball (0 : Fin d → ℂ) ρ')
    (hfr' : ∀ p ∈ rectangleStrip H, p.1 = 0 ∨ p.1 = 1 → f' p ∈ realVectors d)
    (hfs : ContDiffOn ℝ ∞ f (rectangleStrip H)) {K κ : ℝ} (hκ : 0 < κ)
    (hfd : Punctured.HasPuncturedDecay ({0, H} : Finset ℝ) K κ f)
    (he : ∀ p ∈ rectangleStrip H,
      Φ' (p, f' p) = Φ (holoMap (doubleTurn H) p, f (holoMap (doubleTurn H) p))) :
    IsRectangleGauge F.turned.turned H Φ' z v x y n f' fun p =>
      turnField Φ Ψ' ((p, holoMap (doubleTurn H) p), f (holoMap (doubleTurn H) p)) *
        (G (holoMap (doubleTurn H) p) * cornerRotation d n (holoMap (doubleTurn H) p)) := by
  have hH : 0 < H := pos_of_fifth_le hh
  have hD := dualHeight_pos hH
  obtain ⟨O₁, g₁, -, hsub₁, hg₁, hge₁⟩ := exists_extension_turnStrip H
  obtain ⟨O₂, g₂, -, hsub₂, hg₂, hge₂⟩ := exists_extension_turnStrip (dualHeight H)
  refine IsRectangleGauge.read_change (T := holoMap (doubleTurn H)) (σ := fun i => i + 2)
    (e := fun j => j + 2) (a := doubleEndSign) (c := doubleEndConst) HC HC'
    (hG.mul_cornerRotation hh HC) hf hf' hfs hκ hfd ?_ ?_ he (fun i p hi => ?_)
    (fun j => by fin_cases j <;> rfl) (fun j t ht => ?_) (fun j t => ?_) fun j => ?_
  · rw [rectangleStrip_eq]
    have h1 : ContDiffOn ℝ ∞ (holoMap (turnStrip H))
        (Punctured.puncturedStrip ({0, H} : Finset ℝ)) :=
      (hg₁.mono hsub₁).congr fun p hp => (hge₁ hp).symm
    have h2 : ContDiffOn ℝ ∞ (holoMap (turnStrip (dualHeight H)))
        (Punctured.puncturedStrip ({0, dualHeight H} : Finset ℝ)) :=
      (hg₂.mono hsub₂).congr fun p hp => (hge₂ hp).symm
    exact (h2.comp h1 (mapsTo_turnStrip_puncturedStrip hH)).congr
      fun p _ => holoMap_doubleTurn H p
  · rw [rectangleStrip_eq]
    exact mapsTo_doubleTurn_puncturedStrip hH
  · refine ⟨isRectangleEdge_doubleTurn hH hi, ?_⟩
    obtain ⟨hp, hpe⟩ := hi.mem hH
    have hq := mem_of_isRectangleEdge HC' hi (hf' p hp) (hfr' p hp hpe)
    rw [(F.frames_middleShifted (-n) x y z v).1, edgeFrame_turned F.turned hq,
      show i + 2 = i + 1 + 1 by fin_cases i <;> rfl]
    exact edgeFrame_turned F (by fin_cases i <;> exact hq)
  · fin_cases j <;> simp [doubleEndSign, doubleEndConst] <;> constructor <;> linarith [ht.1, ht.2]
  · rw [(F.frames_middleShifted (-n) x y z v).2, angles_middleShifted_zero,
      FramedQuadruple.angles_turned_turned]
    fin_cases j
    · simp [doubleEndSign, doubleEndConst, FramedQuadruple.endFrames]
      rfl
    · simp [doubleEndSign, doubleEndConst, FramedQuadruple.endFrames]
      exact reversed_rotation F.acd.ac hv t |>.trans (by simp)
    · simp [doubleEndSign, doubleEndConst, FramedQuadruple.endFrames]
      rfl
    · have h0 : shiftEnd n (-F.abc.bc.angle y) = -shiftEnd (-n) (F.abc.bc.angle y) := by
        funext i
        simp only [shiftEnd, Pi.neg_apply]
        split_ifs <;> push_cast <;> ring
      simp [doubleEndSign, doubleEndConst, FramedQuadruple.endFrames, h0]
      exact reversed_rotation (shiftAngle F.abc.bc (-n)) hy t |>.trans (by simp [shiftAngle])
  · obtain ⟨Q, U, hUo, hUl, hline, hQs, hQ⟩ := exists_doubleTurnEndMap_chart hH j
    exact ⟨Q, U, planeMul (doubleEndSign j : ℂ), hUo, hUl, hline, hQs,
      fun u => by simp [planeMul_apply, mul_comm], hQ⟩

end FloerTheory.RectangleSigns

end
