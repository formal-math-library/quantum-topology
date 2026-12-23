/-
Gauges after whole turns across the strip.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Gauge.ChangePath
import Canon.Lemmas.FloerTheory.RectangleSigns.Gauge.Reading
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.Rotation
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.TurnedFrame

/-!
# Gauges with the shift moved to the lower end

A gauge with the shift `n` at the last end, followed by `n` whole turns of the first component
across the strip, is a gauge without shift of the quadruple shifted at the lower end: the turns are
the identity on the edges and tend to it at the punctures.

## Main results

* `FloerTheory.RectangleSigns.IsRectangleGauge.mul_field`: a gauge followed by a field.
* `FloerTheory.RectangleSigns.IsRectangleGauge.mul_rotationField`: **the shifted gauge**.
-/

open Complex (equivRealProdCLM)
open Set Filter Metric HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open FloerAnalysis.IndexBridge FloerAnalysis.GLUB
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Ta Tb Tc Td : Set X} {h : ℝ} {x y z v : X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
  {F : FramedQuadruple (d := d) Ta Tb Tc Td} {n : ℤ} {f : ℝ × ℝ → Fin d → ℂ}
  {G : ℝ × ℝ → RealLinearMaps d}

/-- The angles without shift of the shifted quadruple are the rotated ends. -/
theorem angles_shifted_zero (F : FramedQuadruple (d := d) Ta Tb Tc Td) (x y z v : X) (n : ℤ) :
    (F.shifted (-n)).angles x y z v 0 = rotatedEnds n (F.angles x y z v n) := by
  rw [FramedQuadruple.angles_shifted]
  funext j
  fin_cases j
  all_goals simp [rotatedEnds, FramedQuadruple.angles, shiftEnd_shiftEnd]

/-- Deep in the end `j` the rotation is that by the turns `![n, 0, 0, n] j`. -/
theorem tendsto_rotationField_end (hh : 1 / 5 ≤ h) (n : ℤ) (j : Fin 4) :
    ∃ U : Set ℝ, IsOpen U ∧ U ∈ rectangleEndFilter j ∧
      (∀ w ∈ Icc (0 : ℝ) 1 ×ˢ U, DifferentiableWithinAt ℝ
        (fun w => rotationField d n (rectangleEndLine h j w)) strip w) ∧
      ∀ s ∈ Icc (0 : ℝ) 1,
        Tendsto (fun w => rotationField d n (rectangleEndLine h j w)) (rectangleEndNhds j s)
          (𝓝 (zeroRotation d (![n, 0, 0, n] j) s)) ∧
        Tendsto (fderivWithin ℝ (fun w => rotationField d n (rectangleEndLine h j w)) strip)
          (rectangleEndNhds j s) (𝓝 ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
            (deriv (zeroRotation d (![n, 0, 0, n] j)) s))) := by
  have hs : ContDiff ℝ ∞ (rotationField d n) := contDiff_rotationField d n
  have hsd : UniqueDiffOn ℝ strip := (uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ
  have hline : ∀ {i : Fin 4}, rectangleEndLine h i = id → ![n, 0, 0, n] i = n →
      ∃ U : Set ℝ, IsOpen U ∧ U ∈ rectangleEndFilter i ∧
        (∀ w ∈ Icc (0 : ℝ) 1 ×ˢ U, DifferentiableWithinAt ℝ
          (fun w => rotationField d n (rectangleEndLine h i w)) strip w) ∧
        ∀ s ∈ Icc (0 : ℝ) 1,
          Tendsto (fun w => rotationField d n (rectangleEndLine h i w)) (rectangleEndNhds i s)
            (𝓝 (zeroRotation d (![n, 0, 0, n] i) s)) ∧
          Tendsto (fderivWithin ℝ (fun w => rotationField d n (rectangleEndLine h i w)) strip)
            (rectangleEndNhds i s) (𝓝 ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
              (deriv (zeroRotation d (![n, 0, 0, n] i)) s))) := fun {i} hi hn => by
    simp only [hi, hn, id]
    refine ⟨univ, isOpen_univ, univ_mem, fun w _ =>
      (hs.differentiable (by simp) w).differentiableWithinAt, fun s _ => ?_⟩
    have h1 : Tendsto (fun w : ℝ × ℝ => w.1) (rectangleEndNhds i s) (𝓝 s) :=
      tendsto_fst.mono_right nhdsWithin_le_nhds
    have hz := TR.contDiff_endRotation (shiftEnd (-n) (0 : Fin d → ℝ)) (n := (⊤ : ℕ∞))
    refine ⟨(hz.continuous.tendsto _).comp h1, ?_⟩
    refine (((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) (RealLinearMaps d)
      (ContinuousLinearMap.fst ℝ ℝ ℝ)).continuous.tendsto _).comp
        (((hz.continuous_deriv (by simp)).tendsto _).comp h1)).congr' ?_
    filter_upwards [(prod_mem_prod self_mem_nhdsWithin univ_mem :
      Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∈ rectangleEndNhds i s)] with w hw
    refine (((hz.differentiable (by simp) w.1).hasDerivAt.hasFDerivAt.comp w
      hasFDerivAt_fst).hasFDerivWithinAt.congr_fderiv ?_).fderivWithin
        (hsd w ⟨hw.1, trivial⟩) |>.symm
    ext u <;> simp
  have hcorner : ∀ {i : Fin 4} {c : ℝ}, c ∈ ({0, h} : Finset ℝ) →
      rectangleEndLine h i = holoMap (cornerInv c) → rectangleEndFilter i = atBot →
      ![n, 0, 0, n] i = 0 →
      ∃ U : Set ℝ, IsOpen U ∧ U ∈ rectangleEndFilter i ∧
        (∀ w ∈ Icc (0 : ℝ) 1 ×ˢ U, DifferentiableWithinAt ℝ
          (fun w => rotationField d n (rectangleEndLine h i w)) strip w) ∧
        ∀ s ∈ Icc (0 : ℝ) 1,
          Tendsto (fun w => rotationField d n (rectangleEndLine h i w)) (rectangleEndNhds i s)
            (𝓝 (zeroRotation d (![n, 0, 0, n] i) s)) ∧
          Tendsto (fderivWithin ℝ (fun w => rotationField d n (rectangleEndLine h i w)) strip)
            (rectangleEndNhds i s) (𝓝 ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
              (deriv (zeroRotation d (![n, 0, 0, n] i)) s))) := fun {i c} hc hi hf hn => by
    set U := Iio (0 : ℝ)
    have hU : U ∈ rectangleEndFilter i := hf ▸ Iio_mem_atBot 0
    have hz0 : deriv (zeroRotation d 0) = fun _ => 0 := by
      funext a
      rw [show zeroRotation d 0 = fun _ => (1 : RealLinearMaps d) from funext zeroRotation_zero]
      simp
    have hd : ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ U, DifferentiableAt ℝ
        (fun w => rotationField d n (holoMap (cornerInv c) w)) w := fun w hw =>
      (hs.differentiable (by simp) _).comp w
        ((Punctured.contDiffAt_cornerInv hw.2 (n := 1)).differentiableAt (by simp))
    simp only [hi, hn, zeroRotation_zero, hz0]
    refine ⟨U, isOpen_Iio, hU, fun w hw => (hd w hw).differentiableWithinAt,
      fun s _ => ?_⟩
    have hl : rectangleEndNhds i s = (𝓝[Icc (0 : ℝ) 1] s) ×ˢ atBot := by
      rw [rectangleEndNhds, hf]
    rw [hl]
    obtain ⟨hW, hk⟩ := tendsto_cornerInv c s
    have h0 : rotationField d n ((0 : ℝ), c) = 1 :=
      (zeroRotation_edge n (Or.inl rfl)).trans rfl
    refine ⟨?_, ?_⟩
    · have := (hs.continuous.tendsto ((0 : ℝ), c)).comp hW
      rwa [h0] at this
    · obtain ⟨B, hB⟩ := exists_puncturedStrip_far (isSpaced_pair hh)
      rw [show (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (0 : RealLinearMaps d) = 0 by ext <;> simp]
      refine squeeze_zero_norm' (E := ℝ × ℝ →L[ℝ] RealLinearMaps d) ?_ (by
        simpa [-norm_inv] using (((hs.continuous_fderiv (by simp)).norm.tendsto _).comp hW).mul
          ((hk.norm).const_mul (2 : ℝ)))
      filter_upwards [(prod_mem_prod self_mem_nhdsWithin (inter_mem (hf ▸ hU)
        (Iio_mem_atBot (-B))) : Icc (0 : ℝ) 1 ×ˢ (U ∩ Iio (-B)) ∈
          (𝓝[Icc (0 : ℝ) 1] s) ×ˢ atBot)] with w hw
      obtain ⟨-, hL⟩ := (hB w ⟨hw.1, trivial⟩).2 c hc hw.2.2
      show ‖fderivWithin ℝ (rotationField d n ∘ holoMap (cornerInv c)) strip w‖ ≤ _
      rw [(((hs.differentiable (by simp) _).hasFDerivAt.comp w hL).hasFDerivWithinAt
        (s := strip)).fderivWithin (hsd w ⟨hw.1, trivial⟩)]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (Punctured.norm_planeMul_le _) (norm_nonneg _))
  fin_cases j
  exacts [hline rfl rfl, hcorner (by simp) rfl rfl rfl, hcorner (by simp) rfl rfl rfl,
    hline rfl rfl]

/-- **A gauge followed by a field** that is complex linear, the identity on the edges and in each
end tends to a rotation is a gauge of a quadruple with the same frames and the added angles. -/
theorem IsRectangleGauge.mul_field (hG : IsRectangleGauge F h Φ x y z v n f G)
    (H : IsRectangleChart Ta Tb Tc Td h x y z v Φ Ψ V W ρ R)
    {F' : FramedQuadruple (d := d) Ta Tb Tc Td} (hframe : F'.edgeFrame = F.edgeFrame)
    (hends : F'.endFrames x y z v = F.endFrames x y z v) {Z' : ℝ × ℝ → RealLinearMaps d}
    (hZs : ContDiffOn ℝ ∞ Z' (rectangleStrip h))
    (hZc : ∀ p ∈ rectangleStrip h, IsUnit (Z' p) ∧ Commute (Z' p) (Gauge.mulI d))
    (hZe : ∀ p ∈ rectangleStrip h, p.1 = 0 ∨ p.1 = 1 → Z' p = 1) {m : Fin 4 → ℤ} {k' : ℤ}
    (hang : ∀ j (s : ℝ), TR.endRotation (F'.angles x y z v k' j) s =
      TR.endRotation (F.angles x y z v n j) s * zeroRotation d (m j) s)
    (hend : ∀ j, ∃ U : Set ℝ, IsOpen U ∧ U ∈ rectangleEndFilter j ∧
      (∀ w ∈ Icc (0 : ℝ) 1 ×ˢ U,
        DifferentiableWithinAt ℝ (fun w => Z' (rectangleEndLine h j w)) strip w) ∧
      ∀ s ∈ Icc (0 : ℝ) 1,
        Tendsto (fun w => Z' (rectangleEndLine h j w)) (rectangleEndNhds j s)
          (𝓝 (zeroRotation d (m j) s)) ∧
        Tendsto (fderivWithin ℝ (fun w => Z' (rectangleEndLine h j w)) strip)
          (rectangleEndNhds j s) (𝓝 ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
            (deriv (zeroRotation d (m j)) s)))) :
    IsRectangleGauge F' h Φ x y z v k' f fun p => G p * Z' p := by
  refine ⟨hG.contDiffOn.mul hZs, fun p hp => ?_, fun i p hi => ?_, fun j s hs => ?_⟩
  · obtain ⟨hu, hI⟩ := hG.frame p hp
    obtain ⟨hu', hI'⟩ := hZc p hp
    refine ⟨hu.mul hu', ?_⟩
    rw [mul_assoc, hI'.eq, ← mul_assoc, hI, mul_assoc]
  · obtain ⟨hp, he⟩ := hi.mem H.height_pos
    rw [← mul_assoc, hG.edge i p hi, hframe, hZe p hp he, mul_one]
  obtain ⟨U, hUo, hU, hZd, hZ⟩ := hend j
  obtain ⟨hZ₀, hZ₁⟩ := hZ s hs
  obtain ⟨hS₀, hS₁⟩ := hG.tendsto j s hs
  obtain ⟨M, -, hM⟩ := exists_rectangleEndLine H.height_pos (R + 1)
  obtain ⟨hTo, hTl, t₀, ht₀⟩ := rectangleEndTimes_mem M j
  set L := rectangleEndLine h j
  set S := fun w => fibreDeriv Φ (L w, 0) * G (L w) with hSdef
  set Z := fun w => Z' (L w)
  set E := Icc (0 : ℝ) 1 ×ˢ (rectangleEndTimes M j ∩ U)
  have hEn : ∀ w ∈ E, E ∈ 𝓝[strip] w := fun w hw =>
    mem_of_superset (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds
      (((hTo.inter hUo).preimage continuous_snd).mem_nhds hw.2))) fun u hu => ⟨hu.1.1, hu.2⟩
  have hψs : ContDiffOn ℝ ∞ (fun b => L (b, t₀)) (Icc 0 1) := fun b hb =>
    ((hM j (b, t₀) ⟨hb, ht₀⟩).2.2.2.comp b
      (contDiffAt_id.prodMk contDiffAt_const)).contDiffWithinAt
  have hψm : ∀ b ∈ Icc (0 : ℝ) 1, Φ (L (b, t₀), 0) = ![x, y, z, v] j := fun b hb => by
    obtain ⟨r1, -, r3, -⟩ := hM j (b, t₀) ⟨hb, ht₀⟩
    exact H.zero_end r1 j (by linarith)
  have hfib : ∀ w ∈ E, fibreDeriv Φ (L w, 0) = fibreDeriv Φ (L (w.1, t₀), 0) := fun w hw => by
    obtain ⟨o1, o2, o3, -⟩ := hM j w ⟨hw.1, hw.2.1⟩
    obtain ⟨r1, r2, r3, -⟩ := hM j (w.1, t₀) ⟨hw.1, ht₀⟩
    exact (H.endEquiv_static (lt_add_one R) o1 r1
      (rectangleEndEquiv_iff.2 ⟨j, o3.le, r3.le, o2.trans r2.symm⟩)
      (mem_ball_self H.radius_pos)).2.1
  have hSd : ∀ w ∈ E, DifferentiableWithinAt ℝ S strip w := fun w hw =>
    (((((contDiffOn_fibreDeriv_of_const H.isOpen_source H.contMDiffOn hψs
      (fun b hb => H.zero_mem (hM j (b, t₀) ⟨hb, ht₀⟩).1) hψm).comp contDiff_fst.contDiffOn
        fun u (hu : u ∈ E) => hu.1).mul (hG.contDiffOn.comp
          (fun u hu => (hM j u ⟨hu.1, hu.2.1⟩).2.2.2.contDiffWithinAt)
          fun u hu => (hM j u ⟨hu.1, hu.2.1⟩).1)).differentiableOn (by simp) w hw).congr
      (fun u hu => by simp only [hSdef, hfib u hu]; rfl)
        (by simp only [hSdef, hfib w hw]; rfl)).mono_of_mem_nhdsWithin (hEn w hw)
  have hev : ∀ᶠ w in rectangleEndNhds j s, w ∈ E :=
    prod_mem_prod self_mem_nhdsWithin (inter_mem hTl hU)
  have hval : ∀ s : ℝ, F'.endFrames x y z v j * TR.endRotation (F'.angles x y z v k' j) s =
      F.endFrames x y z v j * TR.endRotation (F.angles x y z v n j) s * zeroRotation d (m j) s :=
    fun a => by rw [hends, hang, ← mul_assoc]
  simp only [hval, ← mul_assoc]
  refine ⟨hS₀.mul hZ₀, ?_⟩
  set C := ContinuousLinearMap.compL ℝ (Fin d → ℂ) (Fin d → ℂ) (Fin d → ℂ)
  have h5 := ((((C.precompR (ℝ × ℝ)).continuous₂.tendsto _).comp (hS₀.prodMk_nhds hZ₁)).add
    (((C.precompL (ℝ × ℝ)).continuous₂.tendsto _).comp (hS₁.prodMk_nhds hZ₀)))
  simp only [Function.comp_def, Function.uncurry_apply_pair] at h5
  have hg : ∀ (g : ℝ → RealLinearMaps d), Differentiable ℝ g → ∀ m : ℤ,
      deriv (fun a => g a * zeroRotation d m a) s =
        deriv g s * zeroRotation d m s + g s * deriv (zeroRotation d m) s := fun g hg m =>
    deriv_mul (hg s) ((TR.contDiff_endRotation _ (n := 1)).differentiable (by simp) s)
  rw [hg _ (((TR.contDiff_endRotation _ (n := 1)).differentiable (by simp)).const_mul _),
    show ∀ (a b g ζ : RealLinearMaps d), (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (a * ζ + g * b) =
      C.precompR (ℝ × ℝ) g ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight b) +
        C.precompL (ℝ × ℝ) ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight a) ζ from fun a b g ζ =>
      ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun q => by simp [C, add_comm]]
  refine h5.congr' ?_
  filter_upwards [hev] with w hw
  exact ((C.hasFDerivWithinAt_of_bilinear (hSd w hw).hasFDerivWithinAt
    (hZd w ⟨hw.1, hw.2.2⟩).hasFDerivWithinAt).fderivWithin
      (((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ) w ⟨hw.1, trivial⟩)).symm

/-- **The gauge followed by the turns** is a gauge of the shifted quadruple without shift. -/
theorem IsRectangleGauge.mul_rotationField (hh : 1 / 5 ≤ h)
    (hG : IsRectangleGauge F h Φ x y z v n f G)
    (H : IsRectangleChart Ta Tb Tc Td h x y z v Φ Ψ V W ρ R) :
    IsRectangleGauge (F.shifted (-n)) h Φ x y z v 0 f fun p => G p * rotationField d n p :=
  hG.mul_field H (F.frames_shifted (-n) x y z v).1 (F.frames_shifted (-n) x y z v).2
    (contDiff_rotationField d n).contDiffOn
    (fun p _ => ⟨isUnit_zeroRotation n _, commute_endRotation _ _⟩)
    (fun _ _ he => zeroRotation_edge n he) (m := ![n, 0, 0, n])
    (fun j s => by
      rw [← endRotation_add, angles_shifted_zero]
      congr 1
      funext i
      fin_cases j <;> simp [rotatedEnds, shiftEnd]
      all_goals split <;> simp [*])
    (tendsto_rotationField_end hh n)

end FloerTheory.RectangleSigns

end
