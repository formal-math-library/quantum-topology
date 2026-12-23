/-
The term of order zero and the turned ends of a settled family in a gauge.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckLaw.SettledEnds

/-!
# Settled families as framed strips

In a gauge along the representative moved to the complex family the term of order zero of a
settled family has at the three ends the limits of the potential of the gauge, and scaled to `i`
the gauged family has turned ends there, with the angles of the corners.

## Main results

* `IsSettledTriangleFamily.endLimit_triangleGaugedTerm`: the ends of the strip.
* `IsSettledTriangleFamily.endLimit_cornerField_gauged`: the middle corner.
* `IsSettledTriangleFamily.exists_isTurnedEnd_strip`: the turned ends of the strip.
* `IsSettledTriangleFamily.exists_isTurnedEnd_corner`: the turned end at the middle corner.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter HeegaardFloer
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Orientation
open Complex (equivRealProdCLM)
open FarFloer.Signs hiding scaledFamily
open FarFloer.ContactIndependence (triangleStrip cornerPoint cornerDerivative scaleBy frameStructure
  IsOverTriangle)

noncomputable section

namespace FloerTheory.RectangleSigns.IsSettledTriangleFamily

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ Tγ : Set X}
  {x y v : X} {r : StripRep d X} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {ψ : FloerAnalysis.TriangleClass Tα Tβ Tγ x y v} {F : FramedTriple (d := d) Tα Tβ Tγ} {k : ℤ}
  {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hK : IsSettledTriangleFamily Tα Tβ Tγ K)
  (hr : IsOverTriangle r K ψ) (hG : IsTriangleGauge F (scaledTriangleRep r K 0) x y v k G)
include hK hr hG

/-- At an end of the strip the gauged term has the limit of the potential of the gauge. -/
theorem endLimit_triangleGaugedTerm {σ : ℤˣ} {a : Fin d → ℝ}
    (ha : EndLimit (gaugePotential (scaledTriangleRep r K 0) G) (fun _ => diagI a) σ) :
    EndLimit (triangleGaugedTerm (frameStructure r K) r.potential G) (fun _ => diagI a) σ := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hr₀ := hK.isOverTriangle_scaled hr h0
  obtain ⟨aA, hA⟩ := (hK.exists_endLimit_frameStructure hr).1 σ
  obtain ⟨aB, hB⟩ := ((hK.scaled h0).exists_endLimit_frameStructure hr₀).1 σ
  obtain ⟨l, hlu, hl⟩ := (hG.exists_endLimit hr₀ (isComplexFamily_scaledFamily_zero K)).1 σ
  have hdiff := (hl.inverse hlu).mul ((hA.sub hB).mul (hl.fderivWithin_apply (0, 1)))
  refine ((ha.add hdiff).congr (T₀ := 1) fun p hp hT => ?_).congr_limit fun s _ => ?_
  · have hp1 : 1 ≤ |p.2| := by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp at hT
      · exact hT.trans (le_abs_self _)
      · exact le_abs.2 (Or.inr (by linarith))
    have hpt : p ∈ triangleStrip := ⟨hp, fun h => by
      rw [mem_singleton_iff.1 h] at hp1
      norm_num at hp1⟩
    rw [IsTamedTriangleFamily.gaugePotential_eq_triangleGaugedTerm hpt, triangleGaugedTerm,
      triangleGaugedTerm,
      scaledTriangleRep_potential_of_le (neg_one_le_snd_cornerCoordinate hp1), ← mul_add]
    congr 1
    rw [sub_mul]
    abel
  · simp

/-- Deep at the middle corner the gauged term, read there, has the limit of the potential of the
gauge. -/
theorem endLimit_cornerField_gauged :
    EndLimit (cornerField (triangleGaugedLead (frameStructure r K) G)
        (triangleGaugedTerm (frameStructure r K) r.potential G))
      (fun _ => diagI (F.bc.angle y)) (-1) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hr₀ := hK.isOverTriangle_scaled hr h0
  have hK₀ := isComplexFamily_scaledFamily_zero K
  have hS := hG.isTrianglePotential hr₀ hK₀
  have hS' : EndLimit (cornerPotential (gaugePotential (scaledTriangleRep r K 0) G))
      (fun _ => diagI (F.bc.angle y)) (-1) :=
    endLimit_of_convergesAtEnd (R := 0) ((contDiffOn_cornerPotential hS.contDiffOn).mono
      fun q hq => ⟨hq.1, by simpa using hq.2⟩) contDiffOn_const hS.corner
  obtain ⟨aA, hA⟩ := (hK.exists_endLimit_frameStructure hr).2
  obtain ⟨aB, hB⟩ := ((hK.scaled h0).exists_endLimit_frameStructure hr₀).2
  obtain ⟨l, hlu, hl⟩ := (hG.exists_endLimit hr₀ hK₀).2
  have hdiff := (hl.inverse hlu).mul ((hA.sub hB).mul (hl.fderivWithin_apply (0, 1)))
  refine ((hS'.add hdiff).congr (T₀ := 2) fun q hq hT => ?_).congr_limit fun s _ => ?_
  · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hT
    have hq0 : q.2 < 0 := by linarith
    obtain ⟨hp, -⟩ := cornerPoint_mem hq hq0
    have hd : DifferentiableWithinAt ℝ G strip (cornerPoint q) :=
      (differentiableWithinAt_inter (isOpen_compl_singleton.mem_nhds hp.2)).1
        ((hG.contDiffOn _ hp).differentiableWithinAt (by simp))
    have hlead : triangleGaugedLead (frameStructure (scaledTriangleRep r K 0)
        (FarFloer.Signs.scaledFamily 0 K)) G (cornerPoint q) = FloerAnalysis.Gauge.mulI d := by
      rw [triangleGaugedLead, hK₀.frameStructure_eq hp, mul_assoc,
        hG.frameStructure_mul hr₀ hp, ← mul_assoc, Ring.inverse_mul_cancel _ (hG.isUnit hp),
        one_mul]
    have e₀ : cornerPotential (gaugePotential (scaledTriangleRep r K 0) G) q = cornerField
        (triangleGaugedLead (frameStructure (scaledTriangleRep r K 0)
          (FarFloer.Signs.scaledFamily 0 K)) G)
        (triangleGaugedTerm (frameStructure (scaledTriangleRep r K 0)
          (FarFloer.Signs.scaledFamily 0 K)) (scaledTriangleRep r K 0).potential G) q := by
      rw [cornerField, hlead, ← IsTamedTriangleFamily.gaugePotential_eq_triangleGaugedTerm hp]
      rfl
    have ecf : cornerField (frameStructure r K) r.potential q =
        cornerField (frameStructure (scaledTriangleRep r K 0)
          (FarFloer.Signs.scaledFamily 0 K)) (scaledTriangleRep r K 0).potential q :=
      (cornerRep_scaledTriangleRep_potential (t := 0) hq (by linarith)
        ((hK.scaled h0).frameStructure_mul_self hr hp)).symm
    rw [cornerField_triangleGauged hq hq0 hd (hG.isUnit hp) (hK.frameStructure_mul_self hr hp),
      e₀, cornerField_triangleGauged hq hq0 hd (hG.isUnit hp)
        ((hK.scaled h0).frameStructure_mul_self hr₀ hp), ecf]
    simp only [Function.comp_apply]
    rw [← mul_add]
    congr 1
    rw [sub_mul]
    abel
  · simp

/-- The gauged family is smooth and tamed. -/
theorem contDiffOn_triangleGaugedFamily :
    ContDiffOn ℝ ∞ (triangleGaugedFamily (frameStructure r K) G)
      (Icc (0 : ℝ) 1 ×ˢ triangleStrip) := by
  intro q hq
  obtain ⟨β, hβ, -⟩ := hK.exists_form_gauged hr hG hq.2
  refine ((Scaling.contDiffAt_scaleToI (hβ.isUnit hq.1).1 (hβ.isUnit hq.1).2).comp_contDiffWithinAt
    q (f := fun a : ℝ × ℝ × ℝ => (a.1, triangleGaugedLead (frameStructure r K) G a.2))
    (contDiffWithinAt_fst.prodMk ((hK.contDiffOn_gaugedLead hr hG q.2 hq.2).comp q
      contDiffWithinAt_snd fun a ha => ha.2))).congr (fun a ha => if_pos ha.2) (if_pos hq.2)

/-- The gauged family has turned ends at the ends of the strip. -/
theorem exists_isTurnedEnd_strip :
    (∃ Jl, Punctured.IsTurnedEnd atTop (shiftEnd k (F.ac.angle v))
      (triangleGaugedFamily (frameStructure r K) G)
      (triangleGaugedTerm (frameStructure r K) r.potential G) Jl) ∧
    ∃ Jl, Punctured.IsTurnedEnd atBot (F.ab.angle x)
      (triangleGaugedFamily (frameStructure r K) G)
      (triangleGaugedTerm (frameStructure r K) r.potential G) Jl := by
  have hr₀ := hK.isOverTriangle_scaled hr (left_mem_Icc.2 zero_le_one)
  have hS := hG.isTrianglePotential hr₀ (isComplexFamily_scaledFamily_zero K)
  obtain ⟨la, lb, lc, ta, -, tc⟩ := exists_isTamedField_folds hK hr hG
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
  have hneg : Tendsto (fun t : ℝ => (((-1 : ℤˣ) : ℤ) : ℝ) * t) atBot atTop :=
    tendsto_neg_atBot_atTop.congr fun t => by simp
  have hpos : Tendsto (fun t : ℝ => (((1 : ℤˣ) : ℤ) : ℝ) * t) atTop atTop :=
    tendsto_id.congr fun t => by simp
  refine ⟨?_, ?_⟩
  · refine ⟨_, isTurnedEnd_of_tendsto tc.contDiffOn
      (fun p hp => let ⟨β, hβ, _⟩ := tc.tamed p hp; ⟨β, hβ⟩) tc.tamed_right
      tc.right.contDiffOn_limit (fun τ _ s hs => tc.right.tendsto hpos hs)
      (fun τ _ s hs => tc.right.tendsto_fderivWithin hpos hs) (U := Ioi 1) isOpen_Ioi
      (Ioi_mem_atTop 1) (fun q hq => ?_) fun s hs => tendsto_prod_of_endFilter ?_⟩
    · have hq2 : 1 < q.2.2 := hq.2.2
      rw [triangleGaugedFamily, if_pos (mem_of_mem_of_subset
        (show q.2 ∈ endRegion 1 1 from ⟨⟨hq.2.1, mem_univ _⟩, by simpa using hq2⟩)
        (endRegion_one_subset_triangleStrip 1)), Function.comp_apply,
        (rightFold_eq (by norm_num) (by norm_num) q.2).1 (Or.inl (by linarith))]
    · exact (hK.endLimit_triangleGaugedTerm hr hG (endLimit_of_convergesAtEnd (R := 0)
        (hS.contDiffOn.mono (endRegion_subset_triangleStrip 1)) contDiffOn_const hS.right)).tendsto
          hpos hs
  · refine ⟨_, isTurnedEnd_of_tendsto ta.contDiffOn
      (fun p hp => let ⟨β, hβ, _⟩ := ta.tamed p hp; ⟨β, hβ⟩) ta.tamed_left
      ta.left.contDiffOn_limit (fun τ _ s hs => ta.left.tendsto hneg hs)
      (fun τ _ s hs => ta.left.tendsto_fderivWithin hneg hs) (U := Iio (-1)) isOpen_Iio
      (Iio_mem_atBot (-1)) (fun q hq => ?_) fun s hs => tendsto_prod_of_endFilter ?_⟩
    · have hq2 : q.2.2 < -1 := hq.2.2
      rw [triangleGaugedFamily, if_pos (mem_of_mem_of_subset
        (show q.2 ∈ endRegion (-1) 1 from
          ⟨⟨hq.2.1, mem_univ _⟩, by simp; linarith⟩)
        (endRegion_one_subset_triangleStrip (-1))), Function.comp_apply,
        (leftFold_eq (by norm_num) (by norm_num) q.2).1 (Or.inl (by linarith))]
    · exact (hK.endLimit_triangleGaugedTerm hr hG (endLimit_of_convergesAtEnd (R := 0)
        (hS.contDiffOn.mono (endRegion_subset_triangleStrip (-1))) contDiffOn_const
          hS.left)).tendsto hneg hs

/-- The gauged family has a turned end at the middle corner. -/
theorem exists_isTurnedEnd_corner :
    ∃ Jl, Punctured.IsTurnedEnd atBot (F.bc.angle y)
      (Punctured.cornerPull 0 (triangleGaugedFamily (frameStructure r K) G))
      (Punctured.cornerPullTerm 0 (triangleGaugedFamily (frameStructure r K) G)
        (triangleGaugedTerm (frameStructure r K) r.potential G)) Jl := by
  set A := frameStructure r K
  obtain ⟨la, lb, lc, -, tf, -⟩ := exists_isTamedField_folds hK hr hG
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
  have hneg : Tendsto (fun t : ℝ => (((-1 : ℤˣ) : ℤ) : ℝ) * t) atBot atTop :=
    tendsto_neg_atBot_atTop.congr fun t => by simp
  set f := triangleGaugedLead A G ∘ cornerPoint ∘ cornerFold
  set σ := holoMap sideCoordinate
  have hg := fun τ s hs => tendsto_comp_sideCoordinate (l := lb) tf.contDiffOn (τ₀ := τ) (s₀ := s)
    hs (tf.left.tendsto hneg hs) (tf.left.tendsto_fderivWithin hneg hs)
  -- deep at the corner the field is the gauged family
  have hdeep : ∀ w ∈ strip, w.2 < -2 → (σ w).2 < 0 ∧
      holoMap (cornerInv 0) w = cornerPoint (σ w) ∧ holoMap (cornerInv 0) w ∈ triangleStrip ∧
        f (σ (cornerFold w)) = triangleGaugedLead A G (holoMap (cornerInv 0) w) :=
    fun w hw hw2 => by
    obtain ⟨hs₁, hs₂, hs₃, -⟩ := sideCoordinate_spec hw (by linarith : w.2 < 0)
    have hT : (σ w).2 ≤ -2 := by linarith
    have e : cornerFold w = w := by
      simp [cornerFold, foldTime_of_le one_pos (show w.2 ≤ -(2 * 1) by linarith)]
    have e' : cornerFold (σ w) = σ w := by
      simp [cornerFold, foldTime_of_le one_pos (show (σ w).2 ≤ -(2 * 1) by linarith)]
    refine ⟨by linarith, hs₃.symm, hs₃ ▸ (cornerPoint_mem hs₁ (by linarith)).1, ?_⟩
    rw [e]
    show triangleGaugedLead A G (cornerPoint (cornerFold (σ w))) = _
    rw [e', hs₃]
  refine ⟨_, isTurnedEnd_of_tendsto (f := fun w => f (σ (cornerFold w)))
    (hg 0 0 (left_mem_Icc.2 zero_le_one)).1 (fun p hp => ?_) tf.tamed_left
    tf.left.contDiffOn_limit (fun τ _ s hs => (hg τ s hs).2.1) (fun τ _ s hs => (hg τ s hs).2.2)
    (U := Iio (-2)) isOpen_Iio (Iio_mem_atBot (-2)) (fun q hq => ?_) fun s hs => ?_⟩
  · obtain ⟨β, hβ, -⟩ :=
      tf.tamed _ (sideCoordinate_spec (cornerFold_mem hp).1 (cornerFold_mem hp).2).1
    exact ⟨β, hβ⟩
  · obtain ⟨-, -, h1, h2⟩ := hdeep q.2 ⟨hq.2.1, mem_univ _⟩ hq.2.2
    rw [Punctured.cornerPull, triangleGaugedFamily, if_pos h1, h2]
  refine tendsto_prod_of_endFilter ?_
  have hT := ((hK.endLimit_cornerField_gauged hr hG).tendsto hneg (τ₀ := 0) hs).comp
    (tendsto_sideCoordinate_endFilter (τ₀ := 0) hs)
  have hrate : Tendsto (fun q : ℝ × ℝ × ℝ => sideRate q.2) (Gauge.endFilter 0 s atBot) (𝓝 1) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun q =>
      norm_nonneg _) ((Punctured.eventually_end (Iio_mem_atBot (0 : ℝ))).mono fun q hq =>
        (sideRate_spec hq.2.2).2.1) ?_)
    exact (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot Real.pi_pos)).comp
      (tendsto_snd.comp tendsto_snd)
  have hfac : Tendsto (fun q : ℝ × ℝ × ℝ =>
      Punctured.cornerFactor (f (σ (cornerFold q.2))) (sideRate q.2)) (Gauge.endFilter 0 s atBot)
      (𝓝 1) := by
    have h := (((Complex.continuous_re.tendsto (1 : ℂ)).comp hrate).smul_const
      (ContinuousLinearMap.id ℝ (Fin d → ℂ))).sub
        (((Complex.continuous_im.tendsto (1 : ℂ)).comp hrate).smul (hg 0 s hs).2.1)
    simp only [Complex.one_re, Complex.one_im, one_smul] at h
    convert h using 2
    · rfl
    · exact ((congrArg (ContinuousLinearMap.id ℝ (Fin d → ℂ) - ·) (zero_smul ℝ _)).trans
        (sub_zero (ContinuousLinearMap.id ℝ (Fin d → ℂ)))).symm
  have h := hfac.mul hT
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [Punctured.eventually_end (Iio_mem_atBot (-2 : ℝ))] with q hq
  have hw : q.2 ∈ strip := ⟨hq.2.1, mem_univ _⟩
  obtain ⟨hσ0, hx, hxt, hgf⟩ := hdeep q.2 hw hq.2.2
  have hq0 : q.2.2 < 0 := lt_trans hq.2.2 (by norm_num)
  obtain ⟨β, hβ, -⟩ := hK.exists_form_gauged hr hG hxt
  have hone : triangleGaugedFamily A G (1, holoMap (cornerInv 0) q.2) =
      triangleGaugedLead A G (holoMap (cornerInv 0) q.2) := by
    rw [triangleGaugedFamily, if_pos hxt]
    exact Scaling.scaleToI_one hβ.sq (hβ.isUnit (right_mem_Icc.2 zero_le_one)).1
  have hne : Complex.exp (-(π * Complex.I * equivRealProdCLM.symm q.2)) ≠ 1 := fun e => by
    have h1 := inv_halfPlanePoint_mem_ball hq0
    rw [← cexp_neg_eq_inv, e, mem_ball_zero_iff, norm_one] at h1
    exact lt_irrefl _ h1
  have hκ : (cornerDeriv 0 (equivRealProdCLM.symm (holoMap (cornerInv 0) q.2)))⁻¹ =
      cornerDerivative (σ q.2) * sideRate q.2 := by
    rw [(sideRate_spec hq0).2.2, holoMap, ContinuousLinearEquiv.symm_apply_apply, cornerDeriv,
      cornerExp_cornerInv hne, sub_sub_cancel, inv_div]
    rfl
  refine ContinuousLinearMap.ext fun u => ?_
  show Punctured.cornerFactor (f (σ (cornerFold q.2))) (sideRate q.2)
      (scaleBy (starRingEnd ℂ (cornerDerivative (σ q.2)))
          (triangleGaugedLead A G (cornerPoint (σ q.2)))
        (triangleGaugedTerm A r.potential G (cornerPoint (σ q.2)) u)) = _
  rw [Punctured.cornerPullTerm, ContinuousLinearMap.comp_apply, hone, hκ, hgf,
    scaleBy_conj, ← hx, Punctured.cornerFactor_cornerFactor
      (fun w => DFunLike.congr_fun hβ.sq w), mul_comm]

end FloerTheory.RectangleSigns.IsSettledTriangleFamily

end
