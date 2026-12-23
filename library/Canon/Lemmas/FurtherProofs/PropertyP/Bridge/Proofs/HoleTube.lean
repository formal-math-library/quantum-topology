/-
The torus around a hole over a crossing curve.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.MovedFibre
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.NeckMap
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.HandleNeck
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.RingMotion
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.AnnuliTube
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.BandParity
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CrossingBand

/-!
# Tori around holes

A cylinder has a hole along the fibre of a map to the circle.  A closed curve in the fibre on which
the second function of the cylinder has odd degree gives an odd torus around the hole.

## Main results

* `FurtherProofs.PropertyP.IsStack.exists_holeTube`
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter
open InstantonFloer (isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

/-- The distance from `1` on the circle is comparable to the angle. -/
private theorem normSq_sub_one_mem {z : ℂ} (hz : ‖z‖ = 1) :
    z.arg ^ 2 ≤ 4 * Complex.normSq (z - 1) ∧ Complex.normSq (z - 1) ≤ z.arg ^ 2 := by
  have h2 : Complex.normSq (z - 1) = 2 - 2 * Real.cos z.arg := by
    have h1 : z.re * z.re + z.im * z.im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
    rw [Complex.cos_arg (norm_pos_iff.1 (hz ▸ one_pos)), hz, div_one, Complex.normSq_apply]
    simp
    linear_combination h1
  have h3 := Real.one_sub_sq_div_two_le_cos (x := z.arg)
  have h4 := Real.mul_abs_le_abs_sin (x := z.arg / 2) (by
    rw [abs_div, abs_two]
    linarith [Complex.abs_arg_le_pi z])
  have h5 := Real.sin_sq_eq_half_sub (z.arg / 2)
  rw [mul_div_cancel₀ _ two_ne_zero] at h5
  have h6 : 1 / 2 * |z.arg / 2| ≤ |Real.sin (z.arg / 2)| := le_trans (mul_le_mul_of_nonneg_right
    (by rw [div_le_div_iff₀ two_pos Real.pi_pos]; linarith [Real.pi_le_four]) (abs_nonneg _)) h4
  have h7 := pow_le_pow_left₀ (by positivity) h6 2
  rw [mul_pow, sq_abs, sq_abs, h5] at h7
  rw [h2]
  constructor <;> linarith

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S]
  {a b F : N → ℂ} {c : ℝ} {K M : List (ℝ × (N → ℂ))}
  {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} {J : S × ℝ → N} {ρ : ℝ} {g : S → ℂ}

/-- **The torus around a hole.** -/
theorem IsStack.exists_holeTube (H : IsStack a b M) (hM : M.Perm ((c, F) :: K))
    (hK : ∀ q ∈ K, q.1 ≠ c) (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
    (hJ : IsCollar F J ρ) (hρ : ρ < Real.pi) (hg : IsCrossing g fun s => b (J (s, 0))) {η : ℝ}
    (hη : 0 < η) :
    ∃ (r : ℝ) (τ : torusPiece 0 isLocalFrameOn_planeFrame → (H.cylinder hf).piece),
      0 < r ∧ r < η ∧ Piece.IsPart τ ∧ (∀ x, |((H.cylinder hf).base (τ x)).1 - c| < η) ∧
      ∀ x, (((H.cylinder hf).base x).1 - c) ^ 2 +
          Complex.normSq (F ((H.cylinder hf).base x).2 - 1) = r ^ 2 →
        (∀ s t, |t| < ρ → J (s, t) = ((H.cylinder hf).base x).2 → g s ≠ 1) → x ∈ range τ := by
  have hMK : ∀ h ∈ (c, F) :: K, h ∈ M := fun h => hM.mem_iff.2
  have hc := (H.hole (c, F) (hMK _ List.mem_cons_self)).1
  have hK1 : ∀ h ∈ K, IsCircleMap h.2 := fun h hh =>
    (H.hole h (hMK h (List.mem_cons_of_mem _ hh))).2
  obtain ⟨δ, hδ, hδη, hδρ, hδ1, hδc, hδK⟩ : ∃ δ > 0, δ < η ∧ δ < ρ ∧ δ < 1 ∧ δ < 1 - c ∧
      ∀ q ∈ K, δ < |q.1 - c| := by
    have h1 {m : ℝ} (hm : 0 < m) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < m :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hm)
    obtain ⟨δ, h2, h3, h4, h5, h6, h7⟩ := ((h1 hη).and ((h1 hJ.pos).and ((h1 one_pos).and
      ((h1 (sub_pos.2 hc.2)).and (((List.finite_toSet K).eventually_all.2
        fun q hq => h1 (abs_pos.2 (sub_ne_zero.2 (hK q hq)))).and self_mem_nhdsWithin))))).exists
    exact ⟨δ, h7, h2, h3, h4, h5, h6⟩
  obtain ⟨κ, r, hκs, hκi, hκ, hr, hκr⟩ := hg.exists_annulus
    (H.right.contMDiff.continuous.comp (hJ.contMDiff.continuous.comp (by fun_prop)))
    fun s => H.right.norm_eq_one _
  rw [← range_bandPoint] at hκs hκi hr hκr
  set C := H.cylinder hf
  let ε := δ / Real.exp Real.pi
  have hε : 0 < ε := div_pos hδ (Real.exp_pos _)
  have hn : ∀ w ∈ range bandPoint, ε * ‖w‖ < δ := fun w hw => by
    rw [range_bandPoint] at hw
    have h1 := (Real.log_lt_iff_lt_exp (norm_pos_iff.2 hw.2)).1 (abs_lt.1 hw.1).2
    rw [div_mul_eq_mul_div, div_lt_iff₀ (Real.exp_pos _)]
    exact mul_lt_mul_of_pos_left h1 hδ
  have hre : ∀ w ∈ range bandPoint, |ε * w.re| < δ := fun w hw => by
    rw [abs_mul, abs_of_pos hε]
    exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hε.le).trans_lt (hn w hw)
  have him : ∀ w ∈ range bandPoint, |ε * w.im| < δ := fun w hw => by
    rw [abs_mul, abs_of_pos hε]
    exact (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) hε.le).trans_lt (hn w hw)
  let Φ (z : ℂ × ℂ) : ℝ × C := (c + ε * z.1.re, J (κ z.2, ε * z.1.im))
  have hκv : ∀ v ∈ range bandPoint, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ κ v ∧
      b (J (κ v, 0)) = r v ^ 2 * v := fun v hv => by
    have h1 := hv
    rw [range_bandPoint] at h1
    exact ⟨(hκ v h1.1 h1.2).1, (hκ v h1.1 h1.2).2.2⟩
  have hloc : ∀ z ∈ annuli, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ).prod (𝓡 3)) ∞ Φ z := by
    intro z hz
    let A : (ℂ × ℂ) ≃L[ℝ] ℝ × ℂ × ℝ := ((Complex.equivRealProdCLM.prodCongr (.refl ℝ ℂ)).trans
      (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℂ)).trans
        ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.prodComm ℝ ℝ ℂ))
    have hA : A z = (z.1.re, z.2, z.1.im) := rfl
    let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft (Units.mk0 ε hε.ne')
    have h1 := ((hκv _ hz.2).1.prodMap (e.toDiffeomorph.isLocalDiffeomorph z.1.im)).comp _ _
      (hJ.isLocalDiffeomorphAt (κ z.2) (ε * z.1.im) (abs_lt.1 ((him _ hz.1).trans hδρ)))
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h1
    have h2 := isLocalDiffeomorphAt_cylinderChart hε.ne' c (p := A z) h1
    exact (A.toDiffeomorph.isLocalDiffeomorph z).comp _ _ h2
  have hinj : InjOn Φ annuli := fun z hz z' hz' h => by
    have h1 := hJ.injOn ⟨mem_univ _, abs_lt.1 ((him _ hz.1).trans hδρ)⟩
      ⟨mem_univ _, abs_lt.1 ((him _ hz'.1).trans hδρ)⟩ (congrArg Prod.snd h)
    exact Prod.ext (Complex.ext (mul_left_cancel₀ hε.ne' (add_left_cancel (congrArg Prod.fst h)))
      (mul_left_cancel₀ hε.ne' (congrArg Prod.snd h1))) (hκi hz.2 hz'.2 (congrArg Prod.fst h1))
  have hFJ : ∀ z ∈ annuli, F (Φ z).2 = Complex.exp ((ε * z.1.im : ℝ) * Complex.I) := fun z hz =>
    hJ.apply_eq _ _ (abs_lt.1 ((him _ hz.1).trans hδρ))
  have hKΦ : ∀ x : ℝ, |x| < δ → ∀ y, stackHole K (c + x, y) ≠ 0 := fun x hx y =>
    stackHole_ne_zero hK1 fun q hq h => ((hδK q hq).trans_eq (by
      rw [h, add_sub_cancel_left])).not_gt hx
  have hpart : ∀ z ∈ annuli, Φ z ∈ C.part := fun z hz => by
    have h1 := abs_lt.1 (hre _ hz.1)
    refine ⟨⟨⟨?_, ?_⟩, trivial⟩, fun h0 => ?_⟩
    · show -1 < c + ε * z.1.re
      linarith [hc.1]
    · show c + ε * z.1.re < 1
      linarith
    · have h2 : stackHole K (Φ z) * fibreHole ((Φ z).1 - c : ℝ) (F (Φ z).2) = 0 :=
        (stackHole_of_perm hM _).symm.trans h0
      obtain ⟨h3, h4⟩ := (fibreHole_eq_zero_iff (by
        rw [hFJ z hz, Complex.norm_exp_ofReal_mul_I])).1
          ((mul_eq_zero.1 h2).resolve_left (hKΦ _ (hre _ hz.1) _))
      have h5 := congrArg Complex.arg ((hFJ z hz).symm.trans h4)
      have h6 := abs_lt.1 (((him _ hz.1).trans hδρ).trans hρ)
      rw [Complex.arg_exp_mul_I, Complex.arg_one, toIocMod_eq_self Real.two_pi_pos |>.2
        ⟨h6.1, by linarith [h6.2]⟩] at h5
      have h7 : z.1 = 0 := Complex.ext
        ((mul_eq_zero.1 (show ε * z.1.re = 0 by simpa [Φ] using h3)).resolve_left hε.ne')
        ((mul_eq_zero.1 h5).resolve_left hε.ne')
      exact (range_bandPoint.subset hz.1).2 h7
  -- the functions of the covering
  have hJc := hJ.contMDiff.continuous
  have hy : ContinuousOn (fun p : ℝ × ℂ × ℂ => (c + p.1 * (ε * p.2.1.re),
      J (κ p.2.2, p.1 * (ε * p.2.1.im)))) (Icc 0 1 ×ˢ annuli) := by
    have h1 : ContinuousOn (fun p : ℝ × ℂ × ℂ => κ p.2.2) (Icc 0 1 ×ˢ annuli) :=
      hκs.continuousOn.comp (by fun_prop) fun p hp => hp.2.2
    exact ContinuousOn.prodMk (by fun_prop) (hJc.comp_continuousOn (h1.prodMk (by fun_prop)))
  have key {e : ℝ × N → ℂ} (he : Continuous e) (he0 : ∀ x : ℝ, |x| < δ → ∀ y, e (c + x, y) ≠ 0) :
      IsSquareTimes annuli (fun z => e (c, J (κ z.2, 0)))
        fun z => e (c + ε * z.1.re, J (κ z.2, ε * z.1.im)) := by
    have h1 := IsSquareTimes.of_homotopy (he.comp_continuousOn hy) fun t ht z hz => he0 _ (by
      rw [abs_mul, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans_lt (hre _ hz.1)) _
    simpa using h1
  have hKc : Continuous (stackHole K) := (contMDiff_stackHole hK1).continuous
  have hac : Continuous fun p : ℝ × N => a p.2 * stackHole K p :=
    (H.left.contMDiff.continuous.comp continuous_snd).mul hKc
  have ha0 : ∀ x : ℝ, |x| < δ → ∀ y, a y * stackHole K (c + x, y) ≠ 0 := fun x hx y =>
    mul_ne_zero (fun h => by simpa [h] using H.left.norm_eq_one y) (hKΦ x hx y)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, IsSquareTimes annuli (fun z => z.2 ^ k)
      fun z => a (J (κ z.2, 0)) * stackHole K (c, J (κ z.2, 0)) := by
    have h1 : {ζ : ℂ | ζ ≠ 0 ∧ |Real.log ‖ζ‖| < Real.pi} = range bandPoint := by
      rw [range_bandPoint]
      exact Set.ext fun ζ => and_comm
    obtain ⟨k, hk⟩ := exists_annulus_root Real.pi_pos
      (f := fun v => a (J (κ v, 0)) * stackHole K (c, J (κ v, 0)))
      (hac.comp_continuousOn (continuousOn_const.prodMk (hJc.comp_continuousOn
        ((h1 ▸ hκs.continuousOn).prodMk continuousOn_const)))) fun v _ _ => by
          simpa using ha0 0 (by simpa using hδ) (J (κ v, 0))
    rw [h1] at hk
    exact ⟨k, hk.comp continuousOn_snd fun z hz => hz.2⟩
  have h0 : IsSquareTimes annuli (fun z => z.1 ^ 1 * z.2 ^ k) fun z => C.label 0 (Φ z) := by
    have h1 := (hJ.isSquareTimes_hole hρ (U := {w : ℂ × S | w.1 ≠ 0 ∧ |ε * w.1.im| < ρ}) hε
      fun w hw => hw).comp (V := annuli) (u := fun z => (z.1, κ z.2))
        (continuousOn_fst.prodMk (hκs.continuousOn.comp continuousOn_snd fun z hz => hz.2))
          fun z hz => ⟨(range_bandPoint.subset hz.1).2, (him _ hz.1).trans hδρ⟩
    obtain ⟨s, hs, h2⟩ := h1.mul (hk.trans (key hac ha0))
    refine ⟨s, hs, fun z hz => ⟨(h2 z hz).1, ?_⟩⟩
    have h3 := (h2 z hz).2
    show a (Φ z).2 * stackHole M (Φ z) = s z ^ 2 * (z.1 ^ 1 * z.2 ^ k)
    refine (congrArg (a (Φ z).2 * ·) (stackHole_of_perm hM _)).trans ?_
    rw [pow_one]
    refine Eq.trans ?_ h3
    show a (Φ z).2 * (stackHole K (Φ z) * fibreHole (c + ε * z.1.re - c : ℝ) (F (Φ z).2)) =
      ((1 - (ε * z.1.re : ℝ)) - (1 + (ε * z.1.re : ℝ)) * F (Φ z).2) *
        (a (Φ z).2 * stackHole K (Φ z))
    rw [add_sub_cancel_left, fibreHole]
    ring
  have h1 : IsSquareTimes annuli (fun z => z.1 ^ 0 * z.2 ^ 1) fun z => C.label 1 (Φ z) := by
    have h2 := key (e := fun p => b p.2) (H.right.contMDiff.continuous.comp continuous_snd)
      fun _ _ y h => by simpa [h] using H.right.norm_eq_one y
    refine IsSquareTimes.trans ⟨fun z => r z.2, hr.comp continuousOn_snd fun z hz => hz.2,
      fun z hz => ⟨fun h => ?_, ?_⟩⟩ h2
    · have h3 := H.right.norm_eq_one (J (κ z.2, 0))
      simp [(hκv _ hz.2).2, h] at h3
    · show b (J (κ z.2, 0)) = r z.2 ^ 2 * (z.1 ^ 0 * z.2 ^ 1)
      rw [(hκv _ hz.2).2, pow_zero, one_mul, pow_one]
  have hz₀ : ((bandPoint 0, bandPoint 0) : ℂ × ℂ) ∈ annuli := ⟨mem_range_self _, mem_range_self _⟩
  obtain ⟨x₀, -⟩ : Φ (bandPoint 0, bandPoint 0) ∈ range C.base :=
    (IsLabelling.range_base (hA := C.isLabelling) (hE := HoledCylinder.finrank_cylinder)
      (he := isLocalFrameOn_cylinderFrame C.isLocalFrameOn)).ge (hpart _ hz₀)
  have : Nonempty (C.isLabelling.piece HoledCylinder.finrank_cylinder
    (isLocalFrameOn_cylinderFrame C.isLocalFrameOn)) := ⟨x₀⟩
  obtain ⟨τ, hτ, hτ1⟩ := exists_isPart_annuli (hA := C.isLabelling)
    (hE := HoledCylinder.finrank_cylinder) (he := isLocalFrameOn_cylinderFrame C.isLocalFrameOn)
    (fun z hz => ⟨hloc z hz, hpart z hz⟩) hinj (m := ![![1, k], ![0, 1]]) (by simp)
    (Fin.forall_fin_two.2 ⟨h0, h1⟩)
  have hεδ : 4 * ε < δ := by
    have h2 : 4 < Real.exp Real.pi := by
      linarith [Real.add_one_lt_exp Real.pi_ne_zero, Real.pi_gt_three]
    rw [← mul_div_assoc, div_lt_iff₀ (Real.exp_pos _)]
    nlinarith
  refine ⟨ε, τ, hε, by linarith, hτ, fun x => ?_, fun x hx hxg => (hτ1 x).1 ?_⟩
  · obtain ⟨z, hz, h2⟩ := (hτ1 _).2 ⟨x, rfl⟩
    have h3 : (C.base (τ x)).1 = c + ε * z.1.re := (congrArg Prod.fst h2).symm
    rw [h3, add_sub_cancel_left]
    exact (hre _ hz.1).trans hδη
  · set t := (C.base x).1
    set y := (C.base x).2
    obtain ⟨h2, h3⟩ := normSq_sub_one_mem
      ((H.hole (c, F) (hMK _ List.mem_cons_self)).2.norm_eq_one y)
    have h4 : |(F y).arg| < ρ := (abs_le_of_sq_le_sq (b := 2 * ε) (by nlinarith [sq_nonneg (t - c)])
      (by positivity)).trans_lt (by linarith)
    obtain ⟨s, hs⟩ := hJ.exists_eq y h4
    obtain ⟨v, hv, rfl⟩ := hκr.ge (hxg s _ h4 hs)
    let w : ℂ := ⟨(t - c) / ε, (F y).arg / ε⟩
    have hw : ‖w‖ ^ 2 * ε ^ 2 = (t - c) ^ 2 + (F y).arg ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
      field_simp
    refine ⟨(w, v), ⟨?_, hv⟩, Prod.ext ?_ ?_⟩
    · have h5 : 0 < ε ^ 2 := by positivity
      have h6 : 1 ≤ ‖w‖ := (one_le_sq_iff₀ (norm_nonneg _)).1 (by nlinarith)
      have h7 : ‖w‖ ≤ 3 := abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (t - c)]) (by norm_num) |>.2
      rw [range_bandPoint]
      refine ⟨abs_lt.2 ⟨by linarith [Real.log_nonneg h6, Real.pi_pos], ?_⟩,
        norm_pos_iff.1 (by linarith)⟩
      linarith [Real.log_le_sub_one_of_pos (one_pos.trans_le h6), Real.pi_gt_three]
    · show c + ε * ((t - c) / ε) = t
      rw [mul_div_cancel₀ _ hε.ne', add_sub_cancel]
    · show J (κ v, ε * ((F y).arg / ε)) = y
      rwa [mul_div_cancel₀ _ hε.ne']

end FurtherProofs.PropertyP
