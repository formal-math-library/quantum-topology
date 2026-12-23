/-
Complex structures for which a fibre of a map to the circle is a complex curve.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.Cancel.Loop.Proofs.Curve
import Canon.Lemmas.FloerTheory.NegativeDefinite.Cancel.Loop.Proofs.TubeGerm
import Canon.Lemmas.Knot.TubeBoundary
import Canon.Lemmas.Manifold.BallChart
import Canon.Lemmas.Manifold.LeftInverse
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.CrossTube
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Visible
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Collar

/-!
# Changes of complex structures next to a fibre

A complex structure on the cylinder over a closed framed three-manifold is changed in an open set so
that it is homotopic to one for which a given fibre of a map to the circle is a complex curve.  The
open set has to meet the fibre, and its part off the fibre has to be connected: then it contains a
knot which crosses the fibre once.

## Main results

* `FurtherProofs.PropertyP.IsCollar.exists_crossTube`: a solid torus which crosses the fibre once.
* `FurtherProofs.PropertyP.IsCircleMap.exists_isNormalField`: the change of the complex structure.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter Module Manifold Function Metric

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  {E : N → ℂ} {J : S × ℝ → N} {ρ : ℝ}

/-- A knot which crosses the fibre once. -/
theorem IsCollar.exists_knot (hJ : IsCollar E J ρ) (hρ : ρ < Real.pi)
    (hE : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ E) {O : Set N} (hO : IsOpen O)
    (hOE : IsPreconnected (O \ {x | E x = 1})) {s : S} (hs : J (s, 0) ∈ O) :
    ∃ K : Knot.Link (𝓡 3) N 1, (∀ᶠ t in 𝓝 (0 : ℝ), K 0 t = J (s, t)) ∧
      ∀ t, 0 < |t| → |t| ≤ Real.pi → K 0 t ∈ O \ {x | E x = 1} := by
  have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun t : ℝ => J (s, t) :=
    hJ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  obtain ⟨a, ha, haO⟩ := Metric.mem_nhds_iff.1 (hc.continuous.continuousAt.preimage_mem_nhds
    (hO.mem_nhds hs))
  have hρ0 := hJ.pos
  have h1 : ∀ {t}, t ∈ Ioo (-(min a ρ)) (min a ρ) → t ∈ Ioo (-ρ) ρ := fun ht =>
    ⟨by linarith [ht.1, min_le_right a ρ], ht.2.trans_le (min_le_right _ _)⟩
  have harg := fun t ht => hJ.arg_apply hρ.le s (t := t) ht
  have hmem : ∀ t ∈ Ioo (-(min a ρ)) (min a ρ), t ≠ 0 → J (s, t) ∈ O \ {x | E x = 1} :=
    fun t ht h0 => ⟨haO (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact (abs_lt.2 ht).trans_le (min_le_left _ _)), fun h => h0 (by
      rw [← harg t (h1 ht), show E (J (s, t)) = 1 from h, Complex.arg_one])⟩
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  have hGo : IsOpen (O \ {x | E x = 1}) :=
    hO.sdiff (isClosed_singleton.preimage hE.continuous)
  have hpos := lt_min ha hρ0
  refine FloerTheory.NegativeDefinite.exists_knot_through_arc hGo
    (hGo.isConnected_iff_isPathConnected.1 ⟨⟨_, hmem (min a ρ / 2) ⟨by linarith, by linarith⟩
      (by positivity)⟩, hOE⟩) hpos (fun t _ => hc t) (fun t ht => ?_) (fun t ht t' ht' h => ?_) hmem
  · have h2 := hJ.isLocalDiffeomorphAt s t (h1 ht)
    rw [show (fun t : ℝ => J (s, t)) = J ∘ fun t => (s, t) from rfl, mfderiv_comp t
      (h2.mdifferentiableAt (by simp)) (mdifferentiableAt_const.prodMk mdifferentiableAt_id),
      mfderiv_prod_right]
    exact (h2.mfderivToContinuousLinearEquiv (by simp)).injective.comp
      fun v w h => (Prod.ext_iff.1 h).2
  · rw [← harg t (h1 ht), ← harg t' (h1 ht')]
    exact congrArg (fun x => Complex.arg (E x)) h

variable [CompactSpace N] [IsManifold (𝓡 2) ∞ S]

/-- A tube of a knot which crosses the fibre once, in which the fibre is a disc. -/
theorem IsCollar.exists_tube (hJ : IsCollar E J ρ) (hρ : ρ < Real.pi)
    (hE : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ E) (o : Orientation (𝓡 3) N) {s : S} {K : Knot.Link (𝓡 3) N 1}
    (hK : ∀ᶠ t in 𝓝 (0 : ℝ), K 0 t = J (s, t)) :
    ∃ (β : ℂ → S) (A : Knot.Tube K), IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ β ∧ Injective β ∧
      ∀ᶠ p in 𝓝 0, A 0 p = J (β p.2, p.1) := by
  obtain ⟨i, hi, hinj, hi0⟩ := exists_ballChart (E := EuclideanSpace ℝ (Fin 2)) s
  let L : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  have hβ : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ (i ∘ L) := fun w =>
    (L.toDiffeomorph.isLocalDiffeomorph w).comp _ _ (hi _)
  have hβ0 : i (L 0) = s := by rw [map_zero, hi0]
  have hP : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ fun p : ℝ × ℂ => J (i (L p.2), p.1) :=
    hJ.contMDiff.comp ((hβ.contMDiff.comp contDiff_snd.contMDiff).prodMk contDiff_fst.contMDiff)
  have h0 : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨neg_lt_zero.2 hJ.pos, hJ.pos⟩
  have hbij : Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (fun p : ℝ × ℂ => J (i (L p.2), p.1)) 0) := by
    have : Nonempty S := ⟨s⟩
    obtain ⟨r, hrJ, hr⟩ := hJ.exists_projection hρ.le
    have h1 : E (J (i (L 0), 0)) = 1 := by simp [hJ.apply_eq _ 0 h0]
    have h2 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun x => Complex.arg (E x)) (J (i (L 0), 0)) :=
      ((contDiffAt_arg (n := ∞) (by rw [h1]; exact Complex.one_mem_slitPlane)).comp_contMDiffAt
        (hE _)).mdifferentiableAt (by simp)
    have h3 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) (fun x => (hβ 0).localInverse (r x))
        (J (i (L 0), 0)) := by
      refine MDifferentiableAt.comp (I' := 𝓡 2) _ ?_ ((hr _ (by
        rw [h1, Complex.arg_one, abs_zero]; exact hJ.pos)).2.mdifferentiableAt (by simp))
      rw [hrJ _ 0 h0]
      exact (hβ 0).localInverse_mdifferentiableAt (by simp)
    refine bijective_mfderiv_of_leftInverse (g := fun x => (Complex.arg (E x),
      (hβ 0).localInverse (r x))) (hP.mdifferentiableAt (by simp)) (h2.prodMk_space h3) ?_ (by simp)
    filter_upwards [continuous_fst.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds h0),
      continuous_snd.continuousAt.eventually (hβ 0).localInverse_eventuallyEq_left] with p hp hp'
    exact Prod.ext (hJ.arg_apply hρ.le _ hp) ((congrArg _ (hrJ _ _ hp)).trans hp')
  have hPK : ∀ᶠ t in 𝓝 (0 : ℝ), J (i (L (((t, 0) : ℝ × ℂ).2)), ((t, 0) : ℝ × ℂ).1) = K 0 t :=
    hK.mono fun t ht => by rw [ht, hβ0]
  obtain ⟨o', ho'⟩ : ∃ o' : Orientation (𝓡 3) N, (Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt o' (fun p : ℝ × ℂ => J (i (L p.2), p.1)) 0 :=
    (Orientation.preservesAt_or_neg _ o hbij).elim (fun h => ⟨o, h⟩) fun h => ⟨-o, h⟩
  obtain ⟨A, -, hA⟩ := K.exists_tube_eventuallyEq o' (.of_forall fun p => hP p) hbij hPK ho'
  exact ⟨i ∘ L, A, hβ, hinj.comp L.injective, hA⟩

/-- **A solid torus which crosses the fibre once**, in a given open set whose part off the fibre is
connected. -/
theorem IsCollar.exists_crossTube (hJ : IsCollar E J ρ) (hρ : ρ < Real.pi)
    (hE : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ E) (o : Orientation (𝓡 3) N) {O : Set N} (hO : IsOpen O)
    (hne : (O ∩ {x | E x = 1}).Nonempty) (hOE : IsPreconnected (O \ {x | E x = 1})) {v : N → ℍ[ℝ]}
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ v) :
    ∃ (T C : Set N) (D : Set S) (π : N → S) (p : ℍ[ℝ]), IsCrossTube (fun s => J (s, 0)) T C D π ∧
      T ⊆ O ∧ p * p = -1 ∧ ∀ x ∈ T, v x ≠ p := by
  obtain ⟨x, hxO, hx⟩ := hne
  have harg : Complex.arg (E x) = 0 := by rw [show E x = 1 from hx, Complex.arg_one]
  obtain ⟨s, hs⟩ := hJ.exists_eq x (by rw [harg, abs_zero]; exact hJ.pos)
  rw [harg] at hs
  subst hs
  obtain ⟨K, hK, hKO⟩ := hJ.exists_knot hρ hE hO hOE hxO
  obtain ⟨p, hp, hpK⟩ := exists_mul_self_ne ((hv.comp (K.contMDiff 0)).contDiff.of_le (by simp))
  obtain ⟨β, A, hβ, hβi, hA⟩ := hJ.exists_tube hρ hE o hK
  have h0 : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨neg_lt_zero.2 hJ.pos, hJ.pos⟩
  -- a thin tube
  have hgood : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ t ∈ Icc (-Real.pi) Real.pi,
      A 0 (t, w) ∈ O ∧ v (A 0 (t, w)) ≠ p ∧ (E (A 0 (t, w)) = 1 → t = 0) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    have hc : Continuous fun z : ℂ × ℝ => A 0 (z.2, z.1) := (A.continuous 0).comp (by fun_prop)
    have h1 : A 0 (t, 0) ∈ O := by
      rw [A.core]
      rcases eq_or_ne t 0 with rfl | h
      · rwa [hK.self_of_nhds]
      · exact (hKO t (abs_pos.2 h) (abs_le.2 ht)).1
    have h2 : ∀ᶠ z in 𝓝 ((0 : ℂ), t), A 0 (z.2, z.1) ∈ O := (hO.preimage hc).mem_nhds h1
    have h3 : ∀ᶠ z in 𝓝 ((0 : ℂ), t), v (A 0 (z.2, z.1)) ≠ p :=
      (isOpen_ne_fun (hv.continuous.comp hc) continuous_const).mem_nhds
        (show v (A 0 (t, 0)) ≠ p by rw [A.core]; exact hpK t)
    have h4 : ∀ᶠ z in 𝓝 ((0 : ℂ), t), E (A 0 (z.2, z.1)) = 1 → z.2 = 0 := by
      rcases eq_or_ne t 0 with rfl | h
      · have h5 : Tendsto (fun z : ℂ × ℝ => (z.2, z.1)) (𝓝 (0, 0)) (𝓝 0) :=
          (continuous_snd.prodMk continuous_fst).tendsto' _ _ rfl
        filter_upwards [h5.eventually hA, continuous_snd.continuousAt.eventually_mem
          (isOpen_Ioo.mem_nhds h0)] with z hz hz' h6
        rw [← hJ.arg_apply hρ.le (β z.1) hz', ← show A 0 (z.2, z.1) = J (β z.1, z.2) from hz, h6,
          Complex.arg_one]
      · have h5 : E (A 0 (t, 0)) ≠ 1 := by
          rw [A.core]
          exact (hKO t (abs_pos.2 h) (abs_le.2 ht)).2
        filter_upwards [(isOpen_ne_fun (hE.continuous.comp hc) continuous_const).mem_nhds
          (x := ((0 : ℂ), t)) h5] with z hz h6
        exact absurd h6 hz
    exact h2.and (h3.and h4)
  have hA0 : ∀ᶠ w in 𝓝 (0 : ℂ), A 0 (0, w) = J (β w, 0) :=
    ((continuous_const.prodMk continuous_id).tendsto' (0 : ℂ) (0 : ℝ × ℂ) rfl).eventually hA
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hgood.and hA0)
  have hred : ∀ t w, ‖w‖ < ε → A 0 (t, w) ∈ O ∧ v (A 0 (t, w)) ≠ p ∧
      (E (A 0 (t, w)) = 1 → A 0 (t, w) = A 0 (0, w)) := fun t w hw => by
    rw [← A.apply_arg_exp]
    obtain ⟨h1, h2, h3⟩ := (hball w (mem_ball_zero_iff.2 hw)).1 (Complex.arg (Circle.exp t : ℂ))
      ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
    exact ⟨h1, h2, fun h => by rw [h3 h]⟩
  -- the coordinate in the disc
  let z : N → ℂ := fun x => (invFun (A 0) x).2
  have hz : ∀ t w, z (A 0 (t, w)) = w := fun t w =>
    A.disc_eq_of_apply_eq (invFun_eq ⟨(t, w), rfl⟩)
  have hzs : ∀ t w, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ z (A 0 (t, w)) := fun t w => by
    obtain ⟨g, hg0, hg, hfg⟩ := exists_contMDiffAt_rightInverse (n := ∞) (by simp)
      ((A.contMDiff_self 0) (t, w)) (A.mfderiv_self_bijective 0 (t, w))
    refine (contDiff_snd.contDiffAt.comp_contMDiffAt hg).congr_of_eventuallyEq ?_
    filter_upwards [hfg] with y hy
    conv_lhs => rw [← hy]
    exact hz _ _
  refine ⟨A 0 '' (univ ×ˢ ball 0 ε), A 0 '' (univ ×ˢ closedBall 0 (ε / 2)), β '' ball 0 (ε / 2),
    fun x => β (z x), p, ⟨A.isOpenMap 0 _ (isOpen_univ.prod isOpen_ball),
      (A.isCompact_image_closedBall 0 _).isClosed, image_mono (prod_mono_right
        (closedBall_subset_ball (by linarith))), hβ.isOpenMap _ isOpen_ball,
      (nonempty_ball.2 (by positivity)).image _, ?_, ?_, ?_, ?_, ?_⟩, ?_, hp, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    have hw' : w ∈ ball (0 : ℂ) ε := ball_subset_ball (by linarith) hw
    exact ⟨(0, w), ⟨mem_univ _, hw'⟩, (hball w hw').2⟩
  · rintro s ⟨⟨t, w⟩, ⟨-, hw⟩, hs⟩
    have h1 : E (J (s, 0)) = 1 := by simp [hJ.apply_eq s 0 h0]
    have h2 : J (s, 0) = J (β w, 0) := by
      rw [← (hball w hw).2, ← hs]
      exact (hred t w (mem_ball_zero_iff.1 hw)).2.2 (by rw [hs, h1])
    show β (z (J (s, 0))) = s
    rw [← hs, hz]
    exact (congrArg Prod.fst (hJ.injOn ⟨mem_univ _, h0⟩ ⟨mem_univ _, h0⟩ h2)).symm
  · rintro _ ⟨⟨t, w⟩, -, rfl⟩
    exact (hβ.contMDiff _).comp _ (hzs t w)
  · rintro _ ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    show J (β (z (A 0 (t, w))), 0) ∈ _
    rw [hz, ← (hball w hw).2]
    exact ⟨(0, w), ⟨mem_univ _, hw⟩, rfl⟩
  · rintro _ ⟨⟨t, w⟩, -, rfl⟩ ⟨w', hw', h⟩
    rw [hz] at h
    exact ⟨(t, w), ⟨mem_univ _, ball_subset_closedBall (hβi h ▸ hw')⟩, rfl⟩
  · rintro _ ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    exact (hred t w (mem_ball_zero_iff.1 hw)).1
  · rintro _ ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    exact (hred t w (mem_ball_zero_iff.1 hw)).2.1

/-- **The change of a complex structure next to a fibre.**  The complex structure `v` on the
cylinder over a closed framed three-manifold is changed in the open set `O`, and then it is
homotopic to one for which the fibre of `E` over `1` is a complex curve. -/
theorem IsCircleMap.exists_isNormalField {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]
    (o : Orientation (𝓡 3) N) {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) {E : N → ℂ} (hE : IsCircleMap E)
    (hr : ∀ x, E x = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) E x ≠ 0) (hc : IsPreconnected {x | E x = 1})
    {O : Set N} (hO : IsOpen O) (hne : (O ∩ {x | E x = 1}).Nonempty)
    (hOE : IsPreconnected (O \ {x | E x = 1})) {v : N → ℍ[ℝ]} (hv : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ v)
    (hv1 : ∀ x, v x * v x = -1) :
    ∃ w : ℝ × N → ℍ[ℝ], ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ w ∧ (∀ p, w p * w p = -1) ∧
      (∀ x ∉ O, w (0, x) = v x) ∧ IsNormalField f E fun x => w (1, x) := by
  obtain ⟨S, _, _, _, _, _, _, J, ρ, hJ, hρ⟩ := exists_isCollar hE.contMDiff hE.norm_eq_one hr
    ⟨hne.mono inter_subset_right, hc⟩
  obtain ⟨n, hn, hn1⟩ := hJ.exists_normal hE.contMDiff hf
  obtain ⟨T, C, D, π, p, hT, hTO, hp, hpT⟩ :=
    hJ.exists_crossTube hρ hE.contMDiff o hO hne hOE hv
  obtain ⟨w, hw, hw1, hw0, hwn⟩ := hJ.exists_field hρ hE.contMDiff hE.norm_eq_one hT hv hv1 hn
    (fun s => (hn1 s).1) hp hpT
  refine ⟨w, hw, hw1, fun x hx => hw0 x fun h => hx (hTO h),
    hw.comp (contMDiff_const.prodMk contMDiff_id), fun x => hw1 _, fun x hx => ?_⟩
  have h1 : Complex.arg (E x) = 0 := by rw [hx, Complex.arg_one]
  obtain ⟨s, hs⟩ := hJ.exists_eq x (by rw [h1, abs_zero]; exact hJ.pos)
  rw [h1] at hs
  subst hs
  simp only [hwn]
  exact (hn1 s).2

end FurtherProofs.PropertyP
