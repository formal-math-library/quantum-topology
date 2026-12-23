/-
Lifts of the unfolded power to nearby twisted curves at a branch disc.
-/
import Canon.Lemmas.BorderedFloer.Strips.Source.BranchPiece
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Source.BranchDisc

/-!
# The piece of a nearby twisted curve at a branch disc

In coordinates in which the piece of a late twisted curve at a branch disc is holomorphic the
projection to the strip is near the power, so it is the unfolded power by one small parameter at a
coordinate near the identity.  This gives a lift of the unfolded power on which the values of the
moving map converge.

## Main results

* `BorderedFloer.Isotopy.IsEmbeddedApproximationOn.exists_branchPiece`.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer Metric DiscBranchedCover EuclideanHalfSpace BorderedRiemannSurface

noncomputable section

namespace BorderedFloer.Isotopy

open Strips

namespace IsEmbeddedApproximationOn

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedSequence Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {Jn : ℕ → H.StructureFamily} {x y x' y' : H.Generator} {O' : Set ℂ}
  {ρs ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
  [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)]
  {Pmn Ppn En : ∀ n, Set (Xn n)} {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ}
  {ι κ : Type*} [Fintype ι] [Fintype κ] {D : DeformationData v ι κ} {i : ι}
  {ϑ : OpenPartialHomeomorph ℂ ℂ} {R ρ : ℝ}

/-- **The lift at a branch disc.** Late curves have, for small parameters tending to zero, lifts of
the unfolded power on one disc, with values on the surface near those of the limit. -/
theorem exists_branchPiece (hA : IsEmbeddedApproximationOn H O' J Jn x y ρs x' y' ρs' Pm Pp E u v w
    Pmn Ppn En un vn)
    (hO : ∀ c : ℂ, c.re ∈ Ioo (0 : ℝ) 1 → StripCover.toDisc c ∈ O')
    {V : Set H.Surface}
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hJn : ∀ n, (Jn n : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hc : IsBranchCoordinate J Pm Pp (H.moving Pm Pp u v) D i ϑ R ρ) :
    ∃ r₀ > 0, r₀ < (D.cut i).rIn ∧ closedBall (0 : ℂ) r₀ ⊆ ϑ.source ∧
      ∃ (b : ℕ → Fin (D.order i - 1) → ℂ) (θ : ℕ → ℂ → ℂ),
        Tendsto b atTop (𝓝 0) ∧ TendstoUniformlyOn θ id atTop (closedBall 0 r₀) ∧
        ∀ᶠ n in atTop, ContinuousOn (θ n) (closedBall 0 r₀) ∧ ∃ Ψ : ℂ → Xn n,
          ContinuousOn Ψ (closedBall 0 r₀) ∧ InjOn Ψ (closedBall 0 r₀) ∧
          ∀ z ∈ closedBall (0 : ℂ) r₀, θ n z ∈ ϑ.source ∧ Ψ z ∈ (𝓡∂ 2).interior (Xn n) ∧
            Ψ z ∉ Pmn n ∪ Ppn n ∧
            vn n (Ψ z) = D.value i + (z ^ D.order i + ∑ j, b n j * z ^ (j : ℕ)) ∧
            H.movings Pmn Ppn un vn n (Ψ z) = (chartAt ℂ
                (H.moving Pm Pp u v ((D.disc i).symm 0))).symm (ϑ (θ n z)) := by
  classical
  have := hA.borderedRiemannSurface
  have := fun n => (hA.curves n).source.2
  set Φ := D.disc i
  set c₀ := D.value i
  set m := D.order i
  set c := chartAt ℂ (H.moving Pm Pp u v (Φ.symm 0))
  obtain ⟨R₂, ρ₁, hR₂, hR₂R, -, -, hpow, -, hsheet, hclose⟩ := hA.exists_branchSheet hO hJ hJn hc
  have hR₂s : closedBall (0 : ℂ) R₂ ⊆ ϑ.source :=
    (closedBall_subset_closedBall hR₂R.le).trans hc.radius.2.2
  -- the projection to the strip as a function of the surface coordinate
  set Pr : ∀ n, OpenPartialHomeomorph (Xn n) ℂ → Prop := fun n T => T.target = ball 0 R₂ ∧
    (∀ y, y ∈ T.source ↔ y ∉ Pmn n ∪ Ppn n ∧ ‖vn n y - c₀‖ < ρ₁ ∧
      ∃ z ∈ ball (0 : ℂ) R₂, H.movings Pmn Ppn un vn n y = c.symm (ϑ z)) ∧
    (∀ y ∈ T.source, y ∈ (𝓡∂ 2).interior (Xn n) ∧ H.movings Pmn Ppn un vn n y = c.symm (ϑ (T y))) ∧
    (∀ e ∈ atlas (EuclideanHalfSpace 2) (Xn n), ∀ a : ℂ, 0 < a.im →
      ofComplex a ∈ e.target → param e a ∈ T.source →
        ContDiffAt ℝ ∞ (fun b => T (param e b)) a ∧
          Function.Bijective (fderiv ℝ (fun b => T (param e b)) a)) ∧
    ContDiffOn ℝ ∞ (fun z => vn n (T.symm z)) (ball 0 R₂)
  set G : ℕ → ℂ → ℂ := fun n z =>
    if h : ∃ T, Pr n T then vn n (h.choose.symm z) else 0
  have hG : ∀ᶠ n in atTop, ∃ T, Pr n T ∧ ∀ z, G n z = vn n (T.symm z) :=
    hsheet.mono fun n hn => ⟨hn.choose, hn.choose_spec, fun z => dif_pos hn⟩
  obtain ⟨r, hr, hrR, e, hesymm, he⟩ := exists_straightening (J := J) hJ.1 (fun n =>
    (hJn n).1) hA.structures hc.smooth
    hc.smooth_symm hc.target_subset (c₀ := c₀) (m := m) hR₂ hR₂s hc.equation (G := G)
    (hG.mono fun n ⟨T, hT, hGT⟩ => hT.2.2.2.2.congr fun z _ => hGT z)
    fun δ hδ => by
      filter_upwards [hG, hclose δ hδ] with n ⟨T, hT, hGT⟩ hn z hz
      have hy : T.symm z ∈ T.source := T.map_target (hT.1.symm ▸ hz)
      obtain ⟨hyP, hyv, -⟩ := (hT.2.1 _).1 hy
      rw [hGT z]
      refine hn _ hyP z (ball_subset_closedBall hz) hyv.le ?_
      rw [(hT.2.2.1 _ hy).2, T.right_inv (hT.1.symm ▸ hz)]
  set r₂ := r / 2
  have hr₂ : 0 < r₂ := half_pos hr
  have hr₂R : closedBall (0 : ℂ) r₂ ⊆ closedBall 0 R₂ :=
    closedBall_subset_closedBall ((half_le_self hr.le).trans hrR.le)
  have hinside : ∀ᶠ n in atTop, ∀ w ∈ closedBall (0 : ℂ) r₂, (e n).symm w ∈ ball (0 : ℂ) r := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hesymm r₂ hr₂] with n hn w hw
    have h1 := hn w (hr₂R hw)
    rw [id, dist_comm, dist_eq_norm] at h1
    rw [mem_closedBall_zero_iff] at hw
    rw [mem_ball_zero_iff]
    linarith [norm_le_norm_add_norm_sub' ((e n).symm w) w, show r = r₂ +
      r₂ from (add_halves r).symm]
  -- in the new coordinates it is holomorphic
  set Hf : ℕ → ℂ → ℂ := fun n w => G n ((e n).symm w) - c₀
  set good := fun n => ContinuousOn (Hf n) (closedBall 0 r₂) ∧
    DifferentiableOn ℂ (Hf n) (ball 0 r₂)
  have hgood : ∀ᶠ n in atTop, good n := by
    filter_upwards [hG, he, hinside] with n ⟨T, hT, hGT⟩ ⟨hes, hebij, hehol⟩ hin
    have hball : ball (0 : ℂ) r ⊆ ball 0 R₂ := ball_subset_ball hrR.le
    have hGc : ContinuousOn (G n) (ball 0 R₂) :=
      (hT.2.2.2.2.congr fun z _ => hGT z).continuousOn
    refine ⟨(hGc.comp (e n).symm.continuous.continuousOn fun w hw => hball (hin w hw)).sub
      continuousOn_const, fun w hw => ?_⟩
    refine (DifferentiableAt.sub_const ?_ c₀).differentiableWithinAt
    set z := (e n).symm w
    have hz : z ∈ ball (0 : ℂ) r := hin w (ball_subset_closedBall hw)
    set q := T.symm z
    have hqT : q ∈ T.source := T.map_target (hT.1.symm ▸ hball hz)
    set C := chartAt (EuclideanHalfSpace 2) q
    have hC : C ∈ atlas (EuclideanHalfSpace 2) (Xn n) := chart_mem_atlas _ q
    have hqC : q ∈ C.source := mem_chart_source _ q
    set a := coord C q
    have ha : 0 < a.im := (coord_im_nonneg C q).lt_of_ne' fun h => by
      have hi := (hT.2.2.1 q hqT).1
      rw [← ModelWithCorners.compl_boundary] at hi
      exact hi ((coord_im_eq_zero_iff hC hqC).1 h)
    have hat : ofComplex a ∈ C.target := (coord_mem_half C hqC).2
    have hpa : param C a = q := param_coord C hqC
    set F := fun b => T (param C b)
    have hFa : F a = z := by simp only [F, hpa, q, T.right_inv (hT.1.symm ▸ hball hz)]
    set O := {b : ℂ | 0 < b.im ∧ ofComplex b ∈ C.target} ∩
      param C ⁻¹' (T.source ∩ T ⁻¹' ball 0 r)
    have hO : O ∈ 𝓝 a := inter_mem (((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_preimage_target C)).mem_nhds ⟨ha, hat⟩)
      (((continuousOn_param C).continuousAt ((isOpen_preimage_target C).mem_nhds hat)
        ).preimage_mem_nhds ((T.isOpen_inter_preimage isOpen_ball).mem_nhds (by
          rw [hpa]
          exact ⟨hqT, by rw [mem_preimage, T.right_inv (hT.1.symm ▸ hball hz)]; exact hz⟩)))
    have hcurve := ((hA.curves n).isInsideCurve (hJn n)).curve C hC
    have hhol : ∀ b ∈ interior O, DifferentiableAt ℂ (e n ∘ F) b := by
      intro b hb
      obtain ⟨⟨hb0, hbt⟩, hbT, hbr⟩ := interior_subset hb
      obtain ⟨hFs, -⟩ := hT.2.2.2.1 C hC b hb0 hbt hbT
      have hFd : DifferentiableAt ℝ F b := hFs.differentiableAt (by simp)
      have hts : F b ∈ ϑ.source := hR₂s (ball_subset_closedBall (hball hbr))
      have hval : ∀ b' ∈ O, (⇑c ∘ H.movings Pmn Ppn un vn n ∘ param C) b' = ϑ (F b') ∧
          H.movings Pmn Ppn un vn n (param C b') ∈ c.source := fun b' hb' => by
        have h1 := (hT.2.2.1 _ hb'.2.1).2
        have h2 := hc.target_subset (ϑ.map_source (hR₂s
          (ball_subset_closedBall (hball hb'.2.2))))
        exact ⟨by show c (H.movings Pmn Ppn un vn n (param C b')) = _; rw [h1, c.right_inv h2],
          by rw [h1]; exact c.map_target h2⟩
      have hev : (⇑c ∘ H.movings Pmn Ppn un vn n ∘ param C) =ᶠ[𝓝 b] fun b' => ϑ (F b') := by
        filter_upwards [isOpen_interior.mem_nhds hb] with b' hb'
        exact (hval b' (interior_subset hb')).1
      have heq := hcurve.fderiv_chartAt_apply_I
        (show b ∈ {z : ℂ | 0 < z.im ∧ ofComplex z ∈ C.target}
        from ⟨hb0, hbt⟩) (a₀ := H.moving Pm Pp u v (Φ.symm 0)) (hval b (interior_subset hb)).2
      have hϑd : DifferentiableAt ℝ ϑ (F b) :=
        (hc.smooth.differentiableOn (by simp)).differentiableAt (ϑ.open_source.mem_nhds hts)
      have hfd : fderiv ℝ (⇑c ∘ H.movings Pmn Ppn un vn n ∘ param C) b =
        (fderiv ℝ ϑ (F b)).comp (fderiv ℝ F b) := by
        rw [hev.fderiv_eq]
        exact fderiv_comp b hϑd hFd
      change fderiv ℝ (⇑c ∘ H.movings Pmn Ppn un vn n ∘ param C) b Complex.I =
        PathCoefficients.coefficients (Jn n)
        (H.moving Pm Pp u v (Φ.symm 0)) ((vn n (param C b)).re,
            (⇑c ∘ H.movings Pmn Ppn un vn n ∘ param C) b)
          (fderiv ℝ (⇑c ∘ H.movings Pmn Ppn un vn n ∘ param C) b 1) at heq
      rw [hfd, (hval b (interior_subset hb)).1] at heq
      refine hehol F b hFd hbr ?_
      rw [hGT, show T.symm (F b) = param C b from T.left_inv hbT]
      exact heq
    have hA' : AnalyticAt ℂ (e n ∘ F) a :=
      DifferentiableOn.analyticAt (s := interior O)
        (fun b hb => (hhol b hb).differentiableWithinAt) (interior_mem_nhds.2 hO)
    have hne : deriv (e n ∘ F) a ≠ 0 := by
      intro h0
      obtain ⟨hFs, hFb⟩ := hT.2.2.2.1 C hC a ha hat (by rw [hpa]; exact hqT)
      have h1 := fderiv_comp a (hes.differentiable (by simp) (F a))
        (hFs.differentiableAt (by simp))
      have h2 : fderiv ℝ (⇑(e n) ∘ F) a 1 = 0 := by
        rw [(hA'.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
        simp [h0]
      rw [h1, ContinuousLinearMap.comp_apply] at h2
      exact one_ne_zero (hFb.1 (((hebij (F a)).1 (h2.trans (map_zero _).symm)).trans
        (map_zero _).symm))
    set L := (hA'.hasStrictDerivAt.hasStrictFDerivAt_equiv hne).toOpenPartialHomeomorph
      (⇑(e n) ∘ F)
    have hL : (L : ℂ → ℂ) = e n ∘ F :=
      (hA'.hasStrictDerivAt.hasStrictFDerivAt_equiv hne).toOpenPartialHomeomorph_coe
    have haL : a ∈ L.source :=
      (hA'.hasStrictDerivAt.hasStrictFDerivAt_equiv hne).mem_toOpenPartialHomeomorph_source
    have hLa : L a = w := by rw [hL, Function.comp_apply, hFa]; exact (e n).apply_symm_apply w
    have hwL : w ∈ L.target := hLa ▸ L.map_source haL
    have hsa : L.symm w = a := by rw [← hLa, L.left_inv haL]
    have hLd : DifferentiableAt ℂ L.symm w := (L.hasDerivAt_symm hwL hne (by
      rw [hsa, hL]; exact hA'.differentiableAt.hasDerivAt)).differentiableAt
    have hf : DifferentiableAt ℂ (fun b => vn n (param C b)) a :=
      ((hA.curves n).isStripMap.holomorphic C hC).differentiableAt
        (((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_preimage_target C)).mem_nhds ⟨ha, hat⟩)
    refine ((hsa.symm ▸ hf : DifferentiableAt ℂ (fun b => vn n (param C b)) (L.symm w)).comp w
      hLd).congr_of_eventuallyEq ?_
    filter_upwards [L.open_target.mem_nhds hwL, (L.continuousAt_symm hwL).preimage_mem_nhds
      (hsa.symm ▸ hO)] with w' hw' hbO
    have h1 : e n (F (L.symm w')) = w' := by
      have := L.right_inv hw'
      rwa [hL] at this
    show G n ((e n).symm w') = vn n (param C (L.symm w'))
    conv_lhs => rw [← h1]
    rw [Homeomorph.symm_apply_apply, hGT]
    exact congrArg (vn n) (T.left_inv hbO.2.1)
  have hHlim : ∀ η > 0, ∀ᶠ n in atTop, ∀ w ∈ closedBall (0 : ℂ) r₂, ‖Hf n w - w ^ m‖ < η := by
    intro η hη
    obtain ⟨δ, hδ, hpowc⟩ := Metric.uniformContinuousOn_iff.1
      ((isCompact_closedBall (0 : ℂ) R₂).uniformContinuousOn_of_continuous
        (continuous_pow m).continuousOn) (η / 2) (half_pos hη)
    filter_upwards [hG, hclose (η / 2) (half_pos hη), hinside,
      Metric.tendstoUniformlyOn_iff.1 hesymm δ hδ] with n ⟨T, hT, hGT⟩ hn hin hen w hw
    set z := (e n).symm w
    have hz : z ∈ ball (0 : ℂ) R₂ := ball_subset_ball hrR.le (hin w hw)
    have hy : T.symm z ∈ T.source := T.map_target (hT.1.symm ▸ hz)
    obtain ⟨hyP, hyv, -⟩ := (hT.2.1 _).1 hy
    have h1 := hn _ hyP z (ball_subset_closedBall hz) hyv.le
      (by rw [(hT.2.2.1 _ hy).2, T.right_inv (hT.1.symm ▸ hz)])
    have h2 := hpowc z (ball_subset_closedBall hz) w (hr₂R hw)
      (by rw [dist_comm]; exact hen w (hr₂R hw))
    rw [dist_eq_norm] at h2
    calc ‖Hf n w - w ^ m‖ = ‖(vn n (T.symm z) - (c₀ + z ^ m)) + (z ^ m - w ^ m)‖ := by
          simp only [Hf, hGT, z]; congr 1; ring
      _ ≤ _ := norm_add_le _ _
      _ < η / 2 + η / 2 := add_lt_add h1 h2
      _ = η := add_halves η
  obtain ⟨b, g, hb, hglim, hg⟩ := exists_unfolded_inverse (D.order_pos i) hr₂ hgood hHlim
  have hr₀ : 0 < r₂ / 4 := by positivity
  have hr₂half : closedBall (0 : ℂ) (r₂ / 2) ⊆ closedBall 0 r₂ :=
    closedBall_subset_closedBall (half_le_self hr₂.le)
  have hr₀R : r₂ / 4 ≤ R₂ := ((div_le_self hr₂.le (by norm_num)).trans
    (half_le_self hr.le)).trans hrR.le
  refine ⟨r₂ / 4, hr₀, (hr₀R.trans hR₂R.le).trans_lt hc.radius.2.1,
    (closedBall_subset_closedBall hr₀R).trans hR₂s, b, fun n z => (e n).symm (g n z), hb, ?_, ?_⟩
  · rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    filter_upwards [hg, Metric.tendstoUniformlyOn_iff.1 hesymm (η / 2) (half_pos hη),
      Metric.tendstoUniformlyOn_iff.1 hglim (η / 2) (half_pos hη)] with n hgn hen hgl z hz
    refine (dist_triangle _ (g n z) _).trans_lt ?_
    exact (add_lt_add (hgl z hz) (hen _ (hr₂R (hr₂half (hgn.2.2 z hz).1)))).trans_eq (add_halves η)
  filter_upwards [hg, hinside, hG] with n hgn hin ⟨T, hT, hGT⟩
  have hθc : ContinuousOn (fun z => (e n).symm (g n z)) (closedBall 0 (r₂ / 4)) :=
    (e n).symm.continuous.comp_continuousOn hgn.1
  have hmem : ∀ z ∈ closedBall (0 : ℂ) (r₂ / 4), (e n).symm (g n z) ∈ ball (0 : ℂ) R₂ :=
    fun z hz => ball_subset_ball hrR.le (hin _ (hr₂half (hgn.2.2 z hz).1))
  refine ⟨hθc, fun z => T.symm ((e n).symm (g n z)),
    T.continuousOn_symm.comp hθc fun z hz => hT.1.symm ▸ hmem z hz, ?_, fun z hz => ?_⟩
  · intro a ha a' ha' hab
    exact hgn.2.1 ha ha' ((e n).symm.injective
      (T.symm.injOn (show _ ∈ T.target from hT.1.symm ▸ hmem a ha)
        (show _ ∈ T.target from hT.1.symm ▸ hmem a' ha') hab))
  have hy : T.symm ((e n).symm (g n z)) ∈ T.source := T.map_target (hT.1.symm ▸ hmem z hz)
  refine ⟨hR₂s (ball_subset_closedBall (hmem z hz)), (hT.2.2.1 _ hy).1, ((hT.2.1 _).1 hy).1, ?_,
    by rw [(hT.2.2.1 _ hy).2, T.right_inv (hT.1.symm ▸ hmem z hz)]⟩
  have hval := (hgn.2.2 z hz).2
  simp only [Hf, hGT] at hval
  linear_combination hval

end IsEmbeddedApproximationOn

end BorderedFloer.Isotopy
