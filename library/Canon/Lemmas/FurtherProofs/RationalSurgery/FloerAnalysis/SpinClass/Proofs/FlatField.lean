/-
A compatible field whose function is the flat model in a given chart ball on the surface.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.Blend
import Canon.Lemmas.FloerAnalysis.SpinClass.FieldFlows
import Canon.Lemmas.HeegaardFloer.SpinClassPushforward
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bridge.Proofs.Heegaard.Stable.BendStabilisation

/-!
# A flat piece of a compatible field

Let a chart read a side as the negative set of the flat model of a bend and miss a closed set `S`
which holds the circles.  The function of a compatible field becomes a multiple of the model near
the centre, whose trajectories meet the surface off `S`.  A diffeomorphism which fixes what is
outside the chart and keeps the side shrinks any ball of the chart into that neighbourhood, and
the field pulled back by it is compatible again, with the model as its function on the whole ball.

## Main results

* `FloerAnalysis.SpinClass.exists_flat_compatibleField`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Function HeegaardFloer.IsGeneratorSpinClass Canon Canon.BirthModel

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass

open _root_.FloerAnalysis _root_.FloerAnalysis.SpinClass

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ} {w : ∀ q : M, TangentSpace (𝓡 3) q}

omit [CompactSpace M] in
/-- Near the centre the function of a flow becomes a multiple of the flat model, with the same
level and the same points below it. -/
theorem exists_flat_function (F : LowerFlow w g) {ψ : OpenPartialHomeomorph M Space}
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (h0 : (0 : Space) ∈ ψ.target)
    (hin : ∀ x ∈ ψ.source, F.f x < F.c ↔ flat 1 (-1) (ψ x) < 0) (hc : F.f (ψ.symm 0) = F.c) :
    ∃ (f : M → ℝ) (a : ℝ) (N : Set M), 0 < a ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧
      (∀ q, w q ≠ 0 → 0 < (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f q (w q))) ∧
      (∀ q, (f q < F.c ↔ F.f q < F.c) ∧ (f q = F.c ↔ F.f q = F.c)) ∧
      N ∈ 𝓝 (ψ.symm 0) ∧ N ⊆ ψ.source ∧ ∀ q ∈ N, f q = F.c + a * flat 1 (-1) (ψ q) := by
  classical
  set e := ψ.trans (flatCoord 1 (-1)).toOpenPartialHomeomorph
  have he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M :=
    e.mem_maximalAtlas_of_contMDiffOn
      (((contDiff_flatCoord 1 (-1)).contMDiff.comp_contMDiffOn
        (contMDiffOn_of_mem_maximalAtlas hψ)).mono fun x hx => hx.1)
      ((contMDiffOn_symm_of_mem_maximalAtlas hψ).comp
        (contDiff_flatCoord_symm 1 (-1)).contMDiff.contMDiffOn fun y hy => hy.2)
  have hes : ∀ x, x ∈ e.source ↔ x ∈ ψ.source := fun x => ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩
  have hea : ∀ x, e x = flatCoord 1 (-1) (ψ x) := fun x => rfl
  set p := ψ.symm 0
  have hp : p ∈ e.source := (hes p).2 (ψ.map_target h0)
  have hep : e p = 0 := by rw [hea, ψ.right_inv h0, flatCoord_zero]
  have h0e : (0 : Space) ∈ e.target := hep ▸ e.map_source hp
  set G : Space → ℝ := fun y => F.f (e.symm y) - F.c
  have hG : ContDiffOn ℝ ∞ G e.target := contMDiffOn_iff_contDiffOn.1
    ((F.f_smooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he)).sub
      contMDiffOn_const)
  have hsign : ∀ y ∈ e.target, G y < 0 ↔ y 0 < 0 := fun y hy => by
    have hys := e.map_target hy
    conv_rhs => rw [← e.right_inv hy]
    rw [hea, flatCoord_apply_zero, ← hin _ ((hes _).1 hys), sub_neg]
  set W : Space → Space := fun y =>
    differential (𝓡 3) (𝓡 3) e (e.symm y) (w (e.symm y))
  have hWc : ContinuousOn W e.target :=
    SmoothEulerStructure.BallChange.continuousOn_coordinates
      (IsManifold.maximalAtlas_subset_of_le (show (1 : ℕ∞ω) ≤ ∞ by decide) he)
      F.field_smooth.continuous
  have hGd : ∀ y ∈ e.target, DifferentiableAt ℝ G y := fun y hy =>
    (hG.differentiableOn (by simp)).differentiableAt (e.open_target.mem_nhds hy)
  have hfG : ∀ x ∈ e.source, F.f x = G (e x) + F.c := fun x hx => by
    simp [G, e.left_inv hx]
  have hrate : ∀ x ∈ e.source,
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F.f x (w x)) = fderiv ℝ G (e x) (W (e x)) := by
    intro x hx
    have hchain : ∀ v : R3, differential (𝓡 3) 𝓘(ℝ, ℝ) F.f x v =
        fderiv ℝ G (e x) (differential (𝓡 3) (𝓡 3) e x v) := fun v => by
      rw [MorseDynamics.differential_apply_of_eq_comp he hx
        ((hGd _ (e.map_source hx)).add_const F.c) hfG, fderiv_add_const]
    have hW : ∀ y, y = x →
        (differential (𝓡 3) (𝓡 3) e y (w y)) = differential (𝓡 3) (𝓡 3) e x (w x) := by
      rintro y rfl
      rfl
    exact (hchain (w x)).trans (congrArg _ (hW _ (e.left_inv hx)).symm)
  have hp0 : w p ≠ 0 := F.ne_zero_of_level hc
  obtain ⟨a, r, E, K, ha, hr, hK, hKO, hrK, hE, hEK, hEr, hEs, hEd⟩ :=
    Bridge.Stable.exists_blend e.open_target h0e hG hsign
      (hWc.continuousAt (e.open_target.mem_nhds h0e)) (by
        have := F.increasing p hp0
        rwa [hrate p hp, hep] at this)
  have hdE : ∀ y, DifferentiableAt ℝ E y := hE.differentiable (by simp)
  -- the changed function vanishes only where the old one does
  have hzero : ∀ y ∈ e.target, G y + E y = 0 ↔ G y = 0 := by
    intro y hy
    by_cases hyK : y ∈ K
    swap
    · rw [hEK y hyK, add_zero]
    have hnot : ∀ (L : Space → ℝ), DifferentiableAt ℝ L y → L y = 0 →
        (∀ᶠ z in 𝓝 y, 0 ≤ L z) → fderiv ℝ L y (W y) = 0 := fun L _ hLy hge => by
      have hmin : IsLocalMin L y := by
        filter_upwards [hge] with z hz
        rwa [hLy]
      simp [hmin.fderiv_eq_zero]
    have hy0 : ∀ L : Space → ℝ, ContinuousAt L y → (∀ᶠ z in 𝓝 y, L z < 0 ↔ z 0 < 0) →
        y 0 = 0 → L y = 0 := fun L hL hs hy0 => by
      refine le_antisymm ?_ (not_lt.1 fun h => (hs.self_of_nhds.1 h).ne hy0)
      have hc' : Tendsto (fun t : ℝ => y + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
          (𝓝[<] 0) (𝓝 y) := tendsto_nhdsWithin_of_tendsto_nhds
        ((by fun_prop : Continuous fun t : ℝ =>
          y + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)).tendsto' 0 y (by simp))
      refine le_of_tendsto (hL.tendsto.comp hc') ?_
      filter_upwards [hc'.eventually hs, self_mem_nhdsWithin] with t ht (ht0 : t < 0)
      exact (ht.2 (by simpa [hy0] using ht0)).le
    have hGsign : ∀ᶠ z in 𝓝 y, G z < 0 ↔ z 0 < 0 :=
      eventually_of_mem (e.open_target.mem_nhds hy) hsign
    have hFsign : ∀ᶠ z in 𝓝 y, G z + E z < 0 ↔ z 0 < 0 := by
      filter_upwards [e.open_target.mem_nhds hy] with z hz
      exact (hEs z hz).trans (hsign z hz)
    rcases lt_trichotomy (y 0) 0 with h | h | h
    · exact iff_of_false (hFsign.self_of_nhds.2 h).ne (hGsign.self_of_nhds.2 h).ne
    · exact iff_of_true (hy0 _ ((hGd y hy).add (hdE y)).continuousAt hFsign h)
        (hy0 _ (hGd y hy).continuousAt hGsign h)
    · have hpos : ∀ᶠ z : Space in 𝓝 y, 0 < z 0 :=
        ((EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).continuous.continuousAt).eventually
          (eventually_gt_nhds h)
      refine iff_of_false (fun hLy => ?_) fun hLy => ?_
      · have := hnot (fun z => G z + E z) ((hGd y hy).add (hdE y)) hLy (by
          filter_upwards [hFsign, hpos] with z hz hz0
          exact not_lt.1 fun hl => (hz.1 hl).not_gt hz0)
        rw [fderiv_fun_add (hGd y hy) (hdE y)] at this
        exact (hEd y hyK).ne' this
      · have := hnot G (hGd y hy) hLy (by
          filter_upwards [hGsign, hpos] with z hz hz0
          exact not_lt.1 fun hl => (hz.1 hl).not_gt hz0)
        have hys := e.map_target hy
        have hcx : F.f (e.symm y) = F.c := sub_eq_zero.1 hLy
        have h' := F.increasing _ (F.ne_zero_of_level hcx)
        rw [hrate _ hys, e.right_inv hy, this] at h'
        exact lt_irrefl _ h'
  set D : M → ℝ := e.source.indicator fun x => E (e x)
  set K' := e.symm '' K
  have hK' : IsClosed K' := (hK.image_of_continuousOn (e.continuousOn_symm.mono hKO)).isClosed
  have hKs : K' ⊆ e.source := image_subset_iff.2 fun z hz => e.map_target (hKO hz)
  have hDK : ∀ x ∉ K', D x = 0 := fun x hx => by
    by_cases hxs : x ∈ e.source
    · simp only [D, indicator_of_mem hxs]
      exact hEK _ fun h => hx ⟨_, h, e.left_inv hxs⟩
    · exact indicator_of_notMem hxs _
  have hDs : ∀ x ∈ e.source, D x = E (e x) := fun x hx => indicator_of_mem hx _
  have hD : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ D := fun x => by
    by_cases hx : x ∈ e.source
    · refine (hE.contMDiff.contMDiffAt.comp x
        (contMDiffAt_of_mem_maximalAtlas he hx)).congr_of_eventuallyEq ?_
      filter_upwards [e.open_source.mem_nhds hx] with z hz
      exact hDs z hz
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hK'.isOpen_compl.mem_nhds fun h => hx (hKs h)] with z hz
      exact hDK z hz
  refine ⟨fun x => F.f x + D x, a, e.source ∩ e ⁻¹' ball 0 r, ha, F.f_smooth.add hD,
    fun x hx => ?_, fun x => ?_, (e.isOpen_inter_preimage isOpen_ball).mem_nhds
      ⟨hp, by rw [mem_preimage, hep]; exact mem_ball_self hr⟩,
    fun x hx => (hes x).1 hx.1, fun x hx => ?_⟩
  · by_cases hxK : x ∈ K'
    · obtain ⟨z, hz, rfl⟩ := hxK
      have hzt := hKO hz
      have hchain : ∀ v : R3,
          differential (𝓡 3) 𝓘(ℝ, ℝ) (fun x => F.f x + D x) (e.symm z) v =
            fderiv ℝ G z (differential (𝓡 3) (𝓡 3) e (e.symm z) v) +
              fderiv ℝ E z (differential (𝓡 3) (𝓡 3) e (e.symm z) v) := fun v => by
        rw [MorseDynamics.differential_apply_of_eq_comp he (e.map_target hzt)
          (g := fun y => G y + E y + F.c)
          (by rw [e.right_inv hzt]; exact ((hGd z hzt).add (hdE z)).add_const _)
          (fun y hy => by rw [hfG y hy, hDs y hy]; ring), e.right_inv hzt, fderiv_add_const,
          fderiv_fun_add (hGd z hzt) (hdE z)]
        rfl
      exact (hchain (w (e.symm z))).symm ▸ hEd z hz
    · have h : (fun x => F.f x + D x) =ᶠ[𝓝 x] F.f := by
        filter_upwards [hK'.isOpen_compl.mem_nhds hxK] with z hz
        simp [hDK z hz]
      rw [h.mfderiv_eq]
      exact F.increasing x hx
  · by_cases hxs : x ∈ e.source
    · have hy := e.map_source hxs
      have e1 : F.f x + D x = G (e x) + E (e x) + F.c := by
        rw [hDs x hxs, hfG x hxs]; ring
      beta_reduce
      rw [e1, hfG x hxs]
      simpa only [add_lt_iff_neg_right, add_eq_right] using And.intro (hEs _ hy) (hzero _ hy)
    · simp [D, indicator_of_notMem hxs]
  · show F.f x + D x = _
    rw [hDs x hx.1, hfG x hx.1, ← flatCoord_apply_zero (s := 1) (s' := -1), ← hea,
      ← hEr _ hx.2]
    ring

variable {U S : Set M} {α β : Fin g → Circle → M}

/-- **A flat piece.**  For a compatible field of a side, a chart ball in which the side is the
flat model and a closed set off the chart that holds the circles there are a compatible field and
its function which is a multiple of the model on the ball, and the trajectories that meet the
ball meet the surface off the closed set. -/
theorem exists_flat_compatibleField (hw : IsCompatibleField (closure U) Uᶜ α β w)
    {ψ : OpenPartialHomeomorph M Space}
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) {r : ℝ} (hr : 0 ≤ r)
    (hball : closedBall 0 r ⊆ ψ.target)
    (hin : ∀ x ∈ ψ.source, x ∈ U ↔ flat 1 (-1) (ψ x) < 0) (hS : IsClosed S)
    (hSψ : Disjoint S ψ.source) (hαS : ∀ i, range (α i) ⊆ S) (hβS : ∀ j, range (β j) ⊆ S) :
    ∃ (w' : ∀ q : M, TangentSpace (𝓡 3) q) (f : M → ℝ) (c a : ℝ), 0 < a ∧
      IsCompatibleField (closure U) Uᶜ α β w' ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧
      (∀ q, w' q ≠ 0 → 0 < (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f q (w' q))) ∧
      (∀ q, (q ∈ U ↔ f q < c) ∧ (q ∈ closure U ↔ f q ≤ c)) ∧
      (∀ y ∈ closedBall 0 r, f (ψ.symm y) = c + a * flat 1 (-1) y) ∧
      ∀ γ : ℝ → M, IsMIntegralCurve γ w' → γ 0 ∈ ψ.symm '' closedBall 0 r →
        ∃ t, f (γ t) = c ∧ γ t ∉ S := by
  have hH : closure U ∪ Uᶜ = univ :=
    eq_univ_of_subset (union_subset_union_left _ subset_closure) (union_compl_self U)
  obtain ⟨F, hFb, hFl, -⟩ := exists_lowerFlow hw hH
  have hlt : ∀ x, F.f x < F.c ↔ x ∈ U := fun x => by
    constructor
    · intro h
      by_contra hx
      exact h.ne (hFl.ge ⟨hFb.le h.le, hx⟩)
    · exact fun hx => lt_of_le_of_ne (hFb.ge (subset_closure hx)) fun he => (hFl.le he).2 hx
  have h0 : (0 : Space) ∈ ψ.target := hball (mem_closedBall_self hr)
  have hc : F.f (ψ.symm 0) = F.c := hFl.ge ⟨(Bridge.Stable.mem_closure_iff_nonpos hψ
    (contDiff_flat 1 (-1)) (fun p _ => Bridge.Stable.fderiv_flat_ne_zero p) hin
    (ψ.map_target h0)).2 (by rw [ψ.right_inv h0]; simp [flat]),
    fun hm => by
      have := (hin _ (ψ.map_target h0)).1 hm
      rw [ψ.right_inv h0] at this
      simp [flat] at this⟩
  obtain ⟨f, a, N, ha, hf, hinc, hsame, hN, hNψ, hNf⟩ :=
    exists_flat_function F hψ h0 (fun x hx => (hlt x).trans (hin x hx)) hc
  -- near the centre the trajectories leave the level off `S`
  have hcross : ψ.symm 0 ∈ F.crossing := F.mem_crossing_of_level hc
  have hgood : {q | q ∈ F.crossing ∧ F.exit q ∉ S} ∈ 𝓝 (ψ.symm 0) := by
    refine inter_mem ((F.eventually_time hcross one_pos).mono fun q h => h.1) ?_
    exact (F.continuousAt_exit hcross).preimage_mem_nhds (hS.isOpen_compl.mem_nhds (by
      rw [F.exit_level hc]
      exact fun h => disjoint_left.1 hSψ h (ψ.map_target h0)))
  obtain ⟨h, hh, hsub, hfix, k, hk, hflat⟩ :=
    Bridge.Stable.exists_isMove_shrink hψ hr hball hin (inter_mem hN hgood)
  have hfixS : ∀ x ∈ S, h.symm x = x := fun x hx => by
    have hx' := hfix x (disjoint_left.1 hSψ hx)
    conv_lhs => rw [← hx']
    exact h.symm_apply_apply x
  have hUh : h.symm '' U = U := by
    conv_lhs => rw [← hh.1]
    simp [image_image]
  have hmemU : ∀ x, h x ∈ U ↔ x ∈ U := fun x => by
    conv_lhs => rw [← hh.1]
    exact (injective_coe h).mem_set_image
  have hcl : h.symm '' closure U = closure U := by
    rw [show h.symm '' closure U = closure (h.symm '' U) from
      h.symm.toHomeomorph.image_closure U, hUh]
  have hmemcl : ∀ x, h x ∈ closure U ↔ x ∈ closure U := fun x => by
    conv_rhs => rw [← hcl]
    rw [← (injective_coe h.symm).mem_set_image (s := closure U) (a := h x), h.symm_apply_apply]
  set w' := Manifold.pushField (𝓡 3) (𝓡 3) h.symm w
  have hpush : ∀ q, (mfderiv (𝓡 3) (𝓡 3) h q (w' q) : R3) = w (h q) := fun q => by
    have h1 : ∀ p, (mfderiv (𝓡 3) (𝓡 3) h (h.symm p) (w' (h.symm p)) : R3) = w p := fun p =>
      (congrArg (fun v => mfderiv (𝓡 3) (𝓡 3) h (h.symm p) v)
        (pushField_diffeomorph_apply h.symm w p)).trans (mfderiv_symm_mfderiv h.symm p (w p))
    have h2 := h1 (h q)
    rwa [h.symm_apply_apply] at h2
  have hw' : IsCompatibleField (closure U) Uᶜ α β w' := by
    have h1 := isCompatibleField_pushField h.symm hw
    rw [hcl, image_compl_eq ⟨injective_coe h.symm, surjective_coe h.symm⟩, hUh] at h1
    convert h1 using 1
    · exact funext fun i => funext fun u => (hfixS _ (hαS i (mem_range_self u))).symm
    · exact funext fun i => funext fun u => (hfixS _ (hβS i (mem_range_self u))).symm
  refine ⟨w', f ∘ h, F.c, a * k, mul_pos ha hk, hw', hf.comp h.contMDiff, fun q hq => ?_,
    fun q => ⟨?_, ?_⟩, fun y hy => ?_, fun γ hγ hγ0 => ?_⟩
  · have h0 : w (h q) ≠ 0 := fun h0 =>
      hq ((h.mfderivToContinuousLinearEquiv (by simp) q).map_eq_zero_iff.1 ((hpush q).trans h0))
    refine lt_of_lt_of_eq (hinc _ h0) (Eq.symm ?_)
    exact (mfderiv_comp_apply q (hf.mdifferentiable (by simp) _) (h.mdifferentiable (by simp) _)
      (w' q)).trans (congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (h q)) (hpush q))
  · rw [← hmemU q, comp_apply, (hsame _).1, hlt]
  · rw [← hmemcl q, comp_apply, le_iff_lt_or_eq, (hsame _).1, (hsame _).2, ← le_iff_lt_or_eq]
    exact Set.ext_iff.1 hFb.symm (h q)
  · obtain ⟨hhs, hhf⟩ := hflat y hy
    rw [comp_apply, hNf _ (hsub ⟨_, ⟨y, hy, rfl⟩, rfl⟩).1, hhf]
    ring
  · obtain ⟨hcr, hex⟩ := (hsub ⟨_, hγ0, rfl⟩).2
    have hback : Manifold.pushField (𝓡 3) (𝓡 3) h w' = w := funext fun p => by
      obtain ⟨q, rfl⟩ := surjective_coe h p
      exact (pushField_diffeomorph_apply h w' q).trans (hpush q)
    have he := SpinBalls.curve_eq F.field_smooth (hback ▸ isMIntegralCurve_pushField h hγ)
      (F.integral (h (γ 0))) (by simp [F.flow_zero])
    have het : h (γ (F.time (h (γ 0)))) = F.exit (h (γ 0)) := congrFun he _
    refine ⟨F.time (h (γ 0)), ?_, fun hm => hex ?_⟩
    · rw [comp_apply, het, (hsame _).2]
      exact F.exit_mem_level hcr
    · rw [← het, hfix _ (disjoint_left.1 hSψ hm)]
      exact hm

end FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass
