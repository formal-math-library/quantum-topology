/-
A solution on the open strip passes a long neck only near the times of one divisor.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.NeckPoints
import Canon.Lemmas.FurtherProofs.NeckTriangles.PlaneRegions

/-!
# The times at which a solution is in the neck

Let a map of the closed strip solve in the open strip the equation of structures that are `i` where
a point lies in an open set `U` of one chart, and let no point of the map be in `U` on the edges.
If a function with support in `U` has a small Dirichlet integral and the map meets each divisor in
`U` only a few times, then every time with a point in a connected set on which the function is at
least one is near a time at which the map meets the divisor of one given point of that set.  No
condition on curves enters, so that the statement serves the triangles in each of their charts.

## Main results

* `FurtherProofs.NeckTriangles.solvesAt_of_isStripSolution`: the equation in the complex
  coordinate.
* `FurtherProofs.NeckTriangles.exists_near_time_of_component`: the statement.
* `FurtherProofs.NeckTriangles.exists_near_time`: structures that are `i` in the open set.
-/

open MeasureTheory Set Function Filter Metric SymmetricProductSpace HeegaardFloer
open scoped ENNReal Topology Manifold ContDiff

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Pinch

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {m : ℕ}
  {J : ℝ × ℝ → ∀ x : SymmetricProductSpace S m,
    TangentSpace 𝓘(ℝ, Fin m → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin m → ℂ) x}
  {v : ℝ × ℝ → SymmetricProductSpace S m}

/-- A solution on the open strip satisfies the equation in the complex coordinate. -/
theorem solvesAt_of_isStripSolution {T₀ T₁ : Set (SymmetricProductSpace S m)} {D : Set (ℝ × ℝ)}
    (hv : IsStripSolution T₀ T₁ J D v) {w : ℂ}
    (hw : Complex.equivRealProdCLM w ∈ D ∩ Ioo (0 : ℝ) 1 ×ˢ univ)
    (hsq : ∀ ξ : Fin m → ℂ, J (Complex.equivRealProdCLM w) (v (Complex.equivRealProdCLM w))
      (J (Complex.equivRealProdCLM w) (v (Complex.equivRealProdCLM w)) ξ) = -ξ) :
    SolvesAt (J (Complex.equivRealProdCLM w)) (v ∘ Complex.equivRealProdCLM) w := by
  set e := Complex.equivRealProdCLM with he
  have hmem : D ∩ Icc (0 : ℝ) 1 ×ˢ univ ∈ 𝓝 (e w) :=
    inter_mem (hv.isOpen.mem_nhds hw.1)
      (mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hw.2)
        (prod_mono Ioo_subset_Icc_self Subset.rfl))
  have hvd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin m → ℂ) v (e w) :=
    ((hv.contMDiffOn _ (mem_of_mem_nhds hmem)).contMDiffAt hmem).mdifferentiableAt (by simp)
  have hed : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) e w := e.differentiableAt.mdifferentiableAt
  refine ⟨hvd.comp w hed, ?_⟩
  have hfd : ∀ a : ℂ, planeDeriv (v ∘ e) w a =
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin m → ℂ) v (e w) (e a) := fun a => by
    rw [planeDeriv, mfderiv_comp w hvd hed, mfderiv_eq_fderiv, ContinuousLinearEquiv.fderiv]
    rfl
  have heq := hv.equation _ hw
  have h10 : e (1 : ℂ) = ((1 : ℝ), (0 : ℝ)) := by simp [he]
  have h01 : e Complex.I = ((0 : ℝ), (1 : ℝ)) := by simp [he]
  rw [hfd, hfd, h10, h01]
  exact ((congrArg (J (e w) (v (e w))) (eq_neg_of_add_eq_zero_left heq)).trans
    ((map_neg _ _).trans (neg_eq_iff_eq_neg.2 (hsq _)))).symm

/-- **The times in an open set.**  Let the tuples of a solution with a point in the open set `U` of
a chart lie where the structures are `i`, or let the points in `U` be a single component there.
Then every time with a point in the connected set `P` is within `δ` of a time of the open strip at
which the divisor of the given point `q` of `P` is met. -/
theorem exists_near_time_of_component [CompactSpace S]
    (hvc : ContinuousOn v (Icc (0 : ℝ) 1 ×ˢ univ)) (hv : IsStripSolution univ univ J openStrip v)
    (hdiag : {z ∈ openStrip | ¬ (points (v z)).Nodup}.Countable)
    {V : Set (SymmetricProductSpace S m)} (hV : IsOpen V)
    (hJ : ∀ z ∈ openStrip, ∀ x ∈ V, ∀ ξ : Fin m → ℂ, J z x ξ = Complex.I • ξ)
    {φ : OpenPartialHomeomorph S ℂ} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    {U : Set S} (hU : IsOpen U) (hUc : U ⊆ φ.source)
    (hUV : ∀ z ∈ openStrip, (∃ p ∈ points (v z), p ∈ U) → v z ∈ V ∨
      IsSingleComponent φ U (v ∘ Complex.equivRealProdCLM) (Complex.equivRealProdCLM.symm z))
    (hedge : ∀ t : ℝ, (∀ p ∈ points (v (0, t)), p ∉ U) ∧ ∀ p ∈ points (v (1, t)), p ∉ U) {k : ℕ}
    (hcount : ∀ p ∈ U, {z ∈ openStrip | p ∈ points (v z)}.Finite ∧
      {z ∈ openStrip | p ∈ points (v z)}.ncard ≤ k)
    {ψ : S → ℝ} (hψ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ ψ) (hψ0 : ∀ p, 0 ≤ ψ p)
    (hψU : tsupport ψ ⊆ U) {I δ : ℝ} (hI0 : 0 ≤ I)
    (hI : ∫⁻ y in φ '' U, ENNReal.ofReal (sqGrad (ψ ∘ φ.symm) y) ≤ ENNReal.ofReal I)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hIδ : 16 * (m * k * I) < δ)
    {P : Set S} (hP : IsPreconnected P) (hPψ : ∀ p ∈ P, 1 ≤ ψ p) {q : S} (hq : q ∈ P)
    {z : ℝ × ℝ} (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    (hzP : ∃ p ∈ points (v z), p ∈ P) :
    ∃ w ∈ openStrip, q ∈ points (v w) ∧ dist z w ≤ δ := by
  set e := Complex.equivRealProdCLM with he
  set T : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hT
  have hOT : openStrip ⊆ T := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hPU : P ⊆ U := fun p hp =>
    hψU (subset_tsupport ψ (fun h => (hPψ p hp).not_gt (h.trans_lt zero_lt_one)))
  -- the strip in the complex coordinate
  set Ω : Set ℂ := e ⁻¹' openStrip with hΩdef
  have hΩ : IsOpen Ω := (isOpen_Ioo.prod isOpen_univ).preimage e.continuous
  have hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin m → ℂ) ∞ (v ∘ e) Ω :=
    hv.contMDiffOn.comp e.toContinuousLinearMap.contMDiff.contMDiffOn fun w hw => ⟨hw, hOT hw⟩
  have hCR : ∀ w ∈ Ω, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin m → ℂ) (v ∘ e) w ∧ (v (e w) ∈ V →
      planeDeriv (v ∘ e) w Complex.I = Complex.I • planeDeriv (v ∘ e) w 1) := fun w hw => by
    obtain ⟨hd', hCR⟩ := Bubble.mdifferentiableAt_comp_equivRealProd hv (w := w) ⟨hw, hw⟩
    exact ⟨hd', fun hwV => hCR fun ξ => hJ _ hw _ hwV ξ⟩
  have hcase : ∀ w ∈ Ω, (∃ p ∈ points ((v ∘ e) w), p ∈ U) →
      v (e w) ∈ V ∨ IsSingleComponent φ U (v ∘ e) w := fun w hw h =>
    (hUV (e w) hw h).imp_right fun h' => e.symm_apply_apply w ▸ h'
  have hdiag' : {w ∈ Ω | ¬ (points ((v ∘ e) w)).Nodup}.Countable := hdiag.preimage e.injective
  -- the Dirichlet integral of the sum
  set G : ℝ × ℝ → ℝ := fun w => pointSum ψ (v w) with hGdef
  have hGE : ∫⁻ w in openStrip,
      ENNReal.ofReal (fderiv ℝ G w (1, 0) ^ 2 + fderiv ℝ G w (0, 1) ^ 2) ≤
        ENNReal.ofReal (m * k * I) := by
    rw [← Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding]
    refine le_trans (le_of_eq (lintegral_congr fun w => ?_))
      ((lintegral_sqGrad_pointSum_le (u := v ∘ e) hφ hψ hU hψU hUc hΩ hsm
        (fun W R hWR w hw j hj => ?_) hdiag' (k := k) fun p hp => ?_).trans ?_)
    · rw [show Complex.measurableEquivRealProd w = e w from rfl, ← sqGrad_comp_equivRealProd]
      rfl
    · rcases hcase w hw.2 ⟨_, (hWR.2 w hw.1).1 ▸ mem_points_mk.2 ⟨j, rfl⟩, hj⟩ with hwV | hw'
      · exact hWR.differentiableAt_chart hw.1 ((hCR w hw.2).2 hwV) j hφ (hUc hj)
      · exact hw'.differentiableAt_lift hU hWR hw.1 hj
    · refine le_trans (Eq.le ?_) ((hcount p hp).1.cast_ncard_eq.symm.le.trans
        (by exact_mod_cast (hcount p hp).2))
      rw [← Function.Injective.encard_image e.injective]
      congr 1
      ext x
      exact ⟨fun ⟨w, hw, hx⟩ => hx ▸ hw, fun hx => ⟨e.symm x, by simpa [Ω] using hx, by simp⟩⟩
    · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul m.cast_nonneg,
        ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
      exact mul_le_mul' le_rfl hI
  have hGc : ContinuousOn G T := (continuous_pointSum hψ.continuous).comp_continuousOn hvc
  have hG0 : ∀ w, (∀ p ∈ points (v w), p ∉ U) → G w = 0 := fun w h =>
    pointSum_eq_zero fun p hp => image_eq_zero_of_notMem_tsupport fun h' => h p hp (hψU h')
  have hGd : ∀ w ∈ openStrip, w ∉ {z ∈ openStrip | ¬ (points (v z)).Nodup} →
      DifferentiableAt ℝ G w := by
    intro w hw hnd
    have hn : (points ((v ∘ e) (e.symm w))).Nodup := by
      rw [comp_apply, e.apply_symm_apply]
      exact not_not.1 fun h => hnd ⟨hw, h⟩
    obtain ⟨W, Q, hwW, hQ⟩ := exists_isLocalLift hΩ hsm (z := e.symm w) (by simpa [Ω] using hw) hn
    have hd' : DifferentiableAt ℝ (G ∘ e) (e.symm w) := by
      have hsum : DifferentiableAt ℝ (fun y => ∑ j, ψ (Q y j)) (e.symm w) :=
        DifferentiableAt.fun_sum fun j _ => mdifferentiableAt_iff_differentiableAt.1
          ((hψ.contMDiffAt.mdifferentiableAt (by simp)).comp _ ((hQ.2 _ hwW).2.2.1 j))
      refine hsum.congr_of_eventuallyEq ?_
      filter_upwards [hQ.1.mem_nhds hwW] with y hy
      simp only [comp_apply, hGdef]
      rw [← show SymmetricProductSpace.mk (Q y) = v (e y) from (hQ.2 y hy).1, pointSum_mk]
    simpa [Function.comp_def] using hd'.comp w e.symm.differentiableAt
  obtain ⟨p, hp, hpP⟩ := hzP
  obtain ⟨Q, hQc, hzQ, hQsub, hQfr⟩ := exists_interior_frame hGc hdiag hGd
    (fun t => hG0 _ (hedge t).1) (fun t => hG0 _ (hedge t).2) hGE
    (by positivity) one_pos hδ hδ₁ (by simpa using hIδ) hz
    (((hPψ p hpP).trans (le_pointSum hψ0 hp)).trans (le_abs_self _))
  have hQint : interior Q ⊆ openStrip := fun w hw => by
    have := interior_mono (hQsub.trans inter_subset_right) hw
    rw [interior_prod_eq, interior_Icc, interior_univ] at this
    exact this
  set Q' : Set ℂ := e ⁻¹' Q with hQ'def
  have hint : interior Q' = e ⁻¹' interior Q := (e.toHomeomorph.preimage_interior Q).symm
  obtain ⟨w, hw, hqw⟩ := Bubble.forall_exists_mem_points_of_nhds (f := v ∘ e) (Q := Q')
    (e.toHomeomorph.isCompact_preimage.2 hQc) hP
    (hvc.comp e.continuous.continuousOn fun w hw => (hQsub hw).2)
    (fun p' hp' w hwQ hpw => by
      have hwi : e w ∈ interior Q := by
        by_contra hni
        have hlt := hQfr _ hwQ hni
        have hle : ψ p' ≤ G (e w) := le_pointSum hψ0 hpw
        exact (le_abs_self (G (e w))).not_gt (hlt.trans_le ((hPψ p' hp').trans hle))
      have hwO : w ∈ Ω := hQint hwi
      have hiso : ∀ᶠ y in 𝓝[≠] w, p' ∉ points ((v ∘ e) y) := by
        have hA : {y ∈ Ω | p' ∈ points (v (e y))}.Finite :=
          ((hcount p' (hPU hp')).1.preimage e.injective.injOn).subset fun y hy => hy
        filter_upwards [nhdsWithin_le_nhds ((hA.subset (sdiff_subset
          (t := {w}))).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl), self_mem_nhdsWithin,
          nhdsWithin_le_nhds (hΩ.mem_nhds hwO)] with y hy hyw hyΩ hyp
        exact hy ⟨⟨hyΩ, hyp⟩, hyw⟩
      have hQw : interior Q' ∈ 𝓝 w := isOpen_interior.mem_nhds (hint ▸ hwi)
      refine ⟨hint ▸ hwi, ?_⟩
      rcases hcase w hwO ⟨p', hpw, hPU hp'⟩ with hwV | hw'
      · obtain ⟨r, hr, hrsub⟩ := nhds_basis_closedBall.mem_iff.1
          (inter_mem hQw (eventually_nhdsWithin_iff.1 hiso))
        have hfK : ContinuousOn (v ∘ e) (closedBall w r) :=
          hsm.continuousOn.mono fun y hy => hQint (hint.subset (hrsub hy).1)
        refine (Bubble.eventually_exists_mem_points (l := 𝓝 p') (f := fun _ => v ∘ e)
          (g := v ∘ e) (q := id) hV hr hwV hpw
          (fun y hy hpy => by_contra fun hne => (hrsub hy).2 hne hpy) hfK
          (fun y hy => (hfK y hy).tendsto.comp tendsto_snd) tendsto_id
          (Eventually.of_forall fun _ y hy =>
            hCR y (hQint (hint.subset (hrsub (ball_subset_closedBall hy)).1)))).mono
            fun p'' ⟨y, hy, hpy⟩ => ⟨y, (hrsub (ball_subset_closedBall hy)).1, hpy⟩
      · exact hw'.eventually_exists_mem_points hU hUc hpw (hPU hp') hiso hQw)
    hpP (z₁ := e.symm z) (by simpa [Q'] using interior_subset hzQ) (by simpa using hp) q hq
  refine ⟨e w, hQint (hint.subset hw), hqw, ?_⟩
  rw [dist_comm]
  exact (mem_closedBall.1 (hQsub (interior_subset (hint.subset hw))).1)

/-- **The times in the neck.**  Every time with a point in the connected set `P` is within `δ` of a
time of the open strip at which the divisor of the given point `q` of `P` is met, when the
structures are `i` at all tuples with a point in `U`. -/
theorem exists_near_time [CompactSpace S] (hvc : ContinuousOn v (Icc (0 : ℝ) 1 ×ˢ univ))
    (hv : IsStripSolution univ univ J openStrip v)
    (hdiag : {z ∈ openStrip | ¬ (points (v z)).Nodup}.Countable)
    {φ : OpenPartialHomeomorph S ℂ} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    {U : Set S} (hU : IsOpen U) (hUc : U ⊆ φ.source)
    (hJ : ∀ z ∈ openStrip, ∀ x : SymmetricProductSpace S m, (∃ p ∈ points x, p ∈ U) →
      ∀ ξ : Fin m → ℂ, J z x ξ = Complex.I • ξ)
    (hedge : ∀ t : ℝ, (∀ p ∈ points (v (0, t)), p ∉ U) ∧ ∀ p ∈ points (v (1, t)), p ∉ U) {k : ℕ}
    (hcount : ∀ p ∈ U, {z ∈ openStrip | p ∈ points (v z)}.Finite ∧
      {z ∈ openStrip | p ∈ points (v z)}.ncard ≤ k)
    {ψ : S → ℝ} (hψ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ ψ) (hψ0 : ∀ p, 0 ≤ ψ p)
    (hψU : tsupport ψ ⊆ U) {I δ : ℝ} (hI0 : 0 ≤ I)
    (hI : ∫⁻ y in φ '' U, ENNReal.ofReal (sqGrad (ψ ∘ φ.symm) y) ≤ ENNReal.ofReal I)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hIδ : 16 * (m * k * I) < δ)
    {P : Set S} (hP : IsPreconnected P) (hPψ : ∀ p ∈ P, 1 ≤ ψ p) {q : S} (hq : q ∈ P)
    {z : ℝ × ℝ} (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    (hzP : ∃ p ∈ points (v z), p ∈ P) :
    ∃ w ∈ openStrip, q ∈ points (v w) ∧ dist z w ≤ δ :=
  exists_near_time_of_component hvc hv hdiag (V := {x | ∃ p ∈ points x, p ∈ U})
    (Bubble.isOpen_setOf_exists_mem hU) hJ hφ hU hUc (fun _ _ h => Or.inl h) hedge hcount hψ hψ0
    hψU hI0 hI hδ hδ₁ hIδ hP hPψ hq hz hzP

end FurtherProofs.NeckTriangles

end
