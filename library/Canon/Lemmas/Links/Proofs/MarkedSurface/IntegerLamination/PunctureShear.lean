import Canon.Lemmas.Links.Proofs.MarkedSurface.IntegerLamination.PlaneShear
import Canon.Lemmas.Links.Proofs.MarkedSurface.IntegerLamination.PolarEnd

/-!
# Simple families at a marked point of the interior

The arcs of a simple family which end at a marked point of the interior may leave it in one
direction. An isotopy of the surface, which fixes the marked points and keeps the distance from the
point in a chart, turns them apart.

## Main statements

* `Published.Links.IntegerLamination.exists_punctureShear`: the isotopy.
* `Published.Links.IntegerLamination.exists_isRegularAt_puncture`: it makes the family regular at
  the point.
-/

noncomputable section

open Set Filter Real Canon.MarkedSurface
open scoped Manifold ContDiff Topology

namespace Published.Links.IntegerLamination

variable {M : Canon.MarkedSurface} {k : ℕ} {a : Fin k → Bool} {γ : Fin k → ℝ → M.carrier}

/-- The ends of a simple family at a marked point of the interior have polar coordinates which avoid
the points of one angle. -/
theorem exists_forall_isPolarEnd (h : IsSimpleFamily M a γ) (Q : PunctureChart M) :
    ∃ (θ₀ : ℝ) (ε : Fin k × Bool → ℝ) (ρ θ : Fin k × Bool → ℝ → ℝ),
      ∀ x, IsEndAt a γ (Q.toFun 0) x → IsPolarEnd Q (γ x.1) x.2 (ε x) (ρ x) (θ x) ∧
        ∀ τ ∈ Icc 0 (ε x), θ x τ ∈ Ioo θ₀ (θ₀ + 2 * π) := by
  have hdata : ∀ x, IsEndAt a γ (Q.toFun 0) x → ∃ ε ρ θ, IsPolarEnd Q (γ x.1) x.2 ε ρ θ :=
    fun x hx ↦ exists_isPolarEnd (hx.1 ▸ h.curve x.1) hx.2
  choose! ε ρ θ hpol using hdata
  obtain ⟨θ₀, hθ₀⟩ : ∃ θ₀ : ℝ, θ₀ ∉ ⋃ (x : Fin k × Bool) (m : ℤ), {θ x 0 - m * (2 * π)} :=
    (Countable.dense_compl ℝ (countable_iUnion fun x ↦ countable_iUnion fun m ↦
      countable_singleton _)).nonempty
  simp only [mem_iUnion, mem_singleton_iff, not_exists] at hθ₀
  have hwin : ∀ x, IsEndAt a γ (Q.toFun 0) x → ∃ ε' ∈ Ioc 0 (ε x), ∃ m : ℤ, ∀ τ ∈ Icc 0 ε',
      θ x τ - m * (2 * π) ∈ Ioo θ₀ (θ₀ + 2 * π) := fun x hx ↦ by
    have hε := (hpol x hx).window_mem.1
    set m := toIcoDiv two_pi_pos θ₀ (θ x 0)
    have hm : θ x 0 - m * (2 * π) ∈ Ico θ₀ (θ₀ + 2 * π) := by
      have := toIcoMod_mem_Ico two_pi_pos θ₀ (θ x 0)
      rwa [toIcoMod, zsmul_eq_mul] at this
    have hc : ContinuousWithinAt (fun τ ↦ θ x τ - m * (2 * π)) (Icc 0 (ε x)) 0 :=
      ((hpol x hx).contDiffOn_angle.continuousOn 0 (left_mem_Icc.2 hε.le)).sub
        continuousWithinAt_const
    have hn := hc.preimage_mem_nhdsWithin
      (isOpen_Ioo.mem_nhds ⟨lt_of_le_of_ne hm.1 (hθ₀ x m), hm.2⟩)
    rw [nhdsWithin_Icc_eq_nhdsGE hε] at hn
    obtain ⟨ε', hε', hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 hn
    exact ⟨min ε' (ε x), ⟨lt_min hε' hε, min_le_right _ _⟩, m, fun τ hτ ↦
      hsub ⟨hτ.1, hτ.2.trans (min_le_left _ _)⟩⟩
  choose! ε' hε' m hm using hwin
  refine ⟨θ₀, ε', ρ, fun x τ ↦ θ x τ - m x * (2 * π), fun x hx ↦ ⟨?_, hm x hx⟩⟩
  have h1 := (hpol x hx).mono (hε' x hx)
  refine ⟨h1.window_mem, h1.contDiffOn_radius, h1.contDiffOn_angle.sub contDiffOn_const,
    h1.radius_zero, h1.derivWithin_pos, fun τ hτ ↦ ?_⟩
  rw [h1.eq_polar τ hτ, PunctureChart.polar, PunctureChart.polar,
    ← polarPlane_add_int_mul _ (θ x τ - m x * (2 * π)) (m x), sub_add_cancel]

/-- **The shear of a simple family at a marked point of the interior.** An isotopy of the surface
which fixes the marked points turns the ends of the family at the point to different angles and does
not move the rest of the family. -/
theorem exists_punctureShear (h : IsSimpleFamily M a γ)
    (hm : ∀ i, ∀ t ∈ innerDomain (a i), γ i t ∉ M.marked) (Q : PunctureChart M) :
    ∃ (H : unitInterval → M.carrier ≃ₜ M.carrier) (ε : Fin k × Bool → ℝ)
      (ρ θ : Fin k × Bool → ℝ → ℝ), Continuous (fun x : unitInterval × M.carrier ↦ H x.1 x.2) ∧
      H 0 = Homeomorph.refl M.carrier ∧ (∀ u, ∀ x ∈ M.marked, H u x = x) ∧
      (∀ x, IsEndAt a γ (Q.toFun 0) x →
        IsPolarEnd Q (fun t ↦ H 1 (γ x.1 t)) x.2 (ε x) (ρ x) (θ x)) ∧
      (∀ x y, IsEndAt a γ (Q.toFun 0) x → IsEndAt a γ (Q.toFun 0) y → x ≠ y →
        ∀ m : ℤ, θ y 0 ≠ θ x 0 + m * (2 * π)) ∧
      ∀ i, ∀ t ∈ paramDomain (a i),
        (∀ b, IsEndAt a γ (Q.toFun 0) (i, b) → endInto b t ∉ Ico 0 (ε (i, b))) →
        ∀ᶠ s in 𝓝[paramDomain (a i)] t, H 1 (γ i s) = γ i s := by
  classical
  obtain ⟨θ₀, ε, ρ, θ, hpol⟩ := exists_forall_isPolarEnd h Q
  obtain ⟨K, hK, hpK, hKmem⟩ := h.exists_isClosed (p := Q.toFun 0)
    (fun i t ht e ↦ hm i t ht (e ▸ Q.zero_mem_marked)) fun x hx ↦ (hpol x hx).1.window_mem.1
  let ι := {x // IsEndAt a γ (Q.toFun 0) x}
  -- the radius of the shear
  obtain ⟨δ, ⟨hδK, hδρ⟩, hδ⟩ : ∃ δ : ℝ, ((∀ z ∈ Metric.closedBall 0 δ, Q.toFun z ∉ K) ∧
      ∀ x : ι, δ ≤ ρ x.1 (ε x.1)) ∧ 0 < δ := by
    obtain ⟨d, hd, hball⟩ := Metric.mem_nhds_iff.1
      ((hK.isOpen_compl.preimage Q.contMDiff.continuous).mem_nhds hpK)
    refine (((Eventually.and (p := fun δ : ℝ ↦ ∀ z ∈ Metric.closedBall 0 δ, Q.toFun z ∉ K) ?_
      (eventually_all.2 fun x : ι ↦ ?_)).and self_mem_nhdsWithin :
        ∀ᶠ δ in 𝓝[>] (0 : ℝ), _)).exists
    · filter_upwards [Ioo_mem_nhdsGT hd] with δ hδ z hz
      exact hball (Metric.closedBall_subset_ball hδ.2 hz)
    · have hp := (hpol x.1 x.2).1
      filter_upwards [Ioc_mem_nhdsGT (hp.radius_pos (right_mem_Ioc.2 hp.window_mem.1))] with δ hδ
      exact hδ.2
  choose inv hic hinv hleft using fun x : ι ↦ exists_inverse_radius (hpol _ x.2).1.window_mem.1
    (hpol _ x.2).1.contDiffOn_radius.continuousOn (hpol _ x.2).1.strictMonoOn
    (hpol _ x.2).1.radius_zero (hδρ x)
  obtain ⟨c, hcinj, hcI, G, G', hG, hG', hl, hr, hout, hG0, hnorm, hnode⟩ :=
    exists_planeShear hδ θ₀ (x := fun x : ι ↦ fun r ↦ θ x.1 (inv x r))
      (fun x ↦ (hpol _ x.2).1.contDiffOn_angle.continuousOn.comp (hic x) fun r hr ↦
        Ioc_subset_Icc_self (hinv x r hr).1)
      (fun x r hr ↦ (hpol _ x.2).2 _ (Ioc_subset_Icc_self (hinv x r hr).1)) fun x y hxy r hr he ↦ by
        obtain ⟨hx1, hx2⟩ := hinv x r hr
        obtain ⟨hy1, hy2⟩ := hinv y r hr
        have hpx := (hpol _ x.2).1
        have hpy := (hpol _ y.2).1
        refine hxy (Subtype.ext (h.eq_of_endInto_eq x.2.1 y.2.1
          ⟨hx1.1, hx1.2.trans hpx.window_mem.2⟩ ⟨hy1.1, hy1.2.trans hpy.window_mem.2⟩ ?_).1)
        rw [hpx.eq_polar _ (Ioc_subset_Icc_self hx1), hpy.eq_polar _ (Ioc_subset_Icc_self hy1),
          hx2, hy2, he]
  -- the isotopy of the surface
  let e : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 2)) :=
    { Q.coords.toPartialEquiv with
      open_source := Q.coords.open_source
      open_target := isOpen_univ
      continuousOn_toFun := Q.coords.contMDiffOn_toFun.continuousOn
      continuousOn_invFun := Q.coords.contMDiffOn_invFun.continuousOn }
  obtain ⟨H, hH, hH0, hHout, hHon⟩ := MarkedSurface.exists_isotopy_of_chart e
    (isCompact_closedBall 0 δ) (subset_univ _) G G' hG hG' hl hr
    (fun u z hz ↦ hout u z (by simpa using (not_le.1 (mt mem_closedBall_zero_iff.2 hz)).le)) hG0
  have hHQ : ∀ u z, H u (Q.toFun z) = Q.toFun (G u z) := fun u z ↦ by
    rw [hHon u _ (mem_range_self z)]
    exact congrArg (fun y ↦ Q.toFun (G u y)) (Q.coords_toFun z)
  let c' : Fin k × Bool → ℝ := fun x ↦ if hx : IsEndAt a γ (Q.toFun 0) x then c ⟨x, hx⟩ else 0
  have hc' : ∀ x : ι, c' x = c x := fun x ↦ dif_pos x.2
  let χ : ℝ → ℝ := MarkedSurface.shearCutoff δ
  have hχ0 : χ 0 = 1 := MarkedSurface.shearCutoff_eq_one hδ (by linarith)
  refine ⟨H, ε, ρ, fun x τ ↦ (1 - χ (ρ x τ)) * θ x τ + χ (ρ x τ) * c' x, hH, hH0, ?_, ?_, ?_, ?_⟩
  · intro u x hx
    by_cases hxr : x ∈ range Q.toFun
    · obtain rfl : x = Q.toFun 0 := by
        rw [← mem_singleton_iff, ← Q.range_inter_marked]
        exact ⟨hxr, hx⟩
      rw [hHQ, norm_eq_zero.1 ((hnorm u 0).trans norm_zero)]
    · exact hHout u x fun ⟨z, _, hz⟩ ↦ hxr ⟨z, hz⟩
  · intro x hx
    have hp := (hpol x hx).1
    have hχ : ContDiffOn ℝ ∞ (fun τ ↦ χ (ρ x τ)) (Icc 0 (ε x)) :=
      (MarkedSurface.contDiff_shearCutoff δ).comp_contDiffOn hp.contDiffOn_radius
    refine ⟨hp.window_mem, hp.contDiffOn_radius, ((contDiffOn_const.sub hχ).mul
      hp.contDiffOn_angle).add (hχ.mul contDiffOn_const), hp.radius_zero, hp.derivWithin_pos,
      fun τ hτ ↦ ?_⟩
    rw [hp.eq_polar τ hτ, PunctureChart.polar, hHQ, PunctureChart.polar]
    refine congrArg Q.toFun ?_
    change _ = polarPlane (ρ x τ) ((1 - χ (ρ x τ)) * θ x τ + χ (ρ x τ) * c' x)
    obtain rfl | h0 := hτ.1.eq_or_lt
    · rw [hp.radius_zero, polarPlane_zero, polarPlane_zero]
      exact norm_eq_zero.1 ((hnorm 1 0).trans norm_zero)
    have hρ := hp.radius_pos ⟨h0, hτ.2⟩
    obtain hle | hlt := le_or_gt (ρ x τ) δ
    · have := hnode 1 ⟨x, hx⟩ (ρ x τ) ⟨hρ, hle⟩
      rw [hleft ⟨x, hx⟩ τ hτ, ← hc' ⟨x, hx⟩] at this
      simpa using this
    · rw [hout 1 _ (by rw [norm_polarPlane, abs_of_pos hρ]; exact hlt.le),
        show χ (ρ x τ) = 0 from MarkedSurface.shearCutoff_eq_zero hδ hlt.le]
      simp
  · intro x y hx hy hxy m hm
    simp only [(hpol x hx).1.radius_zero, (hpol y hy).1.radius_zero, hχ0, sub_self, zero_mul,
      zero_add, one_mul, hc' ⟨x, hx⟩, hc' ⟨y, hy⟩] at hm
    have hx' := hcI ⟨x, hx⟩
    have hy' := hcI ⟨y, hy⟩
    have h1 : (m : ℝ) < ((1 : ℤ) : ℝ) := by
      push_cast
      exact lt_of_mul_lt_mul_right (by linarith [hx'.1, hy'.2]) two_pi_pos.le
    have h2 : ((-1 : ℤ) : ℝ) < m := by
      push_cast
      exact lt_of_mul_lt_mul_right (by linarith [hx'.2, hy'.1]) two_pi_pos.le
    rw [Int.cast_lt] at h1 h2
    obtain rfl : m = 0 := by omega
    rw [Int.cast_zero, zero_mul, add_zero] at hm
    exact hxy (congrArg Subtype.val (hcinj hm)).symm
  · intro i t ht hwin
    have hcl : IsClosed (Q.toFun '' Metric.closedBall 0 δ) :=
      ((isCompact_closedBall 0 δ).image Q.contMDiff.continuous).isClosed
    filter_upwards [((h.curve i).contMDiffOn.continuousOn t ht).preimage_mem_nhdsWithin
      (hcl.isOpen_compl.mem_nhds fun ⟨z, hz, hzx⟩ ↦ hδK z hz (hzx ▸ hKmem i t ht hwin))] with s hs
    exact hHout 1 _ hs

/-- **An isotopy makes a simple family regular at a marked point of the interior.** It fixes the
marked points, and the family stays regular where it was. -/
theorem exists_isRegularAt_puncture (h : IsSimpleFamily M a γ)
    (hm : ∀ i, ∀ t ∈ innerDomain (a i), γ i t ∉ M.marked) (Q : PunctureChart M) :
    ∃ H : unitInterval → M.carrier ≃ₜ M.carrier,
      Continuous (fun x : unitInterval × M.carrier ↦ H x.1 x.2) ∧
      H 0 = Homeomorph.refl M.carrier ∧ (∀ u, ∀ x ∈ M.marked, H u x = x) ∧
      IsSimpleFamily M a (fun i t ↦ H 1 (γ i t)) ∧
      IsRegularAt M a (fun i t ↦ H 1 (γ i t)) (Q.toFun 0) ∧
      ∀ q ≠ Q.toFun 0, IsRegularAt M a γ q → IsRegularAt M a (fun i t ↦ H 1 (γ i t)) q := by
  obtain ⟨H, ε, ρ, θ, hH, hH0, hHM, hpol, hθ, hst⟩ := exists_punctureShear h hm Q
  have hcase : ∀ i, ∀ t ∈ paramDomain (a i),
      (∃ b, IsEndAt a γ (Q.toFun 0) (i, b) ∧ endInto b t ∈ Ico 0 (ε (i, b))) ∨
        ∀ᶠ s in 𝓝[paramDomain (a i)] t, H 1 (γ i s) = γ i s := fun i t ht ↦ by
    by_cases hw : ∃ b, IsEndAt a γ (Q.toFun 0) (i, b) ∧ endInto b t ∈ Ico 0 (ε (i, b))
    · exact .inl hw
    · exact .inr (hst i t ht fun b hb hb' ↦ hw ⟨b, hb, hb'⟩)
  have hend : ∀ x, IsEndAt a (fun i t ↦ H 1 (γ i t)) (Q.toFun 0) x → IsEndAt a γ (Q.toFun 0) x :=
    fun x hx ↦ ⟨hx.1, (hHM 1 _ ((h.curve x.1).end_mem hx.1 x.2)) ▸ hx.2⟩
  have hsm : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun t ↦ H 1 (γ i t)) (paramDomain (a i)) :=
    fun i t ht ↦ by
      obtain ⟨b, hb, hw⟩ | hev := hcase i t ht
      · rw [show a i = true from hb.1] at ht ⊢
        exact (hpol _ hb).contMDiffWithinAt hw ht
      · exact ((h.curve i).contMDiffOn t ht).congr_of_eventuallyEq hev (hev.self_of_nhdsWithin ht)
  have hsm' : ∀ x, IsEndAt a γ (Q.toFun 0) x →
      ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun t ↦ H 1 (γ x.1 t)) (paramDomain true) :=
    fun x hx ↦ hx.1 ▸ hsm x.1
  refine ⟨H, hH, hH0, hHM, ⟨fun i ↦ ⟨fun hi t ↦ congrArg (H 1) ((h.curve i).periodic hi t), hsm i,
    fun t ht ↦ ?_, fun hi b ↦ ?_, fun t ht ↦ ?_, fun s hs t ht e ↦ ?_⟩, fun i j s hs t ht e ↦ ?_⟩,
    ⟨fun x hx hb ↦ ?_, fun x y hx hy hne r hr ↦ ?_⟩, fun q hq hr ↦ hr.congr fun x hx ↦ ?_⟩
  · obtain ⟨b, hb, hw⟩ | hev := hcase i t ht
    · have hs := hsm' _ hb
      rw [show a i = true from hb.1] at ht ⊢
      exact (hpol _ hb).velocity_ne hs hw ht
    · rw [curveVelocityWithin, Filter.EventuallyEq.mfderivWithin_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓡∂ 2) hev
        (hev.self_of_nhdsWithin ht)]
      exact (h.curve i).velocity_ne t ht
  · rw [hHM 1 _ ((h.curve i).end_mem hi b)]
    exact (h.curve i).end_mem hi b
  · have ht' := innerDomain_subset _ ht
    obtain ⟨b, hb, hw⟩ | hev := hcase i t ht'
    · have := (hpol _ hb).eq_polar _ (Ico_subset_Icc_self hw)
      rw [endInto_endInto] at this
      rw [this]
      exact Q.isInteriorPoint _
    · rw [hev.self_of_nhdsWithin ht']
      exact (h.curve i).interior t ht
  · exact (h.curve i).simple s hs t ht ((H 1).injective e)
  · exact h.disjoint i j s hs t ht ((H 1).injective e)
  · exact absurd hb (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (Q.isInteriorPoint 0))
  · have hx' := hend x hx
    have hy' := hend y hy
    exact (hpol x hx').endVelocity_ne (hsm' x hx') (hpol y hy') (hsm' y hy') (hθ x y hx' hy' hne) hr
  · have ht := endParam_mem_paramDomain x.2
    have hq' : γ x.1 (endParam x.2) = q := (hHM 1 _ ((h.curve x.1).end_mem hx.1 x.2)) ▸ hx.2
    have := hst x.1 (endParam x.2) (by rwa [hx.1]) fun b hb hw ↦ ?_
    · rwa [hx.1] at this
    · by_cases hbb : b = x.2
      · subst hbb
        exact hq (hq' ▸ hb.2)
      · exact endInto_endParam_notMem hbb (hpol _ hb).window_mem.2 hw

end Published.Links.IntegerLamination
