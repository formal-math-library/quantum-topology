/-
The velocity of translation of a holomorphic strip, and the signs of rigid strips.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeExists
import Canon.Lemmas.FloerAnalysis.Orientation.Model.EndDecay
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.CrossedSign
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.Velocity.Basic

/-!
# The velocity of a strip

The velocity of translation of a strip, written in a frame along it, decays at both ends and is real
on the edges, and the linearised operator of a holomorphic strip kills it.  So every system of
orientations gives a sign to a strip between different points that is cut out with index one.

## Main definitions and results

* `SeidelSmith.stripVelocity`: the velocity in the frame of a representative.
* `SeidelSmith.stripVelocity_mem_stripSections`: it is an admitted section.
* `SeidelSmith.isTranslationVelocity_stripVelocity`: it is in the kernel of the operator.
* `SeidelSmith.diskSign_eq_one_or`: the signs of rigid strips.
-/

open Set Filter Metric HeegaardFloer HeegaardFloer.PathCoefficients FloerAnalysis
open FloerAnalysis.Orientation EmbeddedKahler
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y z : X} {φ : WhitneyClass Tα Tβ x y}
  {r : StripRep d X} {p : ℝ × ℝ}

/-- The velocity tends to zero at the ends. -/
theorem endLimit_stripVelocity (hr : r.IsOver φ) {σ : ℤˣ} (he : r.HasEnd z σ) :
    EndLimit (stripVelocity r) (fun _ => 0) σ := by
  obtain ⟨R, l, hR, hl, hm, hf, -⟩ := exists_rep_end hr he
  refine (((hf.inverse hl).prodMk (hm.fderivWithin_apply (0, 1))).comp_contDiff
    (Φ := fun q : ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) × (Fin d → ℂ) => q.1 q.2)
    (contDiff_fst.clm_apply contDiff_snd)).congr (T₀ := R)
    (fun p hp hpR => stripVelocity_eq hr hp (hR p hp hpR)) |>.congr_limit fun s _ => ?_
  simp

/-- Along an edge the velocity is real. -/
theorem stripVelocity_mem_realVectors (hr : r.IsOver φ) {c t : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    {T : Set X} (hT : ∀ t, r.map (c, t) ∈ T)
    (h : r.frame (c, t) '' realVectors d = tangentVectors T (r.map (c, t))) :
    stripVelocity r (c, t) ∈ realVectors d := by
  have hp : ((c, t) : ℝ × ℝ) ∈ strip := ⟨hc, mem_univ _⟩
  set γ : ℝ → X := fun τ => r.map (c, t + τ)
  have hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ γ := contMDiffOn_univ.1
    ((contMDiffOn_map hr).comp (f := fun τ : ℝ => ((c, t + τ) : ℝ × ℝ))
      (contDiff_const.prodMk (contDiff_const.add contDiff_id)).contMDiff.contMDiffOn
      fun τ _ => ⟨hc, mem_univ _⟩)
  have hγ0 : γ 0 = r.map (c, t) := congrArg (fun a => r.map (c, a)) (add_zero t)
  have hmem : fderivWithin ℝ (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map (c, t)) (r.map q)) strip
      (c, t) (0, 1) ∈ tangentVectors T (r.map (c, t)) := by
    refine ⟨γ, hγ, range_subset_iff.2 fun τ => hT _, hγ0, ?_⟩
    have hd := hasDerivAt_chart_map hr hc (mem_extChartAt_source (r.map (c, t)))
    rw [(hγ.mdifferentiableAt (by simp)).mfderiv]
    simp only [writtenInExtChartAt, hγ0, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
    refine (congrArg (fun L : ℝ →L[ℝ] (Fin d → ℂ) => L 1) (HasDerivAt.comp_const_add t 0
      (by rwa [add_zero])).hasFDerivAt.fderiv).trans ?_
    simp
  rw [← h] at hmem
  obtain ⟨w, hw, hwe⟩ := hmem
  rw [stripVelocity, if_pos hp, ← hwe]
  exact (DFunLike.congr_fun (hr.2.1 _ hp).2 w).symm ▸ hw

/-- **The velocity is an admitted section.** -/
theorem stripVelocity_mem_stripSections (hr : r.IsOver φ) : stripVelocity r ∈ stripSections d := by
  refine ⟨mem_stripTargets_of_ends (fun p hp => if_neg hp) (contDiffOn_stripVelocity hr)
    fun σ => ?_, fun t => ⟨?_, ?_⟩⟩
  · obtain rfl | rfl := Int.units_eq_one_or σ
    · exact (endLimit_stripVelocity hr hr.2.2.2.2.2.2).convergesAtEnd
    · exact (endLimit_stripVelocity hr hr.2.2.2.2.2.1).convergesAtEnd
  · exact stripVelocity_mem_realVectors hr (left_mem_Icc.2 zero_le_one)
      (fun t => (map_edge_mem hr t).2) (hr.2.2.2.2.1 t).2
  · exact stripVelocity_mem_realVectors hr (right_mem_Icc.2 zero_le_one)
      (fun t => (map_edge_mem hr t).1) (hr.2.2.2.2.1 t).1

variable {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {u : C(closedBall (0 : ℂ) 1, X)}

/-- The equation of a holomorphic strip in a chart. -/
theorem chart_equation_of_isHolomorphicDisk (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u)
    (hmap : ∀ q ∈ strip, r.map q = diskExtension u (stripPoint q))
    (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    (hz : r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source) :
    fderiv ℝ (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map q)) p (1, 0) +
      coefficients J z (p.1, extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map p))
        (fderiv ℝ (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map q)) p (0, 1)) = 0 := by
  have hnhds : strip ∈ 𝓝 p := mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp)
    (prod_mono Ioo_subset_Icc_self Subset.rfl)
  have hform : ∀ q ∈ strip, r.map q = stripForm u q := fun q hq => by
    rw [hmap q hq, Transverse.diskExtension_stripPoint]
  have hev : (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map q)) =ᶠ[𝓝 p]
      extChartAt 𝓘(ℝ, Fin d → ℂ) z ∘ stripForm u :=
    mem_of_superset hnhds fun q hq => congrArg (extChartAt 𝓘(ℝ, Fin d → ℂ) z) (hform q hq)
  have hpz : stripForm u p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source :=
    hform p (mem_of_mem_nhds hnhds) ▸ hz
  have hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) (stripForm u) p :=
    ((StripDisc.contMDiffOn_stripForm hu.1).contMDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp)).mdifferentiableAt (by simp)
  have hed : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) z)
      (stripForm u p) :=
    mdifferentiableAt_extChartAt (by rwa [← extChartAt_source 𝓘(ℝ, Fin d → ℂ)])
  have hder : ∀ a : ℝ × ℝ, fderiv ℝ (extChartAt 𝓘(ℝ, Fin d → ℂ) z ∘ stripForm u) p a =
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) z) (stripForm u p)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) (stripForm u) p a) := fun a => by
    rw [← mfderiv_eq_fderiv, mfderiv_comp p hed hf]
    rfl
  have h := congrArg (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) z)
    (stripForm u p)) (GLUB.flat_equation_of_isHolomorphicDisk hJ.1 hu hp.1)
  rw [hev.fderiv_eq, hev.eq_of_nhds, hder, hder]
  refine Eq.trans (congrArg _ (MapChart.coefficients_apply_mfderiv J z p.1 hpz _).symm) ?_
  exact (map_add _ _ _).symm.trans (h.trans (map_zero _))

/-- **The velocity of a holomorphic strip is in the kernel of the linearised operator.** -/
theorem isTranslationVelocity_stripVelocity (hr : r.IsOver φ)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u)
    (hmap : ∀ q ∈ strip, r.map q = diskExtension u (stripPoint q)) (hl : r.IsLinearization J) :
    r.IsTranslationVelocity J (stripVelocity r) := by
  have hv := stripVelocity_mem_stripSections hr
  have hnhds : ∀ {p : ℝ × ℝ}, p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) → strip ∈ 𝓝 p := fun hp =>
    mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp)
      (prod_mono Ioo_subset_Icc_self Subset.rfl)
  have hfr : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), r.frame p (stripVelocity r p) =
      fderiv ℝ (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map q)) p (0, 1) := fun p hp => by
    have h := frameInChart_stripVelocity hr (mem_of_mem_nhds (hnhds hp))
      (mem_extChartAt_source (r.map p))
    rw [frameInChart_eq, chartDeriv_self, fderivWithin_of_mem_nhds (hnhds hp)] at h
    exact h
  refine ⟨hfr, funext fun p => ?_⟩
  by_cases hps : p ∈ strip
  swap
  · exact if_neg hps
  refine EqOn.of_subset_closure (s := Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (g := fun _ => 0)
    (fun p hp => ?_) (continuousOn_operator hr hJ hv.1.2.1) continuousOn_const
    (prod_mono Ioo_subset_Icc_self Subset.rfl) strip_subset_closure_interior hps
  set z := r.map p with hz
  have hp' := mem_of_mem_nhds (hnhds hp)
  have hzs := mem_extChartAt_source (I := 𝓘(ℝ, Fin d → ℂ)) z
  set w : ℝ × ℝ → Fin d → ℂ := fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map q)
  have hsrc : ∀ᶠ q in 𝓝 p, r.map q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source :=
    ((continuousOn_map hr).continuousAt (hnhds hp)).preimage_mem_nhds
      ((isOpen_extChartAt_source z).mem_nhds hzs)
  have hin : ∀ᶠ q in 𝓝 p, q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) :=
    (isOpen_Ioo.prod isOpen_univ).mem_nhds hp
  have hw : ContDiffAt ℝ ∞ w p := (contDiffWithinAt_chart_map hr hp' hzs).contDiffAt (hnhds hp)
  have hw' : DifferentiableAt ℝ (fderiv ℝ w) p :=
    (hw.fderiv_right (m := 1) (by norm_cast)).differentiableAt (by simp)
  have hc : DifferentiableAt ℝ (coefficients J z) (p.1, w p) :=
    ((contDiffOn_coefficients hJ.2 z).contDiffAt (prod_mem_nhds (Icc_mem_nhds hp.1.1 hp.1.2)
      ((isOpen_extChartAt_target z).mem_nhds ((extChartAt _ z).map_source hzs)))).differentiableAt
        (by simp)
  have hev : (fun q => r.frameInChart z q (stripVelocity r q)) =ᶠ[𝓝 p]
      fun q => fderiv ℝ w q (0, 1) := by
    filter_upwards [hsrc, hin] with q hq hqi
    rw [frameInChart_stripVelocity hr (mem_of_mem_nhds (hnhds hqi)) hq,
      fderivWithin_of_mem_nhds (hnhds hqi)]
  have heq : (fun q => fderiv ℝ w q (1, 0) + coefficients J z (q.1, w q) (fderiv ℝ w q (0, 1)))
      =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [hsrc, hin] with q hq hqi
    exact chart_equation_of_isHolomorphicDisk hJ hu hmap hqi hq
  have hD : ∀ a : ℝ × ℝ, HasFDerivAt (fun q => fderiv ℝ w q a)
      ((ContinuousLinearMap.apply ℝ (Fin d → ℂ) a).comp (fderiv ℝ (fderiv ℝ w) p)) p := fun a =>
    (ContinuousLinearMap.apply ℝ (Fin d → ℂ) a).hasFDerivAt.comp p hw'.hasFDerivAt
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => coefficients J z (q.1, w q)) _ p :=
    HasFDerivAt.comp (f := fun q : ℝ × ℝ => (q.1, w q)) p hc.hasFDerivAt
      (hasFDerivAt_fst.prodMk (hw.differentiableAt (by simp)).hasFDerivAt)
  have h3 := congrArg (fun L : ℝ × ℝ →L[ℝ] (Fin d → ℂ) => L (0, 1))
    (((hD (1, 0)).fun_add (h2.clm_apply (hD (0, 1)))).fderiv.symm.trans heq.fderiv_eq)
  have h4 : fderiv ℝ (fun a => pathInChart 𝓘(ℝ, Fin d → ℂ) J z (p.1, a)) (w p) =
      (fderiv ℝ (coefficients J z) (p.1, w p)).comp (ContinuousLinearMap.inr ℝ ℝ (Fin d → ℂ)) := by
    rw [pathInChart_eq_coefficients]
    exact (hc.hasFDerivAt.comp (w p) (hasFDerivAt_prodMk_right p.1 (w p))).fderiv
  have hsymm := (hw.of_le (m := 2) (by norm_cast)).isSymmSndFDerivAt (by simp) (1, 0) (0, 1)
  have hlin := hl _ hv p hp
  rw [hev.fderiv_eq, hfr p hp, (hD (0, 1)).fderiv] at hlin
  suffices h0 : r.frame p (r.operator J (stripVelocity r) p) = 0 by
    have h5 := DFunLike.congr_fun (hr.2.1 p hp').2 (r.operator J (stripVelocity r) p)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, h0, map_zero] at h5
    exact h5.symm
  refine hlin.trans (Eq.trans ?_ (h3.trans (by simp)))
  rw [add_assoc]
  exact congrArg₂ (· + ·) hsymm (congrArg₂ (· + ·)
    (DFunLike.congr_fun (coefficients_self J p.1 z) _).symm
    (congrArg (fun L => L (fderiv ℝ w p (0, 1)) (fderiv ℝ w p (0, 1))) h4))

/-- The velocity of a strip between different points is not zero. -/
theorem stripVelocity_ne_zero (hr : r.IsOver φ) (hxy : x ≠ y) : stripVelocity r ≠ 0 := by
  intro h0
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  set γ : ℝ → X := fun t => r.map (0, t)
  have hγ : Continuous γ := continuousOn_univ.1 ((continuousOn_map hr).comp
    (f := fun t : ℝ => ((0, t) : ℝ × ℝ)) (by fun_prop) fun t _ => ⟨h01, mem_univ _⟩)
  have hloc : IsLocallyConstant γ := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun t => ?_
    set e := extChartAt 𝓘(ℝ, Fin d → ℂ) (γ t)
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 ((isOpen_extChartAt_source (γ t)).preimage hγ) t
      (mem_extChartAt_source (I := 𝓘(ℝ, Fin d → ℂ)) (γ t))
    have hd : ∀ τ ∈ ball t ε, HasDerivAt (fun τ => e (γ τ)) 0 τ := fun τ hτ => by
      have h1 := hasDerivAt_chart_map hr h01 (hb hτ)
      rwa [← frameInChart_stripVelocity hr ⟨h01, mem_univ _⟩ (hb hτ), h0, Pi.zero_apply,
        map_zero] at h1
    filter_upwards [ball_mem_nhds t hε] with τ hτ
    exact e.injOn (hb hτ) (hb (mem_ball_self hε)) (isOpen_ball.is_const_of_deriv_eq_zero
      (convex_ball t ε).isPreconnected
      (fun a ha => (hd a ha).differentiableAt.differentiableWithinAt) (fun a ha => (hd a ha).deriv)
      hτ (mem_ball_self hε))
  have key : ∀ {z : X} {σ : ℤˣ}, r.HasEnd z σ → γ 0 = z := fun {z σ} he => by
    obtain ⟨R, l, hR, -, hm, -, -⟩ := exists_rep_end hr he
    have hσ : ∀ t : ℝ, ((σ : ℤ) : ℝ) * (((σ : ℤ) : ℝ) * t) = t := fun t => by
      obtain rfl | rfl := Int.units_eq_one_or σ <;> simp
    have hc : ∀ t, γ t = γ 0 := fun t => hloc.apply_eq_of_preconnectedSpace t 0
    refine (extChartAt 𝓘(ℝ, Fin d → ℂ) z).injOn ?_ (mem_extChartAt_source z) ?_
    · rw [← hc (((σ : ℤ) : ℝ) * R)]
      exact hR _ ⟨h01, mem_univ _⟩ (hσ R).ge
    · refine eq_of_forall_dist_le fun ε hε => ?_
      obtain ⟨T, hT⟩ := hm.exists_norm_sub_le hε
      have h1 := hT (0, ((σ : ℤ) : ℝ) * T) ⟨h01, mem_univ _⟩ (hσ T).ge
      rwa [show r.map (0, ((σ : ℤ) : ℝ) * T) = γ 0 from hc _, ← dist_eq_norm] at h1
  exact hxy ((key hr.2.2.2.2.2.1).symm.trans (key hr.2.2.2.2.2.2))

/-- **A strip between different points that is cut out with index one has a sign**, `1` or `-1`, in
every system of orientations. -/
theorem diskSign_eq_one_or {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
    (o : CoherentOrientation 𝒥 Tα Tβ) (hJ : J ∈ 𝒥) {x y : ↥(Tα ∩ Tβ)}
    {φ : WhitneyClass Tα Tβ (x : X) y}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ) (hcut : IsCutOutWithIndex J φ u 1)
    (hxy : (x : X) ≠ y) :
    o.diskSign J φ {v | IsTranslate u v} = 1 ∨ o.diskSign J φ {v | IsTranslate u v} = -1 := by
  obtain ⟨r, b, hr, hmap, hl, hm, hn, hb⟩ := hcut
  have hv := stripVelocity_mem_stripSections hr
  have hvel := isTranslationVelocity_stripVelocity hr hu.1 hu.2.2.2 hmap hl
  have hv0 := stripVelocity_ne_zero hr hxy
  obtain ⟨ε, hε, -⟩ := existsUnique_hasDiskSign o hJ hu r (isSmoothlyOver_of_isOver hr) hmap hl hv
    hvel hv0 (surjOn_of_isFraming hm hb) fun ξ hξ h0 =>
      exists_smul_of_isFraming (isLinearMap_operator r J) hm hn hb hv hvel.2 hv0 hξ h0
  rw [FloerAnalysis.Orientation.diskSign_eq o hε]
  obtain ⟨-, -, _, -, r', b', hr', -, -, -, -, hb', -, rfl⟩ := hε
  exact o.sign_eq_one_or φ J r' b' hJ hr'.1 hb'

end SeidelSmith
