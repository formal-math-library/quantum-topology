/-
Directions of perturbation at the injective points of a collar of a holomorphic strip.
-/
import Canon.Lemmas.FloerAnalysis.TR.DiagramDensity

/-!
# Directions at the injective points of a collar

A map that solves the equation of a path of structures only near one edge of the strip has
injective points there, and the directions of perturbation that are zero away from this edge change
the equation at such a point by bumps of every value.

## Main results

* `FurtherProofs.FloerNaturality.exists_commutatorBump`: the bumps at a point where nearby pairs
  of a time and a value come from nearby points alone.
* `FurtherProofs.FloerNaturality.exists_collarDirection`: the directions at the injective points
  of a collar.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter HeegaardFloer
open FloerAnalysis FloerAnalysis.TR FloerAnalysis.GLUB
open HeegaardFloer.PathCoefficients (coefficients contDiffOn_coefficients coefficients_self)

noncomputable section

namespace FurtherProofs.FloerNaturality

section Bump

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

omit [FiniteDimensional ℝ E] [T2Space X] in
/-- The commutator of two paths of endomorphisms at a velocity of `u`, read in a chart. -/
theorem commutator_eq_of_coefficients {Y J : EndomorphismPath 𝓘(ℝ, E) X} {x₀ : X}
    {u : ℝ × ℝ → X} {p : ℝ × ℝ} (hx : u p ∈ (chartAt E x₀).source)
    (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) u p) :
    flatPath Y p.1 (u p) (flatPath J p.1 (u p) (flatDeriv u p (0, 1))) -
        flatPath J p.1 (u p) (flatPath Y p.1 (u p) (flatDeriv u p (0, 1))) =
      flatDeriv (extChartAt 𝓘(ℝ, E) x₀).symm (extChartAt 𝓘(ℝ, E) x₀ (u p))
        (((coefficients Y x₀ (p.1, extChartAt 𝓘(ℝ, E) x₀ (u p))).comp
            (coefficients J x₀ (p.1, extChartAt 𝓘(ℝ, E) x₀ (u p))) -
          (coefficients J x₀ (p.1, extChartAt 𝓘(ℝ, E) x₀ (u p))).comp
            (coefficients Y x₀ (p.1, extChartAt 𝓘(ℝ, E) x₀ (u p))))
          (fderiv ℝ (fun q => extChartAt 𝓘(ℝ, E) x₀ (u q)) p (0, 1))) := by
  have : IsManifold 𝓘(ℝ, E) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  set L : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) (u p)
  set M : E →L[ℝ] E := flatDeriv (extChartAt 𝓘(ℝ, E) x₀).symm (extChartAt 𝓘(ℝ, E) x₀ (u p))
  have hML : ∀ v, M (L v) = v := fun v =>
    ContinuousLinearMap.ext_iff.1 (mfderiv_extChartAt_symm_comp hx) v
  have hco : ∀ (A : EndomorphismPath 𝓘(ℝ, E) X) (v : E),
      coefficients A x₀ (p.1, extChartAt 𝓘(ℝ, E) x₀ (u p)) (L v) =
        L (flatPath A p.1 (u p) v) := by
    intro A v
    have hs : (extChartAt 𝓘(ℝ, E) x₀).symm (extChartAt 𝓘(ℝ, E) x₀ (u p)) = u p :=
      (extChartAt 𝓘(ℝ, E) x₀).left_inv (by rwa [extChartAt_source])
    show mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀)
        ((extChartAt 𝓘(ℝ, E) x₀).symm (extChartAt 𝓘(ℝ, E) x₀ (u p)))
        (A p.1 ((extChartAt 𝓘(ℝ, E) x₀).symm (extChartAt 𝓘(ℝ, E) x₀ (u p)))
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm
            (extChartAt 𝓘(ℝ, E) x₀ (u p)) (L v))) = _
    rw [hs]
    exact congrArg (fun w => L (flatPath A p.1 (u p) w)) (hML v)
  have hder : fderiv ℝ (fun q => extChartAt 𝓘(ℝ, E) x₀ (u q)) p (0, 1) =
      L (flatDeriv u p (0, 1)) := by
    have h := mfderiv_comp (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E)) p
      (mdifferentiableAt_extChartAt (I := 𝓘(ℝ, E)) hx) hu
    rw [mfderiv_eq_fderiv] at h
    exact DFunLike.congr_fun h ((0, 1) : ℝ × ℝ)
  rw [hder, sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hco, hco,
    hco, hco, ← map_sub, hML]

/-- **Bumps of a commutator.**  Let near `z` a pair of a time and a value of `u` come from nearby
points alone.  Then a smooth path `Y` of endomorphisms, zero off a given neighbourhood `N` of the
pair of `z`, has with `J` at the velocity of `u` a commutator that is, in the chart at the value,
a bump with a prescribed value at `z` and support in a given neighbourhood of `z`. -/
theorem exists_commutatorBump {J : EndomorphismPath 𝓘(ℝ, E) X}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, E) J) {S : Set (ℝ × ℝ)} (hS : IsOpen S) (hS1 : S ⊆ openStrip)
    {u : ℝ × ℝ → X} (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ u S) {z : ℝ × ℝ} (hz : z ∈ S)
    (ht : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) u z (0, 1) ≠ 0)
    (hsep : ∀ B ∈ 𝓝 z, ∃ O ∈ 𝓝 (z.1, u z), ∀ q ∈ S, (q.1, u q) ∈ O → q ∈ B)
    {N : Set (ℝ × X)} (hN : N ∈ 𝓝 (z.1, u z)) (v : E) :
    ∃ w : ℝ × ℝ → E, ContinuousAt w z ∧ w z = v ∧ ∀ W ∈ 𝓝 z,
      ∃ (Y : EndomorphismPath 𝓘(ℝ, E) X) (ρ : ℝ × ℝ → ℝ),
        (∀ x₁, ContDiffOn ℝ ∞ (coefficients Y x₁)
          (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₁).target)) ∧
        (∀ s q, (s, q) ∉ N → Y s q = 0) ∧
        (∀ q, 0 ≤ ρ q) ∧ 0 < ρ z ∧ Continuous (fun q => ρ q • w q) ∧
        HasCompactSupport (fun q => ρ q • w q) ∧ tsupport (fun q => ρ q • w q) ⊆ W ∧
        ∀ p ∈ S, flatPath Y p.1 (u p) (flatPath J p.1 (u p) (flatDeriv u p (0, 1))) -
            flatPath J p.1 (u p) (flatPath Y p.1 (u p) (flatDeriv u p (0, 1))) =
          ρ p • flatDeriv (extChartAt 𝓘(ℝ, E) (u z)).symm (extChartAt 𝓘(ℝ, E) (u z) (u p))
            (w p) := by
  have : IsManifold 𝓘(ℝ, E) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  set x₀ := u z with hx₀
  set c := extChartAt 𝓘(ℝ, E) x₀ with hc
  have hzs : u z ∈ c.source := mem_extChartAt_source _
  have hch : ∀ᶠ q in 𝓝 z, q ∈ S ∧ u q ∈ c.source ∧ ContDiffAt ℝ ∞ (fun q => c (u q)) q := by
    filter_upwards [hS.mem_nhds hz, (hu.contMDiffAt (hS.mem_nhds hz)).continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source x₀).mem_nhds hzs)] with q hq hq₀
    exact ⟨hq, hq₀, ((contMDiffAt_extChartAt' (by rwa [← extChartAt_source 𝓘(ℝ, E)])).comp q
      (hu.contMDiffAt (hS.mem_nhds hq))).contDiffAt⟩
  have hmd : ∀ q ∈ S, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) u q := fun q hq =>
    (hu.contMDiffAt (hS.mem_nhds hq)).mdifferentiableAt (by simp)
  have hJc : ContDiffOn ℝ ∞ (coefficients J x₀) (Ioo (0 : ℝ) 1 ×ˢ c.target) :=
    (contDiffOn_coefficients hJ.2 x₀).mono (prod_mono Ioo_subset_Icc_self Subset.rfl)
  have hopen : IsOpen (Ioo (0 : ℝ) 1 ×ˢ c.target) := isOpen_Ioo.prod (isOpen_extChartAt_target x₀)
  set p₀ : ℝ × E := (z.1, c (u z)) with hp₀
  set a : E := fderiv ℝ (fun q => c (u q)) z (0, 1) with ha
  have ha0 : a ≠ 0 := by
    have h := mfderiv_comp (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E)) z
      (mdifferentiableAt_extChartAt (I := 𝓘(ℝ, E)) (mem_chart_source E x₀)) (hmd z hz)
    rw [mfderiv_eq_fderiv] at h
    intro h0
    exact ht ((isInvertible_mfderiv_extChartAt (I := 𝓘(ℝ, E)) hzs).injective
      (((DFunLike.congr_fun h ((0, 1) : ℝ × ℝ)).symm.trans h0).trans (map_zero _).symm))
  obtain ⟨L, hL⟩ := exists_commutator_eq (j := coefficients J x₀ p₀)
    (fun e => by
      rw [hp₀, hc, hx₀, coefficients_self J z.1 (u z)]
      exact hJ.1 z.1 (Ioo_subset_Icc_self (hS1 hz).1) (u z) e) ha0 v
  set w : ℝ × ℝ → E := fun p => (L.comp (coefficients J x₀ (p.1, c (u p))) -
    (coefficients J x₀ (p.1, c (u p))).comp L) (fderiv ℝ (fun q => c (u q)) p (0, 1)) with hw
  have hwc : ∀ᶠ p in 𝓝 z, ContinuousAt w p := by
    filter_upwards [hch] with p hp
    obtain ⟨hpS, hps, hpc⟩ := hp
    have hJ1 : ContinuousAt (coefficients J x₀) (p.1, c (u p)) :=
      hJc.continuousOn.continuousAt (hopen.mem_nhds ⟨(hS1 hpS).1, c.map_source hps⟩)
    have hJ' : ContinuousAt (fun p : ℝ × ℝ => coefficients J x₀ (p.1, c (u p))) p :=
      hJ1.comp (f := fun p : ℝ × ℝ => (p.1, c (u p))) (continuousAt_fst.prodMk hpc.continuousAt)
    exact ((continuousAt_const.clm_comp hJ').sub (hJ'.clm_comp continuousAt_const)).clm_apply
      (((hpc.of_le (m := 1) (WithTop.coe_le_coe.2 le_top)).fderiv_right (m := 0)
        le_rfl).continuousAt.clm_apply continuousAt_const)
  have hwz : w z = v := by
    rw [hw]
    simp only [sub_apply, ContinuousLinearMap.comp_apply, ← hp₀, ← ha, hL]
  refine ⟨w, hwc.self_of_nhds, hwz, fun W hW => ?_⟩
  obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff_ball.1
    ((Filter.eventually_mem_set.2 hW).and (hch.and hwc))
  let χ : ContDiffBump z := ⟨δ / 3, δ / 2, by linarith, by linarith⟩
  obtain ⟨O, hO, hOs⟩ := hsep _ (closedBall_mem_nhds z χ.rIn_pos)
  have hg' : ContinuousAt (fun q : ℝ × E => (q.1, c.symm q.2)) p₀ :=
    continuous_fst.continuousAt.prodMk
      ((continuousAt_extChartAt_symm x₀).comp' (f := Prod.snd (α := ℝ)) (x := p₀)
        continuous_snd.continuousAt)
  have hpre : (fun q : ℝ × E => (q.1, c.symm q.2)) ⁻¹' (O ∩ N) ∩ univ ×ˢ c.target ∈ 𝓝 p₀ := by
    refine inter_mem (hg' ?_) (prod_mem_nhds univ_mem (extChartAt_target_mem_nhds x₀))
    show O ∩ N ∈ 𝓝 (z.1, c.symm (c (u z)))
    rw [c.left_inv hzs]
    exact inter_mem hO hN
  obtain ⟨r, hr, hrsub⟩ := nhds_basis_closedBall.mem_iff.1 hpre
  set f : ContDiffBump p₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hts : tsupport f ⊆ closedBall p₀ r := by rw [f.tsupport_eq]
  have hf0 : ∀ s q, q ∈ c.source → (s, q) ∉ O ∩ N → f (s, c q) = 0 := fun s q hq hn => by
    by_contra hne
    have h' := (hrsub (hts (subset_tsupport f hne))).1
    rw [mem_preimage, c.left_inv hq] at h'
    exact hn h'
  set Y := chartEndomorphism x₀ f L with hYdef
  have hY0 : ∀ s q, (s, q) ∉ O ∩ N → Y s q = 0 := fun s q hn =>
    chartEndomorphism_eq_zero fun hq => hf0 s q (by rwa [hc, extChartAt_source]) hn
  have hYs : ∀ x₁, ContDiffOn ℝ ∞ (coefficients Y x₁)
      (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₁).target) :=
    contDiffOn_coefficients_chartEndomorphism f.contDiff f.hasCompactSupport
      (hts.trans fun q hq => (hrsub hq).2) L
  set ρ : ℝ × ℝ → ℝ := fun p => χ p * f (p.1, c (u p)) with hρ
  have hout : ∀ p, p ∉ ball z δ → χ p = 0 := fun p hp =>
    image_eq_zero_of_notMem_tsupport fun h' => by
      rw [χ.tsupport_eq] at h'
      exact hp (closedBall_subset_ball (half_lt_self hδ) h')
  have hρts : tsupport (fun p => ρ p • w p) ⊆ tsupport (χ : ℝ × ℝ → ℝ) :=
    (tsupport_smul_subset_left _ _).trans (tsupport_mul_subset_left)
  refine ⟨Y, ρ, hYs, fun s q hq => hY0 s q fun hmem => hq hmem.2,
    fun p => mul_nonneg χ.nonneg f.nonneg, ?_, ?_, χ.hasCompactSupport.mul_right.smul_right, ?_,
    fun p hp => ?_⟩
  · simp only [hρ, ← hp₀, χ.one_of_mem_closedBall (mem_closedBall_self χ.rIn_pos.le),
      f.one_of_mem_closedBall (mem_closedBall_self f.rIn_pos.le), one_mul, zero_lt_one]
  · refine continuous_iff_continuousAt.2 fun p => ?_
    by_cases hp : p ∈ ball z δ
    · obtain ⟨-, ⟨-, -, hpc⟩, hpw⟩ := hδs p hp
      exact (χ.continuous.continuousAt.mul (ContinuousAt.comp (g := f)
        f.continuous.continuousAt (continuousAt_fst.prodMk hpc.continuousAt))).smul hpw
    · refine (continuousAt_const (y := (0 : E))).congr ?_
      have hp' : p ∉ tsupport (χ : ℝ × ℝ → ℝ) := by
        rw [χ.tsupport_eq]
        exact fun h' => hp (closedBall_subset_ball (half_lt_self hδ) h')
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hp'] with q hq
      simp [hρ, hq]
  · refine hρts.trans ?_
    rw [χ.tsupport_eq]
    exact fun p hp => (hδs p (closedBall_subset_ball (half_lt_self hδ) hp)).1
  · by_cases hp' : p ∈ closedBall z χ.rIn
    · obtain ⟨-, ⟨-, hps, -⟩, -⟩ :=
        hδs p (closedBall_subset_ball (by linarith [show χ.rIn = δ / 3 from rfl]) hp')
      rw [commutator_eq_of_coefficients (x₀ := x₀) (by rwa [← extChartAt_source 𝓘(ℝ, E)])
        (hmd p hp), hYdef, coefficients_chartEndomorphism_self (c.map_source hps), ← map_smul]
      refine congrArg _ ?_
      simp only [hw, hρ, χ.one_of_mem_closedBall hp', one_mul, sub_apply, smul_apply,
        ContinuousLinearMap.comp_apply, map_smul, smul_sub, ← hc]
    · have hn : (p.1, u p) ∉ O ∩ N := fun hmem => hp' (hOs p hp hmem.1)
      have hY' : flatPath Y p.1 (u p) = 0 := hY0 _ _ hn
      have hρ0 : ρ p = 0 := by
        by_cases hpb : p ∈ ball z δ
        · simp only [hρ, hf0 _ _ (hδs p hpb).2.1.2.1 hn, mul_zero]
        · simp only [hρ, hout p hpb, zero_mul]
      simp [hY', hρ0]

end Bump

variable {D : PointedDiagram} {A : AnalyticData D}

/-- **Directions at the injective points of a collar.**  Let `u` solve the equation of a path near
the edge `s = 0` of the strip, for `s < δ`, and tend to generators at the ends.  If it is not
constant, then at the points of an open set the directions that are zero for `s ≥ δ` change the
equation by bumps of every value, in the chart at the value of `u`. -/
theorem exists_collarDirection (J : A.PathsOf) {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1)
    {u : ℝ × ℝ → SymmetricProductSpace D.Surface D.d} {x y : D.Generator}
    (h : IsOpenStripSolution (fun s => J.1 (δ * s)) (fun p => u (δ * p.1, δ * p.2)) x.1 y.1)
    (hnc : ∃ p ∈ Ioo (0 : ℝ) δ ×ˢ univ, u p ≠ x.1) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ U.Nonempty ∧ U ⊆ Ioo (0 : ℝ) δ ×ˢ univ ∧
      ∀ z ∈ U, ∀ v : Fin D.d → ℂ, ∃ w : ℝ × ℝ → Fin D.d → ℂ, ContinuousAt w z ∧ w z = v ∧
        ∀ W ∈ 𝓝 z, ∃ (Z : A.DirectionOf) (ρ : ℝ × ℝ → ℝ),
          (∀ s ∉ Ioo (0 : ℝ) δ, ∀ x', Z.1 s x' = 0) ∧
          (∀ q, 0 ≤ ρ q) ∧ 0 < ρ z ∧ Continuous (fun q => ρ q • w q) ∧
          HasCompactSupport (fun q => ρ q • w q) ∧ tsupport (fun q => ρ q • w q) ⊆ W ∧
          ∀ p ∈ Ioo (0 : ℝ) δ ×ˢ univ,
            flatPath Z.1 p.1 (u p) (flatPath J.1 p.1 (u p) (flatDeriv u p (0, 1))) -
                flatPath J.1 p.1 (u p) (flatPath Z.1 p.1 (u p) (flatDeriv u p (0, 1))) =
              ρ p • flatDeriv (extChartAt 𝓘(ℝ, Fin D.d → ℂ) (u z)).symm
                (extChartAt 𝓘(ℝ, Fin D.d → ℂ) (u z) (u p)) (w p) := by
  have hδ0 : δ ≠ 0 := hδ.1.ne'
  set m : ℝ × ℝ → ℝ × ℝ := fun q => (δ⁻¹ * q.1, δ⁻¹ * q.2) with hm
  have hmc : ContDiff ℝ ∞ m := by fun_prop
  have hmS : ∀ q ∈ Ioo (0 : ℝ) δ ×ˢ (univ : Set ℝ), m q ∈ openStrip := fun q hq =>
    ⟨⟨mul_pos (inv_pos.2 hδ.1) hq.1.1, (inv_mul_lt_one₀ hδ.1).2 hq.1.2⟩, mem_univ _⟩
  have hvu : ∀ q, u (δ * (m q).1, δ * (m q).2) = u q := fun q => by
    simp only [hm, mul_inv_cancel_left₀ hδ0]
  have hSo : IsOpen (Ioo (0 : ℝ) δ ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  have hS1 : Ioo (0 : ℝ) δ ×ˢ (univ : Set ℝ) ⊆ openStrip :=
    prod_mono (Ioo_subset_Ioo_right hδ.2) Subset.rfl
  have hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin D.d → ℂ) ∞ u (Ioo (0 : ℝ) δ ×ˢ univ) :=
    (h.smooth.comp hmc.contMDiff.contMDiffOn hmS).congr fun q _ => (hvu q).symm
  have hC : IsClosed (closure A.nearDiagonal) := isClosed_closure
  have hx : x.1 ∉ closure A.nearDiagonal := fun hx =>
    disjoint_left.1 A.disjoint_closure hx (Or.inl x.2.1)
  obtain ⟨R, hR⟩ := h.bot _ (hC.isOpen_compl.mem_nhds hx)
  have hnc' : ∃ p ∈ openStrip, u (δ * p.1, δ * p.2) ≠ x.1 := by
    obtain ⟨p, hp, hne⟩ := hnc
    exact ⟨m p, hmS p hp, by rwa [hvu p]⟩
  have hhalf : ((1 / 2 : ℝ), -R) ∈ openStrip := ⟨⟨by norm_num, by norm_num⟩, mem_univ _⟩
  obtain ⟨U', hU's, hU'o, ⟨q₀, hq₀⟩, hU'⟩ := h.exists_isOpen_injective hnc'
    (h.smooth.continuousOn.isOpen_inter_preimage isOpen_openStrip hC.isOpen_compl)
    inter_subset_left ⟨_, hhalf, hR _ hhalf (by simp)⟩
  refine ⟨(Ioo (0 : ℝ) δ ×ˢ univ) ∩ m ⁻¹' U', hSo.inter (hU'o.preimage hmc.continuous), ?_,
    inter_subset_left, fun z hz e => ?_⟩
  · have hq := (hU's hq₀).1
    refine ⟨(δ * q₀.1, δ * q₀.2), ⟨⟨mul_pos hδ.1 hq.1.1, mul_lt_of_lt_one_right hδ.1 hq.1.2⟩,
      mem_univ _⟩, ?_⟩
    simpa only [hm, mem_preimage, inv_mul_cancel_left₀ hδ0] using hq₀
  obtain ⟨hzt, hzx, hzy, hzinj⟩ := hU' (m z) hz.2
  have hzC := (hU's hz.2).2
  simp only [mem_preimage, hvu z] at hzx hzy hzinj hzC
  have hzm : δ • m z = z := smul_inv_smul₀ hδ0 z
  have ht : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin D.d → ℂ) u z (0, 1) ≠ 0 := by
    intro h0
    have hg : HasFDerivAt (fun p : ℝ × ℝ => δ • p) (δ • ContinuousLinearMap.id ℝ (ℝ × ℝ)) (m z) :=
      (hasFDerivAt_id (m z)).const_smul δ
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin D.d → ℂ) u (δ • m z) := by
      rw [hzm]
      exact (hu.contMDiffAt (hSo.mem_nhds hz.1)).mdifferentiableAt (by simp)
    have hc := mfderiv_comp (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (I'' := 𝓘(ℝ, Fin D.d → ℂ))
      (m z) hd hg.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, hg.fderiv, hzm] at hc
    refine hzt ((DFunLike.congr_fun hc ((0, 1) : ℝ × ℝ)).trans ?_)
    exact ((mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin D.d → ℂ) u z).map_smul δ (0, 1)).trans
      ((congrArg (δ • ·) h0).trans (smul_zero δ))
  have hsep : ∀ B ∈ 𝓝 z, ∃ O ∈ 𝓝 (z.1, u z), ∀ q ∈ Ioo (0 : ℝ) δ ×ˢ (univ : Set ℝ),
      (q.1, u q) ∈ O → q ∈ B := by
    intro B hB
    have hB' : (fun p : ℝ × ℝ => δ • p) ⁻¹' B ∈ 𝓝 (m z) :=
      (continuous_const_smul δ).continuousAt.preimage_mem_nhds (by rwa [hzm])
    obtain ⟨O, hO, hOs⟩ := h.exists_nhds_preimage_subset (hmS z hz.1) (by rwa [hvu]) (by rwa [hvu])
      (by rwa [hvu]) hB'
    rw [hvu] at hO
    refine ⟨(fun q => (δ⁻¹ * q.1, q.2)) ⁻¹' O,
      (Continuous.continuousAt (by fun_prop)).preimage_mem_nhds hO, fun q hq hqO => ?_⟩
    have := hOs (m q) (hmS q hq) (by rw [hvu]; exact hqO)
    rwa [mem_preimage, show δ • m q = q from smul_inv_smul₀ hδ0 q] at this
  obtain ⟨w, hwc, hwz, hw⟩ := exists_commutatorBump J.2.1 hSo hS1 hu hz.1 ht hsep
    (N := Ioo (0 : ℝ) δ ×ˢ (closure A.nearDiagonal)ᶜ)
    (prod_mem_nhds (isOpen_Ioo.mem_nhds hz.1.1) (hC.isOpen_compl.mem_nhds hzC)) e
  refine ⟨w, hwc, hwz, fun W hW => ?_⟩
  obtain ⟨Y, ρ, hYs, hY0, hρ⟩ := hw W hW
  exact ⟨⟨Y, hYs, fun s q hq => hY0 s q fun hmem => hmem.2 (subset_closure hq)⟩, ρ,
    fun s hs q => hY0 s q fun hmem => hs hmem.1, hρ⟩

end FurtherProofs.FloerNaturality
