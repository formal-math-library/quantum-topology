/-
The turns of lifts along lines beside a circle, carried to another manifold.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Fields.DiscGauge
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Fields.FrameChange
import Canon.Lemmas.FloerAnalysis.SpinClass.GraphTurns

/-!
# Side turns carried to another manifold

Let a map of open parts of two manifolds keep orientations and carry one embedding of a surface
to another.  Lines beside a circle that bounds a disc in a part bound discs there, so a lift of a
field of the first manifold over that part has along them the turns that a lift of its image has,
each read in the frame of its manifold.

## Main results

* `FloerTheory.NegativeDefinite.exists_disc_of_homotopy`: a disc for a loop homotopic to a rim.
* `FloerTheory.NegativeDefinite.exists_disc_of_band`: discs for the lines beside a circle.
* `FloerTheory.NegativeDefinite.hasSideTurns_transport`: the turns in the other manifold.
-/

open scoped Manifold ContDiff Topology Real
open Set Metric Filter Function PoleDegree EulerVect FloerAnalysis.SpinClass FloerAnalysis.Isotopy

noncomputable section

namespace FloerTheory.NegativeDefinite

/-- **A disc for a loop homotopic to a rim** in the part of the disc. -/
theorem exists_disc_of_homotopy {X : Type*} [TopologicalSpace X] {K : Set X} {D : ℂ → X}
    (hD : ContinuousOn D (closedBall 0 1)) (hDK : MapsTo D (closedBall 0 1) K)
    {c : ℝ → ℝ → X} (hc : Continuous (uncurry c)) (hcp : ∀ τ, Periodic (c τ) (2 * π))
    (hcK : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ θ, c τ θ ∈ K) (h0 : ∀ θ, c 0 θ = D (rim θ)) :
    ∃ D' : ℂ → X, ContinuousOn D' (closedBall 0 1) ∧ MapsTo D' (closedBall 0 1) K ∧
      ∀ θ, D' (rim θ) = c 1 θ := by
  have harg : ∀ z : ℂ, (‖z‖ : ℂ) * rim (Complex.arg z) = z := fun z => by
    simp [rim]
  have hq : IsOpenQuotientMap (Prod.map (id : ℝ → ℝ) Circle.exp) :=
    IsOpenQuotientMap.id.prodMap
      ⟨Circle.exp_surjective, Circle.exp.continuous, isLocalHomeomorph_circleExp.isOpenMap⟩
  set C : ℝ × Circle → X := fun p => c p.1 (Complex.arg (p.2 : ℂ))
  have hCexp : ∀ τ θ, C (τ, Circle.exp θ) = c τ θ := fun τ θ => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp θ))
    show c τ (Complex.arg _) = c τ θ
    rw [hm]
    exact (hcp τ).int_mul m θ
  have hC : Continuous C := hq.isQuotientMap.continuous_iff.2 <|
    hc.congr fun p => (hCexp p.1 p.2).symm
  set u : ℂ → Circle := fun z => Circle.exp (Complex.arg z)
  have hu : ∀ z ≠ (0 : ℂ), (u z : ℂ) = z / (‖z‖ : ℂ) := fun z hz => by
    rw [eq_div_iff (by simpa using hz), mul_comm]
    simp [u, Circle.coe_exp]
  have huc : ContinuousOn u {0}ᶜ := by
    refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_
    refine (continuousOn_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousOn
      fun z hz => ?_).congr fun z hz => hu z hz
    simpa using hz
  set D' : ℂ → X := fun z => if ‖z‖ ≤ 1 / 2 then D (2 * z) else C (2 * ‖z‖ - 1, u z) with hD'
  refine ⟨D', ?_, fun z hz => ?_, fun θ => ?_⟩
  · refine ContinuousOn.if ?_ ?_ ?_
    · rintro z ⟨-, hz⟩
      have hz' : ‖z‖ = 1 / 2 := frontier_le_subset_eq continuous_norm continuous_const hz
      have hz0 : z ≠ 0 := fun e => by norm_num [e] at hz'
      rw [hz', show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num]
      show _ = c 0 _
      rw [h0]
      congr 1
      have e : rim (Complex.arg (u z : ℂ)) = (u z : ℂ) := by
        have h := congrArg ((↑) : Circle → ℂ) (Circle.exp_arg (u z))
        rwa [Circle.coe_exp] at h
      rw [e, hu z hz0, hz']
      push_cast
      ring
    · refine hD.comp (continuous_const.mul continuous_id).continuousOn ?_
      rintro z ⟨-, hz⟩
      rw [(isClosed_le continuous_norm continuous_const).closure_eq] at hz
      simpa [norm_mul] using (by linarith [show ‖z‖ ≤ 1 / 2 from hz] : 2 * ‖z‖ ≤ 1)
    · refine hC.comp_continuousOn (((continuous_const.mul continuous_norm).sub
        continuous_const).continuousOn.prodMk (huc.mono ?_))
      rintro z ⟨-, hz⟩ rfl
      have := closure_lt_subset_le continuous_const continuous_norm
          (by simpa only [not_le] using hz)
      norm_num at this
  · simp only [hD']
    split_ifs with h
    · exact hDK (by simpa [norm_mul] using (by linarith : 2 * ‖z‖ ≤ 1))
    · exact hcK _ ⟨by linarith [not_le.1 h], by linarith [mem_closedBall_zero_iff.1 hz]⟩ _
  · simp only [hD', norm_rim, u]
    rw [if_neg (by norm_num), show (2 : ℝ) * 1 - 1 = 1 by norm_num]
    have e : Circle.exp (Complex.arg (rim θ)) = Circle.exp θ := by
      have := Circle.exp_arg (Circle.exp θ)
      simpa [rim, Circle.coe_exp] using this
    rw [e, hCexp]

variable {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

omit [IsManifold (𝓡 3) ∞ M] [RiemannSurface S] in
/-- **Discs for the lines beside a circle** which bounds one in a part containing the band. -/
theorem exists_disc_of_band {ι : S → M} (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι) {K : Set M}
    (hιK : range ι ⊆ K) {Γ : ℝ × ℝ → S} (hΓ : IsBand Γ) {f : ℝ → ℝ} (hf : Continuous f)
    (hfp : Periodic f (2 * π)) {D : ℂ → M} (hD : ContinuousOn D (closedBall 0 1))
    (hDK : MapsTo D (closedBall 0 1) K) (hDrim : ∀ θ, D (rim θ) = ι (Γ (θ, f θ))) (y : ℝ) :
    ∃ D' : ℂ → M, ContinuousOn D' (closedBall 0 1) ∧ MapsTo D' (closedBall 0 1) K ∧
      ∀ θ, D' (rim θ) = ι (Γ (θ, y)) := by
  obtain ⟨D', hD'c, hD'K, hD'⟩ := exists_disc_of_homotopy hD hDK
    (c := fun τ θ => ι (Γ (θ, (1 - τ) * f θ + τ * y)))
    ((hι.comp hΓ.contMDiff).continuous.comp (continuous_snd.prodMk
      (((continuous_const.sub continuous_fst).mul (hf.comp continuous_snd)).add
        (continuous_fst.mul continuous_const))))
    (fun τ θ => by simp only [hfp θ, hΓ.periodic]) (fun τ _ θ => hιK (mem_range_self _))
    fun θ => by simp [hDrim]
  exact ⟨D', hD'c, hD'K, fun θ => by simpa using hD' θ⟩

variable {e : Fin 3 → (x : N) → TangentSpace (𝓡 3) x} {e' : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
include he

omit [RiemannSurface S] in
/-- The change of frame carries the band vectors of one embedding to those of the other. -/
theorem frameChange_bandVel {U : Set N} (hU : IsOpen U) {Ψ : N → M}
    (hΨ : ContMDiffOn (𝓡 3) (𝓡 3) 1 Ψ U) {ι : S → N} (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι)
    (hιU : range ι ⊆ U) (Γ : ℝ × ℝ → S) (p v : ℝ × ℝ) :
    frameChange he' e Ψ (ι (Γ p)) (bandVel ι (fun x => frameMap he x) Γ p v) =
      bandVel (Ψ ∘ ι) (fun x => frameMap he' x) Γ p v := by
  show frameChange he' e Ψ _ (frameMap he _ _) = frameMap he' _ _
  rw [frameMap_apply, frameChange_frameCoord he' he, frameMap_apply, mfderiv_comp _
    ((hΨ.contMDiffAt (hU.mem_nhds (hιU (mem_range_self _)))).mdifferentiableAt one_ne_zero)
    ((hι _).mdifferentiableAt (by simp))]
  rfl

/-- **Side turns in the other manifold.**  Over a part in which the lines bound discs, a lift of
the field carried over has the turns of a lift of the field. -/
theorem hasSideTurns_transport {U : Set N} (hU : IsOpen U) {Ψ : N → M}
    (hΨ : ContMDiffOn (𝓡 3) (𝓡 3) 1 Ψ U)
    (hdet : ∀ x ∈ U, 0 < LinearMap.det (frameChange he' e Ψ x).toLinearMap) {K : Set N}
    (hKU : K ⊆ U) {ι : S → N} (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι) (hιK : range ι ⊆ K)
    {Γ : ℝ × ℝ → S} (hΓ : IsBand Γ) {f : ℝ → ℝ} (hf : Continuous f) (hfp : Periodic f (2 * π))
    {D : ℂ → N} (hD : ContinuousOn D (closedBall 0 1)) (hDK : MapsTo D (closedBall 0 1) K)
    (hDrim : ∀ θ, D (rim θ) = ι (Γ (θ, f θ))) {n : N → ℝ × ℂ} (hn : ContinuousOn n K)
    (hn0 : ∀ x ∈ K, n x ≠ 0) {r : N → ℂ × ℂ} (hr : ContinuousOn r K)
    (hrp : ∀ x ∈ K, IsSpinor (n x) (r x) ∧ r x ≠ 0) {r' : M → ℂ × ℂ}
    (hr' : ContinuousOn r' (Ψ '' K))
    (hrp' : ∀ x ∈ K, IsSpinor (frameChange he' e Ψ x (n x)) (r' (Ψ x)) ∧ r' (Ψ x) ≠ 0) {ξ : ℤ}
    {d : ℝ} (hd : |d| < 1)
    (htr : ∀ p : ℝ × ℝ, |p.2| < 1 → ∀ c : ℝ,
      |p.2| = |d| → bandVel ι (fun x => frameMap he x) Γ p (1, 0) ≠ c • n (ι (Γ p)))
    (h : HasSideTurns ι (fun x => frameMap he x) Γ ξ d r) :
    HasSideTurns (Ψ ∘ ι) (fun x => frameMap he' x) Γ ξ d r' := by
  intro s hs
  obtain ⟨D', hD'c, hD'K, hD'⟩ := exists_disc_of_band hι hιK hΓ hf hfp hD hDK hDrim (s * d)
  have hsd : |(s : ℝ) * d| = |d| := by rcases hs with rfl | rfl <;> simp
  let Y : ℝ → ℝ × ℂ := fun t => bandVel ι (fun x => frameMap he x) Γ (t, s * d) (1, 0)
  have hYc : Continuous Y := (continuous_bandVel hι (continuous_frameMap he) hΓ).comp
    (f := fun t : ℝ => ((t, (s : ℝ) * d), ((1 : ℝ), (0 : ℝ))))
    ((continuous_id.prodMk continuous_const).prodMk continuous_const)
  have hYp : Periodic Y (2 * π) := fun t => by
    have e := bandVel_periodic (ι := ι) (L := fun x => frameMap he x) hΓ
      (p := (t, (s : ℝ) * d)) 1 (1, 0)
    rw [Int.cast_one, one_mul] at e
    exact e
  have hΨD : ContinuousOn (fun z => Ψ (D' z)) (closedBall 0 1) :=
    hΨ.continuousOn.comp hD'c fun z hz => hKU (hD'K hz)
  have hmain := winds_normal_frameChange (f := n ∘ D') (hn.comp hD'c hD'K)
    (fun z hz => hn0 _ (hD'K hz)) (g := fun z => frameChange he' e Ψ (D' z))
    ((continuousOn_frameChange he' he hU hΨ).comp hD'c fun z hz => hKU (hD'K hz))
    (fun z hz => hdet _ (hKU (hD'K hz))) (hr.comp hD'c hD'K) (fun z hz => hrp _ (hD'K hz))
    (s' := fun z => r' (Ψ (D' z))) (hr'.comp hΨD fun z hz => mem_image_of_mem _ (hD'K hz))
    (fun z hz => hrp' _ (hD'K hz)) (Y := Y) hYc hYp
    (fun t c => by
      show Y t ≠ c • n (D' (rim t))
      rw [hD']
      exact htr (t, s * d) (hsd ▸ hd) c hsd)
    (by
      show Winds (fun t => normal (r (D' (rim t))) (Y t)) _
      simp only [hD']
      exact h s hs)
  refine (congrArg (Winds · _) (funext fun t => ?_)).mp hmain
  simp only [Y, comp_apply, hD',
    frameChange_bandVel he he' hU hΨ hι (hιK.trans hKU) Γ (t, s * d) (1, 0)]

end FloerTheory.NegativeDefinite

end
