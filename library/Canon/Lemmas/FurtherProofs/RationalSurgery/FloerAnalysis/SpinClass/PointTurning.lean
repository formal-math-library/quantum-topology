/-
The turn of a lift of a field round a point of a lower circle.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.PlaneTurning
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.PuncturedTurns
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.SideComparison

/-!
# Turning round a point of a lower circle

A lift of a field on two caps beside a lower circle and on the band less a small disc differs on
the rim of the disc from a lift on the disc by one turn: the two caps give a tangent vector of
the level opposite turns.  The turn has the sign of the determinant of the field and the two
coordinate vectors of the band.

## Main results

* `FloerAnalysis.SpinClass.LowerFlow.discMap_spec`: the coordinates about a point of the circle.
* `FloerAnalysis.SpinClass.LowerFlow.winds_factor_point`: the turn.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric Function PoleDegree EulerVect ComplexConjugate

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.LowerFlow

open _root_.FloerAnalysis.SpinClass _root_.FloerAnalysis.SpinClass.LowerFlow
open FurtherProofs.RationalSurgery

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ} {w : ∀ q : M, TangentSpace (𝓡 3) q} (F : LowerFlow w g)
  (i : Fin g) (L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ) {R ε θ₀ ρ : ℝ}

/-- The coordinates of the band about the point at the angle `θ₀` of the circle. -/
def discMap (R θ₀ : ℝ) (ζ : ℂ) : M := F.annulus i R (ζ.re, θ₀ + ζ.im)

/-- Carried vectors are continuous in the point and the vector. -/
theorem continuousOn_levelVector (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2)
    {X : Type*} [TopologicalSpace X] {s : Set X} {z U : X → ℝ × ℂ} (hz : ContinuousOn z s)
    (hU : ContinuousOn U s)
    (hm : ∀ x ∈ s, axes (z x) ∈ (F.e i).target ∧ F.point i (z x) ∈ F.crossing) :
    ContinuousOn (fun x => F.levelVector i L (z x) (U x)) s := by
  set D : Set (ℝ × ℂ) := {Y | axes Y ∈ (F.e i).target ∧ F.point i Y ∈ F.crossing}
  have hD : IsOpen D :=
    ((F.e i).isOpen_inter_preimage_symm F.isOpen_crossing).preimage axes.continuous
  have hsub : ∀ Y ∈ D, ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (fun Y => F.exitMap i (axes Y)) Y :=
    fun Y hY => (F.contMDiffAt_exitMap i hY.1 hY.2).comp Y
      axes.toContinuousLinearMap.contDiff.contMDiff.contMDiffAt
  have htan : ContinuousOn (tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) fun Y => F.exitMap i (axes Y))
      (Bundle.TotalSpace.proj ⁻¹' D) :=
    (ContMDiffOn.continuousOn_tangentMapWithin (s := D) (n := ∞)
      (fun Y hY => (hsub Y hY).contMDiffWithinAt) (by simp) hD.uniqueMDiffOn).congr fun a ha =>
        (tangentMapWithin_eq_tangentMap (hD.uniqueMDiffWithinAt ha)
          ((hsub _ ha).mdifferentiableAt (by simp))).symm
  exact (hLc.comp_continuousOn (htan.comp
    ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℂ)).symm.continuous.comp_continuousOn
      (hz.prodMk hU)) fun x hx => hm x hx)).congr fun x hx =>
        F.levelVector_eq i L (hm x hx).1 (hm x hx).2 _

variable {F i} (hR : F.IsRadius i R) (hε : ε ≤ R / 2)
  (hcr : ∀ δ θ, |δ| ≤ ε → F.cyl i R (δ, θ) ∈ F.crossing)

include hR hε hcr

omit [T2Space M] in
/-- The points of the band are in the domain of the exit map. -/
theorem sideLoop_mem {δ θ : ℝ} (hδ : |δ| ≤ ε) :
    axes (sideLoop R δ θ) ∈ (F.e i).target ∧ F.point i (sideLoop R δ θ) ∈ F.crossing :=
  ⟨(mem_target_of_small hR (hδ.trans hε)
    (by simp [sideLoop, abs_of_pos hR.1, Complex.norm_exp_ofReal_mul_I])).2.1, by
      have e : F.point i (sideLoop R δ θ) = F.cyl i R (δ, θ) := by
        simp only [point, cyl, cylPoint_eq, sideLoop]
      exact e ▸ hcr δ θ hδ⟩

/-- **The coordinates.**  They are differentiable and carry `1` and `i` to the carried vectors
across and along the circle. -/
theorem discMap_spec (hε0 : 0 < ε) (θ₀ : ℝ) :
    MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) (F.discMap i R θ₀) 0 ∧
      L (F.discMap i R θ₀ 0) (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (F.discMap i R θ₀) 0 (1 : ℂ)) =
        F.levelVector i L (sideLoop R 0 θ₀) (1, 0) ∧
      L (F.discMap i R θ₀ 0) (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (F.discMap i R θ₀) 0 Complex.I) =
        F.levelVector i L (sideLoop R 0 θ₀) (sideVel R θ₀) := by
  set j : ℂ → ℝ × ℂ := fun ζ => sideLoop R ζ.re (θ₀ + ζ.im)
  have hj0 : j 0 = sideLoop R 0 θ₀ := by simp [j]
  have hj : HasFDerivAt j (Complex.reCLM.smulRight ((1 : ℝ), (0 : ℂ)) +
      Complex.imCLM.smulRight (sideVel R θ₀) : ℂ →L[ℝ] ℝ × ℂ) 0 := by
    have h2 : HasFDerivAt (fun ζ : ℂ => (R : ℂ) * Complex.exp (((θ₀ + ζ.im : ℝ) : ℂ) * Complex.I))
        (Complex.imCLM.smulRight (sideVel R θ₀).2) 0 := by
      have h : HasDerivAt (fun t : ℝ => (R : ℂ) * Complex.exp (t * Complex.I)) (sideVel R θ₀).2
          (θ₀ + Complex.imCLM 0) := by
        simpa [Function.comp_def, sideLoop] using
          (hasFDerivAt_snd (𝕜 := ℝ)).comp_hasDerivAt θ₀ (hasDerivAt_sideLoop R 0 θ₀)
      have h' := h.hasFDerivAt.comp (0 : ℂ) ((Complex.imCLM.hasFDerivAt).const_add θ₀)
      refine h'.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp
    have hd := (Complex.reCLM.hasFDerivAt (x := (0 : ℂ))).prodMk h2
    refine hd.congr_fderiv (ContinuousLinearMap.ext fun v => Prod.ext ?_ ?_) <;> simp [sideVel]
  obtain ⟨hY, hc⟩ := sideLoop_mem hR hε hcr (δ := 0) (θ := θ₀) (by simpa using hε0.le)
  have hE : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (fun Y => F.exitMap i (axes Y)) (j 0) := by
    rw [hj0]
    exact ((F.contMDiffAt_exitMap i hY hc).mdifferentiableAt (by simp)).comp _
      (axes : (ℝ × ℂ) →L[ℝ] R3).hasFDerivAt.hasMFDerivAt.mdifferentiableAt
  have hZ : F.discMap i R θ₀ = (fun Y => F.exitMap i (axes Y)) ∘ j := funext fun ζ =>
    (F.exitMap_sideLoop i R ζ.re (θ₀ + ζ.im)).symm
  have hd := hE.hasMFDerivAt.comp 0 hj.hasMFDerivAt
  refine ⟨hZ ▸ hd.mdifferentiableAt, ?_⟩
  have key : ∀ v : ℂ, L (F.discMap i R θ₀ 0) (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (F.discMap i R θ₀) 0 v) =
      F.levelVector i L (sideLoop R 0 θ₀) (v.re • ((1 : ℝ), (0 : ℂ)) + v.im • sideVel R θ₀) :=
    fun v => by
      rw [F.levelVector_eq i L hY hc]
      have key2 : ∀ q Y, q = F.exitMap i (axes (sideLoop R 0 θ₀)) → Y = sideLoop R 0 θ₀ →
          ∀ V : ℝ × ℂ, L q (show R3 from
            mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (fun Y => F.exitMap i (axes Y)) Y V) =
          L (F.exitMap i (axes (sideLoop R 0 θ₀))) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3)
            (fun Y => F.exitMap i (axes Y)) (sideLoop R 0 θ₀) V) := by
        rintro q Y rfl rfl V
        rfl
      rw [hZ, hd.mfderiv]
      exact key2 _ _ (congrArg (fun Y => F.exitMap i (axes Y)) hj0) hj0 _
  exact ⟨by simpa using key 1, by simpa using key Complex.I⟩

/-- **The turn.**  A lift on the caps beside the circle and on the band less a disc turns once
against a lift on the disc round its rim. -/
theorem winds_factor_point (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2)
    (hLi : ∀ q, Injective (L q)) (hε0 : 0 < ε)
    (hinj : ∀ δ θ δ' θ', |δ| ≤ ε → |δ'| ≤ ε → F.annulus i R (δ, θ) = F.annulus i R (δ', θ') →
      cylPoint R δ θ = cylPoint R δ' θ')
    (θ₀ : ℝ) (hρ : 0 < ρ) (hρε : ρ ≤ ε) (hρπ : ρ < π) {Q : Set M}
    (hQ : F.band i R ε \ F.discMap i R θ₀ '' ball 0 ρ ⊆ Q)
    (hQcap : ∀ δ, |δ| = ε → F.capSet i R (sideLoop R δ) ⊆ Q)
    {s r : M → ℂ × ℂ} (hs : ContinuousOn s Q)
    (hsp : ∀ q ∈ Q, IsSpinor (L q (w q)) (s q) ∧ s q ≠ 0)
    (hr : ContinuousOn r (F.discMap i R θ₀ '' closedBall 0 ρ))
    (hrp : ∀ q ∈ F.discMap i R θ₀ '' closedBall 0 ρ, IsSpinor (L q (w q)) (r q) ∧ r q ≠ 0) :
    ∃ c : ℤ, (c = 1 ∨ c = -1) ∧ Winds (fun θ => spinorFactor (r (F.discMap i R θ₀ (ρ * rim θ)))
        (s (F.discMap i R θ₀ (ρ * rim θ)))) c ∧
      0 < (c : ℝ) * triple (L (F.exitMap i (axes (sideLoop R 0 θ₀)))
          (w (F.exitMap i (axes (sideLoop R 0 θ₀)))))
        (F.levelVector i L (sideLoop R 0 θ₀) (1, 0))
        (F.levelVector i L (sideLoop R 0 θ₀) (sideVel R θ₀)) := by
  set Z := F.discMap i R θ₀ with hZ
  obtain ⟨o, ho, hoY⟩ := F.exists_orientation i L hLc hLi
    (C := Icc (-(R / 2)) (R / 2) ×ˢ closedBall (0 : ℂ) R)
    ((convex_Icc _ _).prod (convex_closedBall _ _)).isPreconnected
    fun Y hY => (mem_target_of_small hR (abs_le.2 hY.1) (mem_closedBall_zero_iff.1 hY.2)).2.1
  have hdet : ∀ Y : ℝ × ℂ, |Y.1| ≤ ε → ‖Y.2‖ ≤ R →
      0 < (o : ℝ) * LinearMap.det (F.reading i L Y).toLinearMap := fun Y a b =>
    hoY Y ⟨abs_le.1 (a.trans hε), mem_closedBall_zero_iff.2 b⟩
  set Dom : Set ℂ := {ζ | |ζ.re| ≤ ε}
  set Y : ℂ → ℝ × ℂ := fun ζ => sideLoop R ζ.re (θ₀ + ζ.im)
  set U : ℂ → ℝ × ℂ := fun ζ => sideVel R (θ₀ + ζ.im)
  have hYc : Continuous Y := (continuous_sideLoop R).comp (f := fun ζ : ℂ => (ζ.re, θ₀ + ζ.im))
    (by fun_prop)
  have hUc : Continuous U := (continuous_sideVel R).comp (by fun_prop)
  have hYm : ∀ ζ ∈ Dom, axes (Y ζ) ∈ (F.e i).target ∧ F.point i (Y ζ) ∈ F.crossing :=
    fun ζ hζ => sideLoop_mem hR hε hcr hζ
  set V : ℂ → ℝ × ℂ := fun ζ => F.levelVector i L (Y ζ) (U ζ) with hV
  have hVc : ContinuousOn V Dom := F.continuousOn_levelVector i L hLc hYc.continuousOn
    hUc.continuousOn hYm
  have hYZ : ∀ ζ, F.exitMap i (axes (Y ζ)) = Z ζ := fun ζ => F.exitMap_sideLoop i R _ _
  have hcross : ∀ θ δ, (0 : ℝ) < 1 * (conj (sideLoop R δ θ).2 * (sideVel R θ).2).im := fun θ δ => by
    have e : conj (sideLoop R δ θ).2 * (sideVel R θ).2 = ((R * R : ℝ) : ℂ) * Complex.I := by
      have h : conj (Complex.exp (θ * Complex.I)) * Complex.exp (θ * Complex.I) = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
        simp
      simp only [sideLoop, sideVel, map_mul, Complex.conj_ofReal]
      push_cast
      linear_combination (R : ℂ) * R * Complex.I * h
    rw [e]
    simpa using mul_self_pos.2 hR.1.ne'
  have hVne : ∀ ζ ∈ Dom, ∀ a : ℝ, V ζ ≠ a • L (Z ζ) (w (Z ζ)) := fun ζ hζ a => by
    have hU0 : ∀ b : ℝ, U ζ ≠ b • saddleField (Y ζ) := fun b => ne_smul_saddleField (fun e => by
      have := hcross (θ₀ + ζ.im) ζ.re
      simp only [Y, U] at e
      rw [e] at this
      simp at this) b
    have h := F.levelVector_ne_smul F i L rfl rfl hLi (hYm ζ hζ).1 (hYm ζ hζ).2 hU0
      (a := 1) (b := 0) (r := a) zero_le_one le_rfl (add_zero 1)
    rw [hYZ] at h
    simpa using h
  have hLw0 : ∀ ζ ∈ Dom, L (Z ζ) (w (Z ζ)) ≠ 0 := fun ζ hζ e =>
    F.ne_zero_of_level (F.exit_mem_level (hcr _ _ hζ) : Z ζ ∈ F.level)
      (hLi _ (e.trans (map_zero _).symm))
  have hZc : ContinuousOn Z Dom := fun ζ hζ => by
    have h := (F.continuousAt_exit (hcr ζ.re (θ₀ + ζ.im) hζ)).comp (f := F.cyl i R)
      (x := (ζ.re, θ₀ + ζ.im)) (continuousAt_cyl hR (le_trans hζ (by linarith [hR.1])))
    exact (h.comp (f := fun ζ : ℂ => (ζ.re, θ₀ + ζ.im)) (by fun_prop)).continuousWithinAt
  -- the strip less the disc
  set Rect : Set ℂ := (Icc (-ε) ε ×ℂ Icc (-π) π) \ ball 0 ρ
  have hRD : Rect ⊆ Dom := fun ζ hζ => abs_le.2 hζ.1.1
  have hRQ : ∀ ζ ∈ Rect, Z ζ ∈ Q := fun ζ hζ =>
    hQ ⟨⟨(ζ.re, θ₀ + ζ.im), ⟨hζ.1.1, mem_univ _⟩, rfl⟩, by
    rintro ⟨ζ', hζ', e⟩
    have hn := mem_ball_zero_iff.1 hζ'
    have h1 := (Complex.abs_re_le_norm ζ').trans hn.le
    have h2 := (Complex.abs_im_le_norm ζ').trans_lt hn
    obtain ⟨e1, n, e2⟩ := cylPoint_eq_iff hR.1.ne'
      (hinj _ _ _ _ (h1.trans hρε) (abs_le.2 hζ.1.1) e)
    have hi : |ζ.im| ≤ π := abs_le.2 hζ.1.2
    have hlt : |(n : ℝ)| * (2 * π) < 1 * (2 * π) := by
      have e3 : (n : ℝ) * (2 * π) = ζ.im - ζ'.im := by linarith
      calc |(n : ℝ)| * (2 * π) = |ζ.im - ζ'.im| := by
            rw [← e3, abs_mul, abs_of_pos Real.two_pi_pos]
        _ ≤ |ζ.im| + |ζ'.im| := abs_sub _ _
        _ < 1 * (2 * π) := by linarith
    have hn0 : n = 0 := Int.abs_lt_one_iff.1
      (by exact_mod_cast lt_of_mul_lt_mul_right hlt Real.two_pi_pos.le)
    have : ζ = ζ' := Complex.ext e1.symm (by rw [hn0] at e2; simp at e2; linarith)
    exact hζ.2 (this ▸ hζ')⟩
  set G : ℂ → ℂ := fun ζ => normal (s (Z ζ)) (V ζ)
  have hGc : ContinuousOn G Rect := Continuous.comp_continuousOn
    (g := fun p : (ℂ × ℂ) × (ℝ × ℂ) => normal p.1 p.2) (f := fun ζ => (s (Z ζ), V ζ))
    continuous_normal ((hs.comp (hZc.mono hRD) hRQ).prodMk (hVc.mono hRD))
  have hG0 : ∀ ζ ∈ Rect, G ζ ≠ 0 := fun ζ hζ => normal_ne_zero (hLw0 ζ (hRD hζ))
    (hsp _ (hRQ ζ hζ)).1 (hsp _ (hRQ ζ hζ)).2 (hVne ζ (hRD hζ))
  have hper : ∀ ζ, G (ζ + 2 * π * Complex.I) = G ζ := fun ζ => by
    have e1 : Z (ζ + 2 * π * Complex.I) = Z ζ := by
      simp only [hZ, discMap]
      simpa [add_assoc] using F.annulus_add_int i (R := R) ζ.re (θ₀ + ζ.im) 1
    have e2 : V (ζ + 2 * π * Complex.I) = V ζ := by
      simp [hV, Y, U, sideLoop, sideVel, add_mul, Complex.exp_add]
    simp only [G, e1, e2]
  have hρrect : ∀ θ, (ρ : ℂ) * rim θ ∈ Rect ∧ (ρ : ℂ) * rim θ ∈ closedBall (0 : ℂ) ρ := fun θ => by
    have hn : ‖(ρ : ℂ) * rim θ‖ = ρ := by
      rw [norm_mul, norm_rim, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    exact ⟨⟨⟨abs_le.1 ((Complex.abs_re_le_norm _).trans (hn.le.trans hρε)),
      abs_le.1 ((Complex.abs_im_le_norm _).trans (hn.le.trans hρπ.le))⟩, by
        exact fun hb => (mem_ball_zero_iff.1 hb).ne hn⟩, mem_closedBall_zero_iff.2 hn.le⟩
  -- the edges
  have hedge : ∀ (δ : ℝ) (σ : ℤ), (σ = 1 ∨ σ = -1) → |δ| = ε → 0 < (σ : ℝ) * δ →
      Winds (fun θ : ℝ => G (δ + θ * Complex.I)) (-(σ * o)) := fun δ σ hσ hδ hs' => by
    have hk : Winds (fun θ => (sideLoop R δ θ).2) 1 := by
      have hc : Winds (fun _ : ℝ => (R : ℂ)) 0 :=
        ⟨fun _ => Complex.log R, continuous_const,
          fun _ => Complex.exp_log (Complex.ofReal_ne_zero.2 hR.1.ne'), by simp⟩
      simpa [sideLoop, rim] using hc.mul winds_rim
    have hcap := winds_cap hR hε hcr L hLc hLi ho hσ hdet
      (z := sideLoop R δ) (U := sideVel R)
      ((continuous_sideLoop R).comp (continuous_const.prodMk continuous_id)) (continuous_sideVel R)
      (fun θ => congrArg Prod.fst (periodic_sideLoop R δ θ))
      (fun θ => congrArg Prod.snd (periodic_sideLoop R δ θ))
      (fun θ => hs') (fun θ => hδ.le)
      (fun θ => by simp [sideLoop, abs_of_pos hR.1, Complex.norm_exp_ofReal_mul_I])
      one_ne_zero (fun θ => hcross θ δ) hk (hs.mono (hQcap δ hδ))
      fun q hq => hsp q (hQcap δ hδ hq)
    rw [mul_one] at hcap
    have hper' : Periodic (fun θ : ℝ => G (δ + θ * Complex.I)) (2 * π) := fun θ => by
      show G _ = G _
      rw [← hper ((δ : ℂ) + θ * Complex.I)]
      congr 1
      push_cast
      ring
    have hmem : ∀ θ : ℝ, Z (δ + θ * Complex.I) ∈ F.capSet i R (sideLoop R δ) := fun θ => by
      obtain ⟨hm, hc⟩ := sideLoop_mem hR hε hcr (θ := θ₀ + θ) hδ.le
      refine Or.inr ⟨(1, θ₀ + θ), ⟨right_mem_Icc.2 zero_le_one, mem_univ _⟩, ?_⟩
      simp only [hZ, discMap, one_mul]
      simp only [annulus, exit, point, cyl, cylPoint_eq, sideLoop]
      simp
    have hcont : Continuous fun θ : ℝ => G (δ + θ * Complex.I) := by
      have hD : ∀ θ : ℝ, ((δ : ℂ) + θ * Complex.I) ∈ Dom := fun θ => by simp [Dom, hδ]
      exact Continuous.comp (g := fun p : (ℂ × ℂ) × (ℝ × ℂ) => normal p.1 p.2)
        (f := fun θ : ℝ => (s (Z (δ + θ * Complex.I)), V (δ + θ * Complex.I))) continuous_normal
        (((hs.mono (hQcap δ hδ)).comp_continuous (hZc.comp_continuous (by fun_prop) hD) hmem).prodMk
          (hVc.comp_continuous (by fun_prop) hD))
    have hne : ∀ θ : ℝ, G (δ + θ * Complex.I) ≠ 0 := fun θ =>
      normal_ne_zero (hLw0 _ (by simp [Dom, hδ])) (hsp _ (hQcap δ hδ (hmem θ))).1
        (hsp _ (hQcap δ hδ (hmem θ))).2 (hVne _ (by simp [Dom, hδ]))
    refine winds_shift hcont hne hper' (-θ₀) ?_
    refine (congrArg (Winds · _) (funext fun θ => ?_)).mp hcap
    simp only [G, hV, ← hYZ, Y, U]
    simp
  -- the rim
  have hZρ : MapsTo Z (closedBall 0 ρ) (Z '' closedBall 0 ρ) := mapsTo_image _ _
  have hBD : closedBall (0 : ℂ) ρ ⊆ Dom := fun ζ hζ =>
    (Complex.abs_re_le_norm ζ).trans ((mem_closedBall_zero_iff.1 hζ).trans hρε)
  have hr0 : Winds (fun θ => normal (r (Z (ρ * rim θ))) (V (ρ * rim θ))) 0 :=
    winds_zero_of_convex (μ := fun ζ => normal (r (Z ζ)) (V ζ)) (convex_closedBall 0 ρ)
      (Continuous.comp_continuousOn (g := fun p : (ℂ × ℂ) × (ℝ × ℂ) => normal p.1 p.2)
        (f := fun ζ => (r (Z ζ), V ζ)) continuous_normal
        ((hr.comp (hZc.mono hBD) hZρ).prodMk (hVc.mono hBD)))
      (fun ζ hζ => normal_ne_zero (hLw0 ζ (hBD hζ)) (hrp _ (hZρ hζ)).1 (hrp _ (hZρ hζ)).2
        (hVne ζ (hBD hζ))) (continuous_const.mul continuous_rim) (fun θ => (hρrect θ).2)
      fun θ => by simp only [periodic_rim θ]
  set ν : ℝ → ℂ := fun θ => spinorFactor (r (Z (ρ * rim θ))) (s (Z (ρ * rim θ)))
  have hfac : ∀ θ, s (Z (ρ * rim θ)) =
      (ν θ * (r (Z (ρ * rim θ))).1, ν θ * (r (Z (ρ * rim θ))).2) := fun θ =>
    eq_spinorFactor (hLw0 _ (hRD (hρrect θ).1)) (hrp _ (hZρ (hρrect θ).2)).1
      (hrp _ (hZρ (hρrect θ).2)).2 (hsp _ (hRQ _ (hρrect θ).1)).1
  have hZcirc : Continuous fun θ => Z (ρ * rim θ) := hZc.comp_continuous
    (continuous_const.mul continuous_rim) fun θ => hRD (hρrect θ).1
  have hνc : Continuous ν := by
    have h1 := hs.comp_continuous hZcirc fun θ => hRQ _ (hρrect θ).1
    have h2 := hr.comp_continuous hZcirc fun θ => hZρ (hρrect θ).2
    exact continuousOn_univ.1 (continuousOn_spinorFactor h2.continuousOn h1.continuousOn
      fun θ _ => (hrp _ (hZρ (hρrect θ).2)).2)
  obtain ⟨c, hc⟩ := exists_winds hνc (fun θ e => (hsp _ (hRQ _ (hρrect θ).1)).2
      (by rw [hfac θ, e]; simp)) fun θ => by simp only [ν, periodic_rim θ]
  have hn : Winds (fun θ => G (ρ * rim θ)) (c + c + 0) := by
    refine (congrArg (Winds · _) (funext fun θ => ?_)).mp ((hc.mul hc).mul hr0)
    simp only [G]
    rw [hfac θ, normal_mul, sq]
  have h₁ := hedge ε 1 (Or.inl rfl) (abs_of_pos hε0) (by simpa using hε0)
  have h₂ := hedge (-ε) (-1) (Or.inr rfl) (by rw [abs_neg, abs_of_pos hε0]) (by simpa using hε0)
  rw [Complex.ofReal_neg] at h₂
  have hdiff := edges_sub_eq hρ hρε hρπ hGc hG0 hper h₁ h₂ hn
  obtain rfl : c = -o := by omega
  refine ⟨-o, by rcases ho with rfl | rfl <;> simp, hc, ?_⟩
  obtain ⟨hY0, hc0⟩ := sideLoop_mem hR hε hcr (δ := 0) (θ := θ₀) (by simpa using hε0.le)
  obtain ⟨d, hd, htr⟩ := F.exists_triple_levelVector i L hLc hLi hY0 hc0
    (hdet _ (by simpa [sideLoop] using hε0.le)
      (by simp [sideLoop, abs_of_pos hR.1, Complex.norm_exp_ofReal_mul_I]))
  rw [htr (1, 0) (sideVel R θ₀)]
  have e : triple (saddleField (sideLoop R 0 θ₀)) (1, 0) (sideVel R θ₀) = -(R * R) := by
    have h := hcross θ₀ 0
    have e1 : conj (sideVel R θ₀).2 * (saddleField (sideLoop R 0 θ₀)).2 =
        conj (conj (sideLoop R 0 θ₀).2 * (sideVel R θ₀).2) := by
      rw [map_mul, Complex.conj_conj, saddleField, mul_comm]
    have e2 : conj (sideLoop R 0 θ₀).2 * (sideVel R θ₀).2 = ((R * R : ℝ) : ℂ) * Complex.I := by
      have h : conj (Complex.exp (θ₀ * Complex.I)) * Complex.exp (θ₀ * Complex.I) = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
        simp
      simp only [sideLoop, sideVel, map_mul, Complex.conj_ofReal]
      push_cast
      linear_combination (R : ℂ) * R * Complex.I * h
    simp only [triple]
    rw [e1, e2]
    simp [saddleField, sideLoop, sideVel]
  rw [e]
  push_cast
  have := mul_pos hd (mul_self_pos.2 hR.1.ne')
  linarith

end FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.LowerFlow
