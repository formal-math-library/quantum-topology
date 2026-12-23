/-
The coordinates of the planes along solutions over a half disc.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.HolomorphicPlanes
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.NeckCoordinates
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PlaneFlow
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PushedEdge

/-!
# The planes over a half disc

The coordinates of the planes are holomorphic along a solution of Floer's equation with a term,
where the structures are those of a product and the term does not see them.  So over a half disc
about a point of the edges they are bounded by their values on the arc.  If the term is that of a
flow which turns the planes, this holds up to a factor that depends on the time of the push.

## Main results

* `SeidelSmith.IsTermSolution.differentiableAt_plane`: holomorphic coordinates.
* `SeidelSmith.IsTermSolution.norm_plane_le`: the bound without turns.
* `SeidelSmith.exists_norm_plane_le_of_push`: the bound for flows that turn the planes.
-/

open Set HeegaardFloer SymplecticKhovanov Function FloerAnalysis Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

/-- A solution without a term. -/
theorem _root_.FloerAnalysis.IsStripSolution.isTermSolution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    {T₀ T₁ : Set X} {J : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    {D : Set (ℝ × ℝ)} {v : ℝ × ℝ → X} (h : IsStripSolution T₀ T₁ J D v) :
    IsTermSolution T₀ T₁ J (fun _ => 0) (fun _ => 0) D v where
  isOpen := h.isOpen
  contMDiffOn := h.contMDiffOn
  contDiffOn_term := contDiffOn_const
  equation z hz := by simpa using h.equation z hz
  edge_zero := h.edge_zero
  edge_one := h.edge_one

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

section Plane

variable {d N : ℕ} {P : Type*} [TopologicalSpace P] [ChartedSpace (Fin d → ℂ) P]
  {T₀ T₁ : Set (P × (Fin N → ℂ))}
  {J : ℝ × ℝ → ∀ p : P × (Fin N → ℂ), TangentSpace 𝓘(ℝ, Fin (d + N) → ℂ) p →L[ℝ]
    TangentSpace 𝓘(ℝ, Fin (d + N) → ℂ) p}
  {Y : ∀ p : P × (Fin N → ℂ), TangentSpace 𝓘(ℝ, Fin (d + N) → ℂ) p} {κ : ℝ × ℝ → ℝ}
  {D : Set (ℝ × ℝ)} {w : ℝ × ℝ → P × (Fin N → ℂ)} {k : Fin N}

/-- The coordinates of the planes are smooth along a solution. -/
theorem IsTermSolution.contDiffOn_plane (h : IsTermSolution T₀ T₁ J Y κ D w) {A : Set ℂ}
    (hA : ∀ z ∈ A, Complex.equivRealProdCLM z ∈ D ∩ Icc (0 : ℝ) 1 ×ˢ univ) :
    ContDiffOn ℝ ∞ (fun z => (w (Complex.equivRealProdCLM z)).2 k) A :=
  (((contMDiff_plane k).comp_contMDiffOn h.contMDiffOn).contDiffOn).comp
    Complex.equivRealProdCLM.contDiff.contDiffOn hA

/-- **The coordinates of the planes are holomorphic** along a solution at the points where the
structure covers multiplication by `i` and the term does not see them. -/
theorem IsTermSolution.differentiableAt_plane (h : IsTermSolution T₀ T₁ J Y κ D w) {z : ℂ}
    {q : ℝ × ℝ} (hzq : Complex.equivRealProdCLM z = q) (hq : q ∈ D ∩ Ioo (0 : ℝ) 1 ×ˢ univ)
    (hJ : ∀ u : Fin (d + N) → ℂ, ((joinEquiv d N).symm (J q (w q) u)).2 k =
      Complex.I * ((joinEquiv d N).symm u).2 k)
    (hY : fderiv ℝ κ q = 0 ∨ ((joinEquiv d N).symm (Y (w q))).2 k = 0) :
    DifferentiableAt ℂ (fun z => (w (Complex.equivRealProdCLM z)).2 k) z := by
  subst hzq
  set q := Complex.equivRealProdCLM z with hq_def
  have hq' : D ∩ Icc (0 : ℝ) 1 ×ˢ univ ∈ 𝓝 q :=
    inter_mem (h.isOpen.mem_nhds hq.1) (Icc_prod_univ_mem_nhds hq.2)
  have hw : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin (d + N) → ℂ) w q :=
    (h.contMDiffOn.contMDiffAt hq').mdifferentiableAt (by simp)
  have he : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) Complex.equivRealProdCLM z :=
    Complex.equivRealProdCLM.differentiableAt.mdifferentiableAt
  let D' : ℝ × ℝ →L[ℝ] (Fin (d + N) → ℂ) := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin (d + N) → ℂ) w q
  have h1 (ξ : ℂ) : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (d + N) → ℂ)
      (fun z => w (Complex.equivRealProdCLM z)) z ξ = D' (Complex.equivRealProdCLM ξ) := by
    have h2 := mfderiv_comp z hw he
    rw [mfderiv_eq_fderiv, Complex.equivRealProdCLM.fderiv] at h2
    exact DFunLike.congr_fun h2 ξ
  refine differentiableAt_plane_of_mfderiv (hw.comp z he) ?_
  have h3 : ((joinEquiv d N).symm (D' (1, 0))).2 k +
      Complex.I * ((joinEquiv d N).symm (D' (0, 1))).2 k = 0 := by
    let Y' : Fin (d + N) → ℂ := Y (w q)
    let J' : (Fin (d + N) → ℂ) →L[ℝ] (Fin (d + N) → ℂ) := J q (w q)
    have h4 : (D' (1, 0) - fderiv ℝ κ q (1, 0) • Y') +
      J' (D' (0, 1) - fderiv ℝ κ q (0, 1) • Y') = 0 := h.equation q hq
    have h5 (ξ : ℝ × ℝ) : ((joinEquiv d N).symm (D' ξ - fderiv ℝ κ q ξ • Y')).2 k =
        ((joinEquiv d N).symm (D' ξ)).2 k := by
      have h6 : ((joinEquiv d N).symm (fderiv ℝ κ q ξ • Y')).2 k = 0 := by
        rcases hY with hY | hY
        · simp [hY]
        · rw [map_smul]
          exact smul_eq_zero_of_right (M := ℝ) (fderiv ℝ κ q ξ) hY
      rw [map_sub]
      exact (congrArg (_ - ·) h6).trans (sub_zero _)
    have h7 := congrArg (fun u => ((joinEquiv d N).symm u).2 k) h4
    simp only [map_add, map_zero] at h7
    have h8 := hJ (D' (0, 1) - fderiv ℝ κ q (0, 1) • Y')
    rw [h5] at h8
    rw [← h5 (1, 0), ← h8]
    exact h7
  have h4 := eq_neg_of_add_eq_zero_left h3
  refine (congrArg (fun u => ((joinEquiv d N).symm u).2 k) (h1 Complex.I)).trans (Eq.trans ?_
    (congrArg (fun u => Complex.I * ((joinEquiv d N).symm u).2 k) (h1 1)).symm)
  simp only [Complex.equivRealProdCLM_apply, Complex.I_re, Complex.I_im, Complex.one_re,
    Complex.one_im, h4, mul_neg, ← mul_assoc, Complex.I_mul_I]
  simp

/-- **The planes over a half disc** are bounded by their values on the arc, if their coordinates are
holomorphic where they are large. -/
theorem IsTermSolution.norm_plane_le (h : IsTermSolution T₀ T₁ J Y κ D w) {ρ R : ℝ} {e : ℂ}
    (hρ : ρ < 1) (hR : 0 ≤ R)
    (hD : ∀ z : ℂ, 0 ≤ z.re → ‖z‖ ≤ ρ → Complex.equivRealProdCLM z ∈ D)
    (hJ : ∀ q ∈ D ∩ Ioo (0 : ℝ) 1 ×ˢ univ, R < ‖(w q).2 k‖ → ∀ u : Fin (d + N) → ℂ,
      ((joinEquiv d N).symm (J q (w q) u)).2 k = Complex.I * ((joinEquiv d N).symm u).2 k)
    (hY : ∀ p : P × (Fin N → ℂ), R < ‖p.2 k‖ → ((joinEquiv d N).symm (Y p)).2 k = 0) (he : e ≠ 0)
    (hT₀ : ∀ p ∈ T₀, R < ‖p.2 k‖ → (e * p.2 k ^ 2).im = 0)
    (harc : ∀ z : ℂ, 0 ≤ z.re → ‖z‖ = ρ → ‖(w (Complex.equivRealProdCLM z)).2 k‖ ≤ R) {z : ℂ}
    (hz : 0 ≤ z.re) (hzρ : ‖z‖ ≤ ρ) : ‖(w (Complex.equivRealProdCLM z)).2 k‖ ≤ R := by
  obtain ⟨c, hc⟩ := exists_norm_le_of_neckPush
  have h1 := hc (a := 1) (r := 1) (ρ := ρ) (σ := 0) (R := R) (l := fun _ => 0) (e := e)
    (ζ := fun z => (w (Complex.equivRealProdCLM z)).2 k) one_pos one_pos le_rfl hR contDiff_const
    (fun _ => ⟨le_rfl, zero_le_one⟩) he (h.contDiffOn_plane fun z hz => ⟨hD z hz.1 hz.2,
      ⟨hz.1, ((Complex.re_le_norm z).trans hz.2).trans hρ.le⟩, mem_univ _⟩)
    (fun z hz hzρ hR => ?_) (fun z hz hzρ hR => ?_) harc z hz hzρ
  · simpa using h1
  · have h2 : Complex.equivRealProdCLM z ∈ D ∩ Ioo (0 : ℝ) 1 ×ˢ univ :=
      ⟨hD z hz.le hzρ.le, ⟨hz, ((Complex.re_le_norm z).trans_lt hzρ).trans hρ⟩, mem_univ _⟩
    simpa using h.differentiableAt_plane rfl h2 (hJ _ h2 hR) (.inr (hY _ hR))
  · have h2 : Complex.equivRealProdCLM z = (0, z.im) := Prod.ext hz rfl
    refine hT₀ _ ?_ hR
    rw [h2]
    exact h.edge_zero _ (h2 ▸ hD z hz.ge hzρ.le)

end Plane

variable {d N : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {M : Type*}
  [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M]

/-- **The planes over a half disc with a push** that turns them are bounded by their values on the
arc, up to a factor.  The solution `v` may have a pole `p` where nothing is pushed, but the
coordinate `ζ` of the plane is smooth there. -/
theorem exists_norm_plane_le_of_push : ∃ c : ℝ,
    ∀ {κ : M × (Fin N → ℂ) → PlaneSpace E N} {C : Set M} {S : Set ℂ} {R₀ : ℝ} {l : ℝ → ℝ}
      {F : ℝ → M × (Fin N → ℂ) → M × (Fin N → ℂ)} (_ : IsPlaneFlow (d := d) κ C S R₀ l F)
      {Y : M × (Fin N → ℂ) → Fin (d + N) → ℂ} (_ : ∀ t p,
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin (d + N) → ℂ) (fun t => F t p) t (1 : ℝ) = Y (F t p))
      {K : EndomorphismPath 𝓘(ℝ, Fin (d + N) → ℂ) (M × (Fin N → ℂ))} {a r ρ σ R : ℝ} {e : ℂ},
    CoversPlanes {ζ | R < ‖ζ‖} K → 0 < a → 0 < r → 0 ≤ σ → R₀ ≤ R → 0 ≤ R → ρ < 1 →
    ContDiff ℝ ∞ l → (∀ x, l x ∈ Icc 0 1) → e ≠ 0 →
    ∀ {V V' : Set (M × (Fin N → ℂ))} {D : Set (ℝ × ℝ)} {v : ℝ × ℝ → M × (Fin N → ℂ)},
      IsTermSolution V V' (fun z => carriedFamily F (fun _ => pushTime σ a r z) (fun _ => K) 0
        (pushAngle a r z)) Y (pushTime σ a r) D v →
    ∀ {k : Fin N} {p : ℂ} {ζ : ℂ → ℂ}, ContDiffOn ℝ ∞ ζ {z | 0 ≤ z.re ∧ ‖z‖ ≤ ρ} →
      (∀ z : ℂ, 0 ≤ z.re → ‖z‖ ≤ ρ → z ≠ p →
        Complex.equivRealProdCLM z ∈ D ∧ (v (Complex.equivRealProdCLM z)).2 k = ζ z) →
      (∀ᶠ z in 𝓝 p, neckPush a r z = 0) →
      (∀ z : ℂ, z.re = 0 → ‖z‖ < ρ → R < ‖ζ z‖ → (e * ζ z ^ 2).im = 0) →
      (∀ z : ℂ, 0 ≤ z.re → ‖z‖ = ρ → ‖ζ z‖ ≤ R) →
      ∀ z : ℂ, 0 ≤ z.re → ‖z‖ ≤ ρ → ‖ζ z‖ ≤ R * Real.exp (c * (σ * ρ / r)) := by
  obtain ⟨c, hc⟩ := exists_norm_le_of_neckPush
  refine ⟨c, ?_⟩
  intro κ C S R₀ l F hF Y hY K a r ρ σ R e hK ha hr hσ hR₀ hR hρ hl hl' he V V' D v h k p ζ hζ hv hp
    hedge harc
  refine hc ha hr hσ hR hl hl' he hζ ?_ hedge harc
  let g (z : ℂ) : ℂ := Complex.exp ((σ * neckPush a r z ^ 2 * l ‖ζ z‖ : ℝ) * Complex.I) * ζ z
  have hpos : ∀ z : ℂ, 0 < z.re → ‖z‖ < ρ → {z | 0 ≤ z.re ∧ ‖z‖ ≤ ρ} ∈ 𝓝 z := fun z hz hzρ => by
    filter_upwards [Complex.continuous_re.continuousAt.eventually_const_lt hz,
      continuous_norm.continuousAt.eventually_lt_const hzρ] with z' h1 h2 using ⟨h1.le, h2.le⟩
  have hnhds : ∀ z : ℂ, 0 < z.re → ‖z‖ < ρ → R < ‖ζ z‖ →
      ∀ᶠ z' in 𝓝 z, 0 < z'.re ∧ ‖z'‖ < ρ ∧ R < ‖ζ z'‖ := fun z hz hzρ hzR =>
    (Complex.continuous_re.continuousAt.eventually_const_lt hz).and
      ((continuous_norm.continuousAt.eventually_lt_const hzρ).and
        ((hζ.continuousOn.continuousAt (hpos z hz hzρ)).norm.eventually_const_lt hzR))
  -- the flow carries the solution back to one without a term
  have h1 : IsStripSolution univ univ (fun z => K (pushAngle a r z)) D
      fun z => F (-pushTime σ a r z) (v z) :=
    h.isStripSolution_flow hF.contMDiff hF.apply_neg hY (fun _ _ => hF.carriedFamily_apply)
      (fun _ _ => mem_univ _) fun _ _ => mem_univ _
  have h2 : ∀ z : ℂ, 0 ≤ z.re → ‖z‖ ≤ ρ → R < ‖ζ z‖ → z ≠ p →
      (F (-pushTime σ a r (Complex.equivRealProdCLM z)) (v (Complex.equivRealProdCLM z))).2 k =
        g z := fun z hz hzρ hzR hzp => by
    have h3 := (hv z hz hzρ hzp).2
    have h4 : (Complex.equivRealProdCLM z).1 + (Complex.equivRealProdCLM z).2 * Complex.I = z :=
      Complex.re_add_im z
    rw [hF.snd_eq_exp _ _ k (h3.symm ▸ hR₀.trans hzR.le), h3, pushTime, h4]
    simp [g]
  have h3 : ∀ z : ℂ, 0 < z.re → ‖z‖ < ρ → R < ‖ζ z‖ → z ≠ p → DifferentiableAt ℂ g z :=
    fun z hz hzρ hzR hzp => by
      have h4 : R < ‖(F (-pushTime σ a r (Complex.equivRealProdCLM z))
          (v (Complex.equivRealProdCLM z))).2 k‖ := by
        rwa [h2 z hz.le hzρ.le hzR hzp, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      have h5 := h1.isTermSolution.differentiableAt_plane (k := k) (z := z) rfl
        ⟨(hv z hz.le hzρ.le hzp).1, ⟨hz, ((Complex.re_le_norm z).trans_lt hzρ).trans hρ⟩,
          mem_univ _⟩ (hK _ (pushAngle_mem hz.le) _ k h4) (.inl (fderiv_const_apply _))
      refine h5.congr_of_eventuallyEq ?_
      filter_upwards [hnhds z hz hzρ hzR, isOpen_compl_singleton.mem_nhds hzp] with z' h6 h7
      exact (h2 z' h6.1.le h6.2.1.le h6.2.2 h7).symm
  intro z hz hzρ hzR
  by_cases hzp : z = p
  · subst hzp
    have h4 : {z' | (0 < z'.re ∧ ‖z'‖ < ρ ∧ R < ‖ζ z'‖) ∧ neckPush a r z' = 0} ∈ 𝓝 z :=
      (hnhds z hz hzρ hzR).and hp
    have h5 : EqOn ζ g {z' | (0 < z'.re ∧ ‖z'‖ < ρ ∧ R < ‖ζ z'‖) ∧ neckPush a r z' = 0} :=
      fun z' h => by simp [g, h.2]
    have h6 : ContinuousAt g z := (hζ.continuousOn.continuousAt (hpos z hz hzρ)).congr
      (eventuallyEq_of_mem h4 h5)
    exact ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff h4).1 ⟨fun z' h7 =>
      (h3 z' h7.1.1.1 h7.1.1.2.1 h7.1.1.2.2 h7.2).differentiableWithinAt, h6⟩).differentiableAt h4
  · exact h3 z hz hzρ hzR hzp

end SeidelSmith
