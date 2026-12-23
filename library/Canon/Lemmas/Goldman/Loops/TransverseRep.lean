/-
Closed curves in a given class that cross finitely many given closed curves transversally.
-/
import Canon.Lemmas.Goldman.Loops.ClassPairing
import Canon.Lemmas.Manifold.InteriorChart
import Canon.Lemmas.Skein.Homotopy.Dense
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Transversal representatives

On a surface without boundary a free class has an immersed representative that crosses finitely
many given closed curves transversally.  Start with an immersed representative.  In a window of
parameters that a chart onto the plane covers, translate it by `χ s • w`, where `χ` is the window
function.  The translations that give a non-transversal meeting in the window are critical values
of `(s, t) ↦ (φ (f t) - φ (γ s)) / χ s`, so almost every small `w` is good, and a small one keeps
what was achieved in the earlier windows.

* `Goldman.exists_windowPerturbation`: the perturbations of one window.
* `Goldman.exists_transverse_rep`: the transversal representative.
-/

open Set Filter Topology MeasureTheory
open scoped Manifold ContDiff Real
open Diagram (planeDet)

noncomputable section

namespace Goldman

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]

omit [IsManifold (𝓡 2) ∞ S] in
/-- **The perturbations of a window.**  Where the smooth periodic function `χ` is not zero the
curve `γ` lies in the domain of a chart onto the plane.  Then it belongs to a smooth family
`A w`, with `A 0 = γ`, such that for almost every `w` the curve `A w` crosses a given curve
transversally at the parameters where `χ` is not zero. -/
theorem exists_windowPerturbation (γ : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯)
    {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} (het : e.target = univ)
    (hes : ContMDiffOn (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ e e.source)
    (hesymm : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) ∞ e.symm)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχp : Function.Periodic χ 1)
    (hsupp : ∀ s ∈ closure {s | χ s ≠ 0}, circleCurve γ s ∈ e.source) :
    ∃ A : EuclideanSpace ℝ (Fin 2) → C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯,
      A 0 = γ ∧
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (𝓡 2) ∞
        (fun q : EuclideanSpace ℝ (Fin 2) × ℝ => circleCurve (A q.1) q.2) ∧
      ∀ f : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯, ∀ᵐ w ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
        ∀ s t : ℝ, χ s ≠ 0 → A w (Circle.exp (2 * π * s)) = f (Circle.exp (2 * π * t)) →
          LinearIndependent ℝ ![circleVelocity (A w) (Circle.exp (2 * π * s)),
            circleVelocity f (Circle.exp (2 * π * t))] := by
  classical
  set G : EuclideanSpace ℝ (Fin 2) × ℝ → S := fun q =>
    if χ q.2 = 0 then circleCurve γ q.2
    else e.symm (e (circleCurve γ q.2) + χ q.2 • q.1) with hG
  have hin : ∀ q : EuclideanSpace ℝ (Fin 2) × ℝ, circleCurve γ q.2 ∈ e.source →
      G q = e.symm (e (circleCurve γ q.2) + χ q.2 • q.1) := by
    intro q hq
    by_cases h0 : χ q.2 = 0
    · simp only [hG, if_pos h0]
      rw [h0, zero_smul, add_zero, e.left_inv hq]
    · simp only [hG, if_neg h0]
  have hGs : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (𝓡 2) ∞ G := by
    intro q
    by_cases hq : circleCurve γ q.2 ∈ e.source
    · have hev : ∀ᶠ q' : EuclideanSpace ℝ (Fin 2) × ℝ in 𝓝 q,
          G q' = e.symm (e (circleCurve γ q'.2) + χ q'.2 • q'.1) := by
        filter_upwards [((contMDiff_circleCurve γ).continuous.comp
          continuous_snd).continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hq)] with q' hq'
        exact hin q' hq'
      have h1 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
          (fun q' : EuclideanSpace ℝ (Fin 2) × ℝ => e (circleCurve γ q'.2)) q :=
        (hes.contMDiffAt (e.open_source.mem_nhds hq)).comp q
          (((contMDiff_circleCurve γ).comp contDiff_snd.contMDiff) q)
      have h2 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
          (fun q' : EuclideanSpace ℝ (Fin 2) × ℝ => χ q'.2 • q'.1) q :=
        ((hχ.comp contDiff_snd).smul contDiff_fst).contMDiff q
      exact (hesymm.contMDiffAt.comp q (h1.add h2)).congr_of_eventuallyEq hev
    · have hnc : q.2 ∉ closure {s | χ s ≠ 0} := fun h => hq (hsupp _ h)
      have hev : ∀ᶠ q' : EuclideanSpace ℝ (Fin 2) × ℝ in 𝓝 q, G q' = circleCurve γ q'.2 := by
        filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
          (isClosed_closure.isOpen_compl.mem_nhds hnc)] with q' hq'
        have h0 : χ q'.2 = 0 := by
          by_contra h0
          exact hq' (subset_closure h0)
        simp only [hG, if_pos h0]
      exact (((contMDiff_circleCurve γ).comp contDiff_snd.contMDiff) q).congr_of_eventuallyEq hev
  have hGper : ∀ w, Function.Periodic (fun s => G (w, s)) 1 := by
    intro w s
    have h1 : circleCurve γ (s + 1) = circleCurve γ s := by
      simp only [circleCurve]
      rw [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]
    simp only [hG, hχp s, h1]
  let A : EuclideanSpace ℝ (Fin 2) → C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯ := fun w =>
    closedCurveOf (fun s => G (w, s))
      (hGs.comp (contDiff_const.prodMk contDiff_id).contMDiff) (hGper w)
  have hA : ∀ w, circleCurve (A w) = fun s => G (w, s) := fun w => circleCurve_closedCurveOf _ _ _
  refine ⟨A, circleCurve_injective ?_, ?_, fun f => ?_⟩
  · rw [hA]
    funext s
    by_cases h0 : χ s = 0
    · simp only [hG, if_pos h0]
    · simp only [hG, if_neg h0, smul_zero, add_zero]
      exact e.left_inv (hsupp s (subset_closure h0))
  · simp only [hA]
    exact hGs
  -- the bad translations are critical values of `Ψ`
  set U : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | χ (p 0) ≠ 0 ∧ circleCurve f (p 1) ∈ e.source} with hU
  set Ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun p =>
    (χ (p 0))⁻¹ • (e (circleCurve f (p 1)) - e (circleCurve γ (p 0))) with hΨ
  have hproj : ∀ i : Fin 2, Continuous fun p : EuclideanSpace ℝ (Fin 2) => p i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous
  have hdiffc : ∀ (c : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯) (s : ℝ), circleCurve c s ∈ e.source →
      ContDiffAt ℝ ∞ (fun s => e (circleCurve c s)) s := fun c s hs =>
    contMDiffAt_iff_contDiffAt.1
      ((hes.contMDiffAt (e.open_source.mem_nhds hs)).comp s (contMDiff_circleCurve c s))
  have hΨd : ∀ p ∈ U, DifferentiableAt ℝ Ψ p := by
    intro p hp
    have e0 : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin 2) => p 0) p :=
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).differentiableAt
    have e1 : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin 2) => p 1) p :=
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).differentiableAt
    have h1 : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin 2) => (χ (p 0))⁻¹) p :=
      (((hχ.differentiable (by simp)) (p 0)).comp p e0).inv hp.1
    have h2 := ((hdiffc f (p 1) hp.2).differentiableAt (by simp)).comp p e1
    have h3 := ((hdiffc γ (p 0) (hsupp _ (subset_closure hp.1))).differentiableAt (by simp)).comp p
      e0
    exact h1.smul (h2.sub h3)
  set bad : Set (EuclideanSpace ℝ (Fin 2)) :=
    Ψ '' {p | p ∈ U ∧ (fderiv ℝ Ψ p).det = 0} with hbad
  have hnull : volume bad = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun p hp => (hΨd p hp.1).hasFDerivAt.hasFDerivWithinAt) fun p hp => hp.2
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with w hw s t hs heq
  have hsrc : circleCurve γ s ∈ e.source := hsupp s (subset_closure hs)
  have hval : circleCurve (A w) s = e.symm (e (circleCurve γ s) + χ s • w) :=
    (congrFun (hA w) s).trans (hin (w, s) hsrc)
  have hfsrc : circleCurve f t ∈ e.source := by
    change f (Circle.exp (2 * π * t)) ∈ e.source
    rw [← heq]
    change circleCurve (A w) s ∈ e.source
    rw [hval]
    exact e.map_target (by rw [het]; exact mem_univ _)
  have hevA : (fun σ => e (circleCurve (A w) σ)) =ᶠ[𝓝 s]
      fun σ => e (circleCurve γ σ) + χ σ • w := by
    filter_upwards [(contMDiff_circleCurve γ).continuous.continuousAt.preimage_mem_nhds
      (e.open_source.mem_nhds hsrc)] with σ hσ
    rw [congrFun (hA w) σ, hin (w, σ) hσ]
    exact e.right_inv (by rw [het]; exact mem_univ _)
  set p : EuclideanSpace ℝ (Fin 2) := !₂[s, t] with hp
  have hp0 : p 0 = s := by simp [hp]
  have hp1 : p 1 = t := by simp [hp]
  have hpU : p ∈ U := ⟨by rw [hp0]; exact hs, by rw [hp1]; exact hfsrc⟩
  have hw' : Ψ p = w := by
    have h1 : e (circleCurve (A w) s) = e (circleCurve γ s) + χ s • w := hevA.eq_of_nhds
    have h2 : e (circleCurve (A w) s) = e (circleCurve f t) := congrArg e heq
    simp only [hΨ, hp0, hp1]
    rw [← h2, h1, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hs, one_smul]
  have hdet : (fderiv ℝ Ψ p).det ≠ 0 := fun h0 => hw ⟨p, ⟨hpU, h0⟩, hw'⟩
  -- the two partial derivatives of `Ψ`
  have hγd : HasDerivAt (fun σ => e (circleCurve γ σ))
      (deriv (fun σ => e (circleCurve γ σ)) s) s :=
    ((hdiffc γ s hsrc).differentiableAt (by simp)).hasDerivAt
  have hfd : HasDerivAt (fun σ => e (circleCurve f σ))
      (deriv (fun σ => e (circleCurve f σ)) t) t :=
    ((hdiffc f t hfsrc).differentiableAt (by simp)).hasDerivAt
  have hχd : HasDerivAt χ (deriv χ s) s := ((hχ.differentiable (by simp)) s).hasDerivAt
  set u := deriv (fun σ => e (circleCurve (A w) σ)) s with hu
  set v := deriv (fun σ => e (circleCurve f σ)) t with hv
  have hu' : u = deriv (fun σ => e (circleCurve γ σ)) s + deriv χ s • w := by
    rw [hu, hevA.deriv_eq]
    exact (hγd.add (hχd.smul_const w)).deriv
  have hline : ∀ (x : EuclideanSpace ℝ (Fin 2)),
      HasDerivAt (fun σ : ℝ => p + σ • x) x 0 := fun x => by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const x).const_add p
  have hL : ∀ x, HasDerivAt (fun σ : ℝ => Ψ (p + σ • x)) (fderiv ℝ Ψ p x) 0 := fun x => by
    have h1 := ((hΨd p hpU).hasFDerivAt)
    rw [show p = p + (0 : ℝ) • x by rw [zero_smul, add_zero]] at h1
    have h2 := h1.comp_hasDerivAt 0 (hline x)
    rw [zero_smul, add_zero] at h2
    exact h2
  have d0 : fderiv ℝ Ψ p (EuclideanSpace.single 0 1) = (-(χ s)⁻¹) • u := by
    refine (hL _).unique ?_
    have e1 : (fun σ : ℝ => Ψ (p + σ • EuclideanSpace.single 0 1)) =
        fun σ => (χ (s + σ))⁻¹ • (e (circleCurve f t) - e (circleCurve γ (s + σ))) := by
      funext σ
      simp [hΨ, hp0, hp1]
    rw [e1]
    have hsh : HasDerivAt (fun σ : ℝ => s + σ) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add s
    have hs0 : s + (0 : ℝ) = s := add_zero s
    have k1 : HasDerivAt (fun σ : ℝ => χ (s + σ)) (deriv χ s) 0 := by
      have k := HasDerivAt.comp (h := fun σ : ℝ => s + σ) (0 : ℝ) (hs0.symm ▸ hχd) hsh
      rw [mul_one, add_zero] at k
      exact k
    have k2 : HasDerivAt (fun σ : ℝ => e (circleCurve γ (s + σ)))
        (deriv (fun σ => e (circleCurve γ σ)) s) 0 := by
      have k := HasDerivAt.scomp (h := fun σ : ℝ => s + σ) (0 : ℝ) (hs0.symm ▸ hγd) hsh
      rw [one_smul, add_zero] at k
      exact k
    have k3 := (k1.inv (by rw [hs0]; exact hs)).smul (k2.const_sub (e (circleCurve f t)))
    refine k3.congr_deriv ?_
    rw [hu', hs0]
    have hfe : e (circleCurve f t) - e (circleCurve γ s) = χ s • w := by
      rw [← hw']
      simp only [hΨ, hp0, hp1, smul_smul, mul_inv_cancel₀ hs, one_smul]
    simp only [Pi.inv_apply, hs0, hfe]
    match_scalars <;> field_simp
  have d1 : fderiv ℝ Ψ p (EuclideanSpace.single 1 1) = (χ s)⁻¹ • v := by
    refine (hL _).unique ?_
    have e1 : (fun σ : ℝ => Ψ (p + σ • EuclideanSpace.single 1 1)) =
        fun σ => (χ s)⁻¹ • (e (circleCurve f (t + σ)) - e (circleCurve γ s)) := by
      funext σ
      simp [hΨ, hp0, hp1]
    rw [e1]
    have ht0 : t + (0 : ℝ) = t := add_zero t
    have k := HasDerivAt.scomp (h := fun σ : ℝ => t + σ) (0 : ℝ) (ht0.symm ▸ hfd)
      ((hasDerivAt_id (0 : ℝ)).const_add t)
    rw [one_smul] at k
    have k' : HasDerivAt (fun σ : ℝ => e (circleCurve f (t + σ))) v 0 := k
    exact (k'.sub_const (e (circleCurve γ s))).const_smul (χ s)⁻¹
  have hpd : planeDet u v ≠ 0 := by
    intro h0
    have h1 := planeDet_map (fderiv ℝ Ψ p) (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
    rw [d0, d1] at h1
    have h2 : planeDet ((-(χ s)⁻¹) • u) ((χ s)⁻¹ • v) =
        (-(χ s)⁻¹) * (χ s)⁻¹ * planeDet u v := by
      simp only [planeDet, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [h2, h0, mul_zero] at h1
    refine hdet ?_
    have h3 : planeDet (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
        (EuclideanSpace.single 1 1) = 1 := by simp [planeDet]
    rw [h3, mul_one] at h1
    exact h1.symm
  -- back to the velocities
  have hxsrc' : circleCurve (A w) s ∈ e.source := by
    rw [hval]
    exact e.map_target (by rw [het]; exact mem_univ _)
  set x := circleCurve (A w) s with hxdef
  have hxsrc : x ∈ e.source := hxsrc'
  set L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e x with hLdef
  have hchain : ∀ (c : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯) (σ : ℝ), circleCurve c σ = x →
      deriv (fun σ => e (circleCurve c σ)) σ =
        L ((2 * π) • circleVelocity c (Circle.exp (2 * π * σ))) := by
    intro c σ hc
    rw [← pathVelocity_circleCurve]
    have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (e ∘ circleCurve c) σ (1 : ℝ) =
        mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e x
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (circleCurve c) σ (1 : ℝ)) :=
      mfderiv_comp_apply_of_eq (x := σ) (f := circleCurve c) (g := e)
        ((hes.contMDiffAt (e.open_source.mem_nhds hxsrc)).mdifferentiableAt (by simp))
        ((contMDiff_circleCurve c).mdifferentiableAt (by simp)) hc (1 : ℝ)
    rw [mfderiv_eq_fderiv] at h1
    exact fderiv_apply_one_eq_deriv.symm.trans h1
  rw [hu, hv, hchain (A w) s rfl, hchain f t (heq.symm), planeDet_map] at hpd
  have h4 := Diagram.linearIndependent_of_planeDet_ne_zero (mul_ne_zero_iff.1 hpd).2
  rw [LinearIndependent.pair_iff] at h4 ⊢
  intro a b hab
  refine h4 a b ?_
  rw [smul_comm a, smul_comm b, ← smul_add, hab, smul_zero]

omit [IsManifold (𝓡 2) ∞ S] in
/-- A compact set of points of a closed curve stays in an open set along small deformations. -/
theorem eventually_mem_of_isOpen {P : Type*} [TopologicalSpace P]
    {A : P → C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯}
    (hA : Continuous fun q : P × ℝ => circleCurve (A q.1) q.2) {p₀ : P} {K : Set Circle}
    (hK : IsCompact K) {V : Set S} (hV : IsOpen V) (h : ∀ z ∈ K, A p₀ z ∈ V) :
    ∀ᶠ p in 𝓝 p₀, ∀ z ∈ K, A p z ∈ V :=
  hK.eventually_forall_of_forall_eventually (P := fun p z => A p z ∈ V) fun z hz =>
    (continuous_family_apply hA).continuousAt.eventually (hV.mem_nhds (h z hz))

/-- **Transversal representatives.**  A free class of a surface without boundary has an immersed
representative that crosses each of finitely many given closed curves transversally. -/
theorem exists_transverse_rep [T2Space S] (o : Manifold.Orientation (𝓡 2) S) {k : ℕ}
    (f : Fin k → C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯) (a : FreeLoopClass S) :
    ∃ α : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯, curveClass α = a ∧ (∀ z, circleVelocity α z ≠ 0) ∧
      ∀ j, AreTransverse α (f j) := by
  classical
  obtain ⟨c, hc, hca⟩ := exists_isDiagram_curveClass o ![a]
  set γ₀ := c 0 with hγ₀
  have hint : ∀ x : S, (𝓡 2).IsInteriorPoint x := fun _ => BoundarylessManifold.isInteriorPoint
  -- a window of parameters and a chart about each point
  have hwin : ∀ z : Circle, ∃ (e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))) (s₀ δ : ℝ),
      e.target = univ ∧ ContMDiffOn (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ e e.source ∧
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) ∞ e.symm ∧
      0 < δ ∧ δ ≤ 1 / 2 ∧ Circle.exp (2 * π * s₀) = z ∧
      ∀ s ∈ Icc (s₀ - δ) (s₀ + δ), circleCurve γ₀ s ∈ e.source := by
    intro z
    obtain ⟨s₀, hs₀⟩ := Circle.exists_exp_two_pi_mul z
    obtain ⟨e, hxe, -, -, het, hes, hesymm, -⟩ :=
      Manifold.exists_openPartialHomeomorph_of_isInteriorPoint
        (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))) (hint (circleCurve γ₀ s₀))
        Filter.univ_mem
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
      ((contMDiff_circleCurve γ₀).continuous.continuousAt.preimage_mem_nhds
        (e.open_source.mem_nhds hxe))
    refine ⟨e, s₀, min (r / 2) (1 / 2), het, hes, hesymm, lt_min (by linarith) (by norm_num),
      min_le_right _ _, hs₀, fun s hs => hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hmin := min_le_left (r / 2) (1 / 2 : ℝ)
    constructor <;> linarith [hs.1, hs.2]
  choose e s₀ δ het hes hesymm hδ hδ2 hs₀ hsrc using hwin
  let N : Circle → Set Circle := fun z =>
    (fun s : ℝ => Circle.exp (2 * π * s)) '' Icc (s₀ z - δ z) (s₀ z + δ z)
  let K : Circle → Set Circle := fun z =>
    (fun s : ℝ => Circle.exp (2 * π * s)) '' Icc (s₀ z - δ z / 2) (s₀ z + δ z / 2)
  have hexp : Continuous fun s : ℝ => Circle.exp (2 * π * s) := by fun_prop
  have hKc : ∀ z, IsCompact (K z) := fun z => isCompact_Icc.image hexp
  have hNc : ∀ z, IsCompact (N z) := fun z => isCompact_Icc.image hexp
  have hKnhds : ∀ z, K z ∈ 𝓝 z := by
    intro z
    have h1 : Circle.exp '' Ioo (2 * π * (s₀ z - δ z / 2)) (2 * π * (s₀ z + δ z / 2)) ⊆ K z := by
      rintro y ⟨u, hu, rfl⟩
      refine ⟨u / (2 * π), ⟨?_, ?_⟩, ?_⟩
      · rw [le_div_iff₀ Real.two_pi_pos]; linarith [hu.1]
      · rw [div_le_iff₀ Real.two_pi_pos]; linarith [hu.2]
      · show Circle.exp (2 * π * (u / (2 * π))) = Circle.exp u
        rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']
    refine mem_of_superset ((isLocalHomeomorph_circleExp.isOpenMap _ isOpen_Ioo).mem_nhds ?_) h1
    refine ⟨2 * π * s₀ z, ⟨?_, ?_⟩, hs₀ z⟩ <;>
      nlinarith [mul_pos Real.two_pi_pos (hδ z), Real.two_pi_pos]
  obtain ⟨T₀, -, hcover⟩ := isCompact_univ.elim_nhds_subcover (fun z : Circle => K z)
    fun z _ => hKnhds z
  -- the parameters of a window
  have hmemN : ∀ z s, Real.cos (2 * π * δ z) ≤ Real.cos (2 * π * (s - s₀ z)) →
      Circle.exp (2 * π * s) ∈ N z := by
    intro z s hs
    obtain ⟨m, hm⟩ := Skein.CoreTube.exists_int_abs_sub_le_of_cos_le (hδ z) (hδ2 z) hs
    rw [abs_le] at hm
    exact ⟨s - m, ⟨by linarith [hm.1], by linarith [hm.2]⟩,
      exp_two_pi_mul_eq_iff.2 ⟨m, by ring⟩⟩
  have hmemK : ∀ z s, Circle.exp (2 * π * s) ∈ K z →
      Skein.CoreTube.windowBump (s₀ z) (δ z) s ≠ 0 := by
    rintro z s ⟨s', hs', he⟩
    obtain ⟨m, hm⟩ := exp_two_pi_mul_eq_iff.1 he
    refine Skein.Homotopy.windowBump_ne_zero_iff.2
      (Skein.Homotopy.cos_lt_cos_of_abs_sub_intCast_lt (hδ2 z) m ?_)
    rw [hm, abs_lt]
    constructor <;> linarith [hs'.1, hs'.2, hδ z]
  -- one window after the other
  suffices key : ∀ T : Finset Circle, ∃ γ : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯, curveClass γ = a ∧
      (∀ z, circleVelocity γ z ≠ 0) ∧ (∀ m ∈ T₀, ∀ z ∈ N m, γ z ∈ (e m).source) ∧
      ∀ m ∈ T, m ∈ T₀ → ∀ j, ∀ z ∈ K m, ∀ w, γ z = f j w →
        LinearIndependent ℝ ![circleVelocity γ z, circleVelocity (f j) w] by
    obtain ⟨α, hα, him, -, htr⟩ := key T₀
    refine ⟨α, hα, him, fun j z w h => ?_⟩
    obtain ⟨m, hm, hzm⟩ := mem_iUnion₂.1 (hcover (mem_univ z))
    exact htr m hm hm j z hzm w h
  intro T
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨γ₀, hca 0, hc.circleVelocity_ne_zero 0, fun m _ => ?_, fun m hm => by simp at hm⟩
    rintro y ⟨s, hs, rfl⟩
    exact hsrc m s hs
  | insert m T _ ih =>
    obtain ⟨γ, hγa, hγi, hγN, hγT⟩ := ih
    by_cases hm₀ : m ∈ T₀
    swap
    · refine ⟨γ, hγa, hγi, hγN, fun m' hm' hm'₀ => ?_⟩
      rcases Finset.mem_insert.1 hm' with rfl | hm'T
      · exact absurd hm'₀ hm₀
      · exact hγT m' hm'T hm'₀
    set χ := Skein.CoreTube.windowBump (s₀ m) (δ m) with hχ
    have hsupp : ∀ s ∈ closure {s | χ s ≠ 0}, circleCurve γ s ∈ (e m).source := fun s hs =>
      hγN m hm₀ _ (hmemN m s (Skein.Homotopy.closure_windowBump_ne_zero_subset _ _ hs))
    obtain ⟨A, hA0, hAs, hgood⟩ := exists_windowPerturbation γ (het m) (hes m) (hesymm m)
      (Skein.CoreTube.contDiff_windowBump _ _) (Skein.CoreTube.windowBump_add_one _ _) hsupp
    have hfs : ∀ j, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (𝓡 2) ∞
        fun q : EuclideanSpace ℝ (Fin 2) × ℝ => circleCurve (f j) q.2 := fun j =>
      (contMDiff_circleCurve (f j)).comp contDiff_snd.contMDiff
    have hkeep : ∀ᶠ w in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)),
        (∀ z, circleVelocity (A w) z ≠ 0) ∧ (∀ m' ∈ T₀, ∀ z ∈ N m', A w z ∈ (e m').source) ∧
        ∀ m' ∈ T, m' ∈ T₀ → ∀ j, ∀ z ∈ K m', ∀ w', A w z = f j w' →
          LinearIndependent ℝ ![circleVelocity (A w) z, circleVelocity (f j) w'] := by
      refine (eventually_immersed hAs (by rw [hA0]; exact hγi)).and
        (((Finset.eventually_all T₀).2 fun m' hm' => eventually_mem_of_isOpen hAs.continuous
          (hNc m') (e m').open_source (by rw [hA0]; exact hγN m' hm')).and
        ((Finset.eventually_all T).2 fun m' hm' => ?_))
      by_cases hm'₀ : m' ∈ T₀
      · exact (eventually_all.2 fun j => eventually_transverseOn hAs (hfs j)
          (B := fun _ => f j) (hKc m') (by rw [hA0]; exact hγT m' hm' hm'₀ j)).mono
            fun _ hw _ => hw
      · exact Eventually.of_forall fun _ h => absurd h hm'₀
    obtain ⟨V, hV, hVo, hV0⟩ := eventually_nhds_iff.1 hkeep
    obtain ⟨w, hwV, hwgood⟩ : ∃ w ∈ V, ∀ j, ∀ s t : ℝ, χ s ≠ 0 →
        A w (Circle.exp (2 * π * s)) = f j (Circle.exp (2 * π * t)) →
          LinearIndependent ℝ ![circleVelocity (A w) (Circle.exp (2 * π * s)),
            circleVelocity (f j) (Circle.exp (2 * π * t))] :=
      ((ae_all_iff.2 fun j => hgood (f j)).and_frequently
        (frequently_ae_iff.2 (hVo.measure_pos volume ⟨0, hV0⟩).ne')).exists.imp
          fun w hw => ⟨hw.2, hw.1⟩
    obtain ⟨hwi, hwN, hwT⟩ := hV w hwV
    refine ⟨A w, ?_, hwi, hwN, fun m' hm' hm'₀ j z hz w' heq => ?_⟩
    · have hline : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞
          fun q : ℝ × ℝ => circleCurve (A (q.1 • w)) q.2 :=
        hAs.comp ((contDiff_fst.smul contDiff_const).prodMk contDiff_snd).contMDiff
      have h1 := mk_eq_mk_of_family (A := fun u : ℝ => A (u • w)) hline.continuous 1 0
      simp only [one_smul, zero_smul, hA0] at h1
      exact h1.trans hγa
    · rcases Finset.mem_insert.1 hm' with rfl | hm'T
      · obtain ⟨s, rfl⟩ := Circle.exists_exp_two_pi_mul z
        obtain ⟨t, rfl⟩ := Circle.exists_exp_two_pi_mul w'
        exact hwgood j s t (hmemK _ s hz) heq
      · exact hwT m' hm'T hm'₀ j z hz w' heq

end Goldman

end
