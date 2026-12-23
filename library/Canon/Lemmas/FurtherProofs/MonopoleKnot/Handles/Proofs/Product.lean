/-
The product of a torus with handles and the circle is mapped to the torus part of a closure.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.TorusCollars
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Handles.Proofs.Rates
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CircleMaps

/-!
# The product of a torus with handles and the circle

Two maps of a torus with handles to the circle and the coordinate of the circle are the coordinates
of a map to the torus part of the closure of a knot.  The three turn independently where the first
two are the coordinates of the torus.

## Main results

* `MonopoleKnot.exists_productMap`: the map to the torus part.
* `MonopoleKnot.exists_turnRates_product`: the rates of the coordinates.
-/

noncomputable section

open Set Function Topology Filter Complex
open Canon.Sutured GaugeAnalysis.KnotClosure
open scoped Manifold ContDiff

namespace FurtherProofs.MonopoleKnot

open InstantonKnot PropertyP

attribute [local instance] finrank_real_complex_fact'

variable {S W : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W] {Q : S × Circle → W}

/-- The product of a surface and the circle is mapped to the torus part. -/
theorem exists_productMap [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 3) ∞ W] {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [T2Space M] {K : Knot.Link (𝓡 3) M 1} (T : Knot.Tube K) {x w : S → Circle}
    (hx : ContMDiff (𝓡 2) (𝓡 1) ∞ x) (hw : ContMDiff (𝓡 2) (𝓡 1) ∞ w)
    (hw0 : ∀ y, (w y : ℂ).re ≤ 0) (hQ : Bijective Q)
    (hQ' : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ Q) :
    ∃ σ : W → Closed T, ContMDiff (𝓡 3) (𝓡 3) ∞ σ ∧ ∀ y b, ∃ q : piece,
      σ (Q (y, b)) = (gluing T).inr q ∧ q.1 = torusPoint (x y) (w y) b := by
  have hm (q : S × Circle) : torusPoint (x q.1) (w q.1) q.2 ∈ piece :=
    mem_piece_of_re_nonpos ((torusCoord_one _ _ _).symm ▸ hw0 _)
  let f (q : S × Circle) : piece := ⟨_, hm q⟩
  have hf : ContMDiff ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ f := Manifold.contMDiff_opens_iff.2 fun q =>
    contMDiffAt_torusPoint ((hx.comp contMDiff_fst) q) ((hw.comp contMDiff_fst) q)
      contMDiff_snd.contMDiffAt
  let D := hQ'.diffeomorphOfBijective hQ
  refine ⟨fun p => (gluing T).inr (f (D.symm p)),
    ((gluing T).contMDiff_inr (isSmooth_gluing T)).comp (hf.comp D.symm.contMDiff),
    fun y b => ⟨f (y, b), ?_, rfl⟩⟩
  exact congrArg (fun q => (gluing T).inr (f q)) (D.symm_apply_apply (y, b))

/-- A point that goes round the circle with speed `k`. -/
private theorem hasDerivAt_mul_exp (c : ℂ) (k : ℝ) :
    HasDerivAt (fun t : ℝ => c * Circle.exp (k * t)) (k * I * c) 0 := by
  have h := (((hasDerivAt_id (0 : ℝ)).const_mul k).ofReal_comp.mul_const I).cexp.const_mul c
  simpa [Circle.coe_exp, mul_comm] using h

variable {n : ℕ} {N : Set (Circle × Circle)} {J : Circle × Circle → S} {x a : S → Circle}
  {f₁ f₂ f₃ : W → ℂ}

/-- In the product of a torus with handles and the circle the coordinates turn independently. -/
theorem exists_turnRates_product (hJ : IsHandledTorus n N J) (hQ : Surjective Q)
    (hQ' : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ Q) (hf₁ : IsCircleMap f₁)
    (hf₂ : IsCircleMap f₂) (hf₃ : IsCircleMap f₃) (h₁ : ∀ y b, f₁ (Q (y, b)) = x y)
    (h₂ : ∀ y b, f₂ (Q (y, b)) = -b) (h₃ : ∀ y b, f₃ (Q (y, b)) = a y)
    (hx : ∀ p : Circle × Circle, 0 ≤ (p.2 : ℂ).re + (p.2 : ℂ).im → x (J p) = p.1)
    (ha : ∀ y, (a y : ℂ) = -1 → ∃ z, y = J (z, Circle.exp (Real.pi / 2)))
    (ha' : ∀ z : Circle, ∀ᶠ p in 𝓝 (z, Circle.exp (Real.pi / 2)), (a (J p) : ℂ) = I * p.2) :
    (∀ p, ∃ v : EuclideanSpace ℝ (Fin 3),
      turnRate (fun _ => v) f₁ p = 0 ∧ turnRate (fun _ => v) f₂ p = 1) ∧
    ∀ p, f₃ p = -1 → ∀ r s t : ℝ, ∃ v : EuclideanSpace ℝ (Fin 3), turnRate (fun _ => v) f₁ p = r ∧
      turnRate (fun _ => v) f₂ p = s ∧ turnRate (fun _ => v) f₃ p = t := by
  have hc (z : Circle) (k : ℝ) : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ fun t : ℝ => z * Circle.exp (k * t) :=
    contMDiff_const.mul (contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff)
  refine ⟨fun p => ?_, fun p hp r s t => ?_⟩
  · obtain ⟨⟨y, b⟩, rfl⟩ := hQ p
    obtain ⟨γ, hγ⟩ : ∃ γ : ℝ → W, γ = fun t => Q (y, b * Circle.exp (1 * t)) := ⟨_, rfl⟩
    have h0 : γ 0 = Q (y, b) := by simp [hγ]
    have h1 : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ :=
      hγ ▸ hQ'.contMDiff.comp (contMDiff_const.prodMk (hc b 1))
    obtain ⟨v, hv⟩ := exists_turnRate_eq (h1.mdifferentiableAt (by simp) (x := 0))
    rw [h0] at hv
    refine ⟨v, hv (hf₁.contMDiff.mdifferentiableAt (by simp)) (hf₁.norm_eq_one _) ?_,
      hv (hf₂.contMDiff.mdifferentiableAt (by simp)) (hf₂.norm_eq_one _) ?_⟩
    · simp only [hγ, h₁]
      simpa using hasDerivAt_const (0 : ℝ) (x y : ℂ)
    · simp only [hγ, h₂]
      simpa using hasDerivAt_mul_exp (-b) 1
  · obtain ⟨⟨y, b⟩, rfl⟩ := hQ p
    obtain ⟨z, rfl⟩ := ha y ((h₃ y b).symm.trans hp)
    have hi : (Circle.exp (Real.pi / 2) : ℂ) = I := by
      rw [Circle.coe_exp, ofReal_div, ofReal_ofNat, exp_pi_div_two_mul_I]
    obtain ⟨q, hq⟩ : ∃ q : ℝ → Circle × Circle, q = fun u => (z * Circle.exp (r * u),
      Circle.exp (Real.pi / 2) * Circle.exp (t * u)) := ⟨_, rfl⟩
    have hq0 : q 0 = (z, Circle.exp (Real.pi / 2)) := by simp [hq]
    have hqs : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞ q := hq ▸ (hc z r).prodMk (hc _ t)
    obtain ⟨γ, hγ⟩ : ∃ γ : ℝ → W, γ = fun u => Q (J (q u), b * Circle.exp (s * u)) := ⟨_, rfl⟩
    have h0 : γ 0 = Q (J (z, Circle.exp (Real.pi / 2)), b) := by simp [hγ, hq0]
    have hN : q 0 ∉ N := fun h => by
      have := (hJ.neg _ h).2.2
      rw [hq0, hi, I_im] at this
      exact this.not_gt one_pos
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ 0 := hγ ▸ (hQ'.contMDiff _).comp (0 : ℝ)
      (((hJ.isLocalDiffeomorphAt _ hN).contMDiffAt.comp (0 : ℝ) (hqs 0)).prodMk (hc b s 0))
    obtain ⟨v, hv⟩ := exists_turnRate_eq (h1.mdifferentiableAt (by simp))
    rw [h0] at hv
    have hq' : Tendsto q (𝓝 0) (𝓝 (z, Circle.exp (Real.pi / 2))) := hq0 ▸ hqs.continuous.tendsto 0
    refine ⟨v, hv (hf₁.contMDiff.mdifferentiableAt (by simp)) (hf₁.norm_eq_one _) ?_,
      hv (hf₂.contMDiff.mdifferentiableAt (by simp)) (hf₂.norm_eq_one _) ?_,
      hv (hf₃.contMDiff.mdifferentiableAt (by simp)) (hf₃.norm_eq_one _) ?_⟩
    · have h2 : ∀ᶠ p : Circle × Circle in 𝓝 (z, Circle.exp (Real.pi / 2)), x (J p) = p.1 := by
        have h3 : Continuous fun p : Circle × Circle => (p.2 : ℂ).re + (p.2 : ℂ).im := by fun_prop
        have h4 : 0 < (Circle.exp (Real.pi / 2) : ℂ).re + (Circle.exp (Real.pi / 2) : ℂ).im := by
          simp [hi]
        filter_upwards [(h3.tendsto (z, Circle.exp (Real.pi / 2))).eventually_const_lt h4]
          with p hp using hx p hp.le
      rw [h₁, h2.self_of_nhds]
      refine (hasDerivAt_mul_exp z r).congr_of_eventuallyEq ?_
      filter_upwards [hq'.eventually h2] with u hu
      rw [hγ, h₁, hu, hq, Circle.coe_mul]
    · simp only [hγ, h₂]
      simpa using hasDerivAt_mul_exp (-b) s
    · rw [h₃, (ha' z).self_of_nhds, hi]
      refine (hasDerivAt_mul_exp (I * I) t).congr_of_eventuallyEq ?_
      filter_upwards [hq'.eventually (ha' z)] with u hu
      rw [hγ, h₃, hu, hq, Circle.coe_mul, hi, mul_assoc]

end FurtherProofs.MonopoleKnot
