/-
Zeros of holomorphic functions along convergent discs.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.LocalFields
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Continuity

/-!
# Zeros of the limit

Let holomorphic discs converge, and let their structures be multiplication by `i` near a point of
the limit.  Holomorphic functions of the manifold are holomorphic functions of the strip along the
discs near this point.  So their derivatives converge, and zeros of a derivative converge to such a
zero.

## Main results

* `SeidelSmith.IsComplexOn.tendsto_iterate_deriv`: the derivatives converge.
* `SeidelSmith.IsComplexOn.deriv_eq_zero_of_tendsto`: **zeros of the limit**.
-/

open Filter Set Metric HeegaardFloer FloerAnalysis SymplecticKhovanov
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith.IsComplexOn

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {R : Set (ℝ × X)} {N : Set X} {f : X → ℂ}
  {J : ℕ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {u : ℕ → C(closedBall (0 : ℂ) 1, X)}
  {u₀ : C(closedBall (0 : ℂ) 1, X)} {q : ℕ → ℂ} {q₀ : ℂ}

/-- **The derivatives of holomorphic functions along convergent discs** converge. -/
theorem tendsto_iterate_deriv (hRN : ∀ b ∈ R, b.2 ∈ N)
    (hf : IsHolomorphicFunction (complexStructurePath (d := d) X) N f)
    (hJ : ∀ n, IsComplexOn (J n) R ∧ IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (J n))
    (hu : ∀ n, IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) (J n) (u n)) (hlim : Tendsto u atTop (𝓝 u₀))
    (hq : Tendsto q atTop (𝓝 q₀)) (hre : q₀.re ∈ Ioo (0 : ℝ) 1)
    (hR : (q₀.re, stripForm u₀ (Complex.equivRealProdCLM q₀)) ∈ R) (o : ℕ) :
    Tendsto (fun n => deriv^[o] (planeForm f (stripForm (u n))) (q n)) atTop
      (𝓝 (deriv^[o] (planeForm f (stripForm u₀)) q₀)) := by
  obtain ⟨g, hg, hgu⟩ := MeanCondition.exists_continuous_eq_stripForm (X := X)
  have hgu' (w : C(closedBall (0 : ℂ) 1, X)) {z : ℂ} (hz : z.re ∈ Ioo (0 : ℝ) 1) :
      g (w, Complex.equivRealProdCLM z) = stripForm w (Complex.equivRealProdCLM z) :=
    hgu w _ ⟨Ioo_subset_Icc_self hz, mem_univ _⟩
  have hgc : Continuous fun a : C(closedBall (0 : ℂ) 1, X) × ℂ =>
      g (a.1, Complex.equivRealProdCLM a.2) := by fun_prop
  have h1 : ∀ᶠ a in 𝓝 u₀ ×ˢ 𝓝 q₀, a.2.re ∈ Ioo (0 : ℝ) 1 ∧
      (a.2.re, g (a.1, Complex.equivRealProdCLM a.2)) ∈ R := by
    rw [← nhds_prod_eq]
    refine ((Complex.continuous_re.comp continuous_snd).continuousAt.eventually_mem
      (isOpen_Ioo.mem_nhds hre)).and (((Complex.continuous_re.comp continuous_snd).prodMk
        hgc).continuousAt.eventually_mem ((hJ 0).1.isOpen.mem_nhds ?_))
    exact (hgu' u₀ hre).symm ▸ hR
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 h1
  obtain ⟨ρ, hρ, hQρ⟩ := Metric.eventually_nhds_iff_ball.1 hQ
  have hd : ∀ᶠ n in atTop, DifferentiableOn ℂ (planeForm f (stripForm (u n))) (ball q₀ ρ) := by
    filter_upwards [hlim.eventually hP] with n hn z hz
    obtain ⟨h2, h3⟩ := hPQ hn (hQρ z hz)
    rw [hgu' _ h2] at h3
    exact ((hJ n).1.differentiableAt_planeForm (hJ n).2 (hu n) hf h2 h3
      (hRN _ h3)).differentiableWithinAt
  have hc {z : ℂ} (hz : z ∈ ball q₀ ρ) :
      Tendsto (fun a : C(closedBall (0 : ℂ) 1, X) × ℂ => planeForm f (stripForm a.1) a.2)
        (𝓝 u₀ ×ˢ 𝓝 z) (𝓝 (planeForm f (stripForm u₀) z)) := by
    obtain ⟨h2, h3⟩ := hPQ hP.self_of_nhds (hQρ z hz)
    have h4 : g (u₀, Complex.equivRealProdCLM z) ∈ N := hRN _ h3
    have h5 := (hf.contMDiffOn.continuousOn.continuousAt (hf.isOpen.mem_nhds h4)).tendsto.comp
      (hgc.tendsto (u₀, z))
    rw [hgu' u₀ h2, nhds_prod_eq] at h5
    refine h5.congr' ?_
    filter_upwards [tendsto_snd.eventually (Complex.continuous_re.continuousAt.eventually_mem
      (isOpen_Ioo.mem_nhds h2))] with a ha
    exact congrArg f (hgu' a.1 ha)
  have hF : TendstoLocallyUniformlyOn (fun n => planeForm f (stripForm (u n)))
      (planeForm f (stripForm u₀)) atTop (ball q₀ ρ) := by
    refine tendstoLocallyUniformlyOn_iff_forall_tendsto.2 fun z hz => ?_
    have h2 := (hc hz).comp (hlim.prodMap (tendsto_id (α := ℂ) (x := 𝓝 z)))
    have h3 := (hc hz).comp ((tendsto_const_nhds (x := u₀)).prodMk
      (tendsto_snd (f := (atTop : Filter ℕ)) (g := 𝓝 z)))
    exact ((h3.prodMk_nhds h2).mono_left (prod_mono le_rfl nhdsWithin_le_nhds)).mono_right
      (nhds_le_uniformity _)
  have hall : ∀ o : ℕ, (∀ᶠ n in atTop,
      DifferentiableOn ℂ (deriv^[o] (planeForm f (stripForm (u n)))) (ball q₀ ρ)) ∧
      TendstoLocallyUniformlyOn (fun n => deriv^[o] (planeForm f (stripForm (u n))))
        (deriv^[o] (planeForm f (stripForm u₀))) atTop (ball q₀ ρ) := fun o => by
    induction o with
    | zero => exact ⟨hd, hF⟩
    | succ o ih =>
      simp only [Function.iterate_succ_apply']
      exact ⟨ih.1.mono fun n hn => hn.deriv isOpen_ball, ih.2.deriv ih.1 isOpen_ball⟩
  obtain ⟨h2, h3⟩ := hall o
  have h4 := mem_ball_self (x := q₀) hρ
  exact h3.tendsto_comp ((h3.differentiableOn h2 isOpen_ball).continuousOn q₀ h4) h4
    (tendsto_nhdsWithin_iff.2 ⟨hq, hq.eventually_mem (ball_mem_nhds q₀ hρ)⟩)

/-- **Zeros of the limit.**  Zeros of holomorphic functions, or of their derivatives, along
convergent discs converge to zeros along the limit. -/
theorem deriv_eq_zero_of_tendsto (hRN : ∀ b ∈ R, b.2 ∈ N)
    (hf : IsHolomorphicFunction (complexStructurePath (d := d) X) N f)
    (hJ : ∀ n, IsComplexOn (J n) R ∧ IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (J n))
    (hu : ∀ n, IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) (J n) (u n)) (hlim : Tendsto u atTop (𝓝 u₀))
    (hq : Tendsto q atTop (𝓝 q₀)) (hre : q₀.re ∈ Ioo (0 : ℝ) 1)
    (hR : (q₀.re, stripForm u₀ (Complex.equivRealProdCLM q₀)) ∈ R) {o : ℕ}
    (h : ∀ n, deriv^[o] (planeForm f (stripForm (u n))) (q n) = 0) :
    deriv^[o] (planeForm f (stripForm u₀)) q₀ = 0 :=
  tendsto_nhds_unique (tendsto_iterate_deriv hRN hf hJ hu hlim hq hre hR o) (by simp [h])

end SeidelSmith.IsComplexOn
