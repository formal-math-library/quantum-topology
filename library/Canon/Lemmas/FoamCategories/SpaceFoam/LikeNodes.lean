/-
Nodes of one kind look alike.
-/
import Canon.Lemmas.Analysis.SmoothDivision
import Canon.Lemmas.FoamCategories.SpaceFoam.Seams
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Heights

/-!
# Nodes of one kind look alike

Two nodes of one kind have neighbourhoods that are identified by a map which keeps the height.

## Main results

* `FoamCat.SpaceFoam.isLike_of_isCrossAt`: two crossings look alike.
* `FoamCat.SpaceFoam.IsKindAt.comap_im`: a change of the heights.
* `FoamCat.SpaceFoam.isLike_of_isNodeAt`: two nodes of one kind look alike.
-/

open Set Filter Topology FurtherNotions.PlanarIsotopy
open scoped ContDiff

noncomputable section

namespace FoamCat.SpaceFoam

variable {S S' : Set ℂ} {z z' : ℂ}

/-- Near a common simple zero, a function is a positive multiple of any other function with the
same signs. -/
theorem exists_pos_mul {d e : ℝ → ℝ} {t : ℝ} (hd : ContDiff ℝ ∞ d) (he : ContDiff ℝ ∞ e)
    (hdt : d t = 0) (het : e t = 0) (hd' : 0 < deriv d t) (he' : 0 < deriv e t) :
    ∃ q : ℝ → ℝ, ContDiff ℝ ∞ q ∧ (∀ s, 0 < q s) ∧ ∀ᶠ s in 𝓝 t, e s = q s * d s := by
  have ha := SmoothDivision.contDiff_hadamard hd t
  have hb := SmoothDivision.contDiff_hadamard he t
  rw [← SmoothDivision.hadamard_self] at hd' he'
  have ha₀ := ha.continuous.continuousAt.eventually_const_lt hd'
  have hb₀ := hb.continuous.continuousAt.eventually_const_lt he'
  obtain ⟨l, hl, hlt⟩ := Hadamard.exists_contDiff_eventuallyEq_of_contDiffAt (p := t)
    (g := fun s => Real.log (SmoothDivision.hadamard e t s / SmoothDivision.hadamard d t s)) <| by
      filter_upwards [ha₀, hb₀] with s hs hs'
      exact (hb.contDiffAt.div ha.contDiffAt hs.ne').log (div_pos hs' hs).ne'
  refine ⟨fun s => Real.exp (l s), hl.exp, fun s => Real.exp_pos _, ?_⟩
  filter_upwards [ha₀, hb₀, hlt] with s hs hs' hls
  have h₁ := SmoothDivision.sub_mul_hadamard hd t s
  have h₂ := SmoothDivision.sub_mul_hadamard he t s
  rw [hdt, sub_zero] at h₁
  rw [het, sub_zero] at h₂
  rw [hls, Real.exp_log (div_pos hs' hs), ← h₁, ← h₂]
  field_simp

/-- Two crossings look alike. -/
theorem isLike_of_isCrossAt (hz : IsCrossAt S z) (hz' : IsCrossAt S' z') (him : z.im = z'.im) :
    IsLike False S S' z z' := by
  obtain ⟨f, g, hf, hg, hfz, hgz, hd, h⟩ := hz
  obtain ⟨f', g', hf', hg', hfz', hgz', hd', h'⟩ := hz'
  rw [← him] at hfz' hgz' hd'
  have hsub : ∀ {f g : ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → deriv f z.im < deriv g z.im →
      0 < deriv (fun t => g t - f t) z.im := fun hf hg h => by
    rw [deriv_fun_sub (hg.differentiable (by simp) _) (hf.differentiable (by simp) _)]
    exact sub_pos.2 h
  obtain ⟨q, hq, hq₀, hqz⟩ := exists_pos_mul (t := z.im) (hg.sub hf) (hg'.sub hf')
    (by simp [hfz, hgz]) (by simp [hfz', hgz']) (hsub hf hg hd) (hsub hf' hg' hd')
  have him' : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  have hμ : ContDiff ℝ ∞ fun w : ℂ => f' w.im + q w.im * (w.re - f w.im) :=
    (hf'.comp him').add ((hq.comp him').mul (Complex.reCLM.contDiff.sub (hf.comp him')))
  have hμz : f' z.im + q z.im * (z.re - f z.im) = z'.re := by
    rw [hfz, hfz', sub_self, mul_zero, add_zero]
  refine ⟨_, hμ, fun w => ?_, hμz, False.elim, ?_⟩
  · have h₁ := hasDerivAt_mk_left (hμ.differentiable (by simp)) w.re w.im
    have h₂ := (((hasDerivAt_id' w.re).sub_const (f w.im)).const_mul (q w.im)).const_add (f' w.im)
    exact (h₁.unique h₂).trans (mul_one _) ▸ hq₀ w.im
  · have hc : Tendsto (fun w : ℂ => (⟨f' w.im + q w.im * (w.re - f w.im), w.im⟩ : ℂ)) (𝓝 z)
        (𝓝 z') :=
      (Complex.equivRealProdCLM.symm.continuous.comp
        (hμ.continuous.prodMk Complex.continuous_im)).tendsto' _ _ (Complex.ext hμz him)
    filter_upwards [h, hc.eventually h', (Complex.continuous_im.tendsto z).eventually hqz]
      with w h₁ h₂ h₃
    have hq' := (hq₀ w.im).ne'
    rw [h₁, h₂]
    refine or_congr ?_ ?_
    · simp [hq', sub_eq_zero]
    · rw [← eq_sub_iff_add_eq', h₃, mul_right_inj' hq', sub_left_inj]

/-- Points of the same kind look alike. -/
theorem IsKindAt.isLike {g : Node} (hz : IsKindAt S z g) (hz' : IsKindAt S' z' g) (hzS : z ∈ S)
    (hzS' : z' ∈ S') (him : z.im = z'.im) : IsLike False S S' z z' := by
  cases g with
  | cup k => exact isLike_of_isMinAt hz hz' hzS hzS' him
  | cap k => exact isLike_of_isMaxAt hz hz' hzS hzS' him
  | cross k l => exact isLike_of_isCrossAt hz hz' him
  | dot b a j => exact isLike_of_isVertexAt hz hz' him

/-- The kind of a point does not change under a change of the heights which is a translation near
it. -/
theorem IsKindAt.comap_im {g : Node} {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ)
    (h : IsKindAt S ⟨z.re, τ z.im⟩ g) (hS : (⟨z.re, τ z.im⟩ : ℂ) ∈ S)
    (hz : ∀ᶠ t in 𝓝 z.im, τ t = t + (τ z.im - z.im)) :
    IsKindAt {w | (⟨w.re, τ w.im⟩ : ℂ) ∈ S} z g := by
  have key : ∀ s : ShadedPlanar.Slice Unit,
      IsEvent (fun _ => (default, 0)) (fun _ => ⟨z.re, τ z.im⟩) S s ⟨z.re, τ z.im⟩ →
      IsEvent (fun _ => (default, 0)) (fun _ => z) {w | (⟨w.re, τ w.im⟩ : ℂ) ∈ S} s z :=
    fun s h => h.comap_im hτ hz fun _ _ => rfl
  cases g with
  | cup k => exact (key (.min _) ⟨hS, rfl, h⟩).2.2
  | cap k => exact (key (.max _) ⟨hS, rfl, h⟩).2.2
  | cross k l =>
    obtain ⟨f, g, hf, hg, hfz, hgz, hd, h⟩ := h
    have hd' : ∀ f : ℝ → ℝ, deriv (fun t => f (τ t)) z.im = deriv f (τ z.im) := fun f => by
      have h : (fun t => f (τ t)) =ᶠ[𝓝 z.im] fun t => f (t + (τ z.im - z.im)) :=
        hz.mono fun t ht => congrArg f ht
      rw [h.deriv_eq, deriv_comp_add_const, add_sub_cancel]
    have hc : Continuous fun w : ℂ => (⟨w.re, τ w.im⟩ : ℂ) :=
      Complex.equivRealProdCLM.symm.continuous.comp
        (Complex.continuous_re.prodMk (hτ.continuous.comp Complex.continuous_im))
    exact ⟨fun t => f (τ t), fun t => g (τ t), hf.comp hτ, hg.comp hτ, hfz, hgz,
      by rwa [hd', hd'], (hc.tendsto z).eventually h⟩
  | dot b a j => exact (key (.disc _ ()) ⟨hS, rfl, rfl, h⟩).2.2.2

variable {ι ι' : Type} {κ : ι → ℕ × ℕ × ℕ} {κ' : ι' → ℕ × ℕ × ℕ} {N : ℕ} {F : SpaceFoam ι}
  {G : SpaceFoam ι'}

/-- **Two nodes of one kind look alike**, also when the heights near one of them are changed by a
translation. -/
theorem isLike_of_isNodeAt (hF : F.IsLeftDirected κ N) (hG : G.IsLeftDirected κ' N)
    (hdF : (range F.dot).Finite) (hdG : (range G.dot).Finite) {g : Node} {w z : ℂ}
    (hw : G.IsNodeAt κ' w g) (hz : F.IsNodeAt κ z g) {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ)
    (hτw : ∀ᶠ t in 𝓝 w.im, τ t = t + (z.im - w.im)) :
    IsLike False G.trace {v | (⟨v.re, τ v.im⟩ : ℂ) ∈ F.trace} w ⟨z.re, w.im⟩ := by
  obtain ⟨hwG, hw⟩ := hw.isKindAt hG hdG
  obtain ⟨hzF, hz⟩ := hz.isKindAt hF hdF
  have hτz : τ w.im = z.im := hτw.self_of_nhds.trans (add_sub_cancel _ _)
  have hz' : (⟨z.re, τ w.im⟩ : ℂ) = z := Complex.ext rfl hτz
  exact hw.isLike (IsKindAt.comap_im hτ (by rwa [hz']) (by rwa [hz']) (by simpa only [hτz])) hwG
    (by rwa [mem_ofPred_eq, hz']) rfl

end FoamCat.SpaceFoam
