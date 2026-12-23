/-
Uniform bounds for the equation of a graph over a holomorphic curve.
-/
import Canon.Lemmas.FloerApplications.Taubes.Regularity.Graphs.Equation

/-!
# Bounds for a curve with a transverse section

The equation of a graph over a holomorphic curve has uniform bounds, and the sections that move the
critical values are small compared with the weights.

## Main results

* `FarFloer.Taubes.IsTransverseFrame.exists_hasGraphBounds`: the uniform bounds.
* `FarFloer.Taubes.IsCriticalFamily.exists_isTameAt`: the motions of the critical values.
-/

universe u

open Asymptotics Complex EmbeddedContact Filter HeegaardFloer Manifold Manifold3 Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace FarFloer.Taubes

variable {N : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {ι : M → EuclideanSpace ℝ (Fin N)} {E : TangentBundle (𝓡 3) M → M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J}}
  {o : Manifold.Orientation (𝓡 3) M} {v : Parametrisation M} {σ : v.Domain → ℤˣ}
  {l : v.Domain → ℤ} {e : v.Domain → ℝ × Space} {X : v.Domain → ℂ} {T : v.Domain → ℂ →L[ℝ] ℂ}
  {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ} {B : Set v.Domain}

/-- **The uniform bounds exist** for curves with a transverse section. -/
theorem IsTransverseFrame.exists_hasGraphBounds [CompactSpace M] [T2Space M]
    (hα : IsContactForm o α) (hn : IsNondegenerateReeb α) (hE : IsLocalAddition E)
    (hι : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ ι) (hι1 : Function.Injective ι)
    (hι2 : ∀ x, Function.Injective (ambientDeriv ι x))
    (hv : IsTransverseFrame α J.1 v σ l e X T A) (hB : IsClosed B) (hB' : B ⊆ immersedPart v) :
    ∃ (n : ℕ) (j : v.Domain → EuclideanSpace ℝ (Fin n)) (Z : Finset v.Domain)
      (G : (ℝ × EuclideanSpace ℝ (Fin N)) × ℝ × EuclideanSpace ℝ (Fin N) →
        ℝ × EuclideanSpace ℝ (Fin N))
      (P : M → ℝ × EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin N)) (K ρ δ₁ : ℝ),
      IsClosedEmbedding j ∧ (∀ p : v.Domain,
        (fun q : ℂ × ℂ => j ((chartAt ℂ p).symm q.1) - j ((chartAt ℂ p).symm q.2)) =Θ[
          𝓝 (chartAt ℂ p p, chartAt ℂ p p)] fun q => q.1 - q.2) ∧ 0 < δ₁ ∧
        ∀ δ ∈ Icc 0 δ₁, HasGraphBounds ι E G P α J.1 v e j Z B K ρ δ := by
  obtain ⟨hcpt, hT2, -, hman, hvs, hvJ, -, -⟩ := hv.isCurve
  have : IsManifold 𝓘(ℝ, ℂ) ∞ v.Domain := HeegaardFloer.SmoothEmbedding.isManifold_real v.Domain
  obtain ⟨n, j, hj, hj'⟩ := exists_isTheta_chartAt (D := v.Domain)
  have hfin : (immersedPart v)ᶜ.Finite := by
    refine ((finite_diff_immersedPart hα hn hv.isCurve).union v.punctures.finite_toSet).subset
      fun z hz => ?_
    by_cases hzi : z ∈ v.interior
    exacts [.inl ⟨hzi, hz⟩, .inr (not_not.1 hzi)]
  obtain ⟨G, P, K₁, ρ, hG⟩ := exists_isLineAddition hE hι hι1 hι2
  obtain ⟨K₂, δ₁, hK₂, hδ₁, hbox⟩ := exists_hasBox hι hι1 hι2 hα hn hv.isCurve hj hj'
    (Z := hfin.toFinset) (by simp) hB hB'
  obtain ⟨K₃, hK₃, h3⟩ := hv.exists_isTameAt hα hn hE hι hι1 hι2
  obtain ⟨K₄, hK₄, h4⟩ := hv.exists_norm_le hα hn hE hι hι1 hι2
  have hK₁ := zero_le_one.trans hG.one_le
  refine ⟨n, j, hfin.toFinset, G, P, K₁ + K₂ + K₃ + K₄, ρ, δ₁, hj, hj', hδ₁, fun δ hδ =>
    ⟨hG.mono (by linarith), by simp, hvs, ?_, isOpen_punctured, hδ.1, fun z hz =>
      (hbox z hz).mono (by linarith) hK₂ hδ.2, fun z hz u => (h3 z hz u).mono (by gcongr; linarith),
        fun z hz a u => (h4 z hz a u).trans (by gcongr; linarith)⟩⟩
  intro u
  have hU : IsOpen v.interior := isOpen_punctured
  exact ((IsSmoothAlong.smul (a := fun _ => u.re) hU contMDiffOn_const hv.isSmoothAlong).add hU
    (IsSmoothAlong.smul (a := fun _ => u.im) hU contMDiffOn_const
      (hv.isSmoothAlong.complexStructure hα J.2 hU))).contMDiffOn_ambientVector hι

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
theorem isTameAt_zero {b : ℝ} (hb : 0 ≤ b) (z : v.Domain) : IsTameAt ι v 0 b z := by
  refine ⟨mdifferentiableAt_const, by simpa using hb, fun a => ?_⟩
  have h1 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin N))
      (0 : v.Domain → ℝ × EuclideanSpace ℝ (Fin N)) z = 0 := mfderiv_const
  rw [h1]
  exact norm_zero.trans_le (by positivity)

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
theorem IsTameAt.sum {β : Type*} (s : Finset β)
    {D : β → v.Domain → ℝ × EuclideanSpace ℝ (Fin N)} {b : β → ℝ} {z : v.Domain}
    (h : ∀ i ∈ s, IsTameAt ι v (D i) (b i) z) : IsTameAt ι v (∑ i ∈ s, D i) (∑ i ∈ s, b i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact isTameAt_zero le_rfl z
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

variable {k : ℕ} {τ : Fin k → v.Domain → ℝ × Space}

/-- **The sections that move the critical values** are small compared with the weights. -/
theorem IsCriticalFamily.exists_isTameAt [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hι : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ ι) (hι1 : Function.Injective ι)
    (hι2 : ∀ x, Function.Injective (ambientDeriv ι x)) (hv : v.IsCurve α J.1)
    (hτ : IsCriticalFamily α J.1 v e X τ) {δ : ℝ} (hδ : 0 ≤ δ) (i : Fin k) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ v.interior,
      IsTameAt ι v (fun z => ambientVector ι (v.map z).2 (τ i z)) (K * heightWeight v δ z) z := by
  have hcpt : CompactSpace v.Domain := hv.1
  have hvs := hv.2.2.2.2.1
  have h0 (z : v.Domain) (hz : z ∉ tsupport (τ i)) {b : ℝ} (hb : 0 ≤ b) :
      IsTameAt ι v (fun z => ambientVector ι (v.map z).2 (τ i z)) b z := by
    refine (isTameAt_zero hb z).congr ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with y hy
    rw [hy]
    exact map_zero _
  obtain ⟨b, hb⟩ := exists_isTameAt_section hι hι1 hι2 hα hv (hτ.isSmoothAlong i)
    (fun p hp => by
      obtain ⟨c, V, hV, h⟩ := hτ.isPullbackAt i p hp
      exact ⟨fun _ => c, V, contMDiff_const, hV, h⟩) fun p hp => by
      refine ⟨0, nhdsWithin_le_nhds ?_⟩
      have h1 : p ∉ tsupport (τ i) := fun h => hτ.tsupport_subset i h hp
      filter_upwards [(isClosed_tsupport (τ i)).isOpen_compl.mem_nhds h1] with z hz
      exact h0 z hz le_rfl
  obtain ⟨H, hH⟩ := (isClosed_tsupport (τ i)).isCompact.exists_bound_of_continuousOn
    (f := fun z => (v.map z).1) ((continuous_fst.comp_continuousOn hvs.continuousOn).mono
      (hτ.tsupport_subset i))
  refine ⟨|b| * Real.exp (δ * H), by positivity, fun z hz => ?_⟩
  by_cases hzi : z ∈ tsupport (τ i)
  · refine (hb z hz).mono ((le_abs_self b).trans ?_)
    rw [mul_assoc, heightWeight, ← Real.exp_add]
    refine le_mul_of_one_le_right (abs_nonneg b) (Real.one_le_exp ?_)
    have h2 := mul_le_mul_of_nonneg_left (hH z hzi) hδ
    rw [Real.norm_eq_abs] at h2
    linarith
  · exact h0 z hzi (mul_nonneg (by positivity) (Real.exp_pos _).le)

end FarFloer.Taubes
