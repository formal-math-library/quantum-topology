/-
The maps near a holomorphic curve as reparametrised motions of it.
-/
import Canon.Lemmas.EmbeddedContact.Translation
import Canon.Lemmas.FloerApplications.Taubes.Regularity.Graphs.MapEquation

/-!
# Maps near a curve are motions of it

The solutions of the equation of a graph are small functions on the curve, and they carry the moved
curve to the map.

## Main results

* `FarFloer.Taubes.HasGraphBounds.isCarried`: the map is the moved curve, reparametrised.
* `FarFloer.Taubes.HasGraphBounds.isSmallFunction`: the solutions are small functions.
-/

universe u

open Complex EmbeddedContact Filter HeegaardFloer Manifold Manifold3 Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace FarFloer.Taubes

variable {N n k : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {ι : M → EuclideanSpace ℝ (Fin N)} {E : TangentBundle (𝓡 3) M → M}
  {G : (ℝ × EuclideanSpace ℝ (Fin N)) × ℝ × EuclideanSpace ℝ (Fin N) →
    ℝ × EuclideanSpace ℝ (Fin N)}
  {P : M → ℝ × EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin N)}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J}}
  {o : Manifold.Orientation (𝓡 3) M} {v : Parametrisation M} {e : v.Domain → ℝ × Space}
  {j : v.Domain → EuclideanSpace ℝ (Fin n)} {Z : Finset v.Domain} {B : Set v.Domain}
  {K ρ δ t c R C : ℝ} {τ : Fin k → v.Domain → ℝ × Space} {w : v.Domain → ℝ × M}
  {κ : EuclideanSpace ℝ (Fin k)} {U f : v.Domain → ℂ} {χ : v.Domain → v.Domain}

theorem exists_isSmallRadius (hK : 0 < K) (hρ : 0 < ρ) : ∃ R, IsSmallRadius K ρ R := by
  refine ⟨min (1 / (12 * K ^ 7)) (ρ / (8 * K ^ 2)), by positivity, ?_, ?_⟩
  · have h1 := min_le_left (1 / (12 * K ^ 7)) (ρ / (8 * K ^ 2))
    rwa [le_div_iff₀' (by positivity)] at h1
  · have h1 := min_le_right (1 / (12 * K ^ 7)) (ρ / (8 * K ^ 2))
    rw [le_div_iff₀' (by positivity)] at h1
    linarith

/-- The point of the curve at `z`, moved along the section, is the point of the map at the solution
of the equation. -/
theorem map_eq_moved (hG : IsLineAddition ι E G P K ρ) (hι1 : Function.Injective ι)
    {z z' : v.Domain} (h : ambientCurve ι v z' + ambientDifference ι v w z' + (c, 0) =
      G (ambientCurve ι v z, ambientFrame ι α J.1 v e z (f z) +
        ∑ i, κ i • ambientVector ι (v.map z).2 (τ i z))) :
    ((w z').1 + c, (w z').2) = (moved E v (motion α J.1 v e τ f κ)).map z := by
  have h2 : ambientFrame ι α J.1 v e z (f z) + ∑ i, κ i • ambientVector ι (v.map z).2 (τ i z) =
      ambientVector ι (v.map z).2 (motion α J.1 v e τ f κ z) := by
    change _ = ambientVector ι (v.map z).2 (frameSection α J.1 v e f () z + ∑ i, κ i • τ i z)
    rw [map_add, map_sum]
    simp only [map_smul]
    rfl
  rw [ambientCurve_add_ambientDifference, h2] at h
  have h3 := h.trans (hG.apply_eq (v.map z).1 (v.map z).2 (motion α J.1 v e τ f κ z))
  have h4 : (w z').1 + c = (v.map z).1 + (motion α J.1 v e τ f κ z).1 := congrArg Prod.fst h3
  have h5 : (w z').2 = E ⟨(v.map z).2, (motion α J.1 v e τ f κ z).2⟩ := hι1 (congrArg Prod.snd h3)
  rw [h4, h5]
  rfl

/-- **The map is the moved curve**, reparametrised by the solutions of the equation. -/
theorem HasGraphBounds.isCarried (h : HasGraphBounds ι E G P α J.1 v e j Z B K ρ δ)
    (hR : IsSmallRadius K ρ R) (hE : IsLocalAddition E) (hα : IsContactForm o α)
    (hι : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ ι) (hι1 : Function.Injective ι)
    (hι2 : ∀ x, Function.Injective (ambientDeriv ι x)) (hv : v.IsCurve α J.1)
    (hj : IsClosedEmbedding j) (hj' : ∀ p : v.Domain,
      (fun q : ℂ × ℂ => j ((chartAt ℂ p).symm q.1) - j ((chartAt ℂ p).symm q.2)) =Θ[
        𝓝 (chartAt ℂ p p, chartAt ℂ p p)] fun q => q.1 - q.2)
    (hC : 5 * K ^ 4 + K * (3 * K + Real.exp (2 * K * δ)) ≤ C) (ht : 8 * K ^ 6 * C * t < R)
    {b : v.Domain → ℝ} (hw : IsNear ι v w b)
    (hq : IsGraphEquation ι G α J.1 v e δ t c (ambientDifference ι v w)
      (fun z => ∑ i, κ i • ambientVector ι (v.map z).2 (τ i z)) U)
    (hχ : ∀ z ∈ immersedPart v, IsGraphSolution ι G α J.1 v e j Z (R / K) R c
      (ambientDifference ι v w) (fun z => ∑ i, κ i • ambientVector ι (v.map z).2 (τ i z)) z
        (χ z) (f z))
    (hχ' : ∀ x ∈ v.interior \ immersedPart v, χ x = x ∧ f x = U x) :
    IsCarried (moved E v (motion α J.1 v e τ f κ)) (Parametrisation.shift { v with map := w } c)
      χ := by
  have hK0 : 0 < K := zero_lt_one.trans_le h.isLineAddition.one_le
  have h1 (z : v.Domain) (hz : z ∈ v.interior) : χ z ∈ v.interior ∧
      ((w (χ z)).1 + c, (w (χ z)).2) = (moved E v (motion α J.1 v e τ f κ)).map z := by
    by_cases hzi : z ∈ immersedPart v
    · obtain ⟨b, l, hb, -⟩ := h.hasBox z hzi
      obtain ⟨ξ, h1, h2⟩ := hb.exists_eq
        ((mul_div_cancel₀ R hK0.ne').trans_lt (h.radius_lt_one hR)) (hχ z hzi).isClose
      rw [mul_div_cancel₀ R hK0.ne'] at h1
      have h3 := hb.mapsTo (mem_ball_zero_iff.2 (h1.trans (h.radius_lt_one hR)))
      rw [h.coe_eq, compl_compl, h2] at h3
      exact ⟨h3.1, map_eq_moved h.isLineAddition hι1 (hχ z hzi).apply_eq⟩
    · obtain ⟨h2, h3⟩ := hχ' z ⟨hz, hzi⟩
      refine ⟨h2.symm ▸ hz, map_eq_moved h.isLineAddition hι1 ?_⟩
      rw [h2, h3]
      exact hq.apply_eq z ⟨hz, hzi⟩
  have h0 (z : v.Domain) (hz : z ∈ immersedPart (moved E v (motion α J.1 v e τ f κ))) :
      z ∈ immersedPart v := by
    by_contra hzi
    have hz' : z ∈ v.interior := hz.1
    have h2 : curveDeriv v z = 0 := by
      by_contra h0
      exact hzi ⟨hz', injective_curveDeriv hα (hv.2.2.2.2.2.1 z hz') h0⟩
    have h3 : z ∈ Z := by
      rw [← Finset.mem_coe, h.coe_eq]
      exact hzi
    obtain ⟨h4, h5⟩ := isBigO_of_isClose hj (hj' z) h3 (hχ' z ⟨hz', hzi⟩).1
      ((eventually_mem_immersedPart_of_mem hα hv hz').mono fun y hy => (hχ y hy).isClose)
    have h6 : curveDeriv (moved E v (motion α J.1 v e τ f κ)) z = 0 :=
      hw.curveDeriv_eq_zero hι hι2 h.contMDiffOn h.isOpen hz' h2 h4 (hχ' z ⟨hz', hzi⟩).1 h5
        (c := c) (by
          filter_upwards [h.isOpen.mem_nhds hz'] with y hy using (h1 y hy).2.symm)
    exact one_ne_zero (hz.2 (a₁ := (1 : ℂ)) (a₂ := 0) (by rw [h6]; rfl))
  exact ⟨fun z hz => (h1 z hz).1, fun z hz =>
    (h.contMDiffAt_solution hR hE hι hC ht hq hj.continuous hχ (h0 z hz)).1,
      fun z hz => (h1 z hz).2⟩

/-- The solutions are small functions. -/
theorem HasGraphBounds.isSmallFunction (h : HasGraphBounds ι E G P α J.1 v e j Z B K ρ δ)
    (hR : IsSmallRadius K ρ R) (hE : IsLocalAddition E)
    (hι : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ ι) (hj : Continuous j)
    (hC : 5 * K ^ 4 + K * (3 * K + Real.exp (2 * K * δ)) ≤ C) (ht : 8 * K ^ 6 * C * t < R)
    {D m : v.Domain → ℝ × EuclideanSpace ℝ (Fin N)} (hq : IsGraphEquation ι G α J.1 v e δ t c D m U)
    (hχ : ∀ z ∈ immersedPart v, IsGraphSolution ι G α J.1 v e j Z (R / K) R c D m z (χ z) (f z))
    {C' : ℝ} (hC' : 0 ≤ C')
    (hM : ∀ x w, ‖ambientVector ι x w‖ ≤ C' * metricLength α J.1 x w) :
    IsSmallFunction α J.1 v ((26 * K ^ 11 * C * (1 + C') * t) • heightWeight v δ) f := by
  have hK1 := h.isLineAddition.one_le
  have hK0 := zero_le_one.trans hK1
  have hC0 := zero_le_one.trans (h.one_le_constant hC)
  have ht0 := (abs_nonneg c).trans hq.abs_le
  have h1 (z : v.Domain) (hz : z ∈ immersedPart v) :=
    h.contMDiffAt_solution hR hE hι hC ht hq hj hχ hz
  have h2 (z : v.Domain) : 0 ≤ t * heightWeight v δ z := mul_nonneg ht0 (Real.exp_pos _).le
  refine ⟨fun z hz => (h1 z hz).2.1.contMDiffWithinAt, fun z hz => (h1 z hz).2.2.1.trans ?_,
    fun z a hz => ((h1 z hz).2.2.2 a).trans ?_⟩
  · calc 3 * K ^ 5 * C * (t * heightWeight v δ z) =
        3 * K ^ 5 * C * 1 * (t * heightWeight v δ z) := by ring
      _ ≤ 26 * K ^ 11 * C * (1 + C') * (t * heightWeight v δ z) := by
        have := h2 z
        gcongr
        · norm_num
        · norm_num
        · linarith
      _ = _ := by rw [Pi.smul_apply, smul_eq_mul]; ring
  · have h3 : 0 ≤ metricLength α J.1 (v.map z).2 (curveDeriv v z a) := Real.sqrt_nonneg _
    calc _ ≤ 26 * K ^ 11 * C * (t * heightWeight v δ z) *
          ((1 + C') * metricLength α J.1 (v.map z).2 (curveDeriv v z a)) := by
          have := h2 z
          gcongr
          exact (hM _ _).trans (by gcongr; linarith)
      _ = _ := by rw [Pi.smul_apply, smul_eq_mul]; ring

end FarFloer.Taubes
