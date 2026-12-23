/-
Frames of the normal bundles of immersed holomorphic curves.
-/
import Canon.Lemmas.FloerApplications.Taubes.Frames.Framings
import Canon.Lemmas.FloerApplications.Taubes.Frames.LineDegree
import Canon.Lemmas.FloerApplications.Taubes.Frames.LineFrame
import Canon.Lemmas.FloerApplications.Taubes.Frames.OrbitLoop
import Canon.Lemmas.FloerApplications.Taubes.Frames.Potential
import Canon.Lemmas.FloerApplications.Taubes.Frames.Punctures
import Canon.Lemmas.FloerApplications.Taubes.Frames.VectorField
import Canon.Lemmas.FloerApplications.Taubes.Regularity.EndFrames

/-!
# Framed curves

Every immersed holomorphic curve has a frame of its normal bundle and a vector field without zeros,
in which the normal operator acts on functions, with nondegenerate limits at the punctures.

## Main results

* `FarFloer.Taubes.IsEndFrame.exists_flow`: the orbits at the ends and their linearised flows.
* `FarFloer.Taubes.IsEndFrame.exists_isLineFrame`: a frame and a vector field.
* `FarFloer.Taubes.exists_isFramedCurve`: immersed curves are framed.
* `FarFloer.Taubes.IsFramedCurve.isTransverseFrame`: their frames are transverse.
* `FarFloer.Taubes.IsFramedCurve.isCriticalFamily`: they need no sections at critical points.
-/

universe u

open Complex EmbeddedContact Filter Manifold3 Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {v : Parametrisation M} {σ : v.Domain → ℤˣ}
  {ψ : (x : M) → TangentSpace (𝓡 3) x}

/-- **The orbits at the ends of a curve**, with their linearised flows in a frame. -/
theorem IsEndFrame.exists_flow [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J) (h : IsEndFrame α J v σ ψ)
    {C : v.Domain → Set M} {m : v.Domain → ℕ}
    (hC : ∀ p ∈ v.punctures, v.IsEnd α p (σ p) (C p) (m p) ∧
      IsFrameOn α ψ (C p) ∧ ∀ y ∈ C p, Manifold.extDeriv (𝓡 3) α y ![ψ y, J y (ψ y)] = 1) :
    ∃ (φ : ℝ → M → M) (x : v.Domain → M) (τ θ : v.Domain → ℝ) (i : v.Domain → ℤ), IsReebFlow α φ ∧
      (∀ p ∈ v.punctures, 0 < τ p ∧ φ (τ p) (x p) = x p ∧ ∀ W ∈ 𝓝ˢ (diagonal M),
        ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t : ℝ,
          ((v.map (v.endPoint p (σ p) (r, t))).2, φ (τ p * (t + θ p)) (x p)) ∈ W) ∧
      ∀ p ∈ v.punctures, HasOrbitIndex α J ψ (C p) (m p) (i p) ∧
        HasLoopIndex (asymptoticPotential α J ψ φ (x p) (τ p)) (i p) := by
  obtain ⟨φ, hφ, -⟩ := id hn
  have hx (p : v.Domain) : ∃ (γ : ℝ → M) (T θ : ℝ) (i : ℤ), p ∈ v.punctures →
      IsReebOrbit α γ T ∧ range γ = C p ∧ HasOrbitIndex α J ψ (C p) (m p) i ∧
        ∀ W ∈ 𝓝ˢ (diagonal M), ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t : ℝ,
          ((v.map (v.endPoint p (σ p) (r, t))).2, φ (m p * T * (t + θ)) (γ 0)) ∈ W := by
    by_cases hp : p ∈ v.punctures
    · obtain ⟨hm, γ, T, c, hγ, hγC, -, hW⟩ := (hC p hp).1
      obtain ⟨i, hi⟩ := exists_hasOrbitIndex hα hn hJ h.contMDiff ⟨γ, T, hγ, hγC⟩ (hC p hp).2.1 hm
      refine ⟨γ, T, c / (m p * T), i, fun _ => ⟨hγ, hγC, hi, fun W hWd => (hW W hWd).mono
        fun r hr t => ?_⟩⟩
      have h0 : (m p : ℝ) * T ≠ 0 := (mul_pos (Nat.cast_pos.2 hm) hγ.1).ne'
      rw [flow_trajectory hα hφ hγ.2.1, add_zero, mul_add, mul_div_cancel₀ _ h0, add_comm]
      exact hr t
    · exact ⟨fun _ => (v.map p).2, 0, 0, 0, fun h => (hp h).elim⟩
  choose γ T θ i hx using hx
  refine ⟨φ, fun p => γ p 0, fun p => m p * T p, θ, i, hφ, fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨hγ, hγC, hi, hW⟩ := hx p hp
    refine ⟨mul_pos (Nat.cast_pos.2 hi.1) hγ.1, ?_, hW⟩
    rw [flow_trajectory hα hφ hγ.2.1, add_zero, (hγ.2.2.1.nat_mul (m p)).eq]
  · obtain ⟨hγ, hγC, hi, -⟩ := hx p hp
    have h1 : (fun t => φ t (γ p 0)) = γ p := funext fun t => by
      rw [flow_trajectory hα hφ hγ.2.1, add_zero]
    exact ⟨hi, hasLoopIndex_asymptoticPotential hα hn hJ h.contMDiff h.contact_apply hφ (h1 ▸ hγ)
      (by rw [h1, hγC]; exact (hC p hp).2.2) (by rwa [h1, hγC])⟩

/-- **Frames of the normal bundle and vector fields.** -/
theorem IsEndFrame.exists_isLineFrame [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J) (hv : v.IsCurve α J)
    (hi : ∀ z ∈ v.interior, Function.Injective (curveDeriv v z)) (h : IsEndFrame α J v σ ψ) :
    ∃ k e l X, IsLineFrame α J ψ v (normalPart α J v) σ k e ∧ IsSurfaceField v σ l X := by
  obtain ⟨C, m, hC⟩ := h.exists_isFrameOn
  have key {Q} (hQ : IsLineField α J v Q)
      (h0 : ∀ p ∈ v.punctures, ∀ᶠ z in 𝓝[≠] p, Q z (0, ψ (v.map z).2) ≠ 0) :
      ∃ k e, IsLineFrame α J ψ v Q σ k e := by
    obtain ⟨n, hd⟩ := exists_hasLineDegree hα hJ hv hQ h.contMDiff h0
    obtain ⟨k, e, he, -⟩ := hd.exists_isLineFrame hα hJ hv (punctures_nonempty hα hJ hv) hQ σ
    exact ⟨k, e, he⟩
  have h0 (p) (hp : p ∈ v.punctures) := eventually_parts_ne_zero hα hn hJ hv h.contMDiff
    h.contact_apply hp (hC p hp).1 (hC p hp).2.1
  obtain ⟨k, e, he⟩ := key (isLineField_normalPart hα hJ hv hi) fun p hp =>
    (h0 p hp).mono fun _ h => h.1
  obtain ⟨k', e', he'⟩ := key (isLineField_contactPart hα hJ) fun p hp =>
    (h0 p hp).mono fun _ h => h.2
  obtain ⟨X, hX⟩ := exists_isSurfaceField hα hn hJ hv hi
    (fun p hp => ⟨(hC p hp).1, (hC p hp).2.1⟩) h.contMDiff h.contact_apply he he'
  exact ⟨k, e, _, X, he, hX⟩

/-- **Framed curves.**  Every immersed curve has a frame of its normal bundle and a vector field. -/
theorem exists_isFramedCurve [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J) (hv : v.IsCurve α J)
    (hi : ∀ z ∈ v.interior, Function.Injective (curveDeriv v z)) :
    ∃ σ l e X T A, IsFramedCurve α J v σ l e X T A := by
  obtain ⟨σ, ψ, h⟩ := exists_isEndFrame hα hn hJ hv
  obtain ⟨C, m, hC⟩ := h.exists_isFrameOn
  obtain ⟨φ, x, τ, θ, i, hφ, hx, hA⟩ := h.exists_flow hα hn hJ hC
  obtain ⟨k, e, l, X, he, hX⟩ := h.exists_isLineFrame hα hn hJ hv hi
  obtain ⟨T, hT, hTf⟩ := exists_isSurfacePotential_normalOperator hα hn hJ hv hi
    (fun p hp => ⟨(hC p hp).1, (hC p hp).2.2⟩) h.contMDiff h.contact_apply he hX hφ hx
  refine ⟨σ, _, e, X, T, _, hv, hi, ⟨ψ, k, h, he⟩, hX, hT, fun p hp =>
    (hasLoopIndex_turnedLoop (hA p hp).2 (k p) (θ p)).2.1, fun f hf => (hTf 0 f hf).trans ?_⟩
  have h0 (L : ℂ →L[ℝ] ℂ) : ((0 : ℝ) / 2) • L = 0 := by
    ext1 w
    simp
  exact congrArg (fun T => frameForm α J v e X (surfaceOperator v X T f))
    (funext fun z => (congrArg (T z - ·) (h0 _)).trans (sub_zero _))

variable {l : v.Domain → ℤ} {e : v.Domain → ℝ × Space} {X : v.Domain → ℂ}
  {T : v.Domain → ℂ →L[ℝ] ℂ} {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ}

/-- A framed curve has a transverse frame. -/
theorem IsFramedCurve.isTransverseFrame (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hv : IsFramedCurve α J v σ l e X T A) : IsTransverseFrame α J v σ l e X T A := by
  obtain ⟨ψ, k, hψ, he⟩ := hv.exists_isLineFrame
  refine ⟨hv.isCurve, he.isSmoothAlong, fun z hz => ?_, fun z₀ hz₀ =>
    (hz₀.2 ⟨hz₀.1, hv.injective_curveDeriv z₀ hz₀.1⟩).elim, ⟨ψ, k, hψ, he.eventually_eq⟩,
    hv.isSurfaceField, hv.isSurfacePotential, hv.isNondegeneratePotential, fun f hf z hz => ?_⟩
  · rw [he.apply_eq z hz.1]
    exact he.ne_zero z hz.1
  · have h := congrArg (fun q : FormAlong fun _ : Unit => v => q () z (X z))
      (hv.normalOperator_eq f hf)
    rw [frameForm_apply (hv.isSurfaceField.ne_zero z hz.1)] at h
    have h1 : normalOperator α J (fun _ : Unit => v) 0 (frameSection α J v e f) () z (X z) =
        normalPart α J v z (linearisedEquation α J v (frameSection α J v e f ()) z (X z)) := by
      have h2 : z ∉ v.punctures := hz.1
      simp [normalOperator, normalEquation, h2]
    rw [sectionVariation, normalQuotient, ← h1, h, he.apply_eq z hz.1, ← quotientMap_apply,
      quotientMap_complexLine hα hJ, quotientMap_self hα hJ _ (he.ne_zero z hz.1), mul_one]

/-- An immersed curve needs no sections at critical points. -/
theorem IsFramedCurve.isCriticalFamily (hv : IsFramedCurve α J v σ l e X T A) :
    IsCriticalFamily α J v e X (k := 0) Fin.elim0 where
  isSmoothAlong i := i.elim0
  tsupport_subset i := i.elim0
  isPullbackAt i := i.elim0
  contMDiff_sectionVariation i := i.elim0
  exists_eq _ := ⟨0, 0, fun z hz => absurd ⟨hz.1, hv.injective_curveDeriv z hz.1⟩ hz.2⟩

end FarFloer.Taubes
