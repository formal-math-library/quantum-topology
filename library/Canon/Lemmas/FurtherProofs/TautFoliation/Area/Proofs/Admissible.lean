/-
A diagram with an area form that is exact along its circles is admissible.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.KernelDomains
import Canon.Lemmas.FloerAnalysis.HS.CrossingPaths
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.PeriodicIndex
import Canon.Lemmas.FloerAnalysis.MOV.Diagrams
import Canon.Lemmas.FloerAnalysis.Stab.CrossingCharts
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Action

/-!
# Admissibility from areas

A periodic domain has one jump along each circle.  So if a one-form `η` has a primitive along the
circles, the boundary terms of a periodic domain `f` vanish.  When `f` and `dη` are non-negative off
the regions of the basepoints, `f` vanishes wherever `dη` does not.  If such places join all the
basepoints, this leaves only `f = 0`.

## Main results

* `FurtherProofs.TautFoliation.mul_extDeriv_eq_zero_of_isPeriodicDomain`
* `FurtherProofs.TautFoliation.isAdmissible_of_joined`
-/

open MeasureTheory Set Filter Topology Manifold FloerAnalysis HeegaardFloer
  HeegaardFloer.CurveFamily Manifold3
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.TautFoliation

/-- A function with one jump along each of the curves has no boundary terms for a form that has a
primitive along them. -/
theorem IsPrimitiveAlong.edgeIntegral_eq_zero {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {d : ℕ} {c : Fin d → Circle → S} (hc : IsCurveFamily c)
    {η : (x : S) → TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℝ} (hη : IsSmoothForm 𝓘(ℝ, ℂ) η)
    {A : S → ℝ} (hA : IsPrimitiveAlong c η A) {N : Set S} {k : Fin d}
    (hN : (range (c k) ∩ N).Finite) {f : S → ℤ} {n : ℤ}
    (h : ∀ θ, c k (Circle.exp θ) ∉ N → HasJump f (c k) θ n) :
    edgeIntegral f (c k) η = 0 := by
  have h1 : edgeIntegral f (c k) η = ∫ θ in (0 : ℝ)..2 * π,
      (n : ℝ) * η (c k (Circle.exp θ)) fun _ => velocity (c k) (Circle.exp θ) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1
      ((countable_angles (hc.injective k) hN).measure_zero volume)] with θ hθ _
    rw [arcJump_eq (h θ fun hj => hθ ⟨⟨_, rfl⟩, hj⟩)]
  rw [h1, intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ _ => hA k θ) ((continuous_velocity (hc.contMDiff k) hη).intervalIntegrable _ _),
    Circle.exp_two_pi, Circle.exp_zero, sub_self, mul_zero]

variable {D : PointedDiagram} {η : (x : D.Surface) → TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℝ}
  (hη : IsSmoothForm 𝓘(ℝ, ℂ) η)
  (hpos : ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper),
    (∀ m, D.w m ∉ connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) p) →
      0 ≤ extDeriv 𝓘(ℝ, ℂ) η p ![(1 : ℂ), Complex.I])
  {A B : D.Surface → ℝ} (hA : IsPrimitiveAlong D.lower η A) (hB : IsPrimitiveAlong D.upper η B)

include hη hpos hA hB

/-- A non-negative periodic domain vanishes wherever the area form does not. -/
theorem mul_extDeriv_eq_zero_of_isPeriodicDomain {f : D.Surface → ℤ}
    (hf : IsPeriodicDomain univ (circleSet D.lower) (circleSet D.upper) (range D.w) f)
    (h0 : ∀ p ∈ univ \ (circleSet D.lower ∪ circleSet D.upper), 0 ≤ f p) {p : D.Surface}
    (hp : p ∉ circleSet D.lower ∪ circleSet D.upper) :
    f p * extDeriv 𝓘(ℝ, ℂ) η p ![(1 : ℂ), Complex.I] = 0 := by
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  have ha := D.isCurveFamily_lower
  have hb := D.isCurveFamily_upper
  have hs := isSplit_of_isPeriodicDomain (isClosed_iUnion_of_finite ha.isClosed_range)
    (isClosed_iUnion_of_finite hb.isClosed_range) (fun p hp => D.exists_isCrossingChart hp) hf
  choose x hx using FloerTheory.TorsionNonvanishing.exists_hasJump_of_isSplit ha hb D.crosses hs
  choose y hy using FloerTheory.TorsionNonvanishing.exists_hasJump_of_isSplit hb ha
    (MOV.crosses_symm D.crosses) (f := f) fun p => by
      obtain ⟨U, hU, hpU, G, H, hG, hH, hGH⟩ := hs p
      exact ⟨U, hU, hpU, H, G, hH, hG, fun w hw => (hGH w ⟨hw.1, fun e => hw.2
        (e.elim Or.inr Or.inl)⟩).trans (add_comm _ _)⟩
  have hfin := finite_curves_inter ha hb D.crosses
  have hreg := hf.1
  rw [← compl_eq_univ_sdiff] at hreg
  refine mul_extDeriv_eq_zero ha hb D.crosses (fun k => (D.lower_isSmoothEmbedding k).contMDiff)
    (fun k => (D.upper_isSmoothEmbedding k).contMDiff) (f := f)
    (fun p hp => HS.eventually_eq_of_components ((isClosed_iUnion_of_finite ha.isClosed_range).union
      (isClosed_iUnion_of_finite hb.isClosed_range)) hreg hp) hη (fun p hp => ?_) ?_ hp
  · by_cases h : f p = 0
    · simp [h]
    · exact mul_nonneg (by exact_mod_cast h0 p ⟨mem_univ p, hp⟩)
        (hpos p hp fun m hm => h (by rw [← hreg p hp _ hm, hf.2.1 _ ⟨m, rfl⟩]))
  · rw [Finset.sum_eq_zero fun k _ => hA.edgeIntegral_eq_zero ha hη
        (hfin.subset (inter_subset_inter_left _ (subset_iUnion (fun j => range (D.lower j)) k)))
        (hx k), Finset.sum_eq_zero fun k _ => hB.edgeIntegral_eq_zero hb hη
        (hfin.subset (inter_comm _ _ ▸
          inter_subset_inter_right _ (subset_iUnion (fun j => range (D.upper j)) k))) (hy k),
        add_zero]

/-- **Admissibility from areas.**  A diagram of a manifold all whose maps to the circle have
logarithms is admissible if it has a one-form with primitives along the circles and with a
non-negative area form off the regions of the basepoints, which is positive at points that join all
the basepoints. -/
theorem isAdmissible_of_joined {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (hD : D.IsDiagramOf o)
    (hM : ∀ u : C(M, Circle), Bruschlinsky.IsNull u)
    (hj : ∀ m m', Relation.EqvGen (fun m m' =>
      ∃ p ∈ connectedComponentIn (circleSet D.lower)ᶜ (D.w m),
        p ∈ connectedComponentIn (circleSet D.upper)ᶜ (D.w m') ∧
          0 < extDeriv 𝓘(ℝ, ℂ) η p ![(1 : ℂ), Complex.I]) m m') : D.IsAdmissible := by
  intro f hf h0 y hy
  obtain ⟨r, a, c, hr, ha, hc, hac⟩ := Link.exists_surface_potentials hD hM hf
  have hw : ∀ m, a (D.w m) = c (D.w m) := fun m => by
    have := hac _ (D.w_notMem m)
    rw [hf.2.1 _ (mem_range_self m), Int.cast_zero, mul_zero] at this
    exact sub_eq_zero.1 this.symm
  have hpre : ∀ {γ : Fin D.d → Circle → D.Surface} {b : D.Surface → ℝ}, (∀ T : Set D.Surface,
      IsPreconnected T → T ⊆ (circleSet γ)ᶜ → ∀ p ∈ T, ∀ q ∈ T, b p = b q) → ∀ x p : D.Surface,
      x ∉ circleSet γ → p ∈ connectedComponentIn (circleSet γ)ᶜ x → b p = b x :=
    fun h _ _ hx hp => h _ isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) _
      hp _ (mem_connectedComponentIn hx)
  have hv : ∀ m m', a (D.w m) = a (D.w m') := fun m m' => by
    induction hj m m' with
    | rel m m' h =>
      obtain ⟨p, h1, h2, h3⟩ := h
      have hp : p ∉ circleSet D.lower ∪ circleSet D.upper := fun h => h.elim
        (connectedComponentIn_subset _ _ h1) (connectedComponentIn_subset _ _ h2)
      have h4 := (mul_eq_zero.1
        (mul_extDeriv_eq_zero_of_isPeriodicDomain hη hpos hA hB hf h0 hp)).resolve_right h3.ne'
      have h5 := hac p hp
      rw [h4, mul_zero, hpre ha _ _ (fun h => D.w_notMem m (Or.inl h)) h1,
        hpre hc _ _ (fun h => D.w_notMem m' (Or.inr h)) h2, ← hw] at h5
      exact sub_eq_zero.1 h5.symm
    | refl => rfl
    | symm _ _ _ h => exact h.symm
    | trans _ _ _ _ _ h h' => exact h.trans h'
  obtain ⟨m, hm, -⟩ := D.lower_component y fun h => hy.2 (Or.inl h)
  obtain ⟨m', hm', -⟩ := D.upper_component y fun h => hy.2 (Or.inr h)
  have h1 := hac y hy.2
  rw [← hpre ha _ _ (fun h => hy.2 (Or.inl h)) hm,
    ← hpre hc _ _ (fun h => hy.2 (Or.inr h)) hm', ← hw, hv m m', sub_self] at h1
  exact_mod_cast (mul_eq_zero.1 h1).resolve_left hr

end FurtherProofs.TautFoliation
