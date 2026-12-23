/-
The values of a domain at points of a band beside its circle and at pushes of the circle.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Match.CrossingValue
import Canon.Lemmas.FloerAnalysis.SURG.TriangleTransverse

/-!
# Points beside a circle in its band

Let a band have a circle of a family as its core and a field point to one side of the circle.
Near a point off the other circles, the points of the band at small heights on that side have the
value of the pushes by small positive times, and those on the other side that of the pushes back.

## Main result

* `FloerTheory.NegativeDefinite.eventually_band_eq_push`: the two values.
-/

noncomputable section

open Set Function Filter Topology HeegaardFloer HeegaardFloer.CurveFamily Manifold3
  FloerAnalysis FloerAnalysis.TransverseField FloerAnalysis.Isotopy
open scoped Manifold ContDiff Real ComplexConjugate

namespace FloerTheory.NegativeDefinite

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {e : Fin d → Circle → S} {T : Set S} {P : S → ℤ} {Φ : ℝ → S → S} {V : S → ℂ}

/-- **The pushes and the points of the band.**  For small heights `y` and times `s` the value at
height `σ y` over `θ` is that at the push by `s` when `σ` has the sign of the side of the field
in the band, and the value at height `-σ y` is that at the push by `-s`. -/
theorem eventually_band_eq_push (hΦ : IsPush Φ V) (he : IsCurveFamily e) {se : Fin d → ℝ}
    (hPe : PointsTo e se V) (hT : IsClosed T)
    (hP : ∀ K : Set S, IsPreconnected K → K ⊆ ((⋃ k, range (e k)) ∪ T)ᶜ →
      ∀ p ∈ K, ∀ q ∈ K, P p = P q)
    {i : Fin d} {θ : ℝ} (hout : e i (Circle.exp θ) ∉ T) {G : ℝ × ℝ → S} (hG : IsBand G)
    (hG₀ : ∀ t, e i (Circle.exp t) = G (t, 0)) {o : ℤ}
    (hor : 0 < (o : ℝ) * (conj (bandDeriv G (θ, 0) (1, 0)) * bandDeriv G (θ, 0) (0, 1)).im)
    {σ : ℝ} (hσ : 0 < σ * o * se i) :
    ∀ᶠ r in (𝓝[>] (0 : ℝ)) ×ˢ (𝓝[>] (0 : ℝ)),
      P (G (θ, σ * r.2)) = P (Φ r.1 (e i (Circle.exp θ))) ∧
        P (G (θ, -(σ * r.2))) = P (Φ (-r.1) (e i (Circle.exp θ))) := by
  set x := e i (Circle.exp θ) with hx
  have hcl : IsClosed (⋃ k, range (e k)) :=
    isClosed_iUnion_of_finite fun k => (isCompact_range (he.continuous k)).isClosed
  -- near the point the function is constant off the circle
  have hf : ∀ᶠ y in 𝓝 x, y ∉ range (e i) → ∀ᶠ z in 𝓝 y, P z = P y := by
    have hoth : ∀ᶠ y in 𝓝 x, y ∉ T ∧ ∀ k, k ≠ i → y ∉ range (e k) := by
      refine (hT.isOpen_compl.eventually_mem hout).and (eventually_all.2 fun k => ?_)
      by_cases hk : k = i
      · exact Eventually.of_forall fun y h => absurd hk h
      · filter_upwards [(isCompact_range (he.continuous k)).isClosed.isOpen_compl.eventually_mem
          (Set.disjoint_right.1 (he.disjoint hk) (mem_range_self _))] with y hy _ using hy
    filter_upwards [hoth] with y hy hyi
    have hyC : y ∉ (⋃ k, range (e k)) ∪ T := fun h => h.elim (fun h => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 h
      by_cases hki : k = i
      · exact hyi (hki ▸ hk)
      · exact hy.2 k hki hk) hy.1
    obtain ⟨K, hK, hKC, hKc⟩ : ∃ K ∈ 𝓝 y, K ⊆ ((⋃ k, range (e k)) ∪ T)ᶜ ∧ IsPreconnected K := by
      have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
      obtain ⟨K, ⟨hKo, hyK, hKc⟩, hKC⟩ :=
        (LocallyConnectedSpace.open_connected_basis y).mem_iff.1
          ((hcl.union hT).isOpen_compl.mem_nhds hyC)
      exact ⟨K, hKo.mem_nhds hyK, hKC, hKc.isPreconnected⟩
    filter_upwards [hK] with z hz using hP K hKc hKC z hz y (mem_of_mem_nhds hK)
  -- the two sides
  obtain ⟨L, R, hLR⟩ := exists_sides (x₀ := x) (he.injective i) (he.contMDiff i)
    (he.velocity_ne_zero i) (mem_chart_source ℂ x) hf
  obtain ⟨-, hsd⟩ := hLR.self_of_nhds
  have hvel : coordVelocity (e i) x (Circle.exp θ) = velocity (e i) (Circle.exp θ) := by
    rw [coordVelocity, tangentCoordChange_self (mem_extChartAt_source _)]
  rw [hvel] at hsd
  set v := velocity (e i) (Circle.exp θ) with hv
  have hB : v = bandDeriv G (θ, 0) (1, 0) :=
    Surgery.TriangleFrame.velocity_eq_bandDeriv (q := fun t => (t, (0 : ℝ))) (he.contMDiff i)
      (hG.contMDiff.mdifferentiableAt (by simp))
      ((hasDerivAt_id θ).prodMk (hasDerivAt_const θ (0 : ℝ))) hG₀
  -- the paths into the band
  have hpath : ∀ c : ℝ, ContinuousAt (fun r : ℝ => G (θ, c * r)) 0 ∧
      HasDerivAt (fun r : ℝ => chartAt ℂ x (G (θ, c * r)))
        (c • bandDeriv G (θ, 0) (0, 1)) 0 := fun c => by
    set f : ℝ → S := fun r => G (θ, c * r) with hf
    have hq : HasDerivAt (fun r : ℝ => (θ, c * r)) ((0 : ℝ), c) 0 :=
      (hasDerivAt_const (0 : ℝ) θ).prodMk (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul c)
    have hf0 : f 0 = x := by simp [hf, hx, hG₀]
    have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) f 0 :=
      (hG.contMDiff.mdifferentiableAt (by simp)).comp (0 : ℝ)
        hq.differentiableAt.mdifferentiableAt
    refine ⟨hmd.continuousAt, ?_⟩
    have hd := hmd.hasMFDerivAt.2
    simp only [writtenInExtChartAt, extChartAt, modelWithCornersSelf_coe, chartAt_self_eq,
      OpenPartialHomeomorph.extend, OpenPartialHomeomorph.refl_partialEquiv, range_id,
      modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, OpenPartialHomeomorph.toFun_eq_coe, hf0] at hd
    obtain ⟨L, hL, hL1⟩ : ∃ L : ℝ →L[ℝ] ℂ, HasFDerivAt (fun r : ℝ => chartAt ℂ x (f r)) L 0 ∧
        L 1 = curveVelocity f 0 := ⟨_, hasFDerivWithinAt_univ.1 hd, rfl⟩
    refine hL.hasDerivAt.congr_deriv (hL1.trans ?_)
    rw [show f = G ∘ fun r : ℝ => (θ, c * r) from rfl,
      Surgery.curveVelocity_comp (G := G) (q := fun r : ℝ => (θ, c * r))
      (hG.contMDiff.mdifferentiableAt (by simp)) hq EventuallyEq.rfl]
    have h1 : ((0 : ℝ), c) = c • ((0 : ℝ), (1 : ℝ)) := by simp
    show bandDeriv G (θ, c * 0) (0, c) = _
    rw [mul_zero, h1, map_smul]
  have himB : ∀ c : ℝ, (conj v * (c • bandDeriv G (θ, 0) (0, 1))).im =
      c * (conj v * bandDeriv G (θ, 0) (0, 1)).im := fun c => by
    rw [mul_smul_comm, Complex.smul_im, smul_eq_mul]
  rw [← hB] at hor
  set J := (conj v * bandDeriv G (θ, 0) (0, 1)).im
  -- the push
  have hPush : ∀ c : ℝ, ContinuousAt (fun r : ℝ => Φ (c * r) x) 0 ∧
      HasDerivAt (fun r : ℝ => chartAt ℂ x (Φ (c * r) x)) (c • V x) 0 := fun c => by
    refine ⟨(hΦ.continuous.comp (by fun_prop : Continuous fun r : ℝ => (c * r, x))).continuousAt,
      ?_⟩
    exact (hasDerivAt_chartAt_push hΦ x).scomp_of_eq (0 : ℝ)
      (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul c) (by simp)
  have hV := hPe i (Circle.exp θ)
  rw [← hv, ← hx] at hV
  obtain ⟨c, hc, hc0⟩ : ∃ c : ℝ, (c = 1 ∨ c = -1) ∧ 0 < c * se i := by
    rcases lt_or_gt_of_ne (show se i ≠ 0 from fun h => by simp [h] at hσ) with h | h
    exacts [⟨-1, Or.inr rfl, by linarith⟩, ⟨1, Or.inl rfl, by linarith⟩]
  have hcV : 0 < (conj v * (c • V x)).im := by
    rw [mul_smul_comm, Complex.smul_im, smul_eq_mul]
    have h1 := mul_pos hc0 hV
    have h2 : c * se i * (se i * (conj v * V x).im) = c * (conj v * V x).im * se i ^ 2 := by ring
    exact pos_of_mul_pos_left (h2 ▸ h1) (sq_nonneg _)
  have hcG : 0 < (conj v * ((c * σ) • bandDeriv G (θ, 0) (0, 1))).im := by
    rw [himB]
    have h1 : 0 < σ * o * se i * (c * se i) * (o * J) := mul_pos (mul_pos hσ hc0) hor
    have h2 : σ * o * se i * (c * se i) * (o * J) = c * σ * J * (o * se i) ^ 2 := by ring
    exact pos_of_mul_pos_left (h2 ▸ h1) (sq_nonneg _)
  obtain ⟨hPc, hPd⟩ := hPush c
  obtain ⟨hGc, hGd⟩ := hpath (c * σ)
  have e₁ := hsd (fun r => Φ (c * r) x) (by simp [hΦ.apply_zero, hx]) hPc _ hPd hcV
  have e₂ := hsd (fun r => G (θ, c * σ * r)) (by simp [hG₀]) hGc _ hGd hcG
  filter_upwards [e₁.prod_mk e₂] with r hr
  obtain ⟨⟨-, -, a₁, a₂⟩, -, -, b₁, b₂⟩ := hr
  rcases hc with rfl | rfl <;> simp only [one_mul, neg_mul, mul_neg, neg_neg] at a₁ a₂ b₁ b₂
  · exact ⟨b₁.trans a₁.symm, b₂.trans a₂.symm⟩
  · exact ⟨b₂.trans a₂.symm, b₁.trans a₁.symm⟩

end FloerTheory.NegativeDefinite

end
