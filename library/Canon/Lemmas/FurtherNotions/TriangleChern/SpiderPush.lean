/-
The dual spider number of a triangle by pushes of a vertex and of an edge.
-/
import Canon.Lemmas.FurtherNotions.TriangleChern.SpiderLegs

/-!
# Dual spider numbers by pushes

Let a push of the surface follow a field that points to the left of all circles.  The dual spider
number of a triangle and a triply periodic domain is the value of the domain at the vertex between
the first and the third edge, pushed backwards, less the full turns of the second family, weighted
by the domain, against the third edge pushed backwards.  Pushing forwards instead adds the sum of
the coefficients of the boundary of the domain.

## Main results

* `FurtherNotions.TriangleChern.IsDualSpiderNumber.eventually_eq_push`: both formulas.
-/

noncomputable section

open Set Metric Filter HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.ModelDisk
  SymmetricProductSpace FloerAnalysis FloerAnalysis.IND FloerAnalysis.TransverseField
  FloerTheory.NegativeDefinite
open scoped Manifold ContDiff Topology Real ComplexConjugate

namespace FurtherNotions.TriangleChern

/-- A statement on pairs of small positive numbers holds for small `t` and smaller `s`. -/
theorem eventually_eventually_of_exists {p : ℝ → ℝ → Prop}
    (h : ∃ ε > 0, ∀ s ∈ Ioo 0 ε, ∀ t ∈ Ioo 0 ε, p s t) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᶠ s in 𝓝[>] (0 : ℝ), p s t := by
  obtain ⟨ε, hε, h⟩ := h
  filter_upwards [Ioo_mem_nhdsGT hε] with t ht
  filter_upwards [Ioo_mem_nhdsGT hε] with s hs using h s hs t ht

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S} {x y v : SymmetricProductSpace S d} {z : S}
  {Φ : ℝ → S → S} {V : S → ℂ}

/-- **The dual spider number by pushes** of a vertex and of the third edge, to the right and to the
left of all circles. -/
theorem IsDualSpiderNumber.eventually_eq_push (h : IsPointedTriple a b c z) (hΦ : IsPush Φ V)
    (hVa : ∀ k t, 0 < (conj (velocity (a k) t) * V (a k t)).im)
    (hVb : ∀ k t, 0 < (conj (velocity (b k) t) * V (b k t)).im)
    (hVc : ∀ k t, 0 < (conj (velocity (c k) t) * V (c k t)).im)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v u)
    {vb vc : Fin d → ℝ → ℝ} (hvb : IsBoundaryLift b u π (3 * π / 2) vb)
    (hvc : IsBoundaryLift c u (π / 2) π vc) {P : S → ℤ} {ja jb jc : Fin d → ℤ}
    (hP : HasPeriodicBoundary a b c z P ja jb jc) {D : DualSpider} {σ : ℤ}
    (hσ : IsDualSpiderNumber a b c u D P ja jb jc σ) : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      (σ : ℂ) * (2 * π * Complex.I) =
        ((∑ k, P (Φ (-s) (c k (Circle.exp (vc k (π / 2))))) : ℤ) : ℂ) * (2 * π * Complex.I) -
          turnBox (Φ (-s)) b c jb (fun k => vb k π) (fun k => vc k (π / 2)) (fun k => vc k π) ∧
      ((σ + ∑ k, ja k + ∑ k, jb k + ∑ k, jc k : ℤ) : ℂ) * (2 * π * Complex.I) =
        ((∑ k, P (Φ s (c k (Circle.exp (vc k (π / 2))))) : ℤ) : ℂ) * (2 * π * Complex.I) -
          turnBox (Φ s) b c jb (fun k => vb k π) (fun k => vc k (π / 2)) fun k => vc k π := by
  have ha := Diag.isCurveFamily_of_isSmoothEmbedding h.2.1.1 h.2.1.2.1
  have hb := Diag.isCurveFamily_of_isSmoothEmbedding h.2.2.1.1 h.2.2.1.2.1
  have hc := Diag.isCurveFamily_of_isSmoothEmbedding h.2.2.2.1.1 h.2.2.2.1.2.1
  obtain ⟨hD, a', b', c', ha', hb', hc', hσ⟩ := hσ
  have hleg : ∀ {q : closedBall (0 : ℂ) 1} (l : Path D.centre q),
      Continuous fun x : ℝ => u (l.extend x) := fun l => u.continuous.comp l.continuous_extend
  -- translates of the circles against pushes of the legs
  have tA := eventually_all.2 fun k => eventually_eventually_of_exists
    ((ha' k).exists_passNumber_eq hΦ (hVa k) (hleg D.legA))
  have tB := eventually_all.2 fun k => eventually_eventually_of_exists
    ((hb' k).exists_passNumber_eq hΦ (hVb k) (hleg D.legB))
  have tC := eventually_all.2 fun k => eventually_eventually_of_exists
    ((hc' k).exists_passNumber_eq hΦ (hVc k) (hleg D.legC))
  have hσt : ∀ᶠ t in 𝓝[>] (0 : ℝ), σ = tupleSum P (u D.centre) +
      ∑ k, ja k * passNumber (fun x => map (Φ (-t)) (u (D.legA.extend x)))
        (fun _ => loopAt (a k) 0) +
      ∑ k, jb k * passNumber (fun x => map (Φ (-t)) (u (D.legB.extend x)))
        (fun _ => loopAt (b k) 0) +
      ∑ k, jc k * passNumber (fun x => map (Φ (-t)) (u (D.legC.extend x)))
        (fun _ => loopAt (c k) 0) := by
    filter_upwards [tA, tB, tC] with t tA tB tC
    obtain ⟨s, ⟨na, nb, nc, hna, hnb, hnc, e⟩, eA, eB, eC⟩ := (hσ.and ((eventually_all.2 tA).and
      ((eventually_all.2 tB).and (eventually_all.2 tC)))).exists
    rw [e]
    have hcont : ∀ {γ : Circle → S} {Γ : ℝ → Circle → S}, IsLeftTranslation γ Γ →
        Continuous (Γ s) := fun hΓ => hΓ.continuous.comp (Continuous.prodMk_right s)
    simp only [fun k => ((hna k).eq_passNumber (hcont (ha' k)) 0).trans (eA k),
      fun k => ((hnb k).eq_passNumber (hcont (hb' k)) 0).trans (eB k),
      fun k => ((hnc k).eq_passNumber (hcont (hc' k)) 0).trans (eC k)]
  -- forward and backward pushes
  have hoff : ∀ p ∈ points (u D.centre), (∀ k t, a k t ≠ p) ∧ (∀ k t, b k t ≠ p) ∧
      ∀ k t, c k t ≠ p := fun p hp => by
    have := hD p hp
    simp only [offTriple, Manifold3.circleSet, mem_compl_iff, mem_union, mem_iUnion, not_or,
      not_exists, mem_range] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  have pA := eventually_passNumber_push_eq ha hΦ hVa (hleg D.legA)
    (fun p hp => (hoff p (by simpa using hp)).1)
    (by simpa using hu.2.2.2.1 D.footA D.footA_mem.1 D.footA_mem.2)
  have pB := eventually_passNumber_push_eq hb hΦ hVb (hleg D.legB)
    (fun p hp => (hoff p (by simpa using hp)).2.1)
    (by simpa using hu.2.2.2.2.1 D.footB D.footB_mem.1 D.footB_mem.2.1 D.footB_mem.2.2)
  have pC := eventually_passNumber_push_eq hc hΦ hVc (hleg D.legC)
    (fun p hp => (hoff p (by simpa using hp)).2.2)
    (by simpa using hu.2.2.2.2.2 D.footC D.footC_mem.1 D.footC_mem.2.1 D.footC_mem.2.2)
  have L := eventually_legs_eq h hΦ hVa hVb hVc hu hvb hvc hP D hD
  have hpos : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝[≠] 0) :=
    nhdsWithin_mono 0 fun t ht => (ne_of_gt ht : t ≠ 0)
  have hneg : Tendsto (fun t : ℝ => -t) (𝓝[>] 0) (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2
    ⟨(by simpa using (continuous_neg (G := ℝ)).tendsto 0 : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0)
      ).mono_left nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with t ht using neg_ne_zero.2 (ne_of_gt ht)⟩
  filter_upwards [hσt, pA, pB, pC, hpos.eventually L, hneg.eventually L]
    with t hσt pA pB pC Lp Ln
  refine ⟨by rw [← Ln, ← hσt], ?_⟩
  rw [← Lp]
  refine congrArg (fun m : ℤ => (m : ℂ) * _) ?_
  simp only [pA, pB, pC, mul_add, mul_one, Finset.sum_add_distrib]
  rw [hσt]
  ring

end FurtherNotions.TriangleChern

end
