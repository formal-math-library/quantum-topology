/-
Lemmas only: the degrees of a generator of a marked diagram for its two basepoints.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.DiagramSystems
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Proofs.OfDegree.Handles
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.BasepointDegrees
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.LongitudeRegions

/-!
# The degrees for the two basepoints

On a marked diagram of a knot let a class of triangles of the triple of the zero surgery lead from a
torsion generator through the top generator to a torsion generator of the zero surgery.  For both
basepoints the degree changes by `-1/2`, less the index of the class and plus twice its multiplicity
at the basepoint.  The generator of the zero surgery has the same degree for both.  So the degrees
of the first generator differ by twice the difference of the multiplicities.

## Main results

* `FurtherNotions.KnotFloer.IsZeroSurgeryTriple.degree_sub_degree`: the difference of the degrees.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.Isotopy FloerTheory.AbsoluteGrading
open FloerAnalysis.AnalyticBridge (pointed)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KnotFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o}
  (hd : 0 < D.genus + 1 - 1) {z : D.Surface} {c : Fin (D.genus + 1 - 1) → Circle → D.Surface}
  {i j : Fin (D.genus + 1 - 1)} {P : D.Surface → ℤ}

/-- **The degrees of a generator for the two basepoints** differ by twice the difference of the
multiplicities of a class of triangles to a torsion generator of the zero surgery. -/
theorem IsZeroSurgeryTriple.degree_sub_degree
    (h : IsZeroSurgeryTriple D.lower D.upper c D.basepoint z i j P)
    {δ : PointedDegree} (hδ : IsMoveDegree δ) (htwo : HasTwoHandleLaw δ)
    (hz : z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
    {x : D.Generator} (hx : IsTorsionAt (pointed D hd) x) {θ y : D.SymProduct}
    (hθ : IsTopIntersectionPoint (range ∘ D.upper) (range ∘ c) D.basepoint θ)
    (hy : y ∈ torus (range ∘ D.lower) ∩ torus (range ∘ c))
    (hy0 : ∀ (γ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ c)) y y) (μ n : ℤ),
      IsMaslovIndex (range ∘ D.lower) (range ∘ c) γ μ →
      IsClassMultiplicity (range ∘ D.lower) (range ∘ c) D.basepoint γ n → μ = 2 * n)
    (ψ : TriangleClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (torus (range ∘ c))
      x.1 θ y) {n n' : ℤ} (hn : IsTriangleMultiplicity D.basepoint ψ n)
    (hn' : IsTriangleMultiplicity z ψ n') :
    δ (pointed D hd) x - δ ((pointed D hd).atPoint rfl hz) x = 2 * (n' - n) := by
  have hw₁ := h.isTwoHandleTriple.1
  have hz₁ := h.isTwoHandleTriple.2
  obtain ⟨-, ha, hb, hc, hab, hac, hbc, -⟩ := id hw₁.1
  have hcz := hz₁.1.2.2.2.1.2.2.2
  obtain ⟨ja, jc, hP, hPz, hj⟩ := h.exists_hasPeriodicBoundary
  have hj0 : jc j ≠ 0 := by rw [hj]; exact one_ne_zero
  obtain ⟨μ, hμ, -⟩ := Polygon.existsUnique_isTriangleIndex ha.isCurveFamily hb.isCurveFamily
    hc.isCurveFamily hab.crosses hbc.crosses hac.crosses ψ
  -- the diagram of the zero surgery for the two basepoints
  have hfam := isDiagramFamily_of_isAttachingFamily (D := pointed D hd) (m := (0 : Fin 1)) rfl hc
  have hfamz := isDiagramFamily_of_isAttachingFamily (D := (pointed D hd).atPoint rfl hz)
    (m := (0 : Fin 1)) rfl hz₁.1.2.2.2.1
  have hcross : CurveFamily.Crosses D.lower c := hac.crosses
  -- torsion for the two basepoints
  have hx0 : ∀ (γ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 x.1)
      (μ n : ℤ), IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) γ μ →
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint γ n → μ = 2 * n :=
    fun γ μ n hμ hn => by
      have h1 := hx _ ⟨γ, μ, fun _ => n, hμ, fun _ => hn, rfl⟩
      simp only [maslovDifference, Finset.univ_unique, Finset.sum_const, Finset.card_singleton,
        one_smul] at h1
      omega
  have hxz : ∀ (γ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 x.1)
      (μ n : ℤ), IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) γ μ →
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) z γ n → μ = 2 * n :=
    fun γ μ n hμ hn => by
      obtain ⟨m, hm⟩ := CLS.exists_hasClassMultiplicity (p := D.basepoint)
        (fun k hk => ha.2.2.2 (mem_iUnion.2 ⟨k, hk⟩))
        (fun k hk => hb.2.2.2 (mem_iUnion.2 ⟨k, hk⟩)) γ
      rw [← h.eq_of_loop γ hm hn]
      exact hx0 γ μ m hμ hm
  have hyz : ∀ (γ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ c)) y y) (μ n : ℤ),
      IsMaslovIndex (range ∘ D.lower) (range ∘ c) γ μ →
      IsClassMultiplicity (range ∘ D.lower) (range ∘ c) z γ n → μ = 2 * n :=
    fun γ μ n hμ hn => by
      obtain ⟨m, hm⟩ := CLS.exists_hasClassMultiplicity (p := D.basepoint)
        (fun k hk => ha.2.2.2 (mem_iUnion.2 ⟨k, hk⟩))
        (fun k hk => hc.2.2.2 (mem_iUnion.2 ⟨k, hk⟩)) γ
      rw [← h.eq_of_disc_last γ hm hn]
      exact hy0 γ μ m hμ hm
  have hdiff : ∀ {μ : ℤ} {nw : Fin 1 → ℤ}, μ = 2 * nw 0 → maslovDifference μ nw = 0 := fun h => by
    simp [maslovDifference, h]
  have hxt : IsTorsionAt ((pointed D hd).atPoint rfl hz) x := fun _ ⟨γ, μ, nw, hμ, hn, hm⟩ =>
    hm.trans (hdiff (hxz γ μ _ hμ (hn (0 : Fin 1))))
  have hyt : IsTorsionAt (withCircles (isDiagramFamily_lower (pointed D hd)) hfam hcross) ⟨y, hy⟩ :=
    fun _ ⟨γ, μ, nw, hμ, hn, hm⟩ => hm.trans (hdiff (hy0 γ μ _ hμ (hn (0 : Fin 1))))
  have hytz : IsTorsionAt (withCircles (isDiagramFamily_lower ((pointed D hd).atPoint rfl hz)) hfamz
      hcross) ⟨y, hy⟩ :=
    fun _ ⟨γ, μ, nw, hμ, hn, hm⟩ => hm.trans (hdiff (hyz γ μ _ hμ (hn (0 : Fin 1))))
  -- the trace of the surgery for the two basepoints
  have e₁ := htwo (pointed D hd) hfam hcross (0 : Fin 1) 1 x ⟨y, hy⟩ θ ψ (-1 / 2) (μ - 2 * n) rfl hx
    hyt hw₁ hθ ⟨μ, n, hμ, hn, rfl⟩ (hasTriangleShift_neg_half_of_longitude hd hw₁ h.ncard_eq_one hP
      hj0 x.2 hθ.1 hy hx0 (h.isTorsion θ hθ.1) hy0 ψ)
  have e₂ := htwo ((pointed D hd).atPoint rfl hz) hfamz hcross (0 : Fin 1) 1 x ⟨y, hy⟩ θ ψ (-1 / 2)
    (μ - 2 * n') rfl hxt hytz hz₁ (h.isTopIntersectionPoint hθ) ⟨μ, n', hμ, hn', rfl⟩
    (hasTriangleShift_neg_half_of_longitude hd hz₁ h.ncard_eq_one hPz hj0 x.2 hθ.1 hy hxz
      (fun γ _ _ => h.isTorsion_right hθ.1 γ) hyz ψ)
  have e₃ := degree_atPoint_eq
    (P := withCircles (isDiagramFamily_lower (pointed D hd)) hfam hcross) rfl
    (fun h' => h'.elim hz₁.1.2.1.2.2.2 hcz) hδ (p := D.basepoint)
    (fun h' => h'.elim ha.2.2.2 hc.2.2.2) h.mem_connectedComponentIn ⟨y, hy⟩ hytz
  have e₄ : δ (withCircles (isDiagramFamily_lower (pointed D hd)) hfam hcross) ⟨y, hy⟩ = δ
      (withCircles (isDiagramFamily_lower ((pointed D hd).atPoint rfl hz)) hfamz hcross) ⟨y, hy⟩ :=
    e₃
  simp only [triangleDegree] at e₁ e₂
  push_cast at e₁ e₂
  linarith

end FurtherNotions.KnotFloer

end
