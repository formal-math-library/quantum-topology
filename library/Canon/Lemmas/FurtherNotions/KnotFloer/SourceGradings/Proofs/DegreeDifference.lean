/-
Lemmas only: the degrees of a generator for the two basepoints by triangles of the zero surgery.
-/
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.DegreeShift
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.FreeQuotient
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.TorsionStructure
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.TorsionTriangle

/-!
# The degrees for the two basepoints by triangles

On a diagram of the knot of a link, a torsion generator that has a closest generator of the zero
surgery is joined by triangles to a torsion generator of the zero surgery.  Its degrees for the two
basepoints differ by twice the difference of the multiplicities of these triangles.

## Main results

* `FurtherNotions.KnotFloer.IsZeroSurgery.exists_triangleClass`: the triangles and the degrees.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.Isotopy FloerTheory.AbsoluteGrading
open FloerAnalysis.AnalyticBridge (pointed)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KnotFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}
  {Y₀ : Type} [TopologicalSpace Y₀] [T2Space Y₀] [CompactSpace Y₀]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y₀] [IsManifold (𝓡 3) ∞ Y₀]
  {o₀ : Manifold.Orientation (𝓡 3) Y₀} {D : AnalyticDiagram o} {z : D.Surface}
  {c : Fin (D.genus + 1 - 1) → Circle → D.Surface} {D₀ : AnalyticDiagram o₀}
  {e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D₀.Surface} {P : Y₀ → ℤ}

omit [CompactSpace Y] in
/-- **A torsion generator of the zero surgery**, read on the surface of the marked diagram. -/
theorem IsZeroSurgery.exists_torsion (h : IsZeroSurgery D z c D₀ e P) (hA : D₀.IsAdmissible)
    (hd : 0 < D.genus + 1 - 1) :
    ∃ y ∈ torus (range ∘ D.lower) ∩ torus (range ∘ c),
      ∀ (γ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ c)) y y) (μ n : ℤ),
        IsMaslovIndex (range ∘ D.lower) (range ∘ c) γ μ →
        IsClassMultiplicity (range ∘ D.lower) (range ∘ c) D.basepoint γ n → μ = 2 * n := by
  obtain ⟨hdet, hlo, hbase⟩ := h.hasSameLowerHalf
  obtain ⟨i, j, hT⟩ := h.isZeroSurgeryTriple
  obtain ⟨-, ha, -, hc, -, hac, -, -⟩ := hT.isTwoHandleTriple.1.1
  obtain ⟨τ, -⟩ := Transport.exists_equiv_of_range_eq
    (Transport.injective_range_of_disjoint fun i j hij => by
      simp only [range_comp]
      exact disjoint_image_of_injective e.injective (ha.2.1 hij))
    (Transport.injective_range_of_disjoint
      (FloerTheory.GradingAgreement.isAttachingFamily_diagram D₀).2.1.2.1) hlo
  have hd₀ : D₀.genus + 1 - 1 = D.genus + 1 - 1 := Fin.equiv_iff_eq.1 ⟨τ⟩
  obtain ⟨y₀, hy₀⟩ := exists_isTorsionAt (hd₀ ▸ hd) (AnalyticBridge.isAdmissible_pointed D₀ _ hA)
  obtain ⟨q, hq⟩ := SymmetricProductSpace.mk_surjective y₀.1
  have hfam := isDiagramFamily_of_isAttachingFamily (D := pointed D hd) (m := (0 : Fin 1)) rfl hc
  let p : Fin (D.genus + 1 - 1) → D.Surface := fun i => e.symm (q (Fin.cast hd₀.symm i))
  have hp : SymmetricProductSpace.mk (fun i => e (p (Fin.cast hd₀ i))) = y₀.1 := by
    simp [p, hq]
  have hy : SymmetricProductSpace.mk p ∈ torus (range ∘ D.lower) ∩ torus (range ∘ c) :=
    ⟨mk_mem_torus_of_carried hd₀.symm (pointed D hd).lower_disjoint (pointed D₀ _).lower_disjoint
      hlo (hp ▸ y₀.2.1),
    mk_mem_torus_of_carried hd₀.symm hc.2.1 (pointed D₀ _).upper_disjoint h.range_upper
      (hp ▸ y₀.2.2)⟩
  refine ⟨_, hy, fun γ μ n hμ hn => ?_⟩
  have ht := isTorsionAt_of_isPointedDiffeomorphism
    (D := withCircles (isDiagramFamily_lower (pointed D hd)) hfam hac.crosses)
    ⟨fun q _ => hdet q, hlo, h.range_upper, by
      show e '' range (fun _ : Fin 1 => D.basepoint) = range fun _ : Fin 1 => D₀.basepoint
      rw [range_const, range_const, image_singleton, hbase]⟩ hd₀ (x := ⟨_, hy⟩) rfl hp.symm hy₀
  have h0 := ht _ ⟨γ, μ, fun _ => n, hμ, fun _ => hn, rfl⟩
  simp only [maslovDifference, Finset.univ_unique, Finset.sum_const, Finset.card_singleton,
    one_smul] at h0
  omega

/-- **The degrees for the two basepoints by triangles.**  On a diagram of the knot of a link a
torsion generator with a closest generator of the zero surgery is joined by triangles to a torsion
generator of the zero surgery, and its degrees for the two basepoints differ by twice the difference
of the multiplicities of the triangles there. -/
theorem IsZeroSurgery.exists_triangleClass (h : IsZeroSurgery D z c D₀ e P) (hA : D₀.IsAdmissible)
    {m : ℕ} {K : Knot.Link (𝓡 3) Y 1}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)}
    (hK : IsKnotification o K (Manifold.sphereOrientation 3) L) (hd : 0 < D.genus + 1 - 1)
    (hz : z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) {δ : PointedDegree}
    (hδ : IsMoveDegree δ) (htwo : HasTwoHandleLaw δ) {x : D.Generator}
    (hx : IsTorsionAt (pointed D hd) x) {v : D.SymProduct}
    (hv : IsClosest D.lower D.upper c D.basepoint z x.1 v) :
    ∃ (θ y : D.SymProduct) (ψ : TriangleClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (torus (range ∘ c)) x.1 θ y) (n n' : ℤ),
      IsTopIntersectionPoint (range ∘ D.upper) (range ∘ c) D.basepoint θ ∧
      y ∈ torus (range ∘ D.lower) ∩ torus (range ∘ c) ∧
      (∀ (γ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ c)) y y) (μ n : ℤ),
        IsMaslovIndex (range ∘ D.lower) (range ∘ c) γ μ →
        IsClassMultiplicity (range ∘ D.lower) (range ∘ c) D.basepoint γ n → μ = 2 * n) ∧
      IsTriangleMultiplicity D.basepoint ψ n ∧ IsTriangleMultiplicity z ψ n' ∧
      δ (pointed D hd) x - δ ((pointed D hd).atPoint rfl hz) x = 2 * (n' - n) := by
  obtain ⟨i, j, hT⟩ := h.isZeroSurgeryTriple
  obtain ⟨-, ha, hb, hc, -, -, -, -⟩ := id hT.isTwoHandleTriple.1.1
  obtain ⟨-, hza, hzb, hzc, -, -, -, -⟩ := id hT.isTwoHandleTriple.2.1
  obtain ⟨y, hy, hy0⟩ := h.exists_torsion hA hd
  obtain ⟨θ, ψ₀, hθ, -⟩ := hv
  have := free_quotient_of_isKnotification hK D
  obtain ⟨ψ⟩ := hT.nonempty_triangleClass hd hy (fun γ μ n hμ hn => by
    have h0 := hx _ ⟨γ, μ, fun _ => n, hμ, fun _ => hn, rfl⟩
    simp only [maslovDifference, Finset.univ_unique, Finset.sum_const, Finset.card_singleton,
      one_smul] at h0
    omega) hy0 ψ₀
  have hoff : ∀ {p : D.Surface} {g : Fin (D.genus + 1 - 1) → Circle → D.Surface},
      IsAttachingFamily g p → ∀ k, p ∉ (range ∘ g) k := fun hg k hk =>
    hg.2.2.2 (mem_iUnion.2 ⟨k, hk⟩)
  obtain ⟨n, hn⟩ := exists_isTriangleMultiplicity (hoff ha) (hoff hb) (hoff hc) ψ
  obtain ⟨n', hn'⟩ := exists_isTriangleMultiplicity (hoff hza) (hoff hzb) (hoff hzc) ψ
  exact ⟨θ, y, ψ, n, n', hθ, hy, hy0, hn, hn',
    hT.degree_sub_degree hd hδ htwo hz hx hθ hy hy0 ψ hn hn'⟩

end FurtherNotions.KnotFloer

end
