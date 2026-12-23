/-
A degree for which triangles at two systems with one span have the degree of a product.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.TopClass.Proofs.TorsionLabel
import Canon.Lemmas.FurtherTheory.FloerNaturality.TopClass.TorsionTriangle
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.QuadraticIndex
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.Degree.Models
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.Degree.MoveDegree

/-!
# The degree of a product

Let two systems of circles have one span of windings, as equivalent families do.  Their circles do
not meet in homology, and classes of triangles at a torsion generator of the two, with torsion at
another corner, have one shifted index.  So the square of the first Chern class and the signature of
a triple with these two systems are zero, and the absolute degree is that of a product: along a
class of triangles it changes by the degree of the middle corner less half the number of circles and
less the shifted index.

## Main definitions

* `FurtherTheory.FloerNaturality.HasProductDegree δ`: the law of products.

## Main results

* `FurtherTheory.FloerNaturality.exists_hasProductDegree`: a degree kept by the moves with this law.
-/

open FurtherProofs.DInvariant
open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerTheory.AbsoluteGrading
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S} {z : S}
  (hT : IsPointedTriple a b c z)
  (hspan : windingSpan (range (range ∘ b)) = windingSpan (range (range ∘ c)))

include hT hspan

omit [Nonempty S] in
/-- Two systems with one span do not meet in homology. -/
theorem algebraicIntersection_eq_zero_of_windingSpan (i k : Fin d) :
    algebraicIntersection (b i) (c k) = 0 := by
  classical
  obtain ⟨-, -, hb₀, hc₀, -, -, hbc, -⟩ := id hT
  have := hT.1.compactSpace
  obtain ⟨u, hu, hself⟩ := exists_isDualClass (hb₀.1 i)
  obtain ⟨w, rfl⟩ := Bruschlinsky.cls_surjective u
  obtain ⟨q, hq⟩ := FloerTheory.TriangleEdges.exists_combination_of_windingSpan_le
    (a := fun k => circleMap (hc₀.1 k)) (b := fun k => circleMap (hb₀.1 k))
    (fun k => (hc₀.1 k).isEmbedding) (fun k => (hb₀.1 k).isEmbedding) hspan.ge (Pi.single k 1)
  have h := hq w
  have hb0 : ∀ j, Bruschlinsky.degree (circleMap (hb₀.1 j)) (Bruschlinsky.cls w) = 0 := fun j => by
    rcases eq_or_ne j i with rfl | hne
    · exact hself
    · have hdis := hb₀.isCurveFamily.disjoint hne.symm
      refine (hu _ (hb₀.1 j) fun s t e => ?_).trans ?_
      · exact (disjoint_left.1 hdis (mem_range_self s) ⟨t, e.symm⟩).elim
      · rw [algebraicIntersection, show {p : Circle × Circle | b i p.1 = b j p.2} = ∅ from
          eq_empty_of_forall_notMem fun p e =>
            disjoint_left.1 hdis (mem_range_self p.1) ⟨p.2, Eq.symm e⟩, finsum_mem_empty]
  simp only [← Bruschlinsky.degree_cls, hb0, mul_zero, Finset.sum_const_zero, add_zero] at h
  rw [← hu _ (hc₀.1 k) fun s t e => hbc i k s t e]
  simpa [Pi.single_apply] using h

/-- **No square and no signature**, at torsion generators of the first and the second pair. -/
theorem hasTriangleChernSquare_zero_of_windingSpan (hd : 0 < d)
    {x : ↥(torus (range ∘ a) ∩ torus (range ∘ b))} {θ : ↥(torus (range ∘ b) ∩ torus (range ∘ c))}
    {y : ↥(torus (range ∘ a) ∩ torus (range ∘ c))}
    (hx : IsTorsionGenerator (range ∘ a) (range ∘ b) z x)
    (hθ : IsTorsionGenerator (range ∘ b) (range ∘ c) z θ)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x.1 θ.1 y.1) :
    HasTriangleChernSquare z ψ 0 ∧ IsTripleSignature a b c z 0 := by
  obtain ⟨hS, ha, hb, hc, hab, hac, hbc, -⟩ := id hT
  obtain ⟨hza, hzb, hzc⟩ := notMem_range_of_isPointedTriple hT
  have hzero : HasPeriodicBoundary a b c z 0 0 0 0 :=
    ⟨fun _ _ _ _ => rfl, rfl, fun _ _ _ => Filter.Eventually.of_forall fun _ => sub_self _,
      fun _ _ _ => Filter.Eventually.of_forall fun _ => sub_self _,
      fun _ _ _ => Filter.Eventually.of_forall fun _ => sub_self _⟩
  have hF : ∀ ψ' : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
      x.1 θ.1 y.1, ∃ F, HasShiftedIndex z ψ' F := fun ψ' => by
    obtain ⟨μ, hμ, -⟩ := Polygon.existsUnique_isTriangleIndex ha.isCurveFamily hb.isCurveFamily
      hc.isCurveFamily hab.crosses hbc.crosses hac.crosses ψ'
    obtain ⟨n, hn⟩ := exists_isTriangleMultiplicity hza hzb hzc ψ'
    exact ⟨_, μ, n, hμ, hn, rfl⟩
  refine ⟨⟨0, 1, 0, one_pos, ⟨_, _, _, _, _, _, hzero, hzero, by simp⟩, fun P hP => ⟨0, ?_, ?_⟩,
    by simp⟩, isTripleSignature_zero_of_pairing hT fun _ _ _ _ _ _ _ _ _ _ => by
      simp [algebraicIntersection_eq_zero_of_windingSpan hT hspan]⟩
  · obtain ⟨ja, jb, jc, hP'⟩ := id hP
    have hN : IsTriplyPeriodicDomain a b c z (-P) :=
      ⟨-ja, -jb, -jc, by simpa using hP'.combination (-1) 0 hP'⟩
    obtain ⟨ψ₁, h₁⟩ := exists_isTranslatedBy_of_pos hT hd ψ hP
    obtain ⟨ψ₂, h₂⟩ := exists_isTranslatedBy_of_pos hT hd ψ hN
    obtain ⟨F₁, μ₁, n₁, hμ₁, hn₁, e₁⟩ := hF ψ₁
    obtain ⟨F₂, μ₂, n₂, hμ₂, hn₂, e₂⟩ := hF ψ₂
    refine ⟨ψ₁, ψ₂, F₁, F₂, h₁, h₂, ⟨μ₁, n₁, hμ₁, hn₁, e₁⟩, ⟨μ₂, n₂, hμ₂, hn₂, e₂⟩, ?_⟩
    have := shiftedIndex_eq_of_first hS (by omega) ha.isCurveFamily hb.isCurveFamily
      hc.isCurveFamily hab.crosses hbc.crosses hac.crosses (fun k => (hb.1 k).isEmbedding)
      (fun k => (hc.1 k).isEmbedding) hspan hza hzb hzc hθ hμ₁ hμ₂ hn₁ hn₂ hx
    linarith
  · obtain ⟨ja, jb, jc, hP⟩ := hP
    exact ⟨_, _, _, _, _, _, hzero, hP, by simp⟩

omit hT hspan

/-- Classes of triangles whose middle corner is a torsion generator of two systems with one span
lead from torsion generators to torsion generators, and have the degree of a product. -/
def HasProductDegree (δ : PointedDegree) : Prop :=
  ∀ (D : PointedDiagram) {a b c : Fin D.d → Circle → D.Surface} (ha : IsDiagramFamily D a)
    (hb : IsDiagramFamily D b) (hc : IsDiagramFamily D c) (hab : Crosses a b) (hbc : Crosses b c)
    (hac : Crosses a c) (m : Fin D.k) (x : (withCircles ha hb hab).Generator)
    (θ : (withCircles hb hc hbc).Generator) (y : (withCircles ha hc hac).Generator)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x.1 θ.1 y.1)
    (μ n : ℤ), D.k = 1 → (∀ i j k, range (a i) ∩ range (b j) ∩ range (c k) = ∅) →
    windingSpan (range (range ∘ b)) = windingSpan (range (range ∘ c)) →
    IsTorsionAt (withCircles ha hb hab) x → IsTorsionAt (withCircles hb hc hbc) θ →
    IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ μ → IsTriangleMultiplicity (D.w m) ψ n →
    IsTorsionAt (withCircles ha hc hac) y ∧
      δ (withCircles ha hc hac) y - δ (withCircles ha hb hab) x =
        δ (withCircles hb hc hbc) θ - (D.d : ℚ) / 2 - ((μ - 2 * n : ℤ) : ℚ)

/-- **A degree kept by the moves with the law of products** exists. -/
theorem exists_hasProductDegree : ∃ δ : PointedDegree, IsMoveDegree δ ∧ HasProductDegree δ := by
  obtain ⟨Ms, h⟩ := exists_isGradingFamily'
  refine ⟨_, isMoveDegree_modelDegree' h, fun D a b c ha hb hc hab hbc hac m x θ y ψ μ n hk h3
    hspan hx hθ hμ hn => ?_⟩
  have hT := isPointedTriple_of_isDiagramFamily hk m ha hb hc hab hac hbc h3
  have hx' := (isTorsionAt_iff_isTorsionGenerator (E := withCircles ha hb hab) hk m x).1 hx
  have hθ' := (isTorsionAt_iff_isTorsionGenerator (E := withCircles hb hc hbc) hk m θ).1 hθ
  obtain ⟨hza, hzb, hzc⟩ := notMem_range_of_isPointedTriple hT
  have hy : IsTorsionAt (withCircles ha hc hac) y :=
    (isTorsionAt_iff_isTorsionGenerator (E := withCircles ha hc hac) hk m y).2
      ((isTorsionGenerator_iff_of_triangle hT.1 (by have := D.d_pos; omega) hT.2.1.isCurveFamily
        hT.2.2.1.isCurveFamily hT.2.2.2.1.isCurveFamily hab hbc hac
        (fun k => (hb.1 k).isEmbedding) (fun k => (hc.1 k).isEmbedding) hspan hza hzb hzc hθ' ψ).1
        hx')
  obtain ⟨hq, hσ⟩ := hasTriangleChernSquare_zero_of_windingSpan hT hspan D.d_pos hx' hθ' ψ
  refine ⟨hy, (modelDegree_triangle D (h D.d D.d_pos).2 (h D.d D.d_pos).1 ha hb hc hab hbc hac m x θ
    y ψ _ 0 0 hk hT hx hθ hy ⟨μ, n, hμ, hn, rfl⟩ hq hσ).trans ?_⟩
  push_cast
  ring

end FurtherTheory.FloerNaturality

end
