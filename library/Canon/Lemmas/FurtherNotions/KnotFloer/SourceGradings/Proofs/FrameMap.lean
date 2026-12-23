/-
Lemmas only: the map to the circle that reads the meridian of a marked diagram.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.ReadDiagrams
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.PairRelation
import Canon.Lemmas.FloerAnalysis.SURG.SurfaceCircleMap
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Basic
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.FreeQuotient

/-!
# The map to the circle of a marked diagram

Let the basepoints of an admissible diagram of the knot of a link lie on the two sides of an upper
circle, the meridian.  The surface then has a map to the circle that is `1` on the lower circles,
turns once along the meridian and has degree zero on the other upper circles: periodic domains do
not jump across the meridian, and the first homology of the manifold has no torsion.

## Main results

* `FurtherNotions.KnotFloer.exists_vecMul_eq`: integral solutions from the left.
* `FurtherNotions.KnotFloer.exists_circleMap_of_free`: the map, from the intersection numbers.
* `FurtherNotions.KnotFloer.exists_meridianMap`: the map of a marked diagram.
-/

open scoped Manifold ContDiff Topology
open Set Filter Matrix Bruschlinsky HeegaardFloer FloerAnalysis FloerAnalysis.Surgery
  FloerTheory.AbsoluteGrading FloerTheory.GradingAgreement ComparisonTheorems.HatHomology Manifold3

noncomputable section

namespace FurtherNotions.KnotFloer

/-- **Integral solutions from the left.**  Let the columns of a matrix span a subgroup with free
quotient.  A vector orthogonal to the kernel is an integral combination of the rows. -/
theorem exists_vecMul_eq {ι κ : Type*} [Fintype ι] [Fintype κ] {Q : Matrix ι κ ℤ}
    [Module.Free ℤ ((ι → ℤ) ⧸ Submodule.span ℤ (range Q.col))] {q : κ → ℤ}
    (h : ∀ v, Q *ᵥ v = 0 → q ⬝ᵥ v = 0) : ∃ x : ι → ℤ, x ᵥ* Q = q := by
  classical
  set N := Submodule.span ℤ (range Q.col) with hN
  obtain ⟨s, hs⟩ := Module.projective_lifting_property N.mkQ LinearMap.id N.mkQ_surjective
  -- the projection to the columns
  let T : (ι → ℤ) →ₗ[ℤ] ι → ℤ := LinearMap.id - s ∘ₗ N.mkQ
  have hT : ∀ y, ∃ v, Q *ᵥ v = T y := fun y => by
    suffices hy : T y ∈ LinearMap.range Q.mulVecLin from hy
    rw [Matrix.range_mulVecLin, ← hN, ← Submodule.Quotient.mk_eq_zero, ← N.mkQ_apply]
    simpa [T, sub_eq_zero] using (LinearMap.congr_fun hs (N.mkQ y)).symm
  choose v hv using fun i => hT fun j => if i = j then 1 else 0
  refine ⟨fun i => q ⬝ᵥ v i, funext fun l => ?_⟩
  have hl : T (Q.col l) = Q.col l := by
    simp [T, (Submodule.Quotient.mk_eq_zero N).2 (Submodule.subset_span (mem_range_self l))]
  have h0 := h (∑ i, Q.col l i • v i - Pi.single l 1) (by
    rw [Matrix.mulVec_sub, Matrix.mulVec_single_one, sub_eq_zero, ← Matrix.mulVecLin_apply, map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
      ((LinearMap.pi_apply_eq_sum_univ T (Q.col l)).symm.trans hl)
    rw [map_smul, Matrix.mulVecLin_apply, hv])
  rw [dotProduct_sub, dotProduct_single_one, sub_eq_zero, dotProduct_sum] at h0
  rw [← h0]
  simp [Matrix.vecMul, dotProduct, mul_comm, Finset.mul_sum, mul_left_comm]

/-- **The map from the intersection numbers.**  Let every relation among the second circles modulo
the first ones be without the circle `b μ`, and let the quotient by the intersection numbers be
free.  Then some map to the circle is `1` on the first circles and reads `b μ`. -/
theorem exists_circleMap_of_free {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [CompactSpace S] {d : ℕ} {a b : Fin d → Circle → S} {z : S}
    (ha : IsAttachingFamily a z) (hb : IsAttachingFamily b z) (hab : IsTransversePair a b)
    [Module.Free ℤ ((Fin d → ℤ) ⧸ Submodule.span ℤ (range (intersectionMatrix a b).col))]
    {μ : Fin d} (h : ∀ v, intersectionMatrix a b *ᵥ v = 0 → v μ = 0) :
    ∃ f : C(S, Circle), (∀ k t, f (a k t) = 1) ∧
      ∀ l, Circle.degree (f.comp (circleMap (hb.1 l))) = if l = μ then 1 else 0 := by
  obtain ⟨x, hx⟩ := exists_vecMul_eq (Q := intersectionMatrix a b) (q := Pi.single μ 1)
    fun v hv => by rw [single_one_dotProduct, h v hv]
  choose u hu hu0 using fun k => exists_isDualClass (ha.1 k)
  obtain ⟨f, hf⟩ := cls_surjective (∑ k, x k • u k)
  obtain ⟨g, hg1, hg⟩ := exists_circleMap_eq_one f (fun k => circleMap (ha.1 k))
    (fun k => (ha.1 k).isEmbedding.injective) ha.2.1 fun l => by
      rw [← degree_cls, hf, map_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [map_zsmul]
      rcases eq_or_ne k l with rfl | hkl
      · rw [hu0, smul_zero]
      · have hdis : Disjoint (range (a k)) (range (a l)) := ha.2.1 hkl
        rw [hu k _ (ha.1 l) fun s t e => absurd ⟨t, e.symm⟩ (disjoint_left.1 hdis
          (mem_range_self s)), algebraicIntersection_eq_zero_of_disjoint hdis, smul_zero]
  refine ⟨g, hg1, fun l => ?_⟩
  have hl := congrFun hx l
  simp only [vecMul, dotProduct, of_apply] at hl
  rw [hg, ← degree_cls, hf, map_sum, ← Pi.single_apply μ (1 : ℤ) l, ← hl]
  exact Finset.sum_congr rfl fun k _ => by rw [map_zsmul, hu k _ (hb.1 l) (hab k l), smul_eq_mul]

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {m : ℕ} {K : Knot.Link (𝓡 3) Y 1}
  {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)}

/-- **The map to the circle of a marked diagram.**  Let the basepoints of an admissible diagram of
the knot of a link lie on the two sides of the upper circle `i`.  Some map to the circle is `1` on
the lower circles, has degree one on this circle and degree zero on the other upper ones. -/
theorem exists_meridianMap (hK : IsKnotification o K (Manifold.sphereOrientation 3) L)
    {D : AnalyticDiagram o} {z : D.Surface} (hA : D.IsAdmissible)
    (hD : IsKnotDiagram D.genus 1 D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) (fun _ => D.inclusion D.basepoint)
      (fun _ => D.inclusion z) K) {i : Fin (D.genus + 1 - 1)} {s : Circle} {ε : ℤˣ}
    (hs : D.upper i s ∉ circleSet D.lower)
    (hwz : ∀ᶠ r : ℝ in 𝓝[>] 0, besideCurve (D.upper i) s ((ε : ℤ) * r) ∈
        connectedComponentIn (circleSet D.lower ∪ circleSet D.upper)ᶜ D.basepoint ∧
      besideCurve (D.upper i) s (-((ε : ℤ) * r)) ∈
        connectedComponentIn (circleSet D.lower ∪ circleSet D.upper)ᶜ z) :
    ∃ f : C(D.Surface, Circle), (∀ k t, f (D.lower k t) = 1) ∧
      ∀ j (h : Continuous (D.upper j)), Circle.degree (f.comp ⟨D.upper j, h⟩) =
        if j = i then 1 else 0 := by
  obtain ⟨hS, ha, hb, hab⟩ := isAttachingFamily_diagram D
  have := hS.compactSpace
  have := free_quotient_of_isKnotification hK D
  have hd := Fin.pos i
  have hF := isFiltered_pointed hd hD hK (AnalyticBridge.isAdmissible_pointed D hd hA)
  obtain ⟨f, hf, hf'⟩ := exists_circleMap_of_free ha hb hab (μ := i) fun v hv => by
    obtain ⟨P, hP, hj⟩ := FloerTheory.TorsionNonvanishing.exists_periodicDomain_of_vecMul_eq_zero hS
      hb ha (isTransversePair_comm hab) (y := v) (by
        ext k
        have h := congrFun hv k
        simp only [mulVec, vecMul, dotProduct, of_apply, Pi.zero_apply] at h ⊢
        rw [← neg_eq_zero, ← h, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun l _ => by
          rw [algebraicIntersection_swap (D.lower k) (D.upper l)]
          ring)
    have hP' := isPeriodicDomain_swap hP
    have hz : P z = 0 := by
      have hw : range (AnalyticBridge.pointed D hd).w = {D.basepoint} := range_const
      have h := hF.2 P (hw.symm ▸ hP')
      simpa using h
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
    obtain ⟨r, hr, hrw, hrz⟩ := ((hj i θ fun k h => hs (mem_iUnion.2 ⟨k, h⟩)).and hwz).exists
    have h1 := (DomainBoundary.eq_on_regions_of_isPeriodicDomain hP' _
      (not_or.2 ⟨ha.2.2.2, hb.2.2.2⟩) _ hrw).trans (hP'.2.1 _ rfl)
    have h2 := (DomainBoundary.eq_on_regions_of_isPeriodicDomain hP' _
      (mem_offCurves_of_isKnotDiagram hD) _ hrz).trans hz
    have hside : ∀ t, besideCurve (D.upper i) (Circle.exp θ) t = sidePoint (D.upper i) θ t :=
      fun _ => rfl
    rw [hside] at h1 h2
    rcases Int.units_eq_one_or ε with rfl | rfl
    · simp only [Units.val_one, Int.cast_one, one_mul] at h1 h2
      rw [← hr, h1, h2, sub_zero]
    · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul,
        neg_neg] at h1 h2
      rw [← hr, h1, h2, sub_zero]
  exact ⟨f, hf, fun j _ => hf' j⟩

end FurtherNotions.KnotFloer

end
