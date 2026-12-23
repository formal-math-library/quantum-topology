/-
Classes of first cohomology of a surface with given values on the circles of a two-handle triple.
-/
import Canon.Lemmas.CGP.SurgeryClass
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.SystemLagrangian
import Canon.Lemmas.FloerAnalysis.BDC.SplittingHomology

/-!
# Classes with given values on meridians

Some circles of a family `b` on a surface each meet one circle of a disjoint family `c`, once and
transversally, and no other circle of `c`.  There is a class of first cohomology which vanishes on
the circles of `c` and on the other circles of `b` and has any given values on these.

## Main results

* `FloerTheory.CobordismDegree.exists_evalLoop_eq_degree_smul`: the class of a map to the circle.
* `FloerTheory.CobordismDegree.exists_class_of_meridians`.
* `FloerTheory.CobordismDegree.exists_dual_maps`: the dual maps of an attaching system.
-/

open scoped Manifold ContDiff
open AlgebraicTopology FundamentalGroup Set FloerAnalysis FloerTheory.AbsoluteGrading

noncomputable section

namespace FloerTheory.CobordismDegree

variable {S G : Type} [TopologicalSpace S] [AddCommGroup G]

/-- A class of maps to the circle and a coefficient give a class of first cohomology. -/
theorem exists_evalLoop_eq_degree_smul [PathConnectedSpace S] (u : Bruschlinsky.H1 S) (g : G) :
    ∃ s : singularCohomologyB ℤ S G 1, ∀ γ : C(Circle, S),
      singularCohomologyB.evalLoop ℤ G (circleLoop γ) s = Bruschlinsky.degree γ u • g := by
  obtain ⟨f, rfl⟩ := Bruschlinsky.cls_surjective u
  obtain ⟨x₀⟩ : Nonempty S := inferInstance
  refine ⟨(singularCohomologyOneEquivHom ℤ S G x₀).symm ((zmultiplesHom G g).comp
    ((Bruschlinsky.loopPairing x₀ (Bruschlinsky.cls f)).comp
      (MonoidHom.toAdditive Abelianization.of))), fun γ => ?_⟩
  obtain ⟨a, ha⟩ := exists_representsLoop x₀ γ
  rw [Manifold3.evalLoop_circleLoop_eq_of_representsLoop _ ha, LinearEquiv.apply_symm_apply]
  have h := congrFun (FloerAnalysis.BDC.degreeHom_loopCls x₀ (fun _ : Unit => f) γ) ()
  rw [FloerAnalysis.BDC.loopCls_eq ha] at h
  rw [Bruschlinsky.degree_cls, ← h]
  rfl

variable [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] {d : ℕ} {b c : Fin d → Circle → S}

/-- **Classes with given values on meridians.** -/
theorem exists_class_of_meridians [PathConnectedSpace S]
    (hb : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b i))
    (hc : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i))
    (hcc : Pairwise fun i j => Disjoint (range (c i)) (range (c j))) (htr : IsTransversePair b c)
    {σ : Equiv.Perm (Fin d)} {L : Finset (Fin d)}
    (hdis : ∀ i j, j ≠ σ i → Disjoint (range (b i)) (range (c j)))
    (hone : ∀ i ∈ L, (range (b i) ∩ range (c (σ i))).ncard = 1) {x : Fin d → G}
    (hx : ∀ i ∉ L, x i = 0) :
    ∃ s : singularCohomologyB ℤ S G 1,
      (∀ i, singularCohomologyB.evalLoop ℤ G (circleLoop (circleMap (hc i))) s = 0) ∧
      ∀ i, singularCohomologyB.evalLoop ℤ G (circleLoop (circleMap (hb i))) s = x i := by
  choose u hu hself using fun i => exists_isDualClass (hc i)
  have hsw : ∀ i j s t, c j s = b i t → crossingSign (c j) (b i) s t ≠ 0 := fun i j s t h => by
    rw [Reflection.crossingSign_swap]
    simpa using htr i j t s h.symm
  have hcu : ∀ i j, Bruschlinsky.degree (circleMap (hc i)) (u j) = 0 := fun i j => by
    rcases eq_or_ne j i with rfl | hij
    · exact hself _
    · rw [hu j _ (hc i) fun s t h => absurd ⟨t, h.symm⟩ (disjoint_left.1 (hcc hij) ⟨s, rfl⟩),
        algebraicIntersection_eq_zero_of_disjoint (hcc hij)]
  choose s hs using fun i => exists_evalLoop_eq_degree_smul (u (σ i))
    (algebraicIntersection (c (σ i)) (b i) • x i)
  refine ⟨∑ i, s i, fun i => ?_, fun i => ?_⟩
  · rw [map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [hs, hcu, zero_smul]
  · rw [map_sum, Finset.sum_eq_single i (fun j _ hj => ?_) (by simp), hs, hu _ _ (hb i) (hsw _ _),
      smul_smul]
    · by_cases hi : i ∈ L
      · obtain ⟨p, hp⟩ := ncard_eq_one.1 (hone i hi)
        rw [algebraicIntersection_mul_self_of_meet_once (hc _).isEmbedding.injective
          (hb i).isEmbedding.injective (inter_comm _ _ ▸ hp) (hsw _ _), one_smul]
      · rw [hx i hi, smul_zero]
    · rw [hs, hu _ _ (hb i) (hsw _ _), algebraicIntersection_eq_zero_of_disjoint
        (hdis i _ (σ.injective.ne hj)).symm, zero_smul]

/-- The circles of an attaching system have dual maps to the circle. -/
theorem exists_dual_maps {a : Fin d → Circle → S} {z : S} (ha : IsAttachingFamily a z) :
    ∃ v : Fin d → C(S, Circle), ∀ i k,
      Circle.degree ((v i).comp (circleMap (ha.1 k))) = if i = k then 1 else 0 := by
  suffices ∀ i, ∃ u : Bruschlinsky.H1 S, ∀ k,
      Bruschlinsky.degree (circleMap (ha.1 k)) u = if i = k then 1 else 0 by
    choose u hu using this
    choose v hv using fun i => Bruschlinsky.cls_surjective (u i)
    exact ⟨v, fun i k => by rw [← Bruschlinsky.degree_cls, hv, hu]⟩
  intro i
  obtain ⟨c, hc, ⟨p, hp⟩, hdis, htr⟩ := exists_circle_crossing_once ha i
  obtain ⟨u, hu, -⟩ := exists_isDualClass hc
  have hsw : ∀ k s t, c s = a k t → crossingSign c (a k) s t ≠ 0 := fun k s t h => by
    rw [Reflection.crossingSign_swap]
    simpa using htr k t s h.symm
  refine ⟨algebraicIntersection c (a i) • u, fun k => ?_⟩
  rw [map_smul, hu _ (ha.1 k) (hsw k), smul_eq_mul]
  split_ifs with hik
  · subst hik
    exact algebraicIntersection_mul_self_of_meet_once hc.isEmbedding.injective
      (ha.1 i).isEmbedding.injective (inter_comm _ _ ▸ hp) (hsw i)
  · rw [algebraicIntersection_eq_zero_of_disjoint (hdis k (Ne.symm hik)).symm, mul_zero]

end FloerTheory.CobordismDegree
