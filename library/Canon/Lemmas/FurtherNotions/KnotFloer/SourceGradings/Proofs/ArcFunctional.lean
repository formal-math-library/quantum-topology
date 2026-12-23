/-
Lemmas only: closed chains of arcs as combinations of circles.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.NullBoundary
import Canon.Lemmas.FloerTheory.GradingAgreement.DualArcs
import Canon.Lemmas.FloerTheory.GradingAgreement.Proofs.DualSystem
import Canon.Lemmas.FloerTheory.GradingAgreement.Proofs.Intersection

/-!
# Closed chains of arcs

Arcs on the circles of one family from a tuple to another, and back on those of a second family,
turn every map to the circle by whole turns.  This is a functional on the first cohomology of the
surface.  It is an integral combination of the circles of an attaching family when it vanishes on
the classes that are dual to them.

## Main results

* `FurtherNotions.KnotFloer.exists_functional_of_arcs`: the functional of a closed chain.
* `FurtherNotions.KnotFloer.exists_eq_circleSum`: functionals that vanish on the dual classes.
* `FurtherNotions.KnotFloer.exists_mulVec_eq`: integral solutions over a free quotient.
-/

open scoped Manifold ContDiff Real
open Set Function Module Bruschlinsky HeegaardFloer FloerAnalysis FloerAnalysis.Surgery
  FloerTheory.AbsoluteGrading

noncomputable section

namespace FurtherNotions.KnotFloer

/-- **Closed chains of arcs.**  Arcs on the circles of two families that lead from a tuple to
another one and back turn every map to the circle as a sum of loops does. -/
theorem exists_functional_of_arcs {S : Type*} [TopologicalSpace S] [PathConnectedSpace S] {d : ℕ}
    {a c : Fin d → Circle → S} (ha : ∀ k, Continuous (a k)) (hc : ∀ k, Continuous (c k))
    {sa ea sc ec : Fin d → ℝ}
    (h₁ : SymmetricProductSpace.mk (fun k => a k (Circle.exp (ea k))) =
      SymmetricProductSpace.mk fun k => c k (Circle.exp (sc k)))
    (h₂ : SymmetricProductSpace.mk (fun k => c k (Circle.exp (ec k))) =
      SymmetricProductSpace.mk fun k => a k (Circle.exp (sa k))) :
    ∃ Φ : H1 S →ₗ[ℤ] ℤ, ∀ (u : C(S, Circle)) (Ha Hc : Fin d → ℝ → ℝ),
      (∀ k, IsCircleLift u (a k) (Ha k)) → (∀ k, IsCircleLift u (c k) (Hc k)) →
      ∑ k, (Ha k (ea k) - Ha k (sa k)) + ∑ k, (Hc k (ec k) - Hc k (sc k)) =
        Φ (cls u) * (2 * π) := by
  set τ : ∀ w, Path (PathConnectedSpace.nonempty (X := S)).some w :=
    fun w => PathConnectedSpace.somePath _ w
  set φ : C(S, Circle) → S → ℝ := fun u w => Circle.displacement u (τ w)
  have harc : ∀ {e : Circle → S}, Continuous e → ∀ s t : ℝ, ∃ γ : C(Circle, S),
      ∀ u H, IsCircleLift u e H → H t - H s = Circle.degree (u.comp γ) * (2 * π) +
        φ u (e (Circle.exp t)) * (2 * π) - φ u (e (Circle.exp s)) * (2 * π) := by
    intro e he s t
    obtain ⟨γ, hγ⟩ := Joined.exists_circle_degree
      (((τ _).trans (curvePath e he s t)).trans (τ _).symm)
    refine ⟨γ, fun u H hH => ?_⟩
    have h := hγ u
    rw [Circle.displacement_trans, Circle.displacement_trans, Circle.displacement_symm,
      displacement_curvePath he hH] at h
    simp only [φ]
    field_simp at h ⊢
    linarith
  choose γa hA using fun k => harc (ha k) (sa k) (ea k)
  choose γc hC using fun k => harc (hc k) (sc k) (ec k)
  refine ⟨∑ k, degree (γa k) + ∑ k, degree (γc k), fun u Ha Hc la lc => ?_⟩
  simp only [fun k => hA k u _ (la k), fun k => hC k u _ (lc k), Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [Joined.sum_eq_of_mk_eq (φ u) h₁, Joined.sum_eq_of_mk_eq (φ u) h₂]
  simp only [LinearMap.add_apply, LinearMap.sum_apply, degree_cls, Int.cast_add, Int.cast_sum]
  ring

/-- **Integral solutions.**  Let the columns of a matrix span a subgroup with free quotient.  A
vector orthogonal to all that is orthogonal to the columns is an integral combination of them. -/
theorem exists_mulVec_eq {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℤ}
    [Module.Free ℤ ((Fin d → ℤ) ⧸ Submodule.span ℤ (range Q.col))] {q : Fin d → ℤ}
    (h : ∀ j : Fin d → ℤ, (∀ l, ∑ k, j k * Q k l = 0) → ∑ k, j k * q k = 0) :
    ∃ r : Fin d → ℤ, Q.mulVec r = q := by
  set N := Submodule.span ℤ (range Q.col)
  have h0 : N.mkQ q = 0 := (Module.forall_dual_apply_eq_zero_iff ℤ _).1 fun f => by
    have hf : ∀ v : Fin d → ℤ, f (N.mkQ v) = ∑ k, f (N.mkQ (Pi.single k 1)) * v k := fun v => by
      conv_lhs => rw [show v = ∑ k, v k • Pi.single k (1 : ℤ) by
        ext l; simp [Finset.sum_apply, Pi.single_apply]]
      simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
    rw [hf]
    refine h _ fun l => ?_
    have hl : N.mkQ (Q.col l) = 0 :=
      (Submodule.Quotient.mk_eq_zero N).2 (Submodule.subset_span (mem_range_self l))
    have := hf (Q.col l)
    rw [hl, map_zero] at this
    exact this.symm
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1
    ((Submodule.Quotient.mk_eq_zero N).1 h0)
  refine ⟨r, funext fun k => ?_⟩
  rw [← hr]
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {d : ℕ} {a : Fin d → Circle → S} {z : S}

/-- **Functionals that vanish on the dual classes** of an attaching family are integral combinations
of its circles. -/
theorem exists_eq_circleSum (hS : _root_.Surface.IsOfType S d 0 0) (ha : IsAttachingFamily a z)
    {u : Fin d → H1 S} (hu : ∀ k, IsDualClass (a k) (u k))
    (hu0 : ∀ k, degree (circleMap (ha.1 k)) (u k) = 0) (Φ : H1 S →ₗ[ℤ] ℤ) (h : ∀ k, Φ (u k) = 0) :
    ∃ n : Fin d → ℤ, Φ = circleSum a ha.isCurveFamily.continuous n := by
  classical
  obtain ⟨δ, hδ, hd⟩ := FloerTheory.GradingAgreement.exists_dual_system hS ha
  obtain ⟨v, hva, hvδ⟩ := hd.exists_dual_classes ha hδ
  -- a class without degree along the circles of the two systems is zero
  have hz : ∀ U : H1 S, (∀ k, degree (circleMap (ha.1 k)) U = 0) →
      (∀ k, degree (circleMap (hδ.1 k)) U = 0) → U = 0 := fun U h₁ h₂ =>
    eq_zero_of_forall_degree hS ha fun ε hε => by
      obtain ⟨n, m, hnm⟩ := hd.exists_degree_eq_sum hS ha hδ (circleMap hε)
      obtain ⟨w, rfl⟩ := cls_surjective U
      rw [degree_cls, hnm w]
      simp only [degree_cls] at h₁ h₂
      simp [h₁, h₂]
  set s : Fin d → ℤ := fun k => algebraicIntersection (a k) (δ k)
  have hs : ∀ k, s k * s k = 1 := fun k => hd.algebraicIntersection_mul_self
    (fun i => (ha.1 i).isEmbedding.injective) (fun i => (hδ.1 i).isEmbedding.injective) k
  have hua : ∀ k l, degree (circleMap (ha.1 l)) (u k) = 0 := fun k l => by
    rcases eq_or_ne k l with rfl | hkl
    · exact hu0 k
    · have hdis : Disjoint (range (a k)) (range (a l)) := ha.2.1 hkl
      rw [hu k _ (ha.1 l) fun s t e =>
        absurd ⟨t, e.symm⟩ (disjoint_left.1 hdis (mem_range_self s))]
      exact algebraicIntersection_eq_zero_of_disjoint hdis
  have huδ : ∀ k l, degree (circleMap (hδ.1 l)) (u k) = if l = k then s k else 0 := fun k l => by
    rw [hu k _ (hδ.1 l) (hd.transverse k l)]
    split_ifs with hkl
    · rw [hkl]
    · exact algebraicIntersection_eq_zero_of_disjoint (hd.disjoint k l (Ne.symm hkl))
  refine ⟨fun k => Φ (v k), LinearMap.ext fun U => ?_⟩
  have hU : U = ∑ k, degree (circleMap (ha.1 k)) U • v k +
      ∑ k, (s k * degree (circleMap (hδ.1 k)) U) • u k := by
    refine sub_eq_zero.1 (hz _ (fun l => ?_) fun l => ?_)
    · simp only [map_sub, map_add, map_sum, map_zsmul, hua, smul_zero, Finset.sum_const_zero,
        add_zero, FloerTheory.AbsoluteGrading.circleMap, hva]
      simp
    · simp only [map_sub, map_add, map_sum, map_zsmul, huδ, FloerTheory.AbsoluteGrading.circleMap,
        hvδ, smul_zero, Finset.sum_const_zero, zero_add]
      simp only [smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [mul_right_comm, hs, one_mul, sub_self]
  conv_lhs => rw [hU]
  simp only [map_add, map_sum, map_zsmul, h, smul_zero, Finset.sum_const_zero, add_zero, circleSum,
    LinearMap.sum_apply, LinearMap.smul_apply]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

end FurtherNotions.KnotFloer

end
