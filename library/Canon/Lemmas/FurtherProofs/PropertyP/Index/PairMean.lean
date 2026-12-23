import Canon.Lemmas.FurtherProofs.PropertyP.Index.RegularTerm

/-!
# The projection onto the twisted pairs

* `FurtherProofs.PropertyP.pairMean_eq_self_iff`: the pairs which the projection fixes are the
  twisted pairs.
* `FurtherProofs.PropertyP.SliceTerm.pairMean_hessianEnd`: the Hessian preserves the twisted
  pairs.
-/

open scoped Manifold ContDiff Quaternion
open Manifold FarTopology.InstantonClosed
open InstantonFloer.Closed (Form OrientedFrame PerturbationFamily)

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]}
  {o : Manifold.Orientation (𝓡 3) N} {e : OrientedFrame o}

/-- The pairs which the projection fixes are the twisted pairs. -/
theorem pairMean_eq_self_iff [Fintype G] (ht : IsTwist e.toFun q) {u : PairFields e} :
    pairMean ht u = u ↔ IsTwisted q (toPair u).1 ∧ IsConnection (𝓡 3) q (toPair u).2 := by
  rw [← toPair_injective.eq_iff, pairMean, toPair_liftPairMap]
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => Prod.ext (h.1.twistedMean_eq ht.ne_zero)
    (funext fun i => (h.2 i).2.2.twistedMean_eq ht.ne_zero)⟩
  · rw [← congrArg Prod.fst h]
    exact ht.isTwisted_twistedMean _
  · rw [← congrArg Prod.snd h]
    exact isConnection_twistedMean ht (isSmoothPair_toPair u).2.2

variable [MeasurableSpace N] [BorelSpace N] [CompactSpace N] {S : SliceTerm e.isFrame q}
  {A a : Form N} {P : PerturbationFamily e} {π : P.Element}

namespace SliceTerm

/-- **The Hessian preserves the twisted pairs.** -/
theorem pairMean_hessianEnd [Fintype G] (ht : IsTwist e.toFun q) (hA : IsConnection (𝓡 3) q A)
    (hS : ∀ b, IsConnection (𝓡 3) q b → P.gradientDeriv π A b = S.deriv A b) {u : PairFields e}
    (hu : pairMean ht u = u) :
    pairMean ht (hessianEnd P π hA.closed u) = hessianEnd P π hA.closed u := by
  obtain ⟨h1, h2⟩ := (pairMean_eq_self_iff ht).1 hu
  obtain ⟨h3, h4, -⟩ := isSmoothPair_toPair u
  have h5 := (isSmoothPair_toPair (hessianEnd P π hA.closed u)).2.2
  have h6 : ∀ i, MDifferentiable (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ((toPair u).2 i) := fun i =>
    (h2 i).1.mdifferentiable (by simp)
  rw [pairMean_eq_self_iff]
  rw [toPair_hessianEnd] at h5 ⊢
  refine ⟨fun g x => ?_, fun i => ⟨(h5 i).1, (h5 i).2, fun g x => ?_⟩⟩
  · show -covDivergence e.isFrame A (toPair u).2 (g • x) + 0 =
      q g * (-covDivergence e.isFrame A (toPair u).2 x + 0) * (q g)⁻¹
    rw [isTwisted_covDivergence ht (fun i => (hA i).2.2) h6 (fun i => (h2 i).2.2) g x, add_zero,
      add_zero, mul_neg, neg_mul]
  · show covDeriv e.toFun A (toPair u).1 i (g • x) +
      covExtDeriv e.isFrame A (toPair u).2 (i + 1) (i + 2) (g • x) +
        P.gradientDeriv π A (toPair u).2 i (g • x) = q g * (covDeriv e.toFun A (toPair u).1 i x +
          covExtDeriv e.isFrame A (toPair u).2 (i + 1) (i + 2) x +
            P.gradientDeriv π A (toPair u).2 i x) * (q g)⁻¹
    rw [isTwisted_covExtDeriv ht (fun i => (hA i).2.2) h6 (fun i => (h2 i).2.2) _ _ g x,
      (hA.covDeriv ht e.isFrame h3 h4 h1 i).2.2 g x, hS _ h2,
      (isConnection_deriv hA h2 i).2.2 g x]
    simp only [mul_add, add_mul]

end SliceTerm

end FurtherProofs.PropertyP
