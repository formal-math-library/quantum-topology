/-
The kernel of the Hessian at a regular critical point.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.GaugeRow
import Canon.Lemmas.GaugeAnalysis.ClosedVariation
import Canon.Lemmas.FurtherProofs.PropertyP.Index.RegularTerm
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.HolonomyGradient
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.ProjectionSolve
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.TermGradient

/-!
# Regular critical points

At a critical point the Hessian vanishes on the directions of the gauge transformations.  At a
regular one these are all forms on which it vanishes: the Hessian preserves the twisted pairs of a
function and a form, and has no kernel there, so it is onto.

## Main results

* `FurtherProofs.PropertyP.SliceTerm.IsCritical.hessian_covDeriv`: the directions of the gauge
  transformations.
* `FurtherProofs.PropertyP.SliceTerm.IsRegular.exists_covDeriv_eq`: there are no others.
-/

open scoped Manifold ContDiff Quaternion
open Manifold FarTopology.InstantonClosed GaugeAnalysis
open InstantonFloer.Closed (Form OrientedFrame PerturbationFamily l2Inner starCovCurl hessian)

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

/-- **The directions of the gauge transformations** lie in the kernel of the Hessian at a critical
point. -/
theorem IsCritical.hessian_covDeriv (hA : S.IsCritical A)
    (hP : ∀ A, IsConnection (𝓡 3) q A → P.gradient π A = S.toFun A) {f : N → ℍ[ℝ]}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f) (hre : ∀ x, (f x).re = 0) :
    (hessian P π A (0, covDeriv e.toFun A f)).2 = 0 := by
  rw [hessian_form_snd]
  funext i x
  refine (Cylinder.starCovCurl_add_gradientDeriv_covDeriv P π hA.1.closed hf hre i x).trans ?_
  rw [(vectorField_eq_zero_iff hP hA.1).2 hA]
  simp [Ring.lie_def]

/-- **The kernel of the Hessian at a regular critical point** consists of the directions of the
gauge transformations. -/
theorem IsRegular.exists_covDeriv_eq [T2Space N] [Finite G] (hreg : S.IsRegular A)
    (ht : IsTwist e.toFun q) (hS : S.IsHolonomyGradient) (hA : S.IsCritical A)
    (ha : IsConnection (𝓡 3) q a) (h0 : starCovCurl e A a + S.deriv A a = 0) :
    ∃ f : N → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f ∧ (∀ x, (f x).re = 0) ∧ IsTwisted q f ∧
      covDeriv e.toFun A f = a := by
  have := Fintype.ofFinite G
  obtain ⟨P, π, hP⟩ := hS.exists_gradient_eq
  have hd : ∀ b, IsConnection (𝓡 3) q b → P.gradientDeriv π A b = S.deriv A b := fun b hb =>
    gradientDeriv_eq hP hA.1 hb
  obtain ⟨C, -, hC⟩ := exists_norm_le_of_isRegular ht hA.1 hd hreg
  obtain ⟨u, hu, hua⟩ := (solvableOperator_hessianEnd P π hA.1.closed).exists_apply_eq_of_projection
    (f := formField e a ha.closed) (norm_pairMean_le ht)
    (fun u => by
      rw [pairMean_eq_self_iff, pairMean, toPair_liftPairMap]
      exact ⟨ht.isTwisted_twistedMean _, isConnection_twistedMean ht (isSmoothPair_toPair u).2.2⟩)
    (fun u => pairMean_hessianEnd ht hA.1 hd)
    (fun u hu hpu => norm_le_zero_iff.1 (by simpa [hu] using hC u hpu))
    (by
      rw [pairMean_eq_self_iff, toPair_formField]
      exact ⟨fun g x => by simp, ha⟩)
  obtain ⟨hu1, hu2⟩ := (pairMean_eq_self_iff ht).1 hu
  obtain ⟨hf, hf0, -⟩ := isSmoothPair_toPair u
  set b := a - covDeriv e.toFun A (toPair u).1 with hb
  have hfc := (hA.1.covDeriv ht e.isFrame hf hf0 hu1).closed
  have hbc : InstantonFloer.Closed.IsConnection b := ha.closed.sub hfc
  have h1 : (hessian P π A (0, (toPair u).2)).2 = b := by
    have h2 := congrArg (fun v => (toPair v).2) hua
    simp only [toPair_formField, toPair_hessianEnd] at h2
    rw [hessian_form_snd, hb, ← h2]
    funext i x
    show _ = covDeriv e.toFun A (toPair u).1 i x + starCovCurl e A (toPair u).2 i x +
      P.gradientDeriv π A (toPair u).2 i x - covDeriv e.toFun A (toPair u).1 i x
    rw [Pi.add_apply, Pi.add_apply]
    abel
  have h2 : (hessian P π A (0, b)).2 = 0 := by
    have h3 : formField e b hbc = formField e a ha.closed - formField e _ hfc :=
      toPair_injective <| by simp only [map_sub, toPair_formField, Prod.mk_sub_mk, sub_zero, hb]
    rw [← toPair_formField (e := e) hbc, ← toPair_hessianEnd P π hA.1.closed, h3, map_sub, map_sub,
      toPair_hessianEnd, toPair_hessianEnd, toPair_formField, toPair_formField, Prod.snd_sub,
      hA.hessian_covDeriv hP hf hf0, hessian_form_snd, hd a ha, h0, sub_zero]
  have h3 : b = 0 := eq_zero_of_l2Inner_self e (fun i => (hbc i).1.continuous) <| by
    nth_rw 1 [← h1]
    rw [l2Inner_hessian_comm P π hA.1.closed hu2.closed hbc, h2]
    simp [l2Inner]
  exact ⟨(toPair u).1, hf, hf0, hu1, (sub_eq_zero.1 h3).symm⟩

end SliceTerm

end FurtherProofs.PropertyP
