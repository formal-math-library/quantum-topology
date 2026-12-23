/-
Non-degenerate critical connections over orbifolds of dimension three and exact one-forms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.CalmEnd
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SimplyConnected

/-!
# Non-degenerate critical connections

The critical connections of a perturbed Chern-Simons function are irreducible and non-degenerate if
and only if they have no parallel sections and each one-form which keeps such a connection critical,
to first order, is the covariant derivative of a section.  This criterion does not involve the
divergence of the one-forms.

## Main result

* `FurtherProofs.Orbifold.SliceTerm.isRegular_iff`
-/

open scoped Manifold Quaternion

namespace FurtherProofs.Orbifold.SliceTerm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N]
  [BorelSpace N] [CompactSpace N] [T2Space N] {T : MetricFrame I N 3} {F : QuaternionBundle T}
  {S : SliceTerm F}

/-- **Critical connections are irreducible and non-degenerate** if and only if parallel sections
vanish and the one-forms which keep the connection critical, to first order, are exact. -/
theorem isRegular_iff : S.IsRegular ↔ ∀ A, S.IsCritical A →
    (∀ f, F.IsTest f → F.covForm A f = 0 → f = 0) ∧ ∀ a, F.IsConnection a →
      (∀ x i, F.covExtDeriv A a (i + 1) (i + 2) x + S.deriv A a x i = 0) →
        ∃ f, F.IsTest f ∧ F.covForm A f = a := by
  refine ⟨fun hS A hA => ⟨fun f hf => hS.eq_zero_of_covForm hA hf, fun a ha h0 => ?_⟩,
    fun h A hA u hu => ?_⟩
  · obtain ⟨f, hf, hf0, u, hu, hu'⟩ := hA.exists_hessian_eq_zero ha h0
    have h1 : F.IsTest f := ⟨hf, .of_compactSpace _, hf0⟩
    refine ⟨(-1 : ℝ) • f, h1.smul _, ?_⟩
    rw [QuaternionBundle.covForm_smul A hf, neg_one_smul]
    refine funext fun x => neg_eq_of_add_eq_zero_left ?_
    rw [← hu', hS A hA u hu]
    rfl
  · obtain ⟨h1, h2⟩ := hA.covForm_eq_zero hu
    have ha := isConnection_snd u
    obtain ⟨hp, hd⟩ := h A hA
    obtain ⟨f, hf, hfa⟩ := hd _ ha fun x i => by
      rw [← S.hessian_formPair_snd hA.1 ha, h2]
      rfl
    have h3 := hp _ ⟨(QuaternionBundle.isSmooth_imaginaryPairs.1 u.isSmooth).1, .of_compactSpace _,
      fun x => (u x).2.1⟩ h1
    have h4 := MetricBundle.gradient_eq_zero_of_divergence
      (F := (F.recentre hA.1.1).toMetricBundle) hf.isSmooth fun x => by
        rw [QuaternionBundle.gradient_recentre, hfa, QuaternionBundle.divergence_recentre,
          ← S.hessian_formPair_fst hA.1 ha, h2]
        rfl
    rw [QuaternionBundle.gradient_recentre, hfa] at h4
    refine DFunLike.ext _ _ fun x => Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_))
    exacts [congrFun h3 x, congrFun h4 x]

end FurtherProofs.Orbifold.SliceTerm
