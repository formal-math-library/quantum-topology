/-
Linking numbers of closed curves under maps of the circle and of space.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.FiniteTypeFoundations.Cobordism.Surface
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Cutting.PieceLink
import Canon.Lemmas.GordonLitherland.CrosscapLinking
import Canon.Lemmas.Knot.LoopLinking
import Canon.Lemmas.Manifold.Orientation.EuclideanDet
import Canon.Lemmas.Topology.CircleInvolution

/-!
# Linking numbers under maps of the circle and of space

Two closed curves which run along two others have the linking number of these times the two degrees.
An oriented embedding of space keeps linking numbers.

## Main results

* `FurtherTheorems.LMOFunctor.linkingIntegral_comp_circleMap`: maps of the circle.
* `FurtherTheorems.LMOFunctor.linkingIntegral_comp_of_isPositiveEmbeddingOn`: embeddings of space.
-/

open Set Canon.Clasper FiniteTypeFoundations

open Canon (standardOrientation)

noncomputable section

namespace FurtherTheorems.LMOFunctor

/-- A self-map of the circle which takes no point to its antipode has degree one. -/
theorem degree_eq_one_of_ne_neg {v : C(Circle, Circle)} (h : ∀ z, v z ≠ -z) :
    Circle.degree v = 1 := by
  let r : C(Circle, Circle) := ⟨fun z => -z, continuous_neg⟩
  have h1 := Circle.degree_eq_one_of_forall_apply_ne (f := v.comp r) fun z => by
    simpa [r] using h (-z)
  have h2 := Circle.degree_eq_one_of_forall_apply_ne (f := r) fun z e =>
    z.coe_ne_zero (self_eq_neg.1 (congrArg (fun w : Circle => (w : ℂ)) e).symm)
  rwa [Circle.degree_comp, h2, mul_one] at h1

/-- A closed curve in the image of an injective one is this curve after a self-map of the circle,
which has every property that holds for one choice at each point. -/
theorem exists_circleMap {e f : Circle → Space} (he : Continuous e) (hi : Function.Injective e)
    (hf : Continuous f) {p : Circle → Circle → Prop} (h : ∀ z, ∃ w, e w = f z ∧ p z w) :
    ∃ v : C(Circle, Circle), ∀ z, e (v z) = f z ∧ p z (v z) := by
  choose v hv using h
  exact ⟨⟨v, (he.isClosedEmbedding hi).isEmbedding.continuous_iff.2 (by
    simpa [Function.comp_def, hv] using hf)⟩, hv⟩

/-- Running two closed curves along self-maps of the circle multiplies their linking number by the
two degrees. -/
theorem linkingIntegral_comp_circleMap {k k' ℓ ℓ' : Circle → Space} (hk : Continuous k)
    (hℓ : Continuous ℓ) (hks : ContDiff ℝ 1 fun t : ℝ => k (Circle.exp t))
    (hks' : ContDiff ℝ 1 fun t : ℝ => k' (Circle.exp t))
    (hℓs : ContDiff ℝ 1 fun t : ℝ => ℓ (Circle.exp t))
    (hℓs' : ContDiff ℝ 1 fun t : ℝ => ℓ' (Circle.exp t)) (hne : ∀ z w, k z ≠ ℓ w)
    (u v : C(Circle, Circle)) (hu : ∀ z, k (u z) = k' z) (hv : ∀ z, ℓ (v z) = ℓ' z) :
    Knot.linkingIntegral (fun t => k' (Circle.exp t)) (fun t => ℓ' (Circle.exp t)) =
      Circle.degree u * Circle.degree v *
        Knot.linkingIntegral (fun t => k (Circle.exp t)) fun t => ℓ (Circle.exp t) := by
  have key : ∀ {k ℓ ℓ' : Circle → Space}, Continuous ℓ →
      (ContDiff ℝ 1 fun t : ℝ => k (Circle.exp t)) → (ContDiff ℝ 1 fun t : ℝ => ℓ (Circle.exp t)) →
      (ContDiff ℝ 1 fun t : ℝ => ℓ' (Circle.exp t)) → (∀ z w, k z ≠ ℓ w) →
      ∀ v : C(Circle, Circle), (∀ z, ℓ (v z) = ℓ' z) →
      Knot.linkingIntegral (fun t => k (Circle.exp t)) (fun t => ℓ' (Circle.exp t)) =
        Circle.degree v * Knot.linkingIntegral (fun t => k (Circle.exp t))
          fun t => ℓ (Circle.exp t) := fun {k ℓ ℓ'} hℓ hks hℓs hℓs' hne v hv => by
    have hp : Function.Periodic (fun t => k (Circle.exp t)) (2 * Real.pi) := fun t =>
      congrArg k (Circle.periodic_exp t)
    let E : C(Circle, ↥(range fun t : ℝ => k (Circle.exp t))ᶜ) :=
      ⟨fun z => ⟨ℓ z, fun ⟨t, ht⟩ => hne _ _ ht⟩, hℓ.subtype_mk _⟩
    rw [← Knot.loopLinking_mul_eq_linkingIntegral hks hp hℓs (fun s t => hne _ _) E fun _ => rfl,
      ← Knot.loopLinking_mul_eq_linkingIntegral hks hp hℓs'
        (fun s t => (hv (Circle.exp t)) ▸ hne _ _) (E.comp v) fun _ => hv _, Knot.loopLinking_comp]
    push_cast
    ring
  have hne' : ∀ z w, k' z ≠ ℓ w := fun z w => hu z ▸ hne _ _
  rw [key hℓ hks' hℓs hℓs' hne' v hv, Knot.linkingIntegral_symm hks' hℓs fun s t => hne' _ _,
    key hk hℓs hks hks' (fun z w e => hne _ _ e.symm) u hu,
    Knot.linkingIntegral_symm hℓs hks fun s t e => hne _ _ e.symm]
  ring

/-- An oriented embedding of space keeps linking numbers. -/
theorem linkingIntegral_comp_of_isPositiveEmbeddingOn {g : Space → Space}
    (hg : IsPositiveEmbeddingOn (standardOrientation 3) univ g) {c₁ c₂ : ℝ → Space}
    (h₁ : ContDiff ℝ 2 c₁) (h₂ : ContDiff ℝ 2 c₂) (hp₁ : Function.Periodic c₁ (2 * Real.pi))
    (hp₂ : Function.Periodic c₂ (2 * Real.pi)) (hne : ∀ s t, c₁ s ≠ c₂ t) :
    Knot.linkingIntegral (fun s => g (c₁ s)) (fun t => g (c₂ t)) = Knot.linkingIntegral c₁ c₂ := by
  have hd : 0 < (fderiv ℝ g 0).det := by
    have h := hg.preservesOrientationAt (p := 0) trivial
    rw [← Manifold.Orientation.toOther_euclidean] at h
    exact Manifold.Orientation.euclidean_preservesAt_iff_fderiv_det_pos.1
      ((Manifold.Orientation.preservesAt_iff_other _ _ _ _).2 h)
  obtain ⟨ρ, hρ⟩ := ((hp₁.compact_of_continuous (by positivity) h₁.continuous).union
    (hp₂.compact_of_continuous (by positivity) h₂.continuous)).isBounded.subset_ball 0
  rw [Knot.GordonLitherland.linkingIntegral_comp_of_injOn_ball (contMDiffOn_univ.1 hg.2.1).contDiff
    (hg.injOn.mono (subset_univ _)) hd.ne' h₁ h₂ hp₁ hp₂ hne (fun s => hρ (.inl ⟨s, rfl⟩))
    fun t => hρ (.inr ⟨t, rfl⟩), Real.sign_of_pos hd, one_mul]

end FurtherTheorems.LMOFunctor

end
