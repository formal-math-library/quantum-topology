/-
A primitive of a multiple of the difference of two classes of fields, read on a splitting.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.EulerStructure.DifferenceClass.Proofs.Classification

/-!
# The windings of a primitive along the surface of a splitting

Let `η` be a primitive of `p` times the difference of the cochains of two maps without zeros, and
let both maps lift to spinors on the two handlebodies of a splitting.  Then `p` times the
difference of the two classes of transition maps on the surface is the difference of classes
coming from the two handlebodies, and on the loops of the surface `η` is, modulo `p`, minus the
windings of the first of these.

## Main results

* `FarFloer.Cosmetic.exists_circleMaps_of_primitive`: the two classes.
* `FarFloer.Cosmetic.loopPairing_circleLoop`: windings along a circle as degrees.
* `FarFloer.Cosmetic.degree_pullback_eq_zero`: they vanish on circles that are null-homotopic in
  the handlebody.
-/

open scoped Manifold Topology Simplicial Real
open Set Bruschlinsky AlgebraicTopology SingularSimplex
  FurtherProofs.RationalSurgery.SpinorCocycle FloerAnalysis.SpinClass PoleDegree EulerVect

noncomputable section

namespace FurtherProofs.RationalSurgery.FarFloer.Cosmetic

open FurtherProofs.RationalSurgery

/-- The winding of a map to the circle along the loop of a circle is the degree of the composite. -/
theorem loopPairing_circleLoop {X : Type} [TopologicalSpace X] (u : C(X, Circle))
    (w : C(Circle, X)) (γ : Path (w 1) (w 1))
    (hγ : ∀ t : unitInterval, γ t = w (Circle.exp (2 * π * t))) :
    loopPairing (w 1) (cls u) (loopAb γ) = Circle.degree (u.comp w) := by
  obtain ⟨F, hF⟩ := Circle.exists_lift (u.comp w)
  let Γ : C(unitInterval, ℝ) := ⟨fun t => F (2 * π * t), by fun_prop⟩
  show Multiplicative.toAdd (Circle.fundamentalGroupEquiv (u (w 1))
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.map u.continuous)))) = _
  rw [(Circle.fundamentalGroupEquiv_apply_eq_iff (γ.map u.continuous) Γ
    (fun t => (hF _).trans (congrArg u (hγ t).symm)) (Circle.degree (u.comp w))).2 ?_]
  · rfl
  have h := Circle.lift_add_two_pi F.continuous hF 0
  simpa [Γ] using h

/-- A class from a bigger space has degree zero along a circle null-homotopic there. -/
theorem degree_pullback_eq_zero {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (i : C(X, Y)) {w : C(Circle, X)} (hw : (i.comp w).Nullhomotopic) (h : H1 Y) :
    Bruschlinsky.degree w (pullback i h) = 0 := by
  obtain ⟨y, hy⟩ := hw
  obtain ⟨u, rfl⟩ := cls_surjective h
  rw [degree_pullback, degree_eq_of_homotopic hy, degree_cls]
  exact Circle.degree_const (u y)

variable {N : Type} [TopologicalSpace N]

/-- **A primitive on a splitting.**  Let `η` be a primitive of `p` times the difference of the
cochains of `G` and `G'`, let `c` and `c'` be the transition maps on the surface of their unit
lifts over two pieces homeomorphic to handlebodies, and let `x₀` be a point of the surface.  Then
classes `b₁`, `b₂` of the pieces have `p (c - c') = b₂ - b₁` on the surface, and on the loops at
`x₀` the sum of `η` and the winding of `b₁` is a multiple of `p`. -/
theorem exists_circleMaps_of_primitive {H₁ H₂ : Set N} {g₁ g₂ : ℕ}
    (f₁ : H₁ ≃ₜ Manifold3.handlebody g₁) (f₂ : H₂ ≃ₜ Manifold3.handlebody g₂)
    [PathConnectedSpace ↥(H₁ ∩ H₂)] [LocallyPathConnectedSpace ↥(H₁ ∩ H₂)]
    {G G' : C(N, ℝ × ℂ)} {s₁ s₂ t₁ t₂ : N → ℂ × ℂ} (hs₁ : IsLift G s₁ H₁) (hs₂ : IsLift G s₂ H₂)
    (ht₁ : IsLift G' t₁ H₁) (ht₂ : IsLift G' t₂ H₂) {c c' : C(↥(H₁ ∩ H₂), Circle)}
    (hc : ∀ x : ↥(H₁ ∩ H₂), (c x : ℂ) = spinorFactor (s₁ x) (s₂ x))
    (hc' : ∀ x : ↥(H₁ ∩ H₂), (c' x : ℂ) = spinorFactor (t₁ x) (t₂ x))
    {p : ℤ} {η : singularCochain N ℤ 1}
    (hη : singularCoboundary ℤ N ℤ 1 η = p • (cochain G - cochain G')) (x₀ : ↥(H₁ ∩ H₂)) :
    ∃ (b₁ : C(H₁, Circle)) (b₂ : C(H₂, Circle)),
      p • (cls c - cls c') = pullback (ContinuousMap.inclusion inter_subset_right) (cls b₂) -
          pullback (ContinuousMap.inclusion inter_subset_left) (cls b₁) ∧
        ∀ γ : Path x₀ x₀, p ∣ η (ofPath (γ.map continuous_subtype_val)) +
          loopPairing x₀ (pullback (ContinuousMap.inclusion inter_subset_left) (cls b₁))
            (loopAb γ) := by
  have hclosed : ∀ {H : Set N} {s t : N → ℂ × ℂ}, IsLift G s H → IsLift G' t H →
      ∀ σ, (∀ x, toMap σ x ∈ H) →
        singularCoboundary ℤ N ℤ 1 (p • (liftCochain G s - liftCochain G' t) - η) σ = 0 := by
    intro H s t hs ht σ hσ
    rw [map_sub, Pi.sub_apply, map_smul, Pi.smul_apply, map_sub, Pi.sub_apply, hη, Pi.smul_apply,
      Pi.sub_apply, singularCoboundary_liftCochain hs hσ, singularCoboundary_liftCochain ht hσ,
      sub_self]
  obtain ⟨b₁, hb₁⟩ := exists_circleMap_of_cocycle_on inter_subset_left f₁ (hclosed hs₁ ht₁) x₀
  obtain ⟨b₂, hb₂⟩ := exists_circleMap_of_cocycle_on inter_subset_right f₂ (hclosed hs₂ ht₂) x₀
  have hA₁ := inter_subset_left (t := H₂) (s := H₁)
  have hA₂ := inter_subset_right (t := H₂) (s := H₁)
  refine ⟨b₁, b₂, eq_of_loopPairing_loopAb (x := x₀) fun γ => ?_, fun γ => ?_⟩
  · rw [map_sub, map_zsmul, map_sub, AddMonoidHom.sub_apply, AddMonoidHom.smul_apply,
      AddMonoidHom.sub_apply, ← hb₁ γ, ← hb₂ γ,
      ← liftCochain_sub_ofPath (hs₁.mono hA₁) (hs₂.mono hA₂) hc γ,
      ← liftCochain_sub_ofPath (ht₁.mono hA₁) (ht₂.mono hA₂) hc' γ]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · rw [← hb₁ γ]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel]
    exact dvd_mul_right _ _

end FurtherProofs.RationalSurgery.FarFloer.Cosmetic

end
