import Canon.Bridge.Proofs.Surgery.VectorFramed

/-!
# The linking number of a framed knot with its push-off

The relation `Canon.HasPushOffLinking γ v k` says that all small shifts of a curve `γ` of period one
along a vector field `v` have Gauss linking integral `k` with `γ`. For framed knots this is the
relation `Knot.FramedLink.IsSelfLinkingNumber` between a framed knot and its self-linking number.
The official notion runs the knot with period `2π`.

## Main results

* `Published3.Links.hasPushOffLinking_iff_isSelfLinkingNumber`: the equivalence for a framed knot of
  period `2π`, run with period one.
* `Published3.Links.exists_framedKnot_forall_hasPushOffLinking_iff`: the equivalence for a simple
  regular closed curve of period one with a framing, run with period `2π`.
-/

noncomputable section

open scoped ContDiff
open Real

namespace Published3.Links

/-- The small shifts of a component of a framed link of period one have Gauss linking integral `k`
with it exactly when `k` is its framing number. -/
theorem hasPushOffLinking_iff_framingNumber_eq (F : Canon.SpatialFramedLink)
    (i : Fin F.numComponents) {k : ℤ} :
    Canon.HasPushOffLinking (F.curve i) (F.framing i) k ↔ F.framingNumber i = k :=
  ⟨F.framingNumber_eq_of_hasPushOffLinking i, fun h => h ▸ F.hasPushOffLinking_framingNumber i⟩

/-- For a framed knot `K`, run with period one, the small shifts along the field have Gauss linking
integral `k` with the knot exactly when `k` is the self-linking number of `K`. -/
theorem hasPushOffLinking_iff_isSelfLinkingNumber
    (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) {k : ℤ} :
    Canon.HasPushOffLinking (fun t => K.toFun 0 (2 * π * t)) (fun t => K.framing 0 (2 * π * t)) k ↔
      K.IsSelfLinkingNumber k :=
  (hasPushOffLinking_iff_framingNumber_eq K.toPeriodOneFramed (0 : Fin 1)).trans
    K.isSelfLinkingNumber_iff_framingNumber.symm

/-- A smooth regular closed curve `γ` of period one without double points, with a framing `v`, is a
framed knot once it is run with period `2π`; the small shifts of `γ` along `v` have Gauss linking
integral `k` with `γ` exactly when `k` is the self-linking number of this framed knot. -/
theorem exists_framedKnot_forall_hasPushOffLinking_iff {γ v : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ContDiff ℝ ∞ γ) (hp : Function.Periodic γ 1) (hd : ∀ t, deriv γ t ≠ 0)
    (hi : ∀ s t, γ s = γ t → ∃ k : ℤ, t = s + k) (hv : Canon.IsFraming γ v) :
    ∃ K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1,
      (∀ t, K.toFun 0 t = γ ((2 * π)⁻¹ * t)) ∧ (∀ t, K.framing 0 t = v ((2 * π)⁻¹ * t)) ∧
        ∀ k : ℤ, Canon.HasPushOffLinking γ v k ↔ K.IsSelfLinkingNumber k := by
  let F : Canon.SpatialFramedLink :=
    { numComponents := 1
      curve := fun _ => γ
      smooth := fun _ => hγ
      periodic := fun _ => hp
      deriv_ne_zero := fun _ => hd
      eq_imp := fun i j s t h => ⟨Subsingleton.elim i j, hi s t h⟩
      framing := fun _ => v
      isFraming := fun _ => hv }
  have h2 : (2 * π) ≠ 0 := by positivity
  refine ⟨.ofPeriodOneFramed F (Equiv.refl (Fin 1)), fun _ => rfl, fun _ => rfl, fun k => ?_⟩
  have h := hasPushOffLinking_iff_isSelfLinkingNumber
    (.ofPeriodOneFramed F (Equiv.refl (Fin 1))) (k := k)
  have e : ∀ f : ℝ → EuclideanSpace ℝ (Fin 3), (fun t => f ((2 * π)⁻¹ * (2 * π * t))) = f :=
    fun f => funext fun t => by rw [inv_mul_cancel_left₀ h2]
  exact (iff_of_eq (congrArg₂ (fun a b => Canon.HasPushOffLinking a b k) (e γ) (e v))).symm.trans h

end Published3.Links
