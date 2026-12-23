/-
The sign of an isomorphism which is moved to one that reverses the cokernel.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.TurnAlong
import Canon.Lemmas.FurtherProofs.PropertyP.Gluing.Stabilised

/-!
# Signs of isotopies

An operator becomes invertible with one more unknown, the multiple of a vector.  Isomorphisms carry
it to other operators, and along a path of such isomorphisms the sign of the turn does not change.
If the first of them keeps the operator and reverses the vector, the sign is minus one.

## Main result

* `FurtherProofs.InstantonKnot.Orientation.isTurned_of_isotopy`.
-/

open Filter Topology
open ContinuousLinearMap (IsFredholm)
open FurtherProofs.PropertyP (stabilised)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

/-- The operator `D` with one more unknown, the multiple of `q`. -/
private def withUnknown (D : X →L[ℝ] Y) (q : Y) : X × (Fin 1 → ℝ) →L[ℝ] Y × (Fin 0 → ℝ) :=
  stabilised D ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).smulRight q) 0

private theorem corner_withUnknown (D : X →L[ℝ] Y) (q : Y) : corner (withUnknown D q) = D := by
  ext x
  simp [withUnknown, corner]

private theorem continuous_withUnknown {Z : Type*} [TopologicalSpace Z] {D : Z → X →L[ℝ] Y}
    {q : Z → Y} (hD : Continuous D) (hq : Continuous q) :
    Continuous fun z => withUnknown (D z) (q z) := by
  have h1 (z : Z) : withUnknown (D z) (q z) = .inl ℝ Y _ ∘L (D z ∘L .fst ℝ X _ +
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).smulRight (q z)) ∘L
        .snd ℝ X _) := by
    ext x <;> simp [withUnknown]
  have h2 : Continuous fun z =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).smulRight (q z) :=
    continuous_clm_apply.2 fun u => continuous_const.smul hq
  simp only [h1]
  fun_prop

private theorem carried_withUnknown {D D' : X →L[ℝ] Y} {a : X ≃L[ℝ] X} {b : Y ≃L[ℝ] Y}
    (h : ∀ x, D' (a x) = b (D x)) (q : Y) :
    carried a b (withUnknown D q) = withUnknown D' (b q) := by
  ext x <;> simp [withUnknown, carried, ← h]

variable [CompleteSpace X] [CompleteSpace Y]

/-- **The sign of an isotopy.**  The isomorphisms `a l` and `β s l` carry `D (s, l, 0)` to
`D (s, l, 1)`. -/
theorem Orientation.isTurned_of_isotopy {D : ℝ × ℝ × ℝ → X →L[ℝ] Y} (hD : Continuous D)
    (hf : ∀ z, IsFredholm (D z)) (o : Orientation D) {a : ℝ → X ≃L[ℝ] X} {β : ℝ → ℝ → Y ≃L[ℝ] Y}
    (h : ∀ s l x, D (s, l, 1) (a l x) = β s l (D (s, l, 0) x)) {D₀ : X →L[ℝ] Y}
    (h0 : ∀ l, D (0, l, 0) = D₀) (h0' : ∀ t, D (0, 0, t) = D₀) {q : Y}
    (hq : (stabilised D₀ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ)
      0).smulRight q) (0 : X →L[ℝ] Fin 0 → ℝ)).IsInvertible) (hβ : β 0 0 q = -q)
    (hq' : Continuous fun l => β 0 l q) {l : ℝ} (hβ' : ∀ f, Continuous fun s => β s l f) (s : ℝ) :
    (o.comap (f := fun t => (s, l, t)) (by fun_prop)).IsTurned
      (o.comap (f := fun t => (s, l, t)) (by fun_prop)) 0 1 (a l) (β s l) (-1) := by
  set S := withUnknown D₀ q
  have hS : S.IsInvertible := hq
  have h1 : o.sign (0, l, 0) S = o.sign (0, 0, 0) S :=
    o.sign_eq_of_continuous (f := fun l => ((0 : ℝ), l, (0 : ℝ))) (by fun_prop)
      (R := fun _ => S) continuous_const (fun l => (corner_withUnknown _ _).trans (h0 l).symm)
        (fun _ => hS) l 0
  have h2 : o.sign (0, 0, 1) S = o.sign (0, 0, 0) S :=
    o.sign_eq_of_continuous (f := fun t => ((0 : ℝ), (0 : ℝ), t)) (by fun_prop)
      (R := fun _ => S) continuous_const (fun t => (corner_withUnknown _ _).trans (h0' t).symm)
        (fun _ => hS) 1 0
  have h3 (l : ℝ) : carried (a l) (β 0 l) S = withUnknown (D (0, l, 1)) (β 0 l q) :=
    carried_withUnknown (fun x => (h 0 l x).trans (by rw [h0])) q
  have h4 : o.sign (0, l, 1) (carried (a l) (β 0 l) S) =
      o.sign (0, 0, 1) (carried (a 0) (β 0 0) S) := by
    refine o.sign_eq_of_continuous (f := fun l => ((0 : ℝ), l, (1 : ℝ))) (by fun_prop)
      (R := fun l => carried (a l) (β 0 l) S) ?_ (fun l => by rw [h3, corner_withUnknown])
        (fun l => isInvertible_carried hS) l 0
    simp only [h3]
    exact continuous_withUnknown (hD.comp (by fun_prop)) hq'
  have h5 : carried (a 0) (β 0 0) S =
      onSecond Y (.refl ℝ (Fin 0 → ℝ)) ∘L S ∘L onSecond X (.neg ℝ) := by
    rw [h3, hβ, h0']
    ext x <;> simp [S, withUnknown, onSecond]
  have h6 : o.sign (0, 0, 1) (carried (a 0) (β 0 0) S) = -o.sign (0, 0, 1) S := by
    have h6 : LinearMap.det (ContinuousLinearEquiv.neg ℝ : (Fin 1 → ℝ) ≃L[ℝ] _).toLinearMap =
        -1 := by
      rw [show (ContinuousLinearEquiv.neg ℝ : (Fin 1 → ℝ) ≃L[ℝ] _).toLinearMap =
        (-1 : ℝ) • LinearMap.id from LinearMap.ext fun x => by simp, LinearMap.det_smul]
      simp
    have h7 : LinearMap.det (ContinuousLinearEquiv.refl ℝ (Fin 0 → ℝ)).toLinearMap = 1 :=
      LinearMap.det_id
    rw [h5, o.sign_onSecond ((corner_withUnknown _ _).trans (h0' 1).symm) hS, h6, h7]
    simp [S]
  have h7 : (o.comap (f := fun s => (s, l, (0 : ℝ))) (by fun_prop)).IsTurned
      (o.comap (f := fun s => (s, l, (1 : ℝ))) (by fun_prop)) 0 0 (a l) (β 0 l) (-1) := by
    refine Orientation.isTurned_of_sign_eq (h 0 l) ((corner_withUnknown _ _).trans (h0 l).symm) hS
      ?_
    show o.sign (0, l, 1) (carried (a l) (β 0 l) S) = -1 * o.sign (0, l, 0) S
    rw [h4, h6, h2, h1, neg_one_mul]
  have h8 := h7.of_preconnectedSpace (hD.comp (by fun_prop)) (hD.comp (by fun_prop))
    (fun s => hf _) hβ' (fun s => h s l) s
  exact ⟨h8.apply_eq, h8.sign_carried⟩

end FurtherProofs.InstantonKnot
