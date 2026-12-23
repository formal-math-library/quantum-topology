/-
Operators with further conditions on their kernels.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.WeakSpaces

/-!
# Operators with further conditions

An operator which is onto is an isomorphism together with further conditions which determine the
elements of its kernel.  Two such isomorphisms differ by the sign of the determinants of the
conditions on the kernel.

## Main definition

* `FurtherProofs.InstantonKnot.withConditions L q`: the operator `L` with the conditions `q`.

## Main results

* `FurtherProofs.InstantonKnot.isInvertible_withConditions`: isomorphisms.
* `FurtherProofs.InstantonKnot.relSign_withConditions`: their signs.
-/

open Function Module
open FurtherProofs.PropertyP (relSign)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {X Y Φ W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- The operator `L` with the further conditions `q`. -/
def withConditions (L : X →L[ℝ] Y × Φ) (q : X →L[ℝ] W) : X →L[ℝ] Y × (Φ × W) :=
  (ContinuousLinearEquiv.prodAssoc ℝ Y Φ W).toContinuousLinearMap ∘L L.prod q

variable {L : X →L[ℝ] Y × Φ} {q q' : X →L[ℝ] W}

private theorem withConditions_eq_iff {v : X} {y : Y} {φ : Φ} {w : W} :
    withConditions L q v = (y, φ, w) ↔ L v = (y, φ) ∧ q v = w := by
  have h1 : withConditions L q v = ((L v).1, (L v).2, q v) := rfl
  rw [h1, Prod.mk.injEq, Prod.mk.injEq, ← and_assoc, Prod.ext_iff]

/-- An isomorphism with further conditions is onto. -/
theorem surjective_of_isInvertible (h : (withConditions L q).IsInvertible) : Surjective L := by
  obtain ⟨e, he⟩ := h
  rintro ⟨y, φ⟩
  exact ⟨_, (withConditions_eq_iff.1 ((DFunLike.congr_fun he _).symm.trans
    (e.apply_symm_apply (y, φ, 0)))).1⟩

/-- The kernel of an operator which is an isomorphism with further conditions. -/
theorem exists_kerEquiv (h : (withConditions L q).IsInvertible) :
    ∃ e : L.ker ≃ₗ[ℝ] W, ∀ v, e v = q v := by
  obtain ⟨e, he⟩ := h
  refine ⟨.ofBijective (q.toLinearMap ∘ₗ L.ker.subtype)
    ⟨(injective_iff_map_eq_zero _).2 fun v hv => Subtype.ext (e.injective ?_), fun w => ?_⟩,
      fun v => rfl⟩
  · have h1 : withConditions L q v = (0, 0, 0) := withConditions_eq_iff.2 ⟨v.2, hv⟩
    exact ((DFunLike.congr_fun he _).trans h1).trans (map_zero e).symm
  · have h1 := withConditions_eq_iff.1 ((DFunLike.congr_fun he _).symm.trans
      (e.apply_symm_apply (0, 0, w)))
    exact ⟨⟨_, h1.1⟩, h1.2⟩

variable [FiniteDimensional ℝ W] {B : W →L[ℝ] X} (hB : ∀ v, L v = 0 ↔ ∃ w, B w = v)
include hB

/-- Further conditions are independent on the kernel. -/
theorem det_ne_zero_of_isInvertible (hB' : Injective B) (h : (withConditions L q).IsInvertible) :
    (q ∘L B).det ≠ 0 := by
  obtain ⟨e, he⟩ := exists_kerEquiv h
  have h1 : Injective (q ∘L B) := fun w w' hw => hB' (congrArg Subtype.val (e.injective
    (a₁ := ⟨B w, (hB _).2 ⟨w, rfl⟩⟩) (a₂ := ⟨B w', (hB _).2 ⟨w', rfl⟩⟩)
      (by rw [he, he]; exact hw)))
  exact (LinearEquiv.ofInjectiveEndo (q ∘L B).toLinearMap h1).isUnit_det'.ne_zero

/-- **Isomorphisms** from independent conditions on the kernel. -/
theorem isInvertible_withConditions [CompleteSpace X] [CompleteSpace Y] [CompleteSpace Φ]
    (hL : Surjective L) (h : (q ∘L B).det ≠ 0) : (withConditions L q).IsInvertible := by
  have := FiniteDimensional.complete ℝ W
  let e := (q ∘L B).toContinuousLinearEquivOfDetNeZero h
  have he (w : W) : e w = q (B w) := rfl
  have h1 : Injective (withConditions L q) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨h1, h2⟩ := (withConditions_eq_iff (y := 0) (φ := 0) (w := 0)).1 hv
    obtain ⟨w, rfl⟩ := (hB v).1 h1
    rw [← he, e.map_eq_zero_iff] at h2
    rw [h2, map_zero]
  have h2 : Surjective (withConditions L q) := by
    rintro ⟨y, φ, w⟩
    obtain ⟨v, hv⟩ := hL (y, φ)
    refine ⟨v + B (e.symm (w - q v)), withConditions_eq_iff.2 ⟨?_, ?_⟩⟩
    · rw [map_add, hv, (hB _).2 ⟨_, rfl⟩, add_zero]
    · rw [map_add, ← he, e.apply_symm_apply, add_sub_cancel]
  exact ⟨.ofBijective _ (LinearMap.ker_eq_bot.2 h1) (LinearMap.range_eq_top.2 h2),
    ContinuousLinearEquiv.coe_ofBijective _ _ _⟩

/-- **The signs** of two isomorphisms. -/
theorem relSign_withConditions [Subsingleton Φ] (h : (withConditions L q).IsInvertible)
    (h' : (withConditions L q').IsInvertible) (hq : (q ∘L B).det ≠ 0) :
    relSign (withConditions L q) (withConditions L q') =
      SignType.sign ((q ∘L B).det * (q' ∘L B).det) := by
  let e := (q ∘L B).toContinuousLinearEquivOfDetNeZero hq
  have he (w : W) : e w = q (B w) := rfl
  let C : Φ × W →L[ℝ] Φ × W :=
    (ContinuousLinearMap.id ℝ Φ).prodMap ((q' ∘L B) ∘L e.symm.toContinuousLinearMap)
  have h1 : C.det * (q ∘L B).det = (q' ∘L B).det := by
    have h2 : C.det = ((q' ∘L B) ∘L e.symm.toContinuousLinearMap).det :=
      (LinearMap.det_prodMap LinearMap.id _).trans (by rw [LinearMap.det_id, one_mul])
    rw [h2]
    refine (LinearMap.det_comp _ _).symm.trans (congrArg LinearMap.det (LinearMap.ext fun w => ?_))
    exact congrArg (fun w => q' (B w)) (e.symm_apply_apply w)
  rw [WeakSpaces.relSign_eq_sign_det h h' (fun x => rfl) (C := C), ← h1]
  · rw [mul_comm C.det, ← mul_assoc, sign_mul, sign_pos (mul_self_pos.2 hq), one_mul]
  · rintro v ⟨φ, w⟩ hv
    obtain ⟨h2, h3⟩ := withConditions_eq_iff.1 hv
    obtain ⟨w', rfl⟩ := (hB v).1 (h2.trans (Prod.ext rfl (Subsingleton.elim _ _)))
    refine Prod.ext (Subsingleton.elim _ _) ?_
    show q' (B w') = q' (B (e.symm w))
    rw [← h3, ← he, e.symm_apply_apply]

end FurtherProofs.InstantonKnot
