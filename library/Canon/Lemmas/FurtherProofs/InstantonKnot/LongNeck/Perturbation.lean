/-
Perturbations on manifolds with long necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.Perturbation
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Basic

/-!
# Perturbations and long necks

On a neck a perturbation only depends on the values of the connection on the slices.  So
perturbations on the two halves of a manifold with a long neck are parts of one perturbation.

## Main definitions

* `FurtherProofs.InstantonKnot.Perturbation.IsLocalOver P π`: the perturbation at a point only
  depends on the connection on the fibre of `π` through this point.
* `FurtherProofs.InstantonKnot.Perturbation.IsCarriedBy P' P π j`: the identification `j` carries
  the perturbation `P'` to `P`.
* `FurtherProofs.InstantonKnot.LongNeck.IsGluedPerturbation X P P' P''`: the perturbation `P` is
  made of perturbations on the halves.

## Main results

* `FurtherProofs.InstantonKnot.Perturbation.IsLocalOver.toFun_eq`,
  `FurtherProofs.InstantonKnot.Perturbation.IsLocalOver.deriv_eq`: connections which agree on a
  fibre.
* `FurtherProofs.InstantonKnot.Perturbation.IsLocalOver.deriv_smul`: the derivative commutes with
  functions which are constant on the fibres.
-/

open scoped Manifold ContDiff ENNReal
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP (FormSpace)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {L : Type*}
  [TopologicalSpace L] [ChartedSpace H' L] [IsManifold I' ∞ L] [MeasurableSpace L] [BorelSpace L]
  {T' : MetricFrame I' L 4} {F' : QuaternionBundle T'}

namespace Perturbation

/-- The perturbation at a point only depends on the connection on the fibre of `π` through this
point. -/
def IsLocalOver (P : Perturbation F) (π : M → ℝ) : Prop :=
  ∀ (f h : M → ℝ≥0∞) (x : M), (∀ y, π y = π x → f y = h y) →
    P.majorant.toFun f x = P.majorant.toFun h x

namespace IsLocalOver

variable {P : Perturbation F} {π : M → ℝ} {A B a b : M → FormSpace} {x : M} (h : P.IsLocalOver π)
include h

theorem majorant_eq_zero (ha : ∀ y, π y = π x → a y = 0) :
    P.majorant.toFun (fun y => ‖a y‖ₑ) x = 0 := by
  rw [h _ (fun _ => 0) x fun y hy => by rw [ha y hy, enorm_zero]]
  simpa using congrFun (P.majorant.smul 0 (f := fun _ => 0) measurable_const) x

theorem deriv_eq_zero (hA : F.IsConnection A) (ha : F.IsConnection a)
    (h0 : ∀ y, π y = π x → a y = 0) : P.deriv A a x = 0 := by
  have h1 := P.enorm_deriv_le x hA ha
  rwa [h.majorant_eq_zero h0, nonpos_iff_eq_zero, enorm_eq_zero] at h1

/-- Perturbations of connections which agree on a fibre. -/
theorem toFun_eq (hA : F.IsConnection A) (hB : F.IsConnection B)
    (hAB : ∀ y, π y = π x → A y = B y) : P.toFun A x = P.toFun B x := by
  have h0 : ∀ y, π y = π x → (B - A) y = 0 := fun y hy => by
    rw [Pi.sub_apply, hAB y hy, sub_self]
  have h1 := P.enorm_sub_le x hA (hB.sub hA)
  rw [h.majorant_eq_zero h0, zero_pow two_ne_zero, nonpos_iff_eq_zero, enorm_eq_zero,
    add_sub_cancel, h.deriv_eq_zero hA (hB.sub hA) h0, sub_zero, sub_eq_zero] at h1
  exact h1.symm

/-- Derivatives at connections which agree on a fibre, in directions which agree on it. -/
theorem deriv_eq (hA : F.IsConnection A) (hB : F.IsConnection B) (ha : F.IsConnection a)
    (hb : F.IsConnection b) (hAB : ∀ y, π y = π x → A y = B y)
    (hab : ∀ y, π y = π x → a y = b y) : P.deriv A a x = P.deriv B b x := by
  have h1 := P.enorm_deriv_sub_le x hA ha (hB.sub hA)
  rw [h.majorant_eq_zero (a := B - A) fun y hy => by rw [Pi.sub_apply, hAB y hy, sub_self],
    zero_mul, nonpos_iff_eq_zero, enorm_eq_zero, add_sub_cancel, sub_eq_zero] at h1
  have h2 := h.deriv_eq_zero hB (ha.sub hb) fun y hy => by rw [Pi.sub_apply, hab y hy, sub_self]
  have h3 := P.deriv_add hB (ha.sub hb) hb
  rw [sub_add_cancel] at h3
  rw [← h1, h3, Pi.add_apply, h2, zero_add]

/-- **The derivative commutes with functions which are constant on the fibres.** -/
theorem deriv_smul (hA : F.IsConnection A) (ha : F.IsConnection a) {φ : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hφπ : ∀ y, π y = π x → φ y = φ x) :
    P.deriv A (fun x => φ x • a x) x = φ x • P.deriv A a x :=
  (h.deriv_eq hA hA (ha.smul hφ) (ha.const_smul (φ x)) (fun _ _ => rfl) fun y hy => by
    rw [hφπ y hy, Pi.smul_apply]).trans (congrFun (P.deriv_smul (φ x) hA ha) x)

/-- Fewer fibres. -/
theorem mono {π' : M → ℝ} (hπ : ∀ x y, π y = π x → π' y = π' x) : P.IsLocalOver π' :=
  fun _ _ x hf => h _ _ x fun y hy => hf y (hπ x y hy)

end IsLocalOver

theorem isLocalOver_zero {π : M → ℝ} : (0 : Perturbation F).IsLocalOver π := fun _ _ _ _ => rfl

/-- The identification `j` carries the perturbation `P'` to `P`, where `P'` is local over `π`. -/
structure IsCarriedBy (P' : Perturbation F') (P : Perturbation F) (π : L → ℝ)
    (j : OpenPartialHomeomorph L M) : Prop where
  toFun_eq {A : M → FormSpace} {B : L → FormSpace} {x : L} : F.IsConnection A →
    F'.IsConnection B → x ∈ j.source → (∀ y, π y = π x → A (j y) = B y) →
      P.toFun A (j x) = P'.toFun B x
  deriv_eq {A a : M → FormSpace} {B b : L → FormSpace} {x : L} : F.IsConnection A →
    F.IsConnection a → F'.IsConnection B → F'.IsConnection b → x ∈ j.source →
      (∀ y, π y = π x → A (j y) = B y) → (∀ y, π y = π x → a (j y) = b y) →
        P.deriv A a (j x) = P'.deriv B b x

/-- The inverse of the identification carries the perturbation back. -/
theorem IsCarriedBy.symm {P' : Perturbation F'} {P : Perturbation F} {π' : L → ℝ} {π : M → ℝ}
    {j : OpenPartialHomeomorph L M} (h : P'.IsCarriedBy P π' j)
    (hπ : ∀ x ∈ j.source, ∀ y, π' y = π' x → y ∈ j.source ∧ π (j y) = π (j x)) :
    P.IsCarriedBy P' π j.symm where
  toFun_eq {B A y} hB hA hy hAB := by
    have h1 := j.map_target hy
    rw [← h.toFun_eq hA hB h1 fun z hz => ?_, j.right_inv hy]
    obtain ⟨h2, h3⟩ := hπ _ h1 z hz
    rw [j.right_inv hy] at h3
    rw [← hAB _ h3, j.left_inv h2]
  deriv_eq {B b A a y} hB hb hA ha hy hAB hab := by
    have h1 := j.map_target hy
    rw [← h.deriv_eq hA ha hB hb h1 (fun z hz => ?_) fun z hz => ?_, j.right_inv hy]
    all_goals
      obtain ⟨h2, h3⟩ := hπ _ h1 z hz
      rw [j.right_inv hy] at h3
    · rw [← hAB _ h3, j.left_inv h2]
    · rw [← hab _ h3, j.left_inv h2]

end Perturbation

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [MeasurableSpace E''] [BorelSpace E''] [CompleteSpace E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {R : Type*}
  [TopologicalSpace R] [ChartedSpace H'' R] [IsManifold I'' ∞ R] [MeasurableSpace R] [BorelSpace R]
  {T'' : MetricFrame I'' R 4} {F'' : QuaternionBundle T''} {s : L → ℝ} {s' : R → ℝ} {r : ℝ}

/-- The perturbation `P` on a manifold with a long neck is made of `P'` and `P''`, and on the neck
it only depends on the slices. -/
structure LongNeck.IsGluedPerturbation (X : LongNeck T' s T'' s' T r) (P : Perturbation F)
    (P' : Perturbation F') (P'' : Perturbation F'') : Prop where
  isIdentification_left : F'.toMetricBundle.IsIdentification F.toMetricBundle X.left
  isIdentification_right : F''.toMetricBundle.IsIdentification F.toMetricBundle X.right
  isCarriedBy_left : P'.IsCarriedBy P (fun x => max 0 (s x)) X.left
  isCarriedBy_right : P''.IsCarriedBy P (fun x => max 0 (s' x)) X.right
  isLocalOver : P.IsLocalOver fun y => max (-r) (min r (X.time y))

/-- The slices of the neck seen from the other side. -/
theorem max_min_neg (hr : 0 < r) (t : ℝ) : max (-r) (min r (-t)) = -max (-r) (min r t) := by
  rw [max_min_distrib_left, max_eq_right (by linarith : -r ≤ r), max_neg_neg, ← min_neg_neg,
    neg_neg]

/-- The neck seen from the other side. -/
theorem LongNeck.IsGluedPerturbation.swap {X : LongNeck T' s T'' s' T r} {P : Perturbation F}
    {P' : Perturbation F'} {P'' : Perturbation F''} (h : X.IsGluedPerturbation P P' P'') :
    X.swap.IsGluedPerturbation P P'' P' where
  isIdentification_left := h.isIdentification_right
  isIdentification_right := h.isIdentification_left
  isCarriedBy_left := h.isCarriedBy_right
  isCarriedBy_right := h.isCarriedBy_left
  isLocalOver := h.isLocalOver.mono fun y z hz => by
    rw [swap_time, swap_time, max_min_neg X.pos, max_min_neg X.pos, hz]

end FurtherProofs.InstantonKnot
