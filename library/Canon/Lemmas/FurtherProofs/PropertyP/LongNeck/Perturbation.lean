/-
Perturbations on the halves of a manifold with a long neck.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.Forms

/-!
# Perturbations and long necks

On a neck a perturbation only depends on the values of the connection on the slices.  So it commutes
with functions of the time, and perturbations of the two halves of a manifold with a long neck are
parts of one perturbation.

## Main definitions

* `FurtherProofs.PropertyP.Perturbation.IsLocalOver P π`: the perturbation at a point only depends
  on the connection on the fibre of `π` through this point.
* `FurtherProofs.PropertyP.Perturbation.IsCarriedBy P' P π j`: the identification `j` carries the
  perturbation `P'` to `P`.

## Main results

* `FurtherProofs.PropertyP.Perturbation.IsLocalOver.deriv_smul`: the derivative commutes with
  functions which are constant on the fibres.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {L : Type*} [TopologicalSpace L] [ChartedSpace H L] [IsManifold I ∞ L] [MeasurableSpace L]
  [BorelSpace L]
  {e : Fin 4 → (x : M) → TangentSpace I x} {e' : Fin 4 → (x : L) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] [MulAction G L] {q : G → ℍ[ℝ]}
  {A B a b : Fin 4 → M → ℍ[ℝ]} {x : M}

/-- The majorant of zero is zero. -/
theorem Majorant.toFun_zero {X : Type*} [MeasurableSpace X] {μ : Measure X} (J : Majorant μ) :
    J.toFun 0 = 0 := by
  have h := J.smul 0 (measurable_zero (β := X) (α := ℝ≥0∞))
  simpa [funext_iff, Pi.zero_def] using h

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] in
/-- Products of forms with invariant functions. -/
theorem IsConnection.fun_smul {ι : Type*} {a : ι → M → ℍ[ℝ]} (ha : IsConnection I q a) {φ : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hφg : ∀ (g : G) x, φ (g • x) = φ x) :
    IsConnection I q fun i x => φ x • a i x := fun i => by
  refine ⟨hφ.smul (ha i).1, fun x => ?_, fun g x => ?_⟩
  · show (φ x • a i x).re = 0
    rw [Quaternion.re_smul, (ha i).2.1, smul_zero]
  · show φ (g • x) • a i (g • x) = q g * (φ x • a i x) * (q g)⁻¹
    rw [hφg, (ha i).2.2, mul_smul_comm, smul_mul_assoc]

namespace Perturbation

/-- The perturbation at a point only depends on the connection on the fibre of `π` through this
point. -/
def IsLocalOver (P : Perturbation (I := I) e q) (π : M → ℝ) : Prop :=
  ∀ (f h : M → ℝ≥0∞) (x : M), (∀ y, π y = π x → f y = h y) →
    P.majorant.toFun f x = P.majorant.toFun h x

namespace IsLocalOver

variable {P : Perturbation (I := I) e q} {π : M → ℝ} (h : P.IsLocalOver π)
include h

theorem majorant_eq_zero (ha : ∀ y, π y = π x → ∀ i, a i y = 0) :
    P.majorant.toFun (formSize a) x = 0 := by
  rw [h _ 0 x fun y hy => by simp [formSize, ha y hy], P.majorant.toFun_zero, Pi.zero_apply]

theorem deriv_eq_zero (hA : IsConnection I q A) (ha : IsConnection I q a)
    (h0 : ∀ y, π y = π x → ∀ i, a i y = 0) (i : Fin 3) : P.deriv A a i x = 0 := by
  have h1 := P.formSize_deriv_le x hA ha
  rw [h.majorant_eq_zero h0, nonpos_iff_eq_zero, formSize, Finset.sum_eq_zero_iff] at h1
  simpa using h1 i (Finset.mem_univ i)

/-- Perturbations of connections which agree on a fibre. -/
theorem toFun_eq (hA : IsConnection I q A) (hB : IsConnection I q B)
    (hAB : ∀ y, π y = π x → ∀ i, A i y = B i y) (i : Fin 3) : P.toFun A i x = P.toFun B i x := by
  have ha : IsConnection I q (B - A) := hB.sub hA
  have h0 : ∀ y, π y = π x → ∀ i, (B - A) i y = 0 := fun y hy i => by
    rw [Pi.sub_apply, Pi.sub_apply, hAB y hy, sub_self]
  have h1 := P.formSize_sub_le x hA ha
  rw [h.majorant_eq_zero h0, zero_pow two_ne_zero, nonpos_iff_eq_zero, formSize,
    Finset.sum_eq_zero_iff, add_sub_cancel] at h1
  have h2 := h1 i (Finset.mem_univ i)
  rw [enorm_eq_zero, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply,
    h.deriv_eq_zero hA ha h0, sub_zero, sub_eq_zero] at h2
  exact h2.symm

/-- Derivatives at connections which agree on a fibre, in directions which agree on it. -/
theorem deriv_eq (hA : IsConnection I q A) (hB : IsConnection I q B) (ha : IsConnection I q a)
    (hb : IsConnection I q b) (hAB : ∀ y, π y = π x → ∀ i, A i y = B i y)
    (hab : ∀ y, π y = π x → ∀ i, a i y = b i y) (i : Fin 3) :
    P.deriv A a i x = P.deriv B b i x := by
  have h1 := P.formSize_deriv_sub_le x hA ha (hB.sub hA)
  rw [h.majorant_eq_zero (a := B - A) fun y hy i => by
    rw [Pi.sub_apply, Pi.sub_apply, hAB y hy, sub_self], zero_mul, nonpos_iff_eq_zero, formSize,
    Finset.sum_eq_zero_iff, add_sub_cancel] at h1
  have h2 := h1 i (Finset.mem_univ i)
  rw [enorm_eq_zero, Pi.sub_apply, Pi.sub_apply, sub_eq_zero] at h2
  have h3 := h.deriv_eq_zero hB (ha.sub hb) (fun y hy i => by
    rw [Pi.sub_apply, Pi.sub_apply, hab y hy, sub_self]) i
  have h4 := P.deriv_add hB (ha.sub hb) hb
  rw [sub_add_cancel] at h4
  rw [← h2, h4, Pi.add_apply, Pi.add_apply, h3, zero_add]

/-- **The derivative commutes with functions which are constant on the fibres.** -/
theorem deriv_smul (hA : IsConnection I q A) (ha : IsConnection I q a) {φ : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hφg : ∀ (g : G) x, φ (g • x) = φ x)
    (hφπ : ∀ y, π y = π x → φ y = φ x) (i : Fin 3) :
    P.deriv A (fun i x => φ x • a i x) i x = φ x • P.deriv A a i x := by
  have h1 := h.deriv_eq (x := x) hA hA (ha.fun_smul hφ hφg)
    (ha.fun_smul (φ := fun _ => φ x) contMDiff_const fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun y hy i => by rw [hφπ y hy]) i
  exact h1.trans (congrFun (congrFun (P.deriv_smul (φ x) hA ha) i) x)

end IsLocalOver

/-- The identification `j` carries the perturbation `P'` to `P`, where `P'` is local over `π`. -/
structure IsCarriedBy (P' : Perturbation (I := I) e' q) (P : Perturbation (I := I) e q) (π : L → ℝ)
    (j : OpenPartialHomeomorph L M) : Prop where
  toFun_eq {A : Fin 4 → M → ℍ[ℝ]} {B : Fin 4 → L → ℍ[ℝ]} {x : L} (i : Fin 3) :
    IsConnection I q A → IsConnection I q B → x ∈ j.source →
      (∀ y, π y = π x → ∀ i, A i (j y) = B i y) → P.toFun A i (j x) = P'.toFun B i x
  deriv_eq {A a : Fin 4 → M → ℍ[ℝ]} {B b : Fin 4 → L → ℍ[ℝ]} {x : L} (i : Fin 3) :
    IsConnection I q A → IsConnection I q a → IsConnection I q B → IsConnection I q b →
      x ∈ j.source → (∀ y, π y = π x → ∀ i, A i (j y) = B i y) →
      (∀ y, π y = π x → ∀ i, a i (j y) = b i y) → P.deriv A a i (j x) = P'.deriv B b i x

/-- The inverse of the identification carries the perturbation back. -/
theorem IsCarriedBy.symm {P' : Perturbation (I := I) e' q} {P : Perturbation (I := I) e q}
    {π' : L → ℝ} {π : M → ℝ} {j : OpenPartialHomeomorph L M} (h : P'.IsCarriedBy P π' j)
    (hπ : ∀ x ∈ j.source, ∀ y, π' y = π' x → y ∈ j.source ∧ π (j y) = π (j x)) :
    P.IsCarriedBy P' π j.symm where
  toFun_eq {B A y} i hB hA hy hAB := by
    have h1 := j.map_target hy
    rw [← h.toFun_eq i hA hB h1 fun z hz i => ?_, j.right_inv hy]
    obtain ⟨h2, h3⟩ := hπ _ h1 z hz
    rw [j.right_inv hy] at h3
    rw [← hAB _ h3 i, j.left_inv h2]
  deriv_eq {B b A a y} i hB hb hA ha hy hAB hab := by
    have h1 := j.map_target hy
    rw [← h.deriv_eq i hA ha hB hb h1 (fun z hz i => ?_) fun z hz i => ?_, j.right_inv hy]
    all_goals
      obtain ⟨h2, h3⟩ := hπ _ h1 z hz
      rw [j.right_inv hy] at h3
    · rw [← hAB _ h3 i, j.left_inv h2]
    · rw [← hab _ h3 i, j.left_inv h2]

end Perturbation

end FurtherProofs.PropertyP
