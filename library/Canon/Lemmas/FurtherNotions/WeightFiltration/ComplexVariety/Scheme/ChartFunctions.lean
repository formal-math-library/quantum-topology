/-
Operations with affine charts of a complex variety.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Charts.Pair
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.Affine

/-!
# Operations with affine charts

Sums, products and quotients of regular functions are regular.  The part of a chart where a
polynomial is not zero has a chart, and so has the intersection of two charts whose diagonal is
algebraic.

## Main results

* `FurtherNotions.IsRegularChart.exists_isRegularChart_sep`: where a polynomial is not zero.
* `FurtherNotions.IsRegularChart.inter`: intersections.
-/

open MvPolynomial Set Topology

namespace FurtherNotions

/-- A polynomial in some coordinates and in the inverse of a polynomial `G` is a quotient by a power
of `G`. -/
theorem exists_eval_eq_pow_mul {σ : Type*} (G : MvPolynomial σ ℂ)
    (P : MvPolynomial (Option σ) ℂ) : ∃ (k : ℕ) (Q : MvPolynomial σ ℂ), ∀ v, eval v G ≠ 0 →
      eval v Q = eval v G ^ k * eval (fun o => o.elim (eval v G)⁻¹ v) P := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, by simp⟩
  | add P P' h h' =>
    obtain ⟨k, Q, h⟩ := h
    obtain ⟨k', Q', h'⟩ := h'
    refine ⟨k + k', G ^ k' * Q + G ^ k * Q', fun v hv => ?_⟩
    simp only [map_add, map_mul, map_pow, h v hv, h' v hv]
    ring
  | mul_X P o h =>
    obtain ⟨k, Q, h⟩ := h
    cases o with
    | none => exact ⟨k + 1, Q, fun v hv => by simp [h v hv, pow_succ]; field_simp⟩
    | some i => exact ⟨k, Q * X i, fun v hv => by simp [h v hv, mul_assoc]⟩

namespace IsRegularChart

variable {M : Type} [TopologicalSpace M] {R : (M → ℂ) → M → Prop} {U : Set M} {n : ℕ}
  {f : M → Fin n → ℂ} (h : IsRegularChart R U f)

include h

/-- The part of a chart where a polynomial is not zero has a chart. -/
theorem exists_isRegularChart_sep (G : MvPolynomial (Fin n) ℂ) :
    ∃ (m : ℕ) (f' : M → Fin m → ℂ), IsRegularChart R {x ∈ U | eval (f x) G ≠ 0} f' := by
  let f' (x : M) (o : Option (Fin n)) : ℂ := o.elim (eval (f x) G)⁻¹ (f x)
  have hf' (x : M) : f' x ∘ some = f x := rfl
  refine ⟨_, _, WeightFiltration.isAffineChart_comp_equiv (Fintype.equivFin _).symm (f := f')
    (h.isOpen_sep (A := {v | eval v G ≠ 0}) (isOpen_ne.preimage (MvPolynomial.continuous_eval G)))
    ?_ ?_ fun x hx z => ⟨?_, ?_⟩⟩
  · have h1 : IsEmbedding ({x ∈ U | eval (f x) G ≠ 0}.domRestrict f) :=
      h.2.1.comp (IsEmbedding.inclusion (sep_subset _ _))
    refine IsEmbedding.of_comp (g := fun u : Option (Fin n) → ℂ => u ∘ some)
      (continuous_pi fun o => ?_) (by fun_prop) h1
    cases o with
    | none => exact ((MvPolynomial.continuous_eval G).comp h1.continuous).inv₀ fun x => x.2.2
    | some i => exact (continuous_apply i).comp h1.continuous
  · refine isAlgebraicSet_of_separating fun v hv => ?_
    by_cases hvU : v ∘ some ∈ f '' U
    · obtain ⟨x, hx, hxv⟩ := hvU
      refine ⟨rename some G * X none - 1, fun h0 => hv ?_, ?_⟩
      · rw [map_sub, map_mul, eval_rename, ← hxv, eval_X, map_one, sub_eq_zero] at h0
        refine ⟨x, ⟨hx, left_ne_zero_of_mul_eq_one h0⟩, funext fun o => ?_⟩
        cases o with
        | none => exact inv_eq_of_mul_eq_one_right h0
        | some i => exact congrFun hxv i
      · rintro _ ⟨x, ⟨hx, hG⟩, rfl⟩
        simp [eval_rename, hf', f', hG]
    · obtain ⟨P, hP, hPU⟩ := exists_eval_ne_zero_of_notMem h.2.2.1 hvU
      refine ⟨rename some P, by rwa [eval_rename], ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      rw [eval_rename]
      exact hPU _ ⟨x, hx.1, rfl⟩
  · intro hz
    obtain ⟨P, Q, hQ, hP⟩ := (h.2.2.2 x hx.1 z).1 hz
    exact ⟨rename some P, rename some Q, by rwa [eval_rename], fun y hy => by
      rw [eval_rename, eval_rename]
      exact hP y hy.1⟩
  · rintro ⟨P, Q, hQ, hP⟩
    obtain ⟨k, P', hP'⟩ := exists_eval_eq_pow_mul G P
    obtain ⟨l, Q', hQ'⟩ := exists_eval_eq_pow_mul G Q
    refine (h.2.2.2 x hx.1 z).2 ⟨G ^ (l + 1) * P', G ^ (k + 1) * Q', ?_, fun y hy => ?_⟩
    · rw [map_mul, map_pow, hQ' _ hx.2]
      exact mul_ne_zero (pow_ne_zero _ hx.2) (mul_ne_zero (pow_ne_zero _ hx.2) hQ)
    · by_cases hG : eval (f y) G = 0
      · simp [hG]
      · rw [map_mul, map_mul, map_pow, map_pow, hP' _ hG, hQ' _ hG]
        linear_combination eval (f y) G ^ (k + 1 + l) * hP y ⟨hy, hG⟩

/-- Sums of regular functions are regular. -/
theorem regular_add {z w : M → ℂ} {x : M} (hx : x ∈ U) (hz : R z x) (hw : R w x) :
    R (fun y => z y + w y) x := by
  obtain ⟨P, Q, hQ, hP⟩ := (h.2.2.2 x hx z).1 hz
  obtain ⟨P', Q', hQ', hP'⟩ := (h.2.2.2 x hx w).1 hw
  refine (h.2.2.2 x hx _).2 ⟨Q' * P + Q * P', Q * Q', by simpa using ⟨hQ, hQ'⟩, fun y hy => ?_⟩
  simp only [map_add, map_mul, ← hP y hy, ← hP' y hy]
  ring

/-- Products of regular functions are regular. -/
theorem regular_mul {z w : M → ℂ} {x : M} (hx : x ∈ U) (hz : R z x) (hw : R w x) :
    R (fun y => z y * w y) x := by
  obtain ⟨P, Q, hQ, hP⟩ := (h.2.2.2 x hx z).1 hz
  obtain ⟨P', Q', hQ', hP'⟩ := (h.2.2.2 x hx w).1 hw
  refine (h.2.2.2 x hx _).2 ⟨P * P', Q * Q', by simpa using ⟨hQ, hQ'⟩, fun y hy => ?_⟩
  simp only [map_mul, ← hP y hy, ← hP' y hy]
  ring

/-- A function that is a quotient of regular functions near a point is regular. -/
theorem regular_of_mul_eq {a b z : M → ℂ} {x : M} (hx : x ∈ U) (ha : R a x) (hb : R b x)
    (hbx : b x ≠ 0) {O : Set M} (hxO : x ∈ O) (hO : R (O.indicator 1) x)
    (hz : ∀ y ∈ U ∩ O, b y * z y = a y) : R z x := by
  obtain ⟨P, Q, hQ, hP⟩ := h.exists_fraction hx ha hxO hO
  obtain ⟨P', Q', hQ', hP'⟩ := h.exists_fraction hx hb hxO hO
  refine (h.2.2.2 x hx _).2 ⟨Q' * P, Q * P', ?_, fun y hy => ?_⟩
  · rw [map_mul, ← (hP' x hx).1]
    exact mul_ne_zero hQ (mul_ne_zero hQ' hbx)
  · rw [map_mul, map_mul, ← (hP y hy).1, ← (hP' y hy).1]
    by_cases hyO : y ∈ O
    · rw [← hz y ⟨hy, hyO⟩]
      ring
    · rw [(hP y hy).2 hyO, (hP' y hy).2 hyO]
      ring

/-- Two charts whose diagonal is algebraic meet in a chart. -/
theorem inter {U' : Set M} {n' : ℕ} {f' : M → Fin n' → ℂ} (h' : IsRegularChart R U' f')
    (ha : AffineVariety.IsAlgebraicSet ((fun x => Sum.elim (f x) (f' x)) '' (U ∩ U'))) :
    IsRegularChart R (U ∩ U') fun x => Sum.elim (f x) (f' x) ∘ finSumFinEquiv.symm := by
  refine WeightFiltration.isAffineChart_comp_equiv finSumFinEquiv.symm (h.1.inter h'.1) ?_ ha
    fun x hx z => ⟨fun hz => ?_, ?_⟩
  · have h1 : IsEmbedding ((U ∩ U').domRestrict f) :=
      h.2.1.comp (IsEmbedding.inclusion inter_subset_left)
    have h2 : IsEmbedding ((U ∩ U').domRestrict f') :=
      h'.2.1.comp (IsEmbedding.inclusion inter_subset_right)
    refine IsEmbedding.of_comp (g := fun u : Fin n ⊕ Fin n' → ℂ => u ∘ Sum.inl)
      (continuous_pi fun s => ?_) (by fun_prop) h1
    cases s with
    | inl i => exact (continuous_apply i).comp h1.continuous
    | inr i => exact (continuous_apply i).comp h2.continuous
  · obtain ⟨P, Q, hQ, hP⟩ := (h.2.2.2 x hx.1 z).1 hz
    exact ⟨rename Sum.inl P, rename Sum.inl Q, by rwa [eval_rename, Sum.elim_comp_inl],
      fun y hy => by
        rw [eval_rename, eval_rename, Sum.elim_comp_inl]
        exact hP y hy.1⟩
  · rintro ⟨P, Q, hQ, hP⟩
    have key (P : MvPolynomial (Fin n ⊕ Fin n') ℂ) :
        R (fun y => eval (Sum.elim (f y) (f' y)) P) x := by
      induction P using MvPolynomial.induction_on with
      | C a => simpa using h.isRegularAt_eval hx.1 (C a)
      | add P P' hP hP' => simpa using h.regular_add hx.1 hP hP'
      | mul_X P s hP =>
        cases s with
        | inl i => simpa using h.regular_mul hx.1 hP (h.isRegularAt_eval hx.1 (X i))
        | inr i => simpa using h.regular_mul hx.1 hP (h'.isRegularAt_eval hx.2 (X i))
    exact h.regular_of_mul_eq hx.1 (key P) (key Q) hQ hx.2
      (h'.isRegularAt_indicator hx.2 subset_rfl) fun y hy => hP y hy

end IsRegularChart

end FurtherNotions
