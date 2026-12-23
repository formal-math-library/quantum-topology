/-
Affine charts in terms of the functions that are regular at a point.
-/
import Canon.AffineVariety.Zariski
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Sheaves.LocalPredicate

/-!
# Affine charts and functions regular at a point

The regular functions of a complex variety can be given by saying which functions are regular at
which points.  If these functions have affine charts, they define a Zariski topology and a sheaf.

## Main definitions

* `FurtherNotions.IsRegularChart R U f`: the functions that are regular at a point of `U` are quotients
  of polynomials in the coordinates `f`.
* `FurtherNotions.IsRegularNear t s z x`: the function `z` belongs to the sheaf `s` near the point `x`.
* `FurtherNotions.IsGerms t s R`: the topology `t` and the sheaf `s` are given by the functions regular
  at a point.
* `FurtherNotions.regularTopology`, `FurtherNotions.regularSheaf`: the topology and the sheaf so given.

## Main results

* `FurtherNotions.IsRegularChart.isOpen_iff`, `FurtherNotions.IsRegularChart.pred_iff`: the open sets and
  the functions of the sheaf in a chart.
* `FurtherNotions.isRegularChart_of_sheaf`: the functions that are regular at a point of a chart.
-/

open MvPolynomial Set Topology TopologicalSpace

namespace FurtherNotions

/-- A polynomial that is not zero at a point outside of an algebraic set, and zero on the set. -/
theorem exists_eval_ne_zero_of_notMem {σ : Type*} {A : Set (σ → ℂ)}
    (hA : AffineVariety.IsAlgebraicSet A) {x : σ → ℂ} (hx : x ∉ A) :
    ∃ P : MvPolynomial σ ℂ, eval x P ≠ 0 ∧ ∀ y ∈ A, eval y P = 0 := by
  obtain ⟨S, rfl⟩ := hA
  simp only [mem_ofPred_eq, not_forall] at hx
  obtain ⟨P, hP, hx⟩ := hx
  exact ⟨P, hx, fun y hy => hy P hP⟩

/-- A set is algebraic when every point outside of it is told from it by a polynomial. -/
theorem isAlgebraicSet_of_separating {σ : Type*} {A : Set (σ → ℂ)}
    (h : ∀ x ∉ A, ∃ P : MvPolynomial σ ℂ, eval x P ≠ 0 ∧ ∀ y ∈ A, eval y P = 0) :
    AffineVariety.IsAlgebraicSet A := by
  refine ⟨{P | ∀ y ∈ A, eval y P = 0}, Set.ext fun x => ⟨fun hx P hP => hP x hx, fun hx => ?_⟩⟩
  by_contra hxA
  obtain ⟨P, hP, hPA⟩ := h x hxA
  exact hP (hx P hPA)

variable {M : Type}

/-- The functions that `R` calls regular at a point give the topology `t` and the sheaf `s`: a set
is open when its indicator function is regular at its points, and a function on it belongs to the
sheaf when it is regular at its points. -/
structure IsGerms (t : TopologicalSpace M) (s : @TopCat.LocalPredicate (@TopCat.of M t) fun _ => ℂ)
    (R : (M → ℂ) → M → Prop) : Prop where
  isOpen_iff : ∀ T, IsOpen[t] T ↔ ∀ x ∈ T, R (T.indicator 1) x
  pred_iff : ∀ (T : @Opens M t) (z : M → ℂ), s.pred (fun y : T => z y) ↔ ∀ x ∈ T, R z x

/-- The function `z` belongs to the sheaf `s` on an open set around the point `x`. -/
def IsRegularNear (t : TopologicalSpace M) (s : @TopCat.LocalPredicate (@TopCat.of M t) fun _ => ℂ)
    (z : M → ℂ) (x : M) : Prop :=
  ∃ T : @Opens M t, x ∈ T ∧ s.pred fun y : T => z y

variable {t : TopologicalSpace M} {s : @TopCat.LocalPredicate (@TopCat.of M t) fun _ => ℂ}
  [TopologicalSpace M]

/-- Affine charts in terms of the functions that are regular at a point: on the set `U` they are the
quotients of two polynomials in the coordinates `f`. -/
def IsRegularChart (R : (M → ℂ) → M → Prop) (U : Set M) {n : ℕ} (f : M → Fin n → ℂ) : Prop :=
  IsOpen U ∧ IsEmbedding (U.domRestrict f) ∧ AffineVariety.IsAlgebraicSet (f '' U) ∧
    ∀ x ∈ U, ∀ z : M → ℂ, R z x ↔ ∃ P Q : MvPolynomial (Fin n) ℂ,
      eval (f x) Q ≠ 0 ∧ ∀ y ∈ U, eval (f y) Q * z y = eval (f y) P

namespace IsRegularChart

variable {R : (M → ℂ) → M → Prop} {U : Set M} {n : ℕ} {f : M → Fin n → ℂ}
  (h : IsRegularChart R U f)

include h

theorem injOn : U.InjOn f := fun x hx y hy hxy =>
  congrArg Subtype.val (h.2.1.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy)

/-- Functions that agree near a point are regular there together. -/
theorem congr {x : M} (hx : x ∈ U) {T : Set M} (hxT : x ∈ T) (hT : R (T.indicator 1) x)
    {z w : M → ℂ} (hzw : ∀ y ∈ T, z y = w y) (hz : R z x) : R w x := by
  obtain ⟨P, Q, hQ, hP⟩ := (h.2.2.2 x hx _).1 hz
  obtain ⟨P', Q', hQ', hP'⟩ := (h.2.2.2 x hx _).1 hT
  refine (h.2.2.2 x hx _).2 ⟨P' * P, P' * Q, ?_, fun y hy => ?_⟩
  · rw [map_mul, ← hP' x hx, indicator_of_mem hxT, Pi.one_apply, mul_one]
    exact mul_ne_zero hQ' hQ
  · by_cases hyT : y ∈ T
    · rw [map_mul, map_mul, ← hzw y hyT, mul_assoc, hP y hy]
    · rw [map_mul, map_mul, ← hP' y hy, indicator_of_notMem hyT]
      simp

/-- A part of a chart is Zariski open when the rest is algebraic. -/
theorem forall_indicator_iff {T : Set M} (hT : T ⊆ U) :
    (∀ x ∈ T, R (T.indicator 1) x) ↔ AffineVariety.IsAlgebraicSet (f '' (U \ T)) := by
  constructor
  · intro h1
    refine isAlgebraicSet_of_separating fun v hv => ?_
    by_cases hvU : v ∈ f '' U
    · obtain ⟨x, hx, rfl⟩ := hvU
      have hxT : x ∈ T := by_contra fun hxT => hv ⟨x, ⟨hx, hxT⟩, rfl⟩
      obtain ⟨P, Q, hQ, hP⟩ := (h.2.2.2 x hx _).1 (h1 x hxT)
      refine ⟨P, ?_, ?_⟩
      · rwa [← hP x hx, indicator_of_mem hxT, Pi.one_apply, mul_one]
      · rintro _ ⟨y, ⟨hy, hyT⟩, rfl⟩
        rw [← hP y hy, indicator_of_notMem hyT, mul_zero]
    · obtain ⟨P, hP, hPU⟩ := exists_eval_ne_zero_of_notMem h.2.2.1 hvU
      exact ⟨P, hP, fun y hy => hPU y (image_mono sdiff_subset hy)⟩
  · intro h1 x hx
    have hxT : f x ∉ f '' (U \ T) := by
      rintro ⟨y, ⟨hy, hyT⟩, hyx⟩
      exact hyT (h.injOn hy (hT hx) hyx ▸ hx)
    obtain ⟨P, hP, hPT⟩ := exists_eval_ne_zero_of_notMem h1 hxT
    refine (h.2.2.2 x (hT hx) _).2 ⟨P, P, hP, fun y hy => ?_⟩
    by_cases hyT : y ∈ T
    · rw [indicator_of_mem hyT, Pi.one_apply, mul_one]
    · rw [hPT _ ⟨y, ⟨hy, hyT⟩, rfl⟩, zero_mul]

/-- A part of a chart is open when the rest is algebraic. -/
theorem isOpen_iff (hR : IsGerms t s R) {T : Set M} (hT : T ⊆ U) :
    IsOpen[t] T ↔ AffineVariety.IsAlgebraicSet (f '' (U \ T)) :=
  (hR.isOpen_iff T).trans (h.forall_indicator_iff hT)

/-- The functions of the sheaf in a chart are locally quotients of polynomials. -/
theorem pred_iff (hR : IsGerms t s R) {T : @Opens M t} (hT : (T : Set M) ⊆ U) (z : T → ℂ) :
    s.pred z ↔ ∀ x : T, ∃ P Q : MvPolynomial (Fin n) ℂ, eval (f x) Q ≠ 0 ∧
      ∀ y : T, eval (f y) Q ≠ 0 → z y = eval (f y) P / eval (f y) Q := by
  obtain ⟨z, rfl⟩ : ∃ w : M → ℂ, (fun y : T => w y) = z :=
    ⟨Function.extend Subtype.val z 0, funext fun y => Subtype.val_injective.extend_apply z 0 y⟩
  refine (hR.pred_iff T z).trans ⟨fun h1 x => ?_, fun h1 x hx => ?_⟩
  · obtain ⟨P, Q, hQ, hP⟩ := (h.2.2.2 x (hT x.2) z).1 (h1 x x.2)
    exact ⟨P, Q, hQ, fun y hy => by rw [← hP y (hT y.2), mul_div_cancel_left₀ _ hy]⟩
  · obtain ⟨P, Q, hQ, hP⟩ := h1 ⟨x, hx⟩
    obtain ⟨P', Q', hQ', hP'⟩ :=
      (h.2.2.2 x (hT hx) _).1 ((hR.isOpen_iff T).1 (@Opens.isOpen M t T) x hx)
    refine (h.2.2.2 x (hT hx) z).2 ⟨P' * Q * P, P' * Q * Q, ?_, fun y hy => ?_⟩
    · rw [map_mul, map_mul, ← hP' x (hT hx), indicator_of_mem hx, Pi.one_apply, mul_one]
      exact mul_ne_zero (mul_ne_zero hQ' hQ) hQ
    · simp only [map_mul]
      by_cases hyT : y ∈ (T : Set M)
      · by_cases hQy : eval (f y) Q = 0
        · simp [hQy]
        · have hz : z y = eval (f y) P / eval (f y) Q := hP ⟨y, hyT⟩ hQy
          rw [hz]
          field_simp
      · rw [← hP' y hy, indicator_of_notMem hyT]
        simp

end IsRegularChart

/-- If a sheaf consists in a chart of the functions that are locally quotients of polynomials, the
functions that are regular at a point are quotients of polynomials. -/
theorem isRegularChart_of_sheaf {U : Set M} {n : ℕ} {f : M → Fin n → ℂ} (hU : IsOpen U)
    (hf : IsEmbedding (U.domRestrict f))
    (ht : ∀ T ⊆ U, IsOpen[t] T ↔ AffineVariety.IsAlgebraicSet (f '' (U \ T)))
    (hs : ∀ (T : @Opens M t) (z : T → ℂ), (T : Set M) ⊆ U →
      (s.pred z ↔ ∀ x : T, ∃ P Q : MvPolynomial (Fin n) ℂ, eval (f x) Q ≠ 0 ∧
        ∀ y : T, eval (f y) Q ≠ 0 → z y = eval (f y) P / eval (f y) Q)) :
    IsRegularChart (IsRegularNear t s) U f := by
  have halg : AffineVariety.IsAlgebraicSet (f '' U) := by
    have h0 := (ht ∅ (empty_subset U)).1 (@isOpen_empty M t)
    rwa [sdiff_empty] at h0
  have hUt : IsOpen[t] U := (ht U subset_rfl).2 (by simpa using AffineVariety.IsAlgebraicSet.empty)
  have hinj : U.InjOn f := fun x hx y hy hxy =>
    congrArg Subtype.val (hf.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy)
  refine ⟨hU, hf, halg, fun x hx z => ⟨?_, ?_⟩⟩
  · rintro ⟨T, hxT, hz⟩
    let T' : @Opens M t := @Opens.mk M t (T ∩ U) (@IsOpen.inter M t _ _ (@Opens.isOpen M t T) hUt)
    have hT' : (T' : Set M) ⊆ U := inter_subset_right
    have hz' : s.pred fun y : T' => z y :=
      s.res (CategoryTheory.homOfLE (inter_subset_left : (T' : Set M) ⊆ T)) _ hz
    obtain ⟨P, Q, hQ, hP⟩ := (hs T' _ hT').1 hz' ⟨x, hxT, hx⟩
    obtain ⟨G, hG, hGT⟩ := exists_eval_ne_zero_of_notMem
      ((ht T' hT').1 (@Opens.isOpen M t T')) (x := f x) (by
        rintro ⟨y, ⟨hy, hyT⟩, hyx⟩
        exact hyT (hinj hy hx hyx ▸ ⟨hxT, hx⟩))
    refine ⟨G * Q * P, G * Q * Q, ?_, fun y hy => ?_⟩
    · rw [map_mul, map_mul]
      exact mul_ne_zero (mul_ne_zero hG hQ) hQ
    · simp only [map_mul]
      by_cases hyT : y ∈ (T' : Set M)
      · by_cases hQy : eval (f y) Q = 0
        · simp [hQy]
        · have hzy : z y = eval (f y) P / eval (f y) Q := hP ⟨y, hyT⟩ hQy
          rw [hzy]
          field_simp
      · rw [hGT _ ⟨y, ⟨hy, hyT⟩, rfl⟩]
        simp
  · rintro ⟨P, Q, hQ, hP⟩
    have hT : IsOpen[t] {y ∈ U | eval (f y) Q ≠ 0} := by
      refine (ht _ (sep_subset _ _)).2 (isAlgebraicSet_of_separating fun v hv => ?_)
      by_cases hvU : v ∈ f '' U
      · obtain ⟨y, hy, rfl⟩ := hvU
        refine ⟨Q, fun h0 => hv ⟨y, ⟨hy, fun h1 => h1.2 h0⟩, rfl⟩, ?_⟩
        rintro _ ⟨w, ⟨hw, hwQ⟩, rfl⟩
        exact not_not.1 fun h0 => hwQ ⟨hw, h0⟩
      · obtain ⟨P, hP, hPU⟩ := exists_eval_ne_zero_of_notMem halg hvU
        exact ⟨P, hP, fun y hy => hPU y (image_mono sdiff_subset hy)⟩
    let T : @Opens M t := @Opens.mk M t _ hT
    refine ⟨T, ⟨hx, hQ⟩, (hs T _ (sep_subset _ _)).2 fun y => ⟨P, Q, y.2.2, fun w hw => ?_⟩⟩
    rw [← hP w w.2.1, mul_div_cancel_left₀ _ hw]

/-! ## The topology and the sheaf -/

variable (R : (M → ℂ) → M → Prop)
  (hR : ∀ x, ∃ (U : Set M) (n : ℕ) (f : M → Fin n → ℂ), x ∈ U ∧ IsRegularChart R U f)

include hR in
/-- Constants are regular. -/
theorem isRegular_one (x : M) : R 1 x := by
  obtain ⟨U, n, f, hx, h⟩ := hR x
  exact (h.2.2.2 x hx _).2 ⟨1, 1, by simp, by simp⟩

variable {R} in
include hR in
/-- Functions that agree near a point are regular there together. -/
theorem isRegular_congr {x : M} {T : Set M} (hxT : x ∈ T) (hT : R (T.indicator 1) x) {z w : M → ℂ}
    (hzw : ∀ y ∈ T, z y = w y) (hz : R z x) : R w x := by
  obtain ⟨U, n, f, hx, h⟩ := hR x
  exact h.congr hx hxT hT hzw hz

/-- The Zariski topology given by the functions that are regular at a point. -/
@[instance_reducible]
def regularTopology : TopologicalSpace M where
  IsOpen T := ∀ x ∈ T, R (T.indicator 1) x
  isOpen_univ x _ := by simpa using isRegular_one R hR x
  isOpen_inter T T' hT hT' x hx := isRegular_congr hR hx.1 (hT x hx.1)
    (fun y hy => by by_cases h : y ∈ T' <;> simp [h, hy]) (hT' x hx.2)
  isOpen_sUnion C hC x := fun ⟨T, hT, hx⟩ => isRegular_congr hR hx (hC T hT x hx)
    (fun y hy => by rw [indicator_of_mem (mem_sUnion_of_mem hy hT)]) (isRegular_one R hR x)

/-- The sheaf of the functions that are regular at each point. -/
def regularSheaf : @TopCat.LocalPredicate (@TopCat.of M (regularTopology R hR)) fun _ => ℂ :=
  have hcongr {x : M} {T : Set M} := isRegular_congr (x := x) (T := T) hR
  letI := regularTopology R hR
  { pred {T} z := ∀ x : T, R (Function.extend Subtype.val z 0) x
    res {T T'} i z h x := hcongr x.2 (T.2 x x.2) (fun y hy =>
      (Subtype.val_injective.extend_apply z 0 ⟨y, i.le hy⟩).trans
        (Subtype.val_injective.extend_apply (fun y : T => z ⟨y, i.le y.2⟩) 0 ⟨y, hy⟩).symm)
      (h ⟨x, i.le x.2⟩)
    locality {T} z h x := by
      obtain ⟨T', hx, i, h⟩ := h x
      exact hcongr hx (T'.2 x hx) (fun y hy =>
        (Subtype.val_injective.extend_apply (fun y : T' => z ⟨y, i.le y.2⟩) 0 ⟨y, hy⟩).trans
          (Subtype.val_injective.extend_apply z 0 ⟨y, i.le hy⟩).symm) (h ⟨x, hx⟩) }

theorem isGerms_regularSheaf : IsGerms (regularTopology R hR) (regularSheaf R hR) R := by
  have key (T : @Opens M (regularTopology R hR)) (z : M → ℂ) {x : M} (hx : x ∈ T) :
      R (Function.extend Subtype.val (fun y : T => z y) 0) x ↔ R z x := by
    have hT := @Opens.isOpen M (regularTopology R hR) T x hx
    have he (y : M) (hy : y ∈ T) : Function.extend Subtype.val (fun y : T => z y) 0 y = z y :=
      Subtype.val_injective.extend_apply (fun y : T => z y) 0 ⟨y, hy⟩
    exact ⟨isRegular_congr hR hx hT he, isRegular_congr hR hx hT fun y hy => (he y hy).symm⟩
  exact ⟨fun T => Iff.rfl, fun T z => ⟨fun h x hx => (key T z hx).1 (h ⟨x, hx⟩),
    fun h x => (key T z x.2).2 (h x x.2)⟩⟩

end FurtherNotions
