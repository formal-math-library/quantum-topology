import Canon.Lemmas.KashiwaraVergne.Cosimplicial

/-!
# Homogeneous parts of noncommutative formal series

The part `KV.Ass.homComp d f` of degree `d` of a noncommutative formal series `f`, and the
submodule `KV.Ass.homPart K X d` of the series that are homogeneous of degree `d`: coefficients,
the relation with the filtration by the starting degree, Lie series, products, and substitution
of homogeneous series of degree one for the variables.
-/

open GradedCompletion FreeAlgebra

namespace KV

open Ass

attribute [local instance] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] {X Y : Type*}

/-- The terms of the part of degree `d` of a series: the term of degree `d` of the series, and
zero in the other degrees. -/
theorem Ass.component_homComp (d : ℕ) (f : Ass K X) (e : ℕ) :
    component (gradedPart K X) e (homComp d f) =
      if e = d then component (gradedPart K X) d f else 0 :=
  component_lift_gen_of_mem (component_mem d f) e

/-- The coefficient of a word in the part of degree `d` of a series: the coefficient in the
series if the word has length `d`, and zero otherwise. -/
theorem Ass.coeff_homComp (d : ℕ) (f : Ass K X) (w : List X) :
    coeff w (homComp d f) = if w.length = d then coeff w f else 0 := by
  rw [coeff_eq_repr_component, Ass.component_homComp]
  split_ifs with h
  · rw [coeff_eq_repr_component, h]
  · simp

/-- A series is homogeneous of degree `d` exactly when its coefficients on the words of length
other than `d` vanish. -/
theorem Ass.mem_homPart_iff_coeff {d : ℕ} {f : Ass K X} :
    f ∈ homPart K X d ↔ ∀ w : List X, w.length ≠ d → coeff w f = 0 := by
  rw [Ass.mem_homPart_iff]
  constructor
  · intro h w hw
    rw [coeff_eq_repr_component, h _ hw]
    simp
  · intro h e he
    apply (basisFreeMonoid K X).repr.injective
    ext w
    by_cases hw : w.length = e
    · subst hw
      rw [map_zero]
      exact h (FreeMonoid.toList w) he
    · rw [repr_eq_zero_of_mem_gradedPart (component_mem e f) hw]
      simp

/-- The part of degree `d` of a series is homogeneous of degree `d`. -/
theorem Ass.homComp_mem_homPart (d : ℕ) (f : Ass K X) : homComp d f ∈ homPart K X d := by
  rw [Ass.mem_homPart_iff]
  intro e he
  rw [Ass.component_homComp, if_neg he]

/-- A series that is homogeneous of degree `d` is its own part of degree `d`. -/
theorem Ass.homComp_of_mem_homPart {d : ℕ} {f : Ass K X} (hf : f ∈ homPart K X d) :
    homComp d f = f := by
  rw [Ass.mem_homPart_iff] at hf
  apply ext_component
  intro e
  rw [Ass.component_homComp]
  split_ifs with h
  · rw [h]
  · rw [hf e h]

/-- A series that is homogeneous of degree `d` has no terms of degree below `d`. -/
theorem Ass.homPart_le_degreeGE (d : ℕ) : homPart K X d ≤ degreeGE (gradedPart K X) d := by
  intro f hf
  rw [Ass.mem_homPart_iff] at hf
  rw [mem_degreeGE_iff]
  exact fun e he => hf e (ne_of_lt he)

/-- A series without terms of degree below `d`, minus its part of degree `d`, has no terms of
degree below `d + 1`. -/
theorem Ass.sub_homComp_mem_degreeGE {d : ℕ} {f : Ass K X}
    (hf : f ∈ degreeGE (gradedPart K X) d) :
    f - homComp d f ∈ degreeGE (gradedPart K X) (d + 1) := by
  rw [mem_degreeGE_iff] at hf ⊢
  intro e he
  rw [map_sub, Ass.component_homComp]
  split_ifs with h
  · rw [h, sub_self]
  · rw [hf e (by omega), sub_zero]

/-- For a series without terms of degree below `d`, the part of degree `d` vanishes exactly
when the series has no terms of degree below `d + 1`. -/
theorem Ass.homComp_mem_degreeGE_iff {d : ℕ} {f : Ass K X}
    (hf : f ∈ degreeGE (gradedPart K X) d) :
    homComp d f = 0 ↔ f ∈ degreeGE (gradedPart K X) (d + 1) := by
  constructor
  · intro h
    have h1 := Ass.sub_homComp_mem_degreeGE hf
    rwa [h, sub_zero] at h1
  · intro h
    have h1 : component (gradedPart K X) d f = 0 :=
      mem_degreeGE_iff.mp h d (Nat.lt_succ_self d)
    change lift K (gen : X → Ass K X) (component (gradedPart K X) d f) = 0
    rw [h1, map_zero]

/-- A series that is homogeneous of degree `d` and has no terms of degree below `d + 1` is
zero. -/
theorem Ass.eq_zero_of_mem_homPart_of_mem_degreeGE {d : ℕ} {f : Ass K X}
    (hf : f ∈ homPart K X d) (h : f ∈ degreeGE (gradedPart K X) (d + 1)) : f = 0 := by
  rw [Ass.mem_homPart_iff] at hf
  rw [mem_degreeGE_iff] at h
  apply ext_component
  intro e
  rw [map_zero]
  by_cases he : e = d
  · exact h e (by omega)
  · exact hf e he

/-- The part of degree `d` of a Lie series is a Lie series. -/
theorem Ass.homComp_mem_lie {f : Ass K X} (hf : f ∈ lie K X) (d : ℕ) :
    homComp d f ∈ lie K X :=
  lift_gen_mem_lie (mem_lie_iff.mp hf d)

/-- The product of homogeneous series of degrees `d` and `e` is homogeneous of degree
`d + e`. -/
theorem Ass.mul_mem_homPart {d e : ℕ} {f g : Ass K X} (hf : f ∈ homPart K X d)
    (hg : g ∈ homPart K X e) : f * g ∈ homPart K X (d + e) := by
  rw [Ass.mem_homPart_iff] at hf hg ⊢
  intro n hn
  rw [component_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  by_cases h1 : p.1 = d
  · rw [hg p.2 (by omega), mul_zero]
  · rw [hf p.1 h1, zero_mul]

/-- The generators are homogeneous of degree one. -/
theorem Ass.gen_mem_homPart (x : X) : (gen x : Ass K X) ∈ homPart K X 1 := by
  rw [Ass.mem_homPart_iff]
  intro e he
  change PowerSeries.coeff e (PowerSeries.monomial 1 (ι K x)) = 0
  rw [PowerSeries.coeff_monomial, if_neg he]

/-- The series `1` is homogeneous of degree zero. -/
theorem Ass.one_mem_homPart : (1 : Ass K X) ∈ homPart K X 0 := by
  rw [Ass.mem_homPart_iff_coeff]
  intro w hw
  rw [coeff_one, if_neg]
  rintro rfl
  exact hw rfl

/-- An algebra map from polynomials to series that sends every letter to a homogeneous series of
degree one sends a word of length `d` to a homogeneous series of degree `d`. -/
private theorem Ass.lift_basis_mem_homPart {c : X → Ass K Y} (hc : ∀ x, c x ∈ homPart K Y 1)
    (w : FreeMonoid X) : lift K c (basisFreeMonoid K X w) ∈ homPart K Y w.length := by
  induction w using FreeMonoid.inductionOn' with
  | one =>
    rw [basisFreeMonoid_apply, map_one, map_one, FreeMonoid.length_one]
    exact Ass.one_mem_homPart
  | of_mul x w ih =>
    rw [← basisFreeMonoid_mul, map_mul, FreeMonoid.length_mul, FreeMonoid.length_of,
      basisFreeMonoid_apply K X (FreeMonoid.of x), FreeMonoid.lift_eval_of, lift_ι_apply]
    exact Ass.mul_mem_homPart (hc x) ih

/-- An algebra map from polynomials to series that sends every letter to a homogeneous series of
degree one sends homogeneous polynomials of degree `d` to homogeneous series of degree `d`. -/
private theorem Ass.lift_mem_homPart {c : X → Ass K Y} (hc : ∀ x, c x ∈ homPart K Y 1) {d : ℕ}
    {a : FreeAlgebra K X} (ha : a ∈ gradedPart K X d) : lift K c a ∈ homPart K Y d := by
  rw [gradedPart_eq_span_basis] at ha
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨w, hw, rfl⟩ := ha
    have hw : w.length = d := hw
    subst hw
    exact Ass.lift_basis_mem_homPart hc w
  | zero => simp
  | add a b _ _ iha ihb => rw [map_add]; exact Submodule.add_mem _ iha ihb
  | smul r a _ iha => rw [map_smul]; exact Submodule.smul_mem _ r iha

/-- The algebra map on polynomials that underlies the substitution of homogeneous series of
degree one for the variables sends homogeneous polynomials of degree `d` to homogeneous series of
degree `d`. -/
private theorem Ass.subst_aux_mem_homPart {b : X → Ass K Y} (hb : ∀ x, b x ∈ homPart K Y 1) {d : ℕ}
    {a : FreeAlgebra K X} (ha : a ∈ gradedPart K X d) :
    lift K (fun x => b x - algebraMap K (Ass K Y) (coeff [] (b x))) a ∈ homPart K Y d := by
  refine Ass.lift_mem_homPart (fun x => ?_) ha
  have h0 : coeff [] (b x) = 0 := Ass.mem_homPart_iff_coeff.mp (hb x) [] (by simp)
  rw [h0, map_zero, sub_zero]
  exact hb x

/-- The term of degree `e` of a series after the substitution of homogeneous series of degree
one for the variables only depends on the term of degree `e` of the series. -/
private theorem Ass.component_subst_of_mem_homPart {b : X → Ass K Y} (hb : ∀ x, b x ∈ homPart K Y 1)
    (f : Ass K X) (e : ℕ) :
    component (gradedPart K Y) e (subst b f) =
      component (gradedPart K Y) e
        (lift K (fun x => b x - algebraMap K (Ass K Y) (coeff [] (b x)))
          (component (gradedPart K X) e f)) := by
  change component _ e (sum fun j =>
    lift K (fun x => b x - algebraMap K (Ass K Y) (coeff [] (b x))) (component _ j f)) = _
  rw [component_sum, Finset.sum_eq_single e]
  · intro j _ hj
    exact Ass.mem_homPart_iff.mp (Ass.subst_aux_mem_homPart hb (component_mem j f)) e
      (Ne.symm hj)
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self e)) h

/-- Substituting homogeneous series of degree one preserves the degree of homogeneous series. -/
theorem Ass.subst_mem_homPart {b : X → Ass K Y} (hb : ∀ x, b x ∈ homPart K Y 1) {d : ℕ}
    {f : Ass K X} (hf : f ∈ homPart K X d) : subst b f ∈ homPart K Y d := by
  rw [Ass.mem_homPart_iff]
  intro e he
  rw [Ass.component_subst_of_mem_homPart hb, Ass.mem_homPart_iff.mp hf e he, map_zero, map_zero]

end KV
