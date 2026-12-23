import Canon.GarsideBaxter.CoxeterInterval
import Mathlib.Data.List.Lex
import Mathlib.Data.Set.Function
import Mathlib.Tactic.Group

/-!
# Increasing factorisations in reflection intervals

Fix an element `w` of a Coxeter group and an injective key on the reflections below `w` with
values in a linear order. Suppose that for every `u` in `[1, w]` there is a least reflection
below `u` and that an increasing reduced reflection factorisation of `u` begins with a least
one. Then every `u` in `[1, w]` has exactly one increasing reduced factorisation, it begins with
the least reflection below `u` and it is the lexicographically least one. This is the
lexicographic shellability criterion for intervals of the absolute order.

## Main definitions

* `GarsideBaxter.IsReducedFactorization`: reduced reflection factorisations.
* `GarsideBaxter.IsReflectionBelow`: the reflections below an element.
* `GarsideBaxter.HasLeastFirst`: the two hypotheses of the criterion.

## Main results

* `GarsideBaxter.HasLeastFirst.existsUnique_increasing`: the unique increasing factorisation.
* `GarsideBaxter.HasLeastFirst.increasing_le`: it is the lexicographically least one.
-/

namespace GarsideBaxter

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- A list of reflections of the least possible length with product `u`. -/
structure IsReducedFactorization (cs : CoxeterSystem M W) (u : W) (l : List W) : Prop where
  isReflection : ∀ t ∈ l, cs.IsReflection t
  prod_eq : l.prod = u
  length_eq : l.length = reflectionLength cs u

/-- The reflection `t` lies below `u` in the absolute order: it is the first letter of some
reduced reflection factorisation of `u`. -/
structure IsReflectionBelow (cs : CoxeterSystem M W) (u t : W) : Prop where
  isReflection : cs.IsReflection t
  length_mul : reflectionLength cs (t * u) + 1 = reflectionLength cs u

/-- A reflection has reflection length one. -/
theorem reflectionLength_of_isReflection {t : W} (ht : cs.IsReflection t) :
    reflectionLength cs t = 1 := by
  refine le_antisymm (by simpa using reflectionLength_prod_le cs (l := [t]) (by simpa using ht))
    (Nat.one_le_iff_ne_zero.2 fun h ↦ ?_)
  exact Nat.not_odd_zero (cs.length_one ▸ eq_one_of_reflectionLength_eq_zero cs h ▸ ht.odd_length)

/-- Multiplication by a reflection changes the reflection length by at most one. -/
theorem reflectionLength_le_reflection_mul {t : W} (ht : cs.IsReflection t) (u : W) :
    reflectionLength cs u ≤ reflectionLength cs (t * u) + 1 := by
  have h := reflectionLength_mul_le cs t (t * u)
  rw [← mul_assoc, ht.mul_self, one_mul, reflectionLength_of_isReflection ht] at h
  omega

/-- Some reduced reflection factorisation of any element exists. -/
theorem exists_isReducedFactorization (cs : CoxeterSystem M W) (u : W) :
    ∃ l, IsReducedFactorization cs u l := by
  obtain ⟨l, hl, ht, hu⟩ := exists_minimal_reflection_word cs u
  exact ⟨l, ht, hu, hl⟩

/-- The first letter of a reduced factorisation lies below the element, and the rest is a
reduced factorisation of the quotient. -/
theorem IsReducedFactorization.cons {u t : W} {l : List W}
    (h : IsReducedFactorization cs u (t :: l)) :
    IsReflectionBelow cs u t ∧ IsReducedFactorization cs (t * u) l := by
  have ht : cs.IsReflection t := h.isReflection t List.mem_cons_self
  have hl : ∀ s ∈ l, cs.IsReflection s := fun s hs ↦ h.isReflection s (List.mem_cons_of_mem t hs)
  have hp : l.prod = t * u := by
    rw [← h.prod_eq, List.prod_cons, ← mul_assoc, ht.mul_self, one_mul]
  have hle := reflectionLength_prod_le cs hl
  have hge := reflectionLength_le_reflection_mul ht u
  have hlen := h.length_eq
  rw [hp] at hle
  rw [List.length_cons] at hlen
  exact ⟨⟨ht, by omega⟩, hl, hp, by omega⟩

/-- Every reflection below an element begins some reduced factorisation of it. -/
theorem IsReflectionBelow.cons {u t : W} {l : List W} (ht : IsReflectionBelow cs u t)
    (hl : IsReducedFactorization cs (t * u) l) : IsReducedFactorization cs u (t :: l) where
  isReflection := List.forall_mem_cons.2 ⟨ht.isReflection, hl.isReflection⟩
  prod_eq := by rw [List.prod_cons, hl.prod_eq, ← mul_assoc, ht.isReflection.mul_self, one_mul]
  length_eq := by rw [List.length_cons, hl.length_eq, ht.length_mul]

/-- A reflection below `t * u`, for `t` below `u`, lies below `u` and differs from `t`. -/
theorem IsReflectionBelow.of_mul {u t s : W} (ht : IsReflectionBelow cs u t)
    (hs : IsReflectionBelow cs (t * u) s) : IsReflectionBelow cs u s ∧ s ≠ t := by
  have h1 := ht.length_mul
  have h2 := hs.length_mul
  refine ⟨⟨hs.isReflection, le_antisymm ?_ (reflectionLength_le_reflection_mul hs.isReflection u)⟩,
    ?_⟩
  · have e : s * u = s * t * s⁻¹ * (s * (t * u)) := by
      simp only [mul_assoc, inv_mul_cancel_left]
      rw [← mul_assoc t, ht.isReflection.mul_self, one_mul]
    have h := reflectionLength_mul_le cs (s * t * s⁻¹) (s * (t * u))
    rw [← e, reflectionLength_conj, reflectionLength_of_isReflection ht.isReflection] at h
    omega
  · rintro rfl
    rw [← mul_assoc, ht.isReflection.mul_self, one_mul] at h2
    omega

/-- Every letter of a reduced factorisation lies below the element. -/
theorem IsReducedFactorization.isReflectionBelow {u : W} {l : List W}
    (h : IsReducedFactorization cs u l) {t : W} (ht : t ∈ l) : IsReflectionBelow cs u t := by
  induction l generalizing u with
  | nil => simp at ht
  | cons s l ih =>
    rcases List.mem_cons.1 ht with rfl | ht
    · exact h.cons.1
    · exact (h.cons.1.of_mul (ih h.cons.2 ht)).1

/-- A reflection lies below an element exactly when multiplying by it on the right lowers the
reflection length. -/
theorem isReflectionBelow_iff_mul_right {u t : W} :
    IsReflectionBelow cs u t ↔
      cs.IsReflection t ∧ reflectionLength cs (u * t) + 1 = reflectionLength cs u := by
  refine ⟨fun h ↦ ⟨h.isReflection, ?_⟩, fun h ↦ ⟨h.1, ?_⟩⟩
  · rw [← h.length_mul, ← reflectionLength_conj cs t (u * t), h.isReflection.inv]
    simp only [mul_assoc, h.isReflection.mul_self, mul_one]
  · rw [← h.2, ← reflectionLength_conj cs t (u * t), h.1.inv]
    simp only [mul_assoc, h.1.mul_self, mul_one]

/-- A reflection below an element of the interval of `w` lies below `w`. -/
theorem IsReflectionBelow.of_mem {w u t : W} (ht : IsReflectionBelow cs u t)
    (hu : u ∈ reflectionInterval cs w) : IsReflectionBelow cs w t := by
  refine ⟨ht.isReflection, le_antisymm ?_ (reflectionLength_le_reflection_mul ht.isReflection w)⟩
  have h := reflectionLength_mul_le cs (t * u) (u⁻¹ * w)
  rw [mul_assoc, mul_inv_cancel_left] at h
  have h1 := ht.length_mul
  have h2 := (mem_reflectionInterval cs).1 hu
  omega

/-- The quotient by a reflection below stays in the interval. -/
theorem IsReflectionBelow.mul_mem {w u t : W} (ht : IsReflectionBelow cs u t)
    (hu : u ∈ reflectionInterval cs w) : t * u ∈ reflectionInterval cs w := by
  have e : t * (t * u) * 1 = u := by
    rw [mul_one, ← mul_assoc, ht.isReflection.mul_self, one_mul]
  refine mem_reflectionInterval_of_mul cs (a := t) (b := t * u) (c := 1) (by rwa [e]) ?_
  rw [e, reflectionLength_of_isReflection ht.isReflection, reflectionLength_one]
  exact le_of_eq (by rw [← ht.length_mul, add_zero, add_comm])

/-- A reflection below `u * t`, for `t` below `u`, lies below `u` and differs from `t`. -/
theorem IsReflectionBelow.of_mul_right {u t s : W} (ht : IsReflectionBelow cs u t)
    (hs : IsReflectionBelow cs (u * t) s) : IsReflectionBelow cs u s ∧ s ≠ t := by
  rw [isReflectionBelow_iff_mul_right] at ht hs ⊢
  refine ⟨⟨hs.1, le_antisymm ?_ ?_⟩, ?_⟩
  · have e : u * s = u * t * s * (s⁻¹ * t * s) := by
      simp only [mul_assoc, mul_inv_cancel_left]
      rw [← mul_assoc t t, ht.1.mul_self, one_mul]
    have h := reflectionLength_mul_le cs (u * t * s) (s⁻¹ * t * s)
    have hc := reflectionLength_conj cs s⁻¹ t
    rw [inv_inv, reflectionLength_of_isReflection ht.1] at hc
    rw [← e, hc] at h
    omega
  · have h := reflectionLength_mul_le cs (u * s) s
    rw [mul_assoc, hs.1.mul_self, mul_one, reflectionLength_of_isReflection hs.1] at h
    omega
  · rintro rfl
    rw [mul_assoc, ht.1.mul_self, mul_one] at hs
    omega

/-- The quotient on the right by a reflection below stays in the interval. -/
theorem IsReflectionBelow.mul_right_mem {w u t : W} (ht : IsReflectionBelow cs u t)
    (hu : u ∈ reflectionInterval cs w) : u * t ∈ reflectionInterval cs w := by
  obtain ⟨hr, hlen⟩ := isReflectionBelow_iff_mul_right.1 ht
  have e : 1 * (u * t) * t = u := by rw [one_mul, mul_assoc, hr.mul_self, mul_one]
  refine mem_reflectionInterval_of_mul cs (a := 1) (b := u * t) (c := t) (by rwa [e]) ?_
  rw [e, reflectionLength_of_isReflection hr, reflectionLength_one]
  omega

/-- Every reflection below an element ends some reduced factorisation of it. -/
theorem IsReflectionBelow.snoc {u t : W} {l : List W} (ht : IsReflectionBelow cs u t)
    (hl : IsReducedFactorization cs (u * t) l) : IsReducedFactorization cs u (l ++ [t]) where
  isReflection := by simpa [or_imp, forall_and] using And.intro hl.isReflection ht.isReflection
  prod_eq := by
    simp [hl.prod_eq, mul_assoc, ht.isReflection.mul_self]
  length_eq := by
    rw [List.length_append, hl.length_eq, ← (isReflectionBelow_iff_mul_right.1 ht).2]
    rfl

/-- The two parts of a reduced factorisation are reduced, and their lengths add. -/
theorem IsReducedFactorization.of_append {u : W} {l₁ l₂ : List W}
    (h : IsReducedFactorization cs u (l₁ ++ l₂)) :
    IsReducedFactorization cs l₁.prod l₁ ∧ IsReducedFactorization cs l₂.prod l₂ := by
  have h₁ : ∀ t ∈ l₁, cs.IsReflection t := fun t ht ↦ h.isReflection t (List.mem_append_left _ ht)
  have h₂ : ∀ t ∈ l₂, cs.IsReflection t := fun t ht ↦ h.isReflection t (List.mem_append_right _ ht)
  have hlen := h.length_eq
  have hle := reflectionLength_mul_le cs l₁.prod l₂.prod
  rw [← List.prod_append, h.prod_eq] at hle
  rw [List.length_append] at hlen
  have h₁' := reflectionLength_prod_le cs h₁
  have h₂' := reflectionLength_prod_le cs h₂
  exact ⟨⟨h₁, rfl, by omega⟩, ⟨h₂, rfl, by omega⟩⟩

variable {α : Type*} [LinearOrder α]

/-- The hypotheses of the shellability criterion for a key on the reflections below `w`: it is
injective there, every nontrivial element of the interval has a least reflection below it, and
no reflection below an element precedes the first letter of an increasing reduced factorisation
of it. -/
structure HasLeastFirst (cs : CoxeterSystem M W) (w : W) (key : W → α) : Prop where
  injOn : Set.InjOn key {t | IsReflectionBelow cs w t}
  exists_least : ∀ u ∈ reflectionInterval cs w, u ≠ 1 →
    ∃ t, IsReflectionBelow cs u t ∧ ∀ s, IsReflectionBelow cs u s → key t ≤ key s
  first_le : ∀ u ∈ reflectionInterval cs w, ∀ t l, IsReducedFactorization cs u (t :: l) →
    ((t :: l).map key).Pairwise (· < ·) → ∀ s, IsReflectionBelow cs u s → key t ≤ key s

variable {w : W} {key : W → α}

/-- If below each element of the interval there is a least or a greatest reflection, every
element of the interval has an increasing reduced factorisation. -/
theorem exists_increasing (hinj : Set.InjOn key {t | IsReflectionBelow cs w t})
    (hext : ∀ u ∈ reflectionInterval cs w, u ≠ 1 →
      (∃ t, IsReflectionBelow cs u t ∧ ∀ s, IsReflectionBelow cs u s → key t ≤ key s) ∨
        ∃ t, IsReflectionBelow cs u t ∧ ∀ s, IsReflectionBelow cs u s → key s ≤ key t)
    {u : W} (hu : u ∈ reflectionInterval cs w) :
    ∃ l, IsReducedFactorization cs u l ∧ (l.map key).Pairwise (· < ·) := by
  suffices hex : ∀ n, ∀ u ∈ reflectionInterval cs w, reflectionLength cs u = n →
      ∃ l, IsReducedFactorization cs u l ∧ (l.map key).Pairwise (· < ·) from hex _ u hu rfl
  intro n
  induction n with
  | zero =>
    intro u _ hn
    exact ⟨[], ⟨by simp, by simp [eq_one_of_reflectionLength_eq_zero cs hn], by simp [hn]⟩,
      by simp⟩
  | succ n ih =>
    intro u hu hn
    have hne : ∀ {s t}, IsReflectionBelow cs u s → IsReflectionBelow cs u t → s ≠ t →
        key s ≠ key t := fun hs ht hst he ↦ hst (hinj (hs.of_mem hu) (ht.of_mem hu) he)
    rcases hext u hu (by rintro rfl; simp at hn) with ⟨t, ht, hmin⟩ | ⟨t, ht, hmax⟩
    · obtain ⟨l, hl, hinc⟩ := ih (t * u) (ht.mul_mem hu) (by have := ht.length_mul; omega)
      refine ⟨t :: l, ht.cons hl, List.pairwise_cons.2 ⟨fun a ha ↦ ?_, hinc⟩⟩
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ha
      have hs' := ht.of_mul (hl.isReflectionBelow hs)
      exact lt_of_le_of_ne (hmin s hs'.1) (hne ht hs'.1 hs'.2.symm)
    · obtain ⟨l, hl, hinc⟩ := ih (u * t) (ht.mul_right_mem hu)
        (by have := (isReflectionBelow_iff_mul_right.1 ht).2; omega)
      refine ⟨l ++ [t], ht.snoc hl, ?_⟩
      rw [List.map_append, List.pairwise_append]
      refine ⟨hinc, by simp, fun a ha b hb ↦ ?_⟩
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ha
      obtain rfl : b = key t := by simpa using hb
      have hs' := ht.of_mul_right (hl.isReflectionBelow hs)
      exact lt_of_le_of_ne (hmax s hs'.1) (hne hs'.1 ht hs'.2)

/-- The criterion in the form in which, below each element, either a least or a greatest
reflection is known to exist. -/
theorem HasLeastFirst.of_least_or_greatest
    (hinj : Set.InjOn key {t | IsReflectionBelow cs w t})
    (hext : ∀ u ∈ reflectionInterval cs w, u ≠ 1 →
      (∃ t, IsReflectionBelow cs u t ∧ ∀ s, IsReflectionBelow cs u s → key t ≤ key s) ∨
        ∃ t, IsReflectionBelow cs u t ∧ ∀ s, IsReflectionBelow cs u s → key s ≤ key t)
    (hfirst : ∀ u ∈ reflectionInterval cs w, ∀ t l, IsReducedFactorization cs u (t :: l) →
      ((t :: l).map key).Pairwise (· < ·) → ∀ s, IsReflectionBelow cs u s → key t ≤ key s) :
    HasLeastFirst cs w key := by
  refine ⟨hinj, fun u hu hne ↦ ?_, hfirst⟩
  obtain ⟨_ | ⟨t, l⟩, hl, hinc⟩ := exists_increasing hinj hext hu
  · exact absurd hl.prod_eq.symm hne
  · exact ⟨t, hl.cons.1, hfirst u hu t l hl hinc⟩

/-- An increasing reduced factorisation precedes every other reduced factorisation
lexicographically. -/
theorem HasLeastFirst.increasing_le (h : HasLeastFirst cs w key) {u : W}
    (hu : u ∈ reflectionInterval cs w) {l l' : List W} (hl : IsReducedFactorization cs u l)
    (hinc : (l.map key).Pairwise (· < ·)) (hl' : IsReducedFactorization cs u l') :
    l = l' ∨ l.map key < l'.map key := by
  induction l generalizing u l' with
  | nil =>
    exact Or.inl (List.length_eq_zero_iff.1 (hl'.length_eq.trans hl.length_eq.symm)).symm
  | cons t l ih =>
    match l' with
    | [] => exact absurd (hl'.length_eq.trans hl.length_eq.symm) (by simp)
    | t' :: l' =>
      rcases (h.first_le u hu t l hl hinc t' hl'.cons.1).lt_or_eq with hlt | heq
      · exact Or.inr (List.Lex.rel hlt)
      · have htt : t = t' :=
          h.injOn (hl.cons.1.of_mem hu) (hl'.cons.1.of_mem hu) heq
        subst htt
        refine (ih (hl.cons.1.mul_mem hu) hl.cons.2 (List.pairwise_cons.1 hinc).2
          hl'.cons.2).imp (congrArg _) fun hlex ↦ ?_
        exact List.Lex.cons hlex

/-- Every element of the interval has exactly one increasing reduced factorisation. -/
theorem HasLeastFirst.existsUnique_increasing (h : HasLeastFirst cs w key) {u : W}
    (hu : u ∈ reflectionInterval cs w) :
    ∃! l, IsReducedFactorization cs u l ∧ (l.map key).Pairwise (· < ·) := by
  obtain ⟨l, hl, hinc⟩ :=
    exists_increasing h.injOn (fun v hv hne ↦ .inl (h.exists_least v hv hne)) hu
  refine ⟨l, ⟨hl, hinc⟩, fun l' ⟨hl', hinc'⟩ ↦ ?_⟩
  rcases h.increasing_le hu hl' hinc' hl with he | hlt
  · exact he
  · exact (h.increasing_le hu hl hinc hl').elim Eq.symm fun hlt' ↦ absurd hlt' hlt.asymm

end GarsideBaxter
