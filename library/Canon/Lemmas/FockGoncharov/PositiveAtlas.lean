import Canon.FockGoncharov.Atlas
import Canon.FockGoncharov.PositiveSpace
import Canon.Lemmas.FockGoncharov.Independence

/-!
# Positive rational functions and positive atlases

The positive rational functions in the coordinates of a chart are closed under quotients, finite
sums over a set that is not empty, and substitution: a positive rational function of positive
rational functions of a second chart is a positive rational function of that chart. The
coordinates of the `X`-space and of the `A`-space after a flip, the horocycle length of a hole
and the coordinates of the `A`-space after a rescaling at holes are positive rational functions
of the coordinates before.

In the field of rational functions in finitely many variables, a family in which all the
variables are positive rational functions is algebraically independent. So a family of charts of
this field is a positive atlas as soon as every chart and the chart of the variables are positive
rational functions of one another. For a positive atlas, the good (positive) Laurent polynomials
are those of all of its charts.
-/

namespace FockGoncharov

variable {ι E E' K : Type*} [Field K]

namespace IsPositiveIn

variable {x : E → K} {f g : K}

/-- A coordinate is a positive rational function of the coordinates. -/
theorem coord (e : E) : IsPositiveIn x (x e) :=
  fun _ hx _ _ _ _ => hx e

/-- The constant `1` is a positive rational function. -/
theorem one : IsPositiveIn x 1 :=
  fun _ _ h1 _ _ _ => h1

/-- A sum of positive rational functions is a positive rational function. -/
theorem add (hf : IsPositiveIn x f) (hg : IsPositiveIn x g) : IsPositiveIn x (f + g) :=
  fun S hx h1 ha hm hi => ha _ (hf S hx h1 ha hm hi) _ (hg S hx h1 ha hm hi)

/-- A product of positive rational functions is a positive rational function. -/
theorem mul (hf : IsPositiveIn x f) (hg : IsPositiveIn x g) : IsPositiveIn x (f * g) :=
  fun S hx h1 ha hm hi => hm _ (hf S hx h1 ha hm hi) _ (hg S hx h1 ha hm hi)

/-- The inverse of a positive rational function is a positive rational function. -/
theorem inv (hf : IsPositiveIn x f) : IsPositiveIn x f⁻¹ :=
  fun S hx h1 ha hm hi => hi _ (hf S hx h1 ha hm hi)

/-- A property of the coordinates and of `1` that passes to sums, products and inverses holds
for all the positive rational functions. -/
theorem induction_on {P : K → Prop} (hf : IsPositiveIn x f) (coord : ∀ e, P (x e)) (one : P 1)
    (add : ∀ {g h}, P g → P h → P (g + h)) (mul : ∀ {g h}, P g → P h → P (g * h))
    (inv : ∀ {g}, P g → P g⁻¹) : P f :=
  hf {g | P g} coord one (fun _ hg _ hh => add hg hh) (fun _ hg _ hh => mul hg hh)
    fun _ hg => inv hg

/-- A quotient of positive rational functions is a positive rational function. -/
theorem div (hf : IsPositiveIn x f) (hg : IsPositiveIn x g) : IsPositiveIn x (f / g) := by
  rw [div_eq_mul_inv]
  exact hf.mul hg.inv

/-- A function given by cases. -/
theorem ite {P : Prop} [Decidable P] (hf : IsPositiveIn x f) (hg : IsPositiveIn x g) :
    IsPositiveIn x (if P then f else g) := by
  split_ifs
  · exact hf
  · exact hg

/-- A sum of positive rational functions over a finite set that is not empty is a positive
rational function. -/
theorem sum {s : Finset ι} (hs : s.Nonempty) {F : ι → K} (h : ∀ i ∈ s, IsPositiveIn x (F i)) :
    IsPositiveIn x (∑ i ∈ s, F i) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using h
  | cons a s ha hs ih =>
    rw [Finset.sum_cons]
    exact (h a (Finset.mem_cons_self a s)).add
      (ih fun i hi => h i (Finset.mem_cons.mpr (Or.inr hi)))

/-- A power of a positive rational function with a natural exponent is a positive rational
function. -/
theorem pow (hf : IsPositiveIn x f) (n : ℕ) : IsPositiveIn x (f ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact .one
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul hf

/-- A finite product of positive rational functions is a positive rational function. -/
theorem prod {s : Finset ι} {F : ι → K} (h : ∀ i ∈ s, IsPositiveIn x (F i)) :
    IsPositiveIn x (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact .one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- A natural number other than zero is a positive rational function: a sum of ones. -/
theorem natCast {n : ℕ} (hn : n ≠ 0) : IsPositiveIn x (n : K) := by
  induction n with
  | zero => exact absurd rfl hn
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | h
    · rw [zero_add, Nat.cast_one]
      exact .one
    · rw [Nat.cast_succ]
      exact (ih h.ne').add .one

/-- A positive rational function of positive rational functions: if `f` is a positive rational
function of the coordinates `x`, and these are positive rational functions of the coordinates
`y`, then `f` is a positive rational function of `y`. -/
theorem trans {y : E' → K} (hf : IsPositiveIn x f) (h : ∀ e, IsPositiveIn y (x e)) :
    IsPositiveIn y f :=
  hf.induction_on h .one .add .mul .inv

end IsPositiveIn

section Flip

variable [DecidableEq E] (Γ : TrivalentRibbonGraph E) (k : E) {y : E' → K}

/-- The coordinates of the `X`-space after a flip are positive rational functions of the
coordinates before it. -/
theorem isPositiveIn_xFlip {x : E → K} (h : ∀ e, IsPositiveIn y (x e)) (e : E) :
    IsPositiveIn y (xFlip Γ k x e) := by
  by_cases hl : Γ.IsLoop k
  · rw [xFlip, if_pos hl]
    exact h e
  · by_cases he : e = k
    · simp only [xFlip, if_neg hl, if_pos he]
      exact (h k).inv
    · have H1 := IsPositiveIn.one.add (h k)
      have H2 := (IsPositiveIn.one.add (h k).inv).inv
      simp only [xFlip, if_neg hl, if_neg he]
      exact ((h e).mul ((H1.ite .one).mul (H1.ite .one))).mul ((H2.ite .one).mul (H2.ite .one))

/-- The coordinates of the `A`-space after a flip are positive rational functions of the
coordinates before it. -/
theorem isPositiveIn_aFlip {a : E → K} (h : ∀ e, IsPositiveIn y (a e)) (e : E) :
    IsPositiveIn y (aFlip Γ k a e) := by
  unfold aFlip
  split_ifs with hl
  · exact h e
  · by_cases he : e = k
    · subst he
      rw [Function.update_self]
      exact (((h _).mul (h _)).add ((h _).mul (h _))).div (h e)
    · rw [Function.update_of_ne he]
      exact h e

/-- The coordinates of the `X`-space after a sequence of flips are positive rational functions
of the coordinates before it. -/
theorem isPositiveIn_xChart {x : E → K} (h : ∀ e, IsPositiveIn y (x e)) (w : List E) (e : E) :
    IsPositiveIn y (xChart Γ x w e) := by
  induction w generalizing Γ x with
  | nil => exact h e
  | cons j w ih => exact ih (Γ.flip j) fun e => isPositiveIn_xFlip Γ j h e

/-- The coordinates of the `A`-space after a sequence of flips are positive rational functions
of the coordinates before it. -/
theorem isPositiveIn_aChart {a : E → K} (h : ∀ e, IsPositiveIn y (a e)) (w : List E) (e : E) :
    IsPositiveIn y (aChart Γ a w e) := by
  induction w generalizing Γ a with
  | nil => exact h e
  | cons j w ih => exact ih (Γ.flip j) fun e => isPositiveIn_aFlip Γ j h e

variable [Fintype E]

/-- The horocycle length of a hole is a positive rational function of the coordinates of the
`A`-space: a sum, over the corners at the hole, of quotients of coordinates, and every hole has
a corner. -/
theorem isPositiveIn_horocycleLength {a : E → K} (h : ∀ e, IsPositiveIn y (a e))
    (p : Γ.Hole) : IsPositiveIn y (horocycleLength Γ a p) := by
  rw [horocycleLength, ← Finset.sum_filter]
  refine IsPositiveIn.sum ?_ fun d _ => (h _).div ((h _).mul (h _))
  obtain ⟨d, hd⟩ := Quotient.exists_rep p
  exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ d, hd⟩⟩

/-- The coordinates of the `A`-space after a rescaling at holes are positive rational functions
of the coordinates before it. -/
theorem isPositiveIn_twist {a : E → K} (h : ∀ e, IsPositiveIn y (a e)) (σ : Finset Γ.Hole)
    (e : E) : IsPositiveIn y (twist Γ σ a e) :=
  ((h e).mul ((isPositiveIn_horocycleLength Γ h _).ite .one)).mul
    ((isPositiveIn_horocycleLength Γ h _).ite .one)

end Flip

section Independence

variable [Finite E]

/-- In the field of rational functions in finitely many variables, a family indexed like the
variables, in whose members all the variables are positive rational functions, is algebraically
independent: it generates the field, which has the number of the variables as transcendence
degree. -/
theorem algebraicIndependent_of_isPositiveIn {T : E → FractionRing (MvPolynomial E ℤ)}
    (h : ∀ e, IsPositiveIn T (coord e)) : AlgebraicIndependent ℤ T :=
  algebraicIndependent_of_isAlgebraic fun e => (h e).induction_on
    (fun e => isAlgebraic_algebraMap
      (⟨T e, Algebra.subset_adjoin (Set.mem_range_self e)⟩ : Algebra.adjoin ℤ (Set.range T)))
    isAlgebraic_one (fun h h' => h.add h') (fun h h' => h.mul h') fun h => h.inv

/-- A family of charts of the field of rational functions in finitely many variables is a
positive atlas when the coordinates of every chart are positive rational functions of the
variables and the variables are positive rational functions of the coordinates of every
chart. -/
theorem isPositiveAtlas_of_coord [Nonempty ι] {T : ι → E → FractionRing (MvPolynomial E ℤ)}
    (h1 : ∀ i e, IsPositiveIn coord (T i e)) (h2 : ∀ i e, IsPositiveIn (T i) (coord e)) :
    IsPositiveAtlas T :=
  ⟨‹_›, fun i => by
      convert algebraicIndependent_of_isPositiveIn (h2 i)
      · rfl
      · exact Subsingleton.elim _ _,
    fun i j e => (h1 j e).trans (h2 i)⟩

/-- The chart of the variables of the field of rational functions in finitely many variables is,
alone, a positive atlas. -/
theorem isPositiveAtlas_coord :
    IsPositiveAtlas fun _ : Unit => (coord : E → FractionRing (MvPolynomial E ℤ)) :=
  isPositiveAtlas_of_coord (fun _ e => .coord e) fun _ e => .coord e

end Independence

section Good

variable {T : ι → E → K}

/-- For a positive atlas, the good Laurent polynomials are the functions that are Laurent
polynomials with integer coefficients in every chart. -/
theorem goodLaurent_eq (hT : IsPositiveAtlas T) : goodLaurent T =
    ⨅ i, Subring.closure (Set.range (T i) ∪ Set.range fun e => (T i e)⁻¹) :=
  if_pos hT

/-- For a positive atlas, the good positive Laurent polynomials are the functions that are
Laurent polynomials with natural coefficients in every chart. -/
theorem goodPositive_eq (hT : IsPositiveAtlas T) : goodPositive T =
    ⨅ i, Subsemiring.closure (Set.range (T i) ∪ Set.range fun e => (T i e)⁻¹) :=
  if_pos hT

/-- For a family of charts that is not a positive atlas, every element of the field counts as a
good Laurent polynomial. -/
theorem goodLaurent_of_not (hT : ¬ IsPositiveAtlas T) : goodLaurent T = ⊤ :=
  if_neg hT

/-- For a family of charts that is not a positive atlas, every element of the field counts as a
good positive Laurent polynomial. -/
theorem goodPositive_of_not (hT : ¬ IsPositiveAtlas T) : goodPositive T = ⊤ :=
  if_neg hT

end Good

end FockGoncharov
