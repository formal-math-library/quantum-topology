import Canon.Lemmas.KhovanovRozansky.LabelCoeff
import Canon.Lemmas.Khovanov.CubeCommutes
import Canon.Lemmas.MatrixFactorization.Degree

/-!
# Edge maps of the cube of resolutions in the basis of the squarefree monomials

Let `E` be the set of marked points of a diagram and let `f : E → A`, `g : E → B` send a point to
its circle in two adjacent resolutions, which differ at a crossing with marked points `p`, `q`.
A polynomial in the variables of the points gives, for each resolution, a function on the
labellings of its circles: substitute for the variable of a point a multiple of the variable of
its circle (`KhovanovRozansky.labelHom`) and take the coefficients of the squarefree monomials
(`KhovanovRozansky.labelCoeff`). This file compares the functions of the two resolutions.

## Main statements

* `KhovanovRozansky.labelCoeff_labelHom_merge`: when two circles merge, the passage from the
  finer to the coarser resolution is the multiplication of the Khovanov cube.
* `KhovanovRozansky.labelCoeff_labelHom_split`: when a circle splits, multiplication by
  `η p * x_p + η q * x_q` followed by the passage to the finer resolution is the comultiplication.
* `KhovanovRozansky.exists_labelCoeff_labelHom_sub_eq_zero`: a linear form annihilated by
  `η p * x_p - η q * x_q` in the finer resolution is a multiple of `η p * x_p + η q * x_q` there.
* `KhovanovRozansky.labelCoeff_labelHom_prod_X_mul`: the effect of multiplication by the
  variables of points on distinct circles.
* `KhovanovRozansky.exists_hasDegree_labelCoeff_labelHom_rename_eq`: the functions supported on
  labellings with `n` labels `true`, on circles met by a subfamily of the points, come from
  homogeneous polynomials of degree `2 n` in the variables of the subfamily.
-/

namespace KhovanovRozansky

open MvPolynomial KhovanovB.CubeCommutes

section Coeff

variable {σ : Type} [Fintype σ]

/-- The coefficients of a constant: the constant at the empty subset, `0` at the others. -/
theorem labelCoeff_C (c : ℚ) (L : σ → Bool) :
    labelCoeff (C c : MvPolynomial σ ℚ) L = if ∀ i, L i = false then c else 0 := by
  have h := congrFun (labelCoeff_C_mul c (1 : MvPolynomial σ ℚ)) L
  rw [mul_one, Pi.smul_apply, labelCoeff_one, smul_eq_mul, mul_ite, mul_one, mul_zero] at h
  exact h

/-- The squarefree monomial of a subset is the product of its variables. -/
theorem monomial_labelExponent (L : σ → Bool) :
    monomial (labelExponent L) (1 : ℚ) = ∏ i ∈ Finset.univ.filter fun i => L i = true, X i := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ fun i => pow_zero _,
    Finset.prod_filter]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [labelExponent_apply]
  split_ifs <;> simp

omit [Fintype σ] in
/-- The substitution fixes the constants. -/
theorem labelHom_C {μ : Type} (circ : μ → σ) (η : μ → ℚ) (c : ℚ) :
    labelHom circ η (C c) = C c := by
  rw [labelHom, aeval_C]
  rfl

omit [Fintype σ] in
/-- Substituting after renaming the variables along `k` is the substitution along `k`. -/
theorem labelHom_rename {μ ν : Type} (k : ν → μ) (circ : μ → σ) (η : μ → ℚ)
    (P : MvPolynomial ν ℚ) :
    labelHom circ η (rename k P) = labelHom (circ ∘ k) (η ∘ k) P := by
  rw [labelHom, aeval_rename]
  rfl

/-- The substitution followed by the coefficients turns multiplication by a constant into
multiplication of every coefficient by it. -/
theorem labelCoeff_labelHom_C_mul {μ : Type} (circ : μ → σ) (η : μ → ℚ) (c : ℚ)
    (P : MvPolynomial μ ℚ) (L : σ → Bool) :
    labelCoeff (labelHom circ η (C c * P)) L = c * labelCoeff (labelHom circ η P) L := by
  rw [map_mul, labelHom_C, labelCoeff_C_mul, Pi.smul_apply, smul_eq_mul]

variable [DecidableEq σ]

/-- The coefficients of the image of a variable: `η e` at the subset that consists of the
circle of `e` alone, and `0` at the others. -/
theorem labelCoeff_labelHom_X_mul_one {μ : Type} (circ : μ → σ) (η : μ → ℚ) (e : μ)
    (L : σ → Bool) :
    labelCoeff (labelHom circ η (X e * 1)) L =
      if L = (fun i => decide (i = circ e)) then η e else 0 := by
  rw [labelCoeff_labelHom_X_mul, map_one, labelCoeff_one]
  by_cases h : L = fun i => decide (i = circ e)
  · have h1 : L (circ e) = true := by
      rw [h]
      simp
    have h2 : ∀ i, Function.update L (circ e) false i = false := by
      intro i
      by_cases hi : i = circ e
      · rw [hi, Function.update_self]
      · rw [Function.update_of_ne hi, h]
        simp [hi]
    rw [if_pos h, if_pos h1, if_pos h2, mul_one]
  · rw [if_neg h]
    by_cases h1 : L (circ e) = true
    · rw [if_pos h1, if_neg, mul_zero]
      intro h2
      refine h (funext fun i => ?_)
      by_cases hi : i = circ e
      · rw [hi, h1]
        simp
      · have h3 := h2 i
        rw [Function.update_of_ne hi] at h3
        rw [h3]
        simp [hi]
    · rw [if_neg h1]

/-- Moving an element across a sum over all subsets: the sum over the subsets that contain `a`,
each taken with the subset without `a`, is the sum over the subsets that do not contain `a`,
each taken with the subset with `a` added. -/
theorem sum_ite_update_mul (a : σ) (c w : (σ → Bool) → ℚ) :
    ∑ L : σ → Bool, (if L a = true then c (Function.update L a false) else 0) * w L =
      ∑ L : σ → Bool, c L * if L a = false then w (Function.update L a true) else 0 := by
  have hinv : Function.Involutive fun L : σ → Bool => Function.update L a (!L a) := by
    intro L
    simp
  refine Fintype.sum_equiv hinv.toPerm _ _ fun L => ?_
  change _ = c (Function.update L a (!L a)) *
    if Function.update L a (!L a) a = false then
      w (Function.update (Function.update L a (!L a)) a true) else 0
  rw [Function.update_self, Function.update_idem]
  cases hL : L a
  · simp
  · have h1 : Function.update L a true = L := by
      rw [← hL, Function.update_eq_self]
    simp [h1]

end Coeff

section Partition

variable {E A B : Type}

/-- Away from the two circles at the crossing, two adjacent circle maps cut the points into the
same classes: a point off these circles lies on the circle of `w` for one map exactly when it
does for the other. -/
theorem mergeOrSplit_eq_iff_of_off {f : E → A} {g : E → B} {p q : E}
    (h : MergeOrSplit f g p q) {z : E} (hp : f z ≠ f p) (hq : f z ≠ f q) (w : E) :
    g z = g w ↔ f z = f w := by
  rcases h with h | h
  · rw [h.2.2 z w]
    constructor
    · rintro (h1 | ⟨h1 | h1, -⟩)
      · exact h1
      · exact absurd h1 hp
      · exact absurd h1 hq
    · exact Or.inl
  · constructor
    · intro h1
      exact (h.2.2 z w).2 (Or.inl h1)
    · intro h1
      rcases (h.2.2 z w).1 h1 with h2 | ⟨h2 | h2, -⟩
      · exact h2
      · exact absurd ((h.2.2 z p).2 (Or.inl h2)) hp
      · exact absurd ((h.2.2 z q).2 (Or.inl h2)) hq

variable [Fintype E] [DecidableEq A] [DecidableEq B]

/-- The edge maps of the cube commute with the variable of a point `e`: the coefficient from
`ℓ₀` with the label `true` added on the circle of `e` to `ℓ'` vanishes unless `ℓ'` has the label
`true` on the circle of `e`, and then it is the coefficient from `ℓ₀` to `ℓ'` with that label
removed. -/
theorem edgeCoeff_update {f : E → A} {g : E → B} {p q : E} (h : MergeOrSplit f g p q) (e : E)
    (ℓ₀ : A → Bool) (ℓ' : B → Bool) :
    (if ℓ' (g e) = true then
        edgeCoeff f g p q mulCoeff comulCoeff ℓ₀ (Function.update ℓ' (g e) false) else 0) =
      if ℓ₀ (f e) = false then
        edgeCoeff f g p q mulCoeff comulCoeff (Function.update ℓ₀ (f e) true) ℓ' else 0 := by
  by_cases hoff : f e ≠ f p ∧ f e ≠ f q
  · obtain ⟨hep, heq⟩ := hoff
    have hgp : g p ≠ g e := fun h1 => hep ((mergeOrSplit_eq_iff_of_off h hep heq p).1 h1.symm)
    have hgq : g q ≠ g e := fun h1 => heq ((mergeOrSplit_eq_iff_of_off h hep heq q).1 h1.symm)
    have hcond : (ℓ' (g e) = true ∧ ∀ z, f z ≠ f p → f z ≠ f q →
          Function.update ℓ' (g e) false (g z) = ℓ₀ (f z)) ↔
        (ℓ₀ (f e) = false ∧ ∀ z, f z ≠ f p → f z ≠ f q →
          ℓ' (g z) = Function.update ℓ₀ (f e) true (f z)) := by
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, fun z hzp hzq => ?_⟩
        · have h3 := h2 e hep heq
          rw [Function.update_self] at h3
          exact h3.symm
        · by_cases hz : f z = f e
          · rw [hz, Function.update_self, (mergeOrSplit_eq_iff_of_off h hzp hzq e).2 hz]
            exact h1
          · rw [Function.update_of_ne hz]
            have h3 := h2 z hzp hzq
            rwa [Function.update_of_ne
              (fun h4 => hz ((mergeOrSplit_eq_iff_of_off h hzp hzq e).1 h4))] at h3
      · rintro ⟨h1, h2⟩
        refine ⟨?_, fun z hzp hzq => ?_⟩
        · have h3 := h2 e hep heq
          rwa [Function.update_self] at h3
        · by_cases hz : f z = f e
          · rw [(mergeOrSplit_eq_iff_of_off h hzp hzq e).2 hz, Function.update_self, hz]
            exact h1.symm
          · rw [Function.update_of_ne
              (fun h4 => hz ((mergeOrSplit_eq_iff_of_off h hzp hzq e).1 h4))]
            have h3 := h2 z hzp hzq
            rwa [Function.update_of_ne hz] at h3
    unfold edgeCoeff
    rw [Function.update_of_ne hgp, Function.update_of_ne hgq,
      Function.update_of_ne (Ne.symm hep), Function.update_of_ne (Ne.symm heq)]
    by_cases h1 : ℓ' (g e) = true
    · by_cases h2 : ∀ z, f z ≠ f p → f z ≠ f q →
          Function.update ℓ' (g e) false (g z) = ℓ₀ (f z)
      · obtain ⟨h3, h4⟩ := hcond.1 ⟨h1, h2⟩
        rw [if_pos h1, if_pos h2, if_pos h3, if_pos h4]
      · rw [if_pos h1, if_neg h2]
        by_cases h3 : ℓ₀ (f e) = false
        · rw [if_pos h3, if_neg fun h4 => h2 (hcond.2 ⟨h3, h4⟩).2]
        · rw [if_neg h3]
    · rw [if_neg h1]
      by_cases h3 : ℓ₀ (f e) = false
      · rw [if_pos h3, if_neg fun h4 => h1 (hcond.2 ⟨h3, h4⟩).1]
      · rw [if_neg h3]
  · have hon : f e = f p ∨ f e = f q := by
      by_contra h1
      exact hoff ⟨fun h2 => h1 (Or.inl h2), fun h2 => h1 (Or.inr h2)⟩
    have hgz : ∀ z, f z ≠ f p → f z ≠ f q → g z ≠ g e := by
      intro z hzp hzq h1
      have h2 := (mergeOrSplit_eq_iff_of_off h hzp hzq e).1 h1
      rcases hon with h3 | h3
      · exact hzp (h2.trans h3)
      · exact hzq (h2.trans h3)
    have hfz : ∀ z, f z ≠ f p → f z ≠ f q → f z ≠ f e := by
      intro z hzp hzq h1
      rcases hon with h3 | h3
      · exact hzp (h1.trans h3)
      · exact hzq (h1.trans h3)
    have hL : (∀ z, f z ≠ f p → f z ≠ f q →
          Function.update ℓ' (g e) false (g z) = ℓ₀ (f z)) ↔
        ∀ z, f z ≠ f p → f z ≠ f q → ℓ' (g z) = ℓ₀ (f z) := by
      refine forall_congr' fun z => forall_congr' fun hzp => forall_congr' fun hzq => ?_
      rw [Function.update_of_ne (hgz z hzp hzq)]
    have hR : (∀ z, f z ≠ f p → f z ≠ f q →
          ℓ' (g z) = Function.update ℓ₀ (f e) true (f z)) ↔
        ∀ z, f z ≠ f p → f z ≠ f q → ℓ' (g z) = ℓ₀ (f z) := by
      refine forall_congr' fun z => forall_congr' fun hzp => forall_congr' fun hzq => ?_
      rw [Function.update_of_ne (hfz z hzp hzq)]
    unfold edgeCoeff
    simp only [hL, hR]
    by_cases hO : ∀ z, f z ≠ f p → f z ≠ f q → ℓ' (g z) = ℓ₀ (f z)
    · simp only [if_pos hO]
      rcases h with h | h
      · have hge : g e = g p := (h.coarse_eq_iff e).2 hon
        simp only [if_neg h.1, hge, Function.update_self]
        rcases hon with h2 | h2
        · simp only [h2, Function.update_self, Function.update_of_ne (Ne.symm h.1)]
          generalize ℓ₀ (f p) = x
          generalize ℓ₀ (f q) = y
          generalize ℓ' (g p) = c
          revert x y c
          decide
        · simp only [h2, Function.update_self, Function.update_of_ne h.1]
          generalize ℓ₀ (f p) = x
          generalize ℓ₀ (f q) = y
          generalize ℓ' (g p) = c
          revert x y c
          decide
      · have hfe : f e = f p := by
          rcases hon with h2 | h2
          · exact h2
          · exact h2.trans h.2.1.symm
        simp only [if_pos h.2.1, hfe, Function.update_self]
        rcases (h.coarse_eq_iff e).1 hfe with h2 | h2
        · simp only [h2, Function.update_self, Function.update_of_ne (Ne.symm h.1)]
          generalize ℓ₀ (f p) = x
          generalize ℓ' (g p) = v
          generalize ℓ' (g q) = w
          revert x v w
          decide
        · simp only [h2, Function.update_self, Function.update_of_ne h.1]
          generalize ℓ₀ (f p) = x
          generalize ℓ' (g p) = v
          generalize ℓ' (g q) = w
          revert x v w
          decide
    · simp only [if_neg hO, ite_self]

end Partition

variable {E A B : Type} [Fintype E] [DecidableEq E] [Fintype A] [DecidableEq A] [Fintype B]
  [DecidableEq B]

omit [DecidableEq E] in
/-- The edge maps of the cube are linear over the polynomials. If the coefficients of a
polynomial `M` in the label model of `g` are the image of the empty labelling of `f` under the
edge map, then for every polynomial `P` the coefficients of `M * P` in the label model of `g`
are the image under the edge map of the coefficients of `P` in the label model of `f`. -/
theorem labelCoeff_labelHom_mul_eq_sum_edgeCoeff {f : E → A} {g : E → B} {p q : E}
    (h : MergeOrSplit f g p q) (η : E → ℚ) (M : MvPolynomial E ℚ)
    (hM : ∀ ℓ' : B → Bool, labelCoeff (labelHom g η M) ℓ' =
      (edgeCoeff f g p q mulCoeff comulCoeff (fun _ => false) ℓ' : ℚ))
    (P : MvPolynomial E ℚ) (ℓ' : B → Bool) :
    labelCoeff (labelHom g η (M * P)) ℓ' =
      ∑ ℓ : A → Bool, labelCoeff (labelHom f η P) ℓ *
        (edgeCoeff f g p q mulCoeff comulCoeff ℓ ℓ' : ℚ) := by
  induction P using MvPolynomial.induction_on generalizing ℓ' with
  | C c =>
    rw [mul_comm, map_mul, labelHom_C, labelCoeff_C_mul, Pi.smul_apply, hM, smul_eq_mul]
    rw [Finset.sum_eq_single (fun _ : A => false)]
    · rw [labelHom_C, labelCoeff_C, if_pos fun _ => rfl]
    · intro ℓ _ hℓ
      rw [labelHom_C, labelCoeff_C, if_neg fun h1 => hℓ (funext h1), zero_mul]
    · intro h1
      exact absurd (Finset.mem_univ _) h1
  | add P Q hP hQ =>
    rw [mul_add, map_add, map_add, Pi.add_apply, hP, hQ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [map_add, map_add, Pi.add_apply, add_mul]
  | mul_X P e hP =>
    have h1 : M * (P * X e) = X e * (M * P) := by ring
    rw [h1, labelCoeff_labelHom_X_mul, hP]
    have h2 : ∀ ℓ : A → Bool, labelCoeff (labelHom f η (P * X e)) ℓ =
        if ℓ (f e) = true then
          η e * labelCoeff (labelHom f η P) (Function.update ℓ (f e) false) else 0 := by
      intro ℓ
      rw [mul_comm, labelCoeff_labelHom_X_mul]
    simp only [h2]
    rw [sum_ite_update_mul (f e) (fun ℓ => η e * labelCoeff (labelHom f η P) ℓ)
      (fun ℓ => (edgeCoeff f g p q mulCoeff comulCoeff ℓ ℓ' : ℚ))]
    have h3 : ∀ ℓ₀ : A → Bool,
        (if ℓ₀ (f e) = false then
          (edgeCoeff f g p q mulCoeff comulCoeff (Function.update ℓ₀ (f e) true) ℓ' : ℚ)
          else 0) =
        if ℓ' (g e) = true then
          (edgeCoeff f g p q mulCoeff comulCoeff ℓ₀ (Function.update ℓ' (g e) false) : ℚ)
          else 0 := by
      intro ℓ₀
      have h4 := congrArg (Int.cast : ℤ → ℚ) (edgeCoeff_update h e ℓ₀ ℓ')
      rw [Int.cast_ite, Int.cast_ite, Int.cast_zero] at h4
      exact h4.symm
    simp only [h3]
    by_cases h5 : ℓ' (g e) = true
    · simp only [if_pos h5]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      ring
    · simp only [if_neg h5, mul_zero, Finset.sum_const_zero]

omit [DecidableEq E] in
/-- Merge. Here `f` is the finer partition, with two circles through `p` and `q`, and `g` the
coarser one. The coefficients of a polynomial in the label model of the coarser partition are
obtained from those in the finer one by the multiplication `m` of the Khovanov cube. -/
theorem labelCoeff_labelHom_merge {f : E → A} {g : E → B} {p q : E} (h : Refines f g p q)
    (hg : Function.Surjective g) (η : E → ℚ) (P : MvPolynomial E ℚ) (ℓ' : B → Bool) :
    labelCoeff (labelHom g η P) ℓ' =
      ∑ ℓ : A → Bool, labelCoeff (labelHom f η P) ℓ *
        (edgeCoeff f g p q mulCoeff comulCoeff ℓ ℓ' : ℚ) := by
  have hM : ∀ ℓ' : B → Bool, labelCoeff (labelHom g η 1) ℓ' =
      (edgeCoeff f g p q mulCoeff comulCoeff (fun _ => false) ℓ' : ℚ) := by
    intro ℓ'
    rw [map_one, labelCoeff_one]
    unfold edgeCoeff
    rw [if_neg h.1]
    by_cases hall : ∀ i, ℓ' i = false
    · rw [if_pos hall, if_pos fun z _ _ => hall (g z), hall (g p)]
      simp [mulCoeff]
    · rw [if_neg hall]
      by_cases hO : ∀ z, f z ≠ f p → f z ≠ f q → ℓ' (g z) = false
      · rw [if_pos hO]
        have hp : ℓ' (g p) = true := by
          by_contra h1
          refine hall fun i => ?_
          obtain ⟨z, rfl⟩ := hg i
          by_cases hz : f z ≠ f p ∧ f z ≠ f q
          · exact hO z hz.1 hz.2
          · have h2 : g z = g p := by
              refine (h.coarse_eq_iff z).2 ?_
              by_contra h3
              exact hz ⟨fun h4 => h3 (Or.inl h4), fun h4 => h3 (Or.inr h4)⟩
            rw [h2]
            simpa using h1
        rw [hp]
        simp [mulCoeff]
      · rw [if_neg hO]
        simp
  have key := labelCoeff_labelHom_mul_eq_sum_edgeCoeff (Or.inl h) η 1 hM P ℓ'
  rwa [one_mul] at key

omit [DecidableEq E] in
/-- Split. Here `g` is the finer partition, with two circles through `p` and `q`, and `f` the
coarser one. Multiplication by `η p * x_p + η q * x_q` followed by the passage to the finer
partition is the comultiplication `Δ` of the Khovanov cube. -/
theorem labelCoeff_labelHom_split {f : E → A} {g : E → B} {p q : E} (h : Refines g f p q)
    (hg : Function.Surjective g) (η : E → ℚ) (hp : η p * η p = 1) (hq : η q * η q = 1)
    (P : MvPolynomial E ℚ) (ℓ' : B → Bool) :
    labelCoeff (labelHom g η ((C (η p) * X p + C (η q) * X q) * P)) ℓ' =
      ∑ ℓ : A → Bool, labelCoeff (labelHom f η P) ℓ *
        (edgeCoeff f g p q mulCoeff comulCoeff ℓ ℓ' : ℚ) := by
  refine labelCoeff_labelHom_mul_eq_sum_edgeCoeff (Or.inr h) η _ (fun ℓ' => ?_) P ℓ'
  have himg : labelHom g η (C (η p) * X p + C (η q) * X q) =
      X (g p) * 1 + X (g q) * 1 := by
    rw [map_add, map_mul, map_mul, labelHom_C, labelHom_C, labelHom_X, labelHom_X, ← mul_assoc,
      ← mul_assoc, ← C_mul, ← C_mul, hp, hq, C_1, one_mul, one_mul, mul_one, mul_one]
  rw [himg, map_add, Pi.add_apply, labelCoeff_X_mul, labelCoeff_X_mul, labelCoeff_one,
    labelCoeff_one]
  unfold edgeCoeff
  rw [if_pos h.2.1]
  -- the condition away from the crossing, for a labelling with one label `true` at the crossing
  have hE : ∀ u v : E, (g u = g p ∧ g v = g q) ∨ (g u = g q ∧ g v = g p) →
      ℓ' (g v) = false →
      ((∀ i, Function.update ℓ' (g u) false i = false) ↔
        ∀ z, f z ≠ f p → f z ≠ f q → ℓ' (g z) = false) := by
    intro u v huv hv
    have hu' : g u = g p ∨ g u = g q := by
      rcases huv with h1 | h1
      · exact Or.inl h1.1
      · exact Or.inr h1.1
    have hfu : f u = f p := (h.coarse_eq_iff u).2 hu'
    constructor
    · intro h1 z hzp _
      have h2 := h1 (g z)
      rwa [Function.update_of_ne fun h3 => hzp ((h.of_fine_eq h3).trans hfu)] at h2
    · intro h1 i
      obtain ⟨z, rfl⟩ := hg i
      by_cases hz : g z = g u
      · rw [hz, Function.update_self]
      · rw [Function.update_of_ne hz]
        by_cases hzp : f z = f p
        · have h2 : g z = g v := by
            rcases (h.coarse_eq_iff z).1 hzp with h3 | h3 <;> rcases huv with h4 | h4
            · exact absurd (h3.trans h4.1.symm) hz
            · exact h3.trans h4.2.symm
            · exact h3.trans h4.2.symm
            · exact absurd (h3.trans h4.1.symm) hz
          rw [h2]
          exact hv
        · exact h1 z hzp fun h3 => hzp (h3.trans h.2.1.symm)
  cases hlp : ℓ' (g p) <;> cases hlq : ℓ' (g q)
  · simp [comulCoeff]
  · have h1 := hE q p (Or.inr ⟨rfl, rfl⟩) hlp
    simp only [h1]
    simp [comulCoeff]
  · have h1 := hE p q (Or.inl ⟨rfl, rfl⟩) hlq
    simp only [h1]
    simp [comulCoeff]
  · have h1 : ¬∀ i, Function.update ℓ' (g p) false i = false := by
      intro h2
      have h3 := h2 (g q)
      rw [Function.update_of_ne (Ne.symm h.1), hlq] at h3
      exact absurd h3 (by decide)
    have h2 : ¬∀ i, Function.update ℓ' (g q) false i = false := by
      intro h2
      have h3 := h2 (g p)
      rw [Function.update_of_ne h.1, hlp] at h3
      exact absurd h3 (by decide)
    simp [h1, h2, comulCoeff]

omit [Fintype E] [DecidableEq E] [DecidableEq B] in
/-- The kernel of the label model is an ideal: products with any polynomial stay in it. -/
theorem labelCoeff_labelHom_mul_eq_zero (g : E → B) (η : E → ℚ) (P Q : MvPolynomial E ℚ)
    (hP : labelCoeff (labelHom g η P) = 0) : labelCoeff (labelHom g η (P * Q)) = 0 := by
  rw [map_mul]
  exact labelCoeff_mul_eq_zero _ _ hP

omit [Fintype E] [DecidableEq E] [DecidableEq B] in
/-- Degrees. If `P` is homogeneous of degree `k`, the variables having degree `2`, then its
coefficients in the label model vanish at the labellings whose number of labels `true` is not
`k / 2`. -/
theorem labelCoeff_labelHom_eq_zero_of_hasDegree (g : E → B) (η : E → ℚ) (P : MvPolynomial E ℚ)
    (k : ℤ) (hP : MatrixFactorization.HasDegree P k) (ℓ : B → Bool)
    (hℓ : 2 * ((Finset.univ.filter fun b => ℓ b = true).card : ℤ) ≠ k) :
    labelCoeff (labelHom g η P) ℓ = 0 :=
  labelCoeff_eq_zero_of_isWeightedHomogeneous _ k (labelHom_hasDegree hP) ℓ hℓ

omit [Fintype E] [DecidableEq E] in
/-- The multiplier of a split. A polynomial `r` of degree one whose product with
`η p * x_p - η q * x_q` dies in the label model of `g`, where `p` and `q` lie on different
circles, is a rational multiple of `η p * x_p + η q * x_q` in that model. -/
theorem exists_labelCoeff_labelHom_sub_eq_zero {g : E → B} {p q : E} (hpq : g p ≠ g q)
    (η : E → ℚ) (hp : η p * η p = 1) (hq : η q * η q = 1) (r : MvPolynomial E ℚ)
    (hr : MatrixFactorization.HasDegree r 2)
    (hmul : labelCoeff (labelHom g η ((C (η p) * X p - C (η q) * X q) * r)) = 0) :
    ∃ α : ℚ, labelCoeff (labelHom g η (r - C α * (C (η p) * X p + C (η q) * X q))) = 0 := by
  obtain ⟨F, hF⟩ : ∃ F, F = labelCoeff (labelHom g η r) := ⟨_, rfl⟩
  -- the hypothesis, coefficient by coefficient
  have hrel : ∀ ℓ : B → Bool,
      (if ℓ (g p) = true then F (Function.update ℓ (g p) false) else 0) =
        if ℓ (g q) = true then F (Function.update ℓ (g q) false) else 0 := by
    intro ℓ
    have h1 := congrFun hmul ℓ
    have h2 : (C (η p) * X p - C (η q) * X q) * r =
        C (η p) * (X p * r) - C (η q) * (X q * r) := by ring
    have hp' : ∀ x : ℚ, η p * (η p * x) = x := fun x => by rw [← mul_assoc, hp, one_mul]
    have hq' : ∀ x : ℚ, η q * (η q * x) = x := fun x => by rw [← mul_assoc, hq, one_mul]
    rw [h2, map_sub, map_sub, Pi.sub_apply, labelCoeff_labelHom_C_mul,
      labelCoeff_labelHom_C_mul, labelCoeff_labelHom_X_mul, labelCoeff_labelHom_X_mul,
      Pi.zero_apply, ← hF, mul_ite, mul_ite, mul_zero, mul_zero, hp', hq'] at h1
    exact sub_eq_zero.1 h1
  -- the two circles at the crossing have the same coefficient
  have hα : F (fun i => decide (i = g q)) = F (fun i => decide (i = g p)) := by
    have h1 := hrel fun i => decide (i = g p ∨ i = g q)
    have e1 : Function.update (fun i => decide (i = g p ∨ i = g q)) (g p) false =
        fun i => decide (i = g q) := by
      funext i
      by_cases hi : i = g p
      · rw [hi, Function.update_self]
        simp [hpq]
      · rw [Function.update_of_ne hi]
        simp [hi]
    have e2 : Function.update (fun i => decide (i = g p ∨ i = g q)) (g q) false =
        fun i => decide (i = g p) := by
      funext i
      by_cases hi : i = g q
      · rw [hi, Function.update_self]
        simp [Ne.symm hpq]
      · rw [Function.update_of_ne hi]
        simp [hi]
    rw [if_pos (by simp), if_pos (by simp), e1, e2] at h1
    exact h1
  -- the other circles have coefficient zero
  have hoff : ∀ b', b' ≠ g p → b' ≠ g q → F (fun i => decide (i = b')) = 0 := by
    intro b' h1 h2
    have h3 := hrel fun i => decide (i = g p ∨ i = b')
    have e3 : Function.update (fun i => decide (i = g p ∨ i = b')) (g p) false =
        fun i => decide (i = b') := by
      funext i
      by_cases hi : i = g p
      · rw [hi, Function.update_self]
        simp [Ne.symm h1]
      · rw [Function.update_of_ne hi]
        simp [hi]
    rw [if_pos (by simp), if_neg (by simp [Ne.symm hpq, Ne.symm h2]), e3] at h3
    exact h3
  refine ⟨F fun i => decide (i = g p), ?_⟩
  funext ℓ
  have h4 : C (F fun i => decide (i = g p)) * (C (η p) * X p + C (η q) * X q) =
      C ((F fun i => decide (i = g p)) * η p) * (X p * 1) +
        C ((F fun i => decide (i = g p)) * η q) * (X q * 1) := by
    rw [C_mul, C_mul]
    ring
  rw [map_sub, map_sub, Pi.sub_apply, h4, map_add, map_add, Pi.add_apply,
    labelCoeff_labelHom_C_mul, labelCoeff_labelHom_C_mul, labelCoeff_labelHom_X_mul_one,
    labelCoeff_labelHom_X_mul_one, Pi.zero_apply, ← hF]
  by_cases hℓp : ℓ = fun i => decide (i = g p)
  · have hℓq : ℓ ≠ fun i => decide (i = g q) := by
      intro h5
      have h6 := congrFun (hℓp.symm.trans h5) (g p)
      simp [hpq] at h6
    rw [if_pos hℓp, if_neg hℓq, hℓp, mul_zero, add_zero, mul_assoc, hp, mul_one, sub_self]
  · rw [if_neg hℓp]
    by_cases hℓq : ℓ = fun i => decide (i = g q)
    · rw [if_pos hℓq, hℓq, hα, mul_zero, zero_add, mul_assoc, hq, mul_one, sub_self]
    · rw [if_neg hℓq, mul_zero, mul_zero, add_zero, sub_zero]
      by_cases hcard : (Finset.univ.filter fun b => ℓ b = true).card = 1
      · obtain ⟨b', hb'⟩ := Finset.card_eq_one.1 hcard
        have hiff : ∀ i, ℓ i = true ↔ i = b' := by
          intro i
          have h5 := Finset.ext_iff.1 hb' i
          simpa using h5
        have hℓ : ℓ = fun i => decide (i = b') := by
          funext i
          by_cases hi : i = b'
          · rw [(hiff i).2 hi]
            simp [hi]
          · have h5 : ℓ i = false := by simpa using mt (hiff i).1 hi
            rw [h5]
            simp [hi]
        rw [hℓ]
        refine hoff b' (fun h5 => hℓp ?_) fun h5 => hℓq ?_
        · rw [hℓ, h5]
        · rw [hℓ, h5]
      · rw [hF]
        exact labelCoeff_labelHom_eq_zero_of_hasDegree g η r 2 hr ℓ fun h5 => hcard (by omega)

omit [Fintype E] in
/-- The multiplier of a merge. A polynomial of degree zero is a constant. -/
theorem exists_eq_C_of_hasDegree_zero (r : MvPolynomial E ℚ)
    (hr : MatrixFactorization.HasDegree r 0) : ∃ α : ℚ, r = C α := by
  refine ⟨coeff 0 r, ?_⟩
  ext m
  rw [coeff_C]
  by_cases hm : 0 = m
  · rw [if_pos hm, hm]
  · rw [if_neg hm]
    by_contra hne
    have hw : Finsupp.weight (fun _ : E => (2 : ℤ)) m = 0 := hr hne
    rw [Finsupp.weight_apply, Finsupp.sum] at hw
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      nsmul_nonneg (by norm_num : (0 : ℤ) ≤ 2) (m i)).1 hw
    refine hm (Finsupp.ext fun i => ?_).symm
    by_contra hi
    have h1 := h0 i (Finsupp.mem_support_iff.2 hi)
    rw [nsmul_eq_mul] at h1
    have h2 : (m i : ℤ) = 0 := by linarith
    exact hi (by exact_mod_cast h2)

/-- Product of variables on different circles. Multiplying by the variables of a set `U` of
points that lie on pairwise different circles moves the coefficients: the coefficient at `ℓ` is
zero unless all circles of `U` carry the label `true` in `ℓ`, and then it is the product of the
`η e` times the coefficient at the labelling with these circles reset to `false`. -/
theorem labelCoeff_labelHom_prod_X_mul (g : E → B) (η : E → ℚ) (U : Finset E)
    (hU : Set.InjOn g (U : Set E)) (P : MvPolynomial E ℚ) (ℓ : B → Bool) :
    labelCoeff (labelHom g η ((∏ e ∈ U, X e) * P)) ℓ =
      if ∀ e ∈ U, ℓ (g e) = true then
        (∏ e ∈ U, η e) * labelCoeff (labelHom g η P)
          (fun b => if ∃ e ∈ U, g e = b then false else ℓ b)
      else 0 := by
  induction U using Finset.induction_on generalizing ℓ with
  | empty => simp
  | insert e₀ U' he₀ ih =>
    have hU' : Set.InjOn g (U' : Set E) :=
      hU.mono (Finset.coe_subset.2 (Finset.subset_insert _ _))
    have hne : ∀ e ∈ U', g e ≠ g e₀ := by
      intro e he h1
      have h2 : e = e₀ := hU (Finset.mem_coe.2 (Finset.mem_insert_of_mem he))
        (Finset.mem_coe.2 (Finset.mem_insert_self _ _)) h1
      exact he₀ (h2 ▸ he)
    rw [Finset.prod_insert he₀, mul_assoc, labelCoeff_labelHom_X_mul, ih hU']
    by_cases h0 : ℓ (g e₀) = true
    · rw [if_pos h0]
      have hiff : (∀ e ∈ U', Function.update ℓ (g e₀) false (g e) = true) ↔
          ∀ e ∈ U', ℓ (g e) = true := by
        refine forall_congr' fun e => forall_congr' fun he => ?_
        rw [Function.update_of_ne (hne e he)]
      have hfun : (fun b => if ∃ e ∈ U', g e = b then false
          else Function.update ℓ (g e₀) false b) =
          fun b => if ∃ e ∈ insert e₀ U', g e = b then false else ℓ b := by
        funext b
        by_cases hb : b = g e₀
        · subst hb
          rw [Function.update_self, ite_self, if_pos ⟨e₀, Finset.mem_insert_self _ _, rfl⟩]
        · rw [Function.update_of_ne hb]
          have h1 : (∃ e ∈ insert e₀ U', g e = b) ↔ ∃ e ∈ U', g e = b := by
            constructor
            · rintro ⟨e, he, rfl⟩
              rcases Finset.mem_insert.1 he with rfl | he
              · exact absurd rfl hb
              · exact ⟨e, he, rfl⟩
            · rintro ⟨e, he, rfl⟩
              exact ⟨e, Finset.mem_insert_of_mem he, rfl⟩
          simp only [h1]
      simp only [hiff, hfun]
      by_cases h1 : ∀ e ∈ U', ℓ (g e) = true
      · have h2 : ∀ e ∈ insert e₀ U', ℓ (g e) = true := by
          intro e he
          rcases Finset.mem_insert.1 he with rfl | he
          · exact h0
          · exact h1 e he
        rw [if_pos h1, if_pos h2, Finset.prod_insert he₀, mul_assoc]
      · have h2 : ¬∀ e ∈ insert e₀ U', ℓ (g e) = true := fun h2 =>
          h1 fun e he => h2 e (Finset.mem_insert_of_mem he)
        rw [if_neg h1, if_neg h2, mul_zero]
    · have h2 : ¬∀ e ∈ insert e₀ U', ℓ (g e) = true := fun h2 =>
        h0 (h2 e₀ (Finset.mem_insert_self _ _))
      rw [if_neg h0, if_neg h2]

omit [Fintype E] [DecidableEq E] in
/-- Variables that do not occur. A polynomial in the variables of a subfamily `k : μ → E` has
no coefficient at a labelling with the label `true` on a circle that contains no point of the
subfamily. -/
theorem labelCoeff_labelHom_rename_eq_zero {μ : Type} (k : μ → E) (g : E → B) (η : E → ℚ)
    (P : MvPolynomial μ ℚ) (ℓ : B → Bool) (b : B) (hb : ∀ m, g (k m) ≠ b) (hℓ : ℓ b = true) :
    labelCoeff (labelHom g η (rename k P)) ℓ = 0 := by
  rw [labelHom_rename]
  induction P using MvPolynomial.induction_on generalizing ℓ with
  | C c =>
    rw [labelHom_C, labelCoeff_C, if_neg]
    intro h1
    rw [h1 b] at hℓ
    exact absurd hℓ (by decide)
  | add P Q hP hQ => rw [map_add, map_add, Pi.add_apply, hP ℓ hℓ, hQ ℓ hℓ, add_zero]
  | mul_X P m hP =>
    rw [mul_comm, labelCoeff_labelHom_X_mul]
    split_ifs with h1
    · have hbm : b ≠ (g ∘ k) m := fun h2 => hb m h2.symm
      rw [hP _ (by rw [Function.update_of_ne hbm]; exact hℓ), mul_zero]
    · rfl

omit [Fintype E] [DecidableEq E] [Fintype B] in
/-- A product of the variables of distinct circles that all contain a point of the subfamily
`k` is the image of a polynomial in the variables of the subfamily, homogeneous of degree twice
the number of circles. -/
theorem exists_hasDegree_labelHom_rename_eq_prod {μ : Type} (k : μ → E) (g : E → B)
    (η : E → ℚ) (hη : ∀ e, η e ≠ 0) (T : Finset B) (hT : ∀ b ∈ T, ∃ m, g (k m) = b) :
    ∃ M : MvPolynomial μ ℚ, MatrixFactorization.HasDegree M (2 * (T.card : ℤ)) ∧
      labelHom g η (rename k M) = ∏ b ∈ T, X b := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨1, ?_, by simp⟩
    simpa using (MatrixFactorization.HasDegree.one (ι := μ))
  | insert b T' hb ih =>
    obtain ⟨M, hM, hM'⟩ := ih fun b' hb' => hT b' (Finset.mem_insert_of_mem hb')
    obtain ⟨m, hm⟩ := hT b (Finset.mem_insert_self _ _)
    refine ⟨C (η (k m))⁻¹ * X m * M, ?_, ?_⟩
    · refine (((MatrixFactorization.HasDegree.C (η (k m))⁻¹).mul
        (MatrixFactorization.HasDegree.X m)).mul hM).congr ?_
      rw [Finset.card_insert_of_notMem hb]
      push_cast
      ring
    · rw [map_mul, map_mul, map_mul, map_mul, rename_C, rename_X, labelHom_C, labelHom_X, hM',
        Finset.prod_insert hb, hm, ← mul_assoc (C _), ← C_mul, inv_mul_cancel₀ (hη _), C_1,
        one_mul]

omit [Fintype E] [DecidableEq E] in
/-- Surjectivity with degrees. Every function on the labellings that is supported on the
labellings with exactly `n` labels `true`, all of them on circles that contain a point of the
subfamily `k : μ → E`, is the family of coefficients of a polynomial in the variables of the
subfamily that is homogeneous of degree `2 n`. -/
theorem exists_hasDegree_labelCoeff_labelHom_rename_eq {μ : Type} (k : μ → E) (g : E → B)
    (η : E → ℚ) (hη : ∀ e, η e ≠ 0) (n : ℕ) (F : (B → Bool) → ℚ)
    (hF : ∀ ℓ, F ℓ ≠ 0 → (Finset.univ.filter fun b => ℓ b = true).card = n ∧
      ∀ b, ℓ b = true → ∃ m, g (k m) = b) :
    ∃ P : MvPolynomial μ ℚ, MatrixFactorization.HasDegree P (2 * n) ∧
      labelCoeff (labelHom g η (rename k P)) = F := by
  have key : ∀ ℓ : B → Bool, F ℓ ≠ 0 → ∃ M : MvPolynomial μ ℚ,
      MatrixFactorization.HasDegree M (2 * n) ∧
        labelCoeff (labelHom g η (rename k M)) = fun ℓ' => if ℓ' = ℓ then 1 else 0 := by
    intro ℓ hℓ
    obtain ⟨hcard, hrange⟩ := hF ℓ hℓ
    obtain ⟨M, hM, hM'⟩ := exists_hasDegree_labelHom_rename_eq_prod k g η hη
      (Finset.univ.filter fun b => ℓ b = true) fun b hb => hrange b (Finset.mem_filter.1 hb).2
    rw [hcard] at hM
    refine ⟨M, hM, ?_⟩
    rw [hM', ← monomial_labelExponent]
    funext ℓ'
    exact labelCoeff_monomial ℓ ℓ'
  choose! M hM using key
  refine ⟨∑ ℓ : B → Bool, C (F ℓ) * M ℓ, ?_, ?_⟩
  · refine MatrixFactorization.HasDegree.sum _ _ _ fun ℓ _ => ?_
    by_cases hℓ : F ℓ = 0
    · rw [hℓ, C_0, zero_mul]
      exact MatrixFactorization.HasDegree.zero _
    · have h1 := (MatrixFactorization.HasDegree.C (F ℓ)).mul (hM ℓ hℓ).1
      rwa [zero_add] at h1
  · funext ℓ'
    rw [map_sum, map_sum, map_sum, Finset.sum_apply]
    have h1 : ∀ ℓ, labelCoeff (labelHom g η (rename k (C (F ℓ) * M ℓ))) ℓ' =
        if ℓ = ℓ' then F ℓ else 0 := by
      intro ℓ
      by_cases hℓ : F ℓ = 0
      · simp [hℓ]
      · rw [map_mul, rename_C, labelCoeff_labelHom_C_mul, (hM ℓ hℓ).2, mul_ite, mul_one,
          mul_zero]
        by_cases h2 : ℓ = ℓ'
        · rw [if_pos h2, if_pos h2.symm]
        · rw [if_neg h2, if_neg fun h3 => h2 h3.symm]
    simp only [h1]
    rw [Finset.sum_ite_eq' Finset.univ ℓ' F, if_pos (Finset.mem_univ _)]

end KhovanovRozansky
