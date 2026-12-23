/-
The tensor of a diagram of chords, multiplied out in the universal enveloping superalgebra, is the
signed state sum of the word of the chords.
-/
import Canon.LieSuper.WeightSystem
import Canon.LieSuper.TensorCoeff
import Canon.Lemmas.LieSuper.StateSum
import Canon.Lemmas.LieSuper.WordWeight
import Canon.Lemmas.ChordDiagram.Kirchhoff

/-!
# The tensor of a diagram of chords in the universal enveloping superalgebra

A Jacobi diagram without trivalent vertices on `m` numbered legs is a set of chords joining the
legs in pairs.  For a metrized Lie superalgebra `g` with a homogeneous basis `e`, its tensor has
the coefficients `LieSuperalgebraB.tensorCoeff`.  Multiplying the factors of the tensor in the
universal enveloping superalgebra, in the order of the legs, gives the sum over the labellings
`a` of the legs of the coefficient at `a` times `e (a 0) ⋯ e (a (m - 1))`.  This file shows that
this sum is the signed state sum `LieSuper.universalWeightSystem.stateSum` of the word of the
chords over the basis and its dual basis, the sum that defines Kontsevich's universal weight
system of a chord diagram.

## Main results

* `LieSuper.koszul_ofFn`: the Koszul exponent of a word counts the pairs of odd letters that
  stand in the wrong order.
* `LieSuper.wordProd_ofFn`: the ordered product along a word, place by place.
* `LieSuper.prod_ofFn_sum_smul`: a product of sums in an algebra is the sum of the products.
* `LieSuper.koszul_edgeRank_eq_sign`: the Koszul sign of a row of chords is the sign of the
  Koszul exponent of the word of the chords.
* `LieSuper.sum_edgeWeight_smul_prod`: the tensor of a row of chords, multiplied out, is the
  signed state sum of the word that names every place by its chord.
* `LieSuper.sum_tensorCoeff_smul_prod_eq_codeWeight`: for a diagram without trivalent vertices
  whose legs are the places of a Gauss code `w`, the tensor, multiplied out, is the weight
  `LieSuper.universalWeightSystem.codeWeight` of `w`.
-/

namespace LieSuper

open Module UniversalEnveloping

/-! ### Words written place by place -/

section Words

variable {α : Type*}

/-- **The Koszul exponent counts inversions.**  For a word given place by place, with a letter
and a degree at each place, the Koszul exponent is the sum, over the pairs of places `i < j`
whose letters stand in the wrong order, of the product of the two degrees. -/
theorem koszul_ofFn [LinearOrder α] {n : ℕ} (f : Fin n → α × ZMod 2) :
    koszul (List.ofFn f) =
      ∑ i : Fin n, ∑ j : Fin n,
        if i < j ∧ (f j).1 < (f i).1 then (f i).2 * (f j).2 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, koszul_cons, ih fun i => f i.succ, Fin.sum_univ_succ]
    congr 1
    · rw [List.map_ofFn, List.sum_ofFn, Fin.sum_univ_succ]
      simp only [lt_self_iff_false, false_and, if_false, zero_add, Fin.succ_pos, true_and]
      rfl
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.sum_univ_succ]
      simp only [Fin.not_lt_zero, false_and, if_false, zero_add, Fin.succ_lt_succ_iff]

/-- **The ordered product along a word, place by place.**  The factor at a place is `x` of its
letter if the letter occurs again later, and `y` of its letter otherwise. -/
theorem wordProd_ofFn [DecidableEq α] {A : Type*} [Monoid A] (x y : α → A) {n : ℕ}
    (f : Fin n → α) :
    wordProd x y (List.ofFn f) =
      (List.ofFn fun i => if ∃ j, i < j ∧ f j = f i then x (f i) else y (f i)).prod := by
  induction n with
  | zero => simp [wordProd]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons]
    show (if f 0 ∈ List.ofFn (fun i : Fin n => f i.succ) then x (f 0) else y (f 0)) *
      wordProd x y (List.ofFn fun i : Fin n => f i.succ) = _
    rw [ih fun i => f i.succ]
    have h0 : f 0 ∈ List.ofFn (fun i : Fin n => f i.succ) ↔
        ∃ j, (0 : Fin (n + 1)) < j ∧ f j = f 0 := by
      rw [List.mem_ofFn]
      constructor
      · rintro ⟨j, hj⟩
        exact ⟨j.succ, Fin.succ_pos j, hj⟩
      · rintro ⟨j, hj, hj'⟩
        obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr (Fin.pos_iff_ne_zero.mp hj)
        exact ⟨j', hj'⟩
    have hs : ∀ i : Fin n, (∃ j : Fin n, i < j ∧ f j.succ = f i.succ) ↔
        ∃ j : Fin (n + 1), i.succ < j ∧ f j = f i.succ := by
      intro i
      constructor
      · rintro ⟨j, hj, hj'⟩
        exact ⟨j.succ, Fin.succ_lt_succ_iff.mpr hj, hj'⟩
      · rintro ⟨j, hj, hj'⟩
        have hj0 : j ≠ 0 := fun e => by rw [e] at hj; exact absurd hj (Fin.not_lt_zero _)
        obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj0
        exact ⟨j', Fin.succ_lt_succ_iff.mp hj, hj'⟩
    congr 1
    · by_cases h : f 0 ∈ List.ofFn (fun i : Fin n => f i.succ)
      · rw [if_pos h, if_pos (h0.mp h)]
      · rw [if_neg h, if_neg (fun h' => h (h0.mpr h'))]
    · congr 1
      refine congrArg List.ofFn (funext fun i => ?_)
      by_cases h : ∃ j : Fin n, i < j ∧ f j.succ = f i.succ
      · rw [if_pos h, if_pos ((hs i).mp h)]
      · rw [if_neg h, if_neg (fun h' => h ((hs i).mpr h'))]

/-- **A product of sums is the sum of the products.**  In an algebra, the ordered product of `n`
linear combinations of the elements `A j` is the sum, over the ways `c` of choosing one term in
each factor, of the product of the coefficients times the ordered product of the chosen
elements. -/
theorem prod_ofFn_sum_smul {K U ι : Type*} [CommSemiring K] [Semiring U] [Algebra K U]
    [Fintype ι] {n : ℕ} (C : Fin n → ι → K) (A : ι → U) :
    (List.ofFn fun i => ∑ j, C i j • A j).prod =
      ∑ c : Fin n → ι, (∏ i, C i (c i)) • (List.ofFn fun i => A (c i)).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, ih fun i => C i.succ,
      ← (Fin.consEquiv fun _ : Fin (n + 1) => ι).sum_comp, Fintype.sum_prod_type,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Fin.prod_univ_succ, List.ofFn_succ, List.prod_cons]
    simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    rw [smul_mul_smul_comm]

end Words

/-! ### Signs -/

section Signs

variable (R : Type*) [CommRing R]

/-- The sign of a sum of degrees is the product of the signs. -/
theorem sign_sum {κ : Type*} (s : Finset κ) (f : κ → ZMod 2) :
    sign R (∑ x ∈ s, f x) = ∏ x ∈ s, sign R (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, sign_add, ih]

/-- The sign of a product of two degrees is `-1` exactly when both are odd. -/
theorem sign_mul_eq_ite (a b : ZMod 2) :
    sign R (a * b) = if a = 1 ∧ b = 1 then -1 else 1 := by
  rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl <;> simp

end Signs

/-! ### Chords on a row of places -/

section Chords

variable {m : ℕ} {π : Equiv.Perm (Fin m)} (hπ : ∀ x, π (π x) = x) (hπ' : ∀ x, π x ≠ x)

/-- The chord through a place of a row of `m` places joined in pairs by `π`, named by its first
end: the place itself if its partner comes later, and the partner otherwise. -/
def chordAt (i : Fin m) : {x : Fin m // x < π x} :=
  if h : i < π i then ⟨i, h⟩
  else ⟨π i, by rw [hπ]; exact lt_of_le_of_ne (not_lt.mp h) (hπ' i)⟩

/-- The first end of the chord through a place, by cases. -/
theorem coe_chordAt (i : Fin m) :
    (chordAt hπ hπ' i : Fin m) = if i < π i then i else π i := by
  unfold chordAt
  split_ifs <;> rfl

/-- A first end is its own chord. -/
theorem chordAt_coe (a : {x : Fin m // x < π x}) : chordAt hπ hπ' a = a :=
  Subtype.ext (by rw [coe_chordAt, if_pos a.2])

/-- The two ends of a chord have the same chord. -/
theorem chordAt_pair (i : Fin m) : chordAt hπ hπ' (π i) = chordAt hπ hπ' i := by
  apply Subtype.ext
  rw [coe_chordAt, coe_chordAt, hπ]
  rcases lt_or_gt_of_ne (hπ' i) with h | h
  · rw [if_pos h, if_neg (not_lt.mpr h.le)]
  · rw [if_neg (not_lt.mpr h.le), if_pos h]

/-- Two places have the same chord exactly when they are equal or partners. -/
theorem chordAt_eq_iff {i j : Fin m} :
    chordAt hπ hπ' j = chordAt hπ hπ' i ↔ j = i ∨ j = π i := by
  constructor
  · intro h
    have h1 := congrArg Subtype.val h
    rw [coe_chordAt, coe_chordAt] at h1
    split_ifs at h1
    · exact Or.inl h1
    · exact Or.inr h1
    · exact Or.inr (by rw [← h1, hπ])
    · exact Or.inl (π.injective h1)
  · rintro (rfl | rfl)
    · rfl
    · exact chordAt_pair hπ hπ' i

/-- The chord through a place is met again later exactly when the place is a first end. -/
theorem exists_lt_chordAt_eq_iff (i : Fin m) :
    (∃ j, i < j ∧ chordAt hπ hπ' j = chordAt hπ hπ' i) ↔ i < π i := by
  constructor
  · rintro ⟨j, hj, hj'⟩
    rcases (chordAt_eq_iff hπ hπ').mp hj' with rfl | rfl
    · exact absurd hj (lt_irrefl _)
    · exact hj
  · intro h
    exact ⟨π i, h, chordAt_pair hπ hπ' i⟩

/-- The place of an end in the row of the ends written chord by chord, the chords in the order
of their first ends: twice the place of the first end of its chord, plus one for a second end. -/
theorem edgeRank_eq (x : Fin m) :
    Jacobi.Diagram.edgeRank (fun y : Fin m => (y : ℕ)) π x =
      2 * ((chordAt hπ hπ' x : Fin m) : ℕ) + if x < π x then 0 else 1 := by
  unfold Jacobi.Diagram.edgeRank
  rw [coe_chordAt]
  by_cases h : x < π x
  · rw [if_pos (Fin.lt_def.mp h), if_pos h, if_pos h, add_zero]
  · rw [if_neg (fun h' => h (Fin.lt_def.mpr h')), if_neg h, if_neg h]

/-- **The two Koszul signs agree.**  For degrees that are the same at the two ends of every
chord, the sign of bringing the ends from the order chord by chord into their order in the row
is the sign of the Koszul exponent of the word of the chords. -/
theorem koszul_edgeRank_eq_sign (R : Type*) [CommRing R] (d : Fin m → ZMod 2) :
    Jacobi.Diagram.koszul R (Jacobi.Diagram.edgeRank (fun y : Fin m => (y : ℕ)) π)
        (fun y : Fin m => (y : ℕ)) d =
      sign R (koszul (List.ofFn fun i => (chordAt hπ hπ' i, d i))) := by
  rw [koszul_ofFn, sign_sum]
  unfold Jacobi.Diagram.koszul
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [sign_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hij : i < j
  · have key : Jacobi.Diagram.edgeRank (fun y : Fin m => (y : ℕ)) π j <
        Jacobi.Diagram.edgeRank (fun y : Fin m => (y : ℕ)) π i ↔
          chordAt hπ hπ' j < chordAt hπ hπ' i := by
      have hlt : chordAt hπ hπ' j < chordAt hπ hπ' i ↔
          ((chordAt hπ hπ' j : Fin m) : ℕ) < ((chordAt hπ hπ' i : Fin m) : ℕ) := Iff.rfl
      rw [edgeRank_eq hπ hπ', edgeRank_eq hπ hπ', hlt]
      constructor
      · intro h
        have hle : ((chordAt hπ hπ' j : Fin m) : ℕ) ≤ ((chordAt hπ hπ' i : Fin m) : ℕ) := by
          split_ifs at h <;> omega
        rcases lt_or_eq_of_le hle with h1 | h1
        · exact h1
        · exfalso
          have h2 : chordAt hπ hπ' j = chordAt hπ hπ' i := Subtype.ext (Fin.ext h1)
          rcases (chordAt_eq_iff hπ hπ').mp h2 with rfl | rfl
          · exact lt_irrefl _ hij
          · rw [hπ, if_pos hij, if_neg (not_lt.mpr hij.le), h1] at h
            omega
      · intro h
        split_ifs <;> omega
    simp only [key, hij, Fin.lt_def.mp hij, true_and]
    by_cases hc : chordAt hπ hπ' j < chordAt hπ hπ' i
    · rw [if_pos hc, sign_mul_eq_ite]
      simp only [hc, true_and, and_comm]
    · rw [if_neg hc, sign_zero]
      simp only [hc, false_and, if_false]
  · have hji : ¬ ((i : ℕ) < (j : ℕ)) := fun h => hij (Fin.lt_def.mpr h)
    simp only [hij, hji, false_and, and_false, if_false, sign_zero]

end Chords

/-! ### The tensor of a row of chords in the universal enveloping superalgebra -/

section Main

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {I : Type*} [Fintype I] [DecidableEq I] {g : LieSuperalgebraB K L}
  {B : LinearMap.BilinForm K L}

/-- The dual basis of a basis `b` for a non-degenerate form, `B (b* k) (b j) = δ k j`, in terms
of the Casimir coefficients: `b* k = ∑ j, Ω k j • b j`. -/
theorem dualBasis_eq_sum_casimirMatrix (hB : B.Nondegenerate) (b : Basis I K L) (k : I) :
    B.dualBasis hB b k = ∑ j, LieSuperalgebraB.casimirMatrix B b k j • b j := by
  have hG : IsUnit (LinearMap.BilinForm.toMatrix b B).det :=
    isUnit_iff_ne_zero.mpr ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp hB)
  have h2 : ∀ l, B (∑ j, LieSuperalgebraB.casimirMatrix B b k j • b j) (b l) =
      if k = l then 1 else 0 := by
    intro l
    have h3 := congrFun (congrFun (Matrix.nonsing_inv_mul _ hG) k) l
    rw [Matrix.mul_apply, Matrix.one_apply] at h3
    rw [← h3]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      LieSuperalgebraB.casimirMatrix, LinearMap.BilinForm.toMatrix_apply]
  have h1 := sum_dualBasis_right hB b (∑ j, LieSuperalgebraB.casimirMatrix B b k j • b j)
  rw [← h1]
  simp only [h2, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- The signed state sum of a word written place by place. -/
theorem stateSum_ofFn {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    (g : LieSuperalgebraB R M) {J : Type*} [Fintype J] (x y : J → M) (par : J → ZMod 2)
    {α : Type*} [Fintype α] [LinearOrder α] {n : ℕ} (f : Fin n → α) :
    universalWeightSystem.stateSum g x y par (List.ofFn f) =
      ∑ ℓ : α → J, sign R (koszul (List.ofFn fun i => (f i, par (ℓ (f i))))) •
        (List.ofFn fun i => if ∃ j, i < j ∧ f j = f i then UniversalEnveloping.ι g (x (ℓ (f i)))
          else UniversalEnveloping.ι g (y (ℓ (f i)))).prod := by
  unfold universalWeightSystem.stateSum
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [wordProd_ofFn, List.map_ofFn]
  rfl

/-- **The tensor of a row of chords, multiplied out.**  Let `π` join `m` places in pairs.  For a
metrized Lie superalgebra `g` with a homogeneous basis `e`, the sum over the labellings `a` of the
places of the weight of `a` (the Casimir coefficients of the chords, with the Koszul sign of
bringing the ends from the order chord by chord into their places) times the product
`e (a 0) ⋯ e (a (m - 1))` in the universal enveloping superalgebra is the signed state sum, over
the basis and its dual basis, of the word that names every place by its chord. -/
theorem sum_edgeWeight_smul_prod (h : g.IsMetrized B) (b : g.HomogeneousBasis I) {m : ℕ}
    {π : Equiv.Perm (Fin m)} (hπ : ∀ x, π (π x) = x) (hπ' : ∀ x, π x ≠ x) :
    ∑ a : Fin m → I,
        Jacobi.Diagram.edgeWeight b.degree (fun i j => LieSuperalgebraB.casimirMatrix B b.basis i j)
          (fun y : Fin m => (y : ℕ)) π a • (List.ofFn fun i => ι g (b.basis (a i))).prod =
      universalWeightSystem.stateSum g b.basis (B.dualBasis h.nondegenerate b.basis) b.degree
        (List.ofFn (chordAt hπ hπ')) := by
  have hG := h.isUnit_det_toMatrix b.basis
  have hΩ0 : ∀ i j, b.degree i ≠ b.degree j → LieSuperalgebraB.casimirMatrix B b.basis i j = 0 :=
    fun i j hij => LieSuperalgebraB.casimirMatrix_eq_zero h b.mem_part hG hij
  have hprod : ∀ ℓ : {x : Fin m // x < π x} → I,
      (List.ofFn fun i => if i < π i then ι g (b.basis (ℓ (chordAt hπ hπ' i)))
          else ι g (B.dualBasis h.nondegenerate b.basis (ℓ (chordAt hπ hπ' i)))).prod =
        ∑ c : Fin m → I,
          (∏ i, if i < π i then (if c i = ℓ (chordAt hπ hπ' i) then (1 : K) else 0)
            else LieSuperalgebraB.casimirMatrix B b.basis (ℓ (chordAt hπ hπ' i)) (c i)) •
            (List.ofFn fun i => ι g (b.basis (c i))).prod := by
    intro ℓ
    rw [← prod_ofFn_sum_smul
      (fun i j => if i < π i then (if j = ℓ (chordAt hπ hπ' i) then (1 : K) else 0)
        else LieSuperalgebraB.casimirMatrix B b.basis (ℓ (chordAt hπ hπ' i)) j)
      (fun j => ι g (b.basis j))]
    refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
    by_cases hi : i < π i
    · simp only [hi, if_true, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ]
    · simp only [hi, if_false]
      rw [dualBasis_eq_sum_casimirMatrix, map_sum]
      simp only [map_smul]
  rw [stateSum_ofFn]
  simp only [exists_lt_chordAt_eq_iff hπ hπ', hprod, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  rw [Finset.sum_eq_single (fun a : {x : Fin m // x < π x} => c a)]
  · -- the labelling of the chords by the labels of their first ends
    have hW : (∏ i, if i < π i then (if c i = c (chordAt hπ hπ' i) then (1 : K) else 0)
        else LieSuperalgebraB.casimirMatrix B b.basis (c (chordAt hπ hπ' i)) (c i)) =
        ∏ x : Fin m, if (x : ℕ) < (π x : ℕ) then
          LieSuperalgebraB.casimirMatrix B b.basis (c x) (c (π x)) else 1 := by
      rw [← Equiv.prod_comp π]
      refine Finset.prod_congr rfl fun x _ => ?_
      rw [hπ, coe_chordAt, hπ]
      rcases lt_or_gt_of_ne (hπ' x) with hx | hx
      · rw [if_pos hx, if_pos hx, if_pos rfl, if_neg (fun h' => absurd (Fin.lt_def.mpr h')
          (not_lt.mpr hx.le))]
      · rw [if_neg (not_lt.mpr hx.le), if_neg (not_lt.mpr hx.le), if_pos (Fin.lt_def.mp hx)]
    rw [hW]
    unfold Jacobi.Diagram.edgeWeight
    by_cases hz : (∏ x : Fin m, if (x : ℕ) < (π x : ℕ) then
        LieSuperalgebraB.casimirMatrix B b.basis (c x) (c (π x)) else 1) = 0
    · rw [hz, mul_zero, mul_zero]
    · have hd1 : ∀ x : Fin m, x < π x → b.degree (c (π x)) = b.degree (c x) := by
        intro x hx
        by_contra hne
        refine hz (Finset.prod_eq_zero (Finset.mem_univ x) ?_)
        rw [if_pos (Fin.lt_def.mp hx), hΩ0 _ _ (Ne.symm hne)]
      have hd : ∀ x : Fin m, b.degree (c (π x)) = b.degree (c x) := by
        intro x
        rcases lt_or_gt_of_ne (hπ' x) with hx | hx
        · have := hd1 (π x) (by rw [hπ]; exact hx)
          rw [hπ] at this
          exact this.symm
        · exact hd1 x hx
      congr 1
      rw [koszul_edgeRank_eq_sign hπ hπ' K fun x => b.degree (c x)]
      congr 3
      funext i
      refine Prod.ext rfl ?_
      show b.degree (c i) = b.degree (c (chordAt hπ hπ' i : Fin m))
      rw [coe_chordAt]
      split_ifs
      · rfl
      · rw [hd]
  · intro ℓ _ hℓ
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hℓ
    have hzero : (∏ i, if i < π i then (if c i = ℓ (chordAt hπ hπ' i) then (1 : K) else 0)
        else LieSuperalgebraB.casimirMatrix B b.basis (ℓ (chordAt hπ hπ' i)) (c i)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ (a : Fin m)) ?_
      rw [if_pos a.2, chordAt_coe, if_neg (fun e => ha e.symm)]
    rw [hzero, mul_zero]
  · intro h'
    exact absurd (Finset.mem_univ _) h'

/-- The pairing of the legs of a diagram without trivalent vertices, as a permutation of the
numbers of the legs. -/
def legPerm {m : ℕ} (D : Jacobi.Diagram (Fin 0) (Fin m)) : Equiv.Perm (Fin m) :=
  ((Equiv.emptySum (Fin 0 × Fin 3) (Fin m)).symm.trans D.pair).trans
    (Equiv.emptySum (Fin 0 × Fin 3) (Fin m))

/-- In a diagram without trivalent vertices the partner of a leg is a leg. -/
theorem pair_inr_eq {m : ℕ} (D : Jacobi.Diagram (Fin 0) (Fin m)) (i : Fin m) :
    D.pair (Sum.inr i) = Sum.inr (legPerm D i) := by
  have h : ∀ x : Jacobi.HalfEdge (Fin 0) (Fin m),
      x = Sum.inr (Equiv.emptySum (Fin 0 × Fin 3) (Fin m) x) := by
    rintro (⟨v, _⟩ | j)
    · exact v.elim0
    · rfl
  exact h _

/-- The pairing of the legs is an involution. -/
theorem legPerm_legPerm {m : ℕ} (D : Jacobi.Diagram (Fin 0) (Fin m)) (i : Fin m) :
    legPerm D (legPerm D i) = i := by
  have h := D.pair_pair (Sum.inr i)
  rw [pair_inr_eq, pair_inr_eq] at h
  exact Sum.inr_injective h

/-- No leg is paired with itself. -/
theorem legPerm_ne {m : ℕ} (D : Jacobi.Diagram (Fin 0) (Fin m)) (i : Fin m) :
    legPerm D i ≠ i := by
  intro h
  have h1 := D.pair_ne (Sum.inr i)
  rw [pair_inr_eq, h] at h1
  exact h1 rfl

/-- The coefficients of the tensor of a diagram without trivalent vertices are the weights of the
labellings of its legs, placed in a row in the order of their numbers. -/
theorem tensorCoeff_eq_edgeWeight (g : LieSuperalgebraB K L) (B : LinearMap.BilinForm K L)
    (b : g.HomogeneousBasis I) {m : ℕ} (D : Jacobi.Diagram (Fin 0) (Fin m)) (a : Fin m → I) :
    g.tensorCoeff B b D a =
      Jacobi.Diagram.edgeWeight b.degree
        (fun i j => LieSuperalgebraB.casimirMatrix B b.basis i j) (fun y : Fin m => (y : ℕ))
        (legPerm D) a := by
  unfold LieSuperalgebraB.tensorCoeff Jacobi.Diagram.superStateSum
  rw [Fintype.sum_unique, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  have key := Jacobi.Diagram.edgeWeight_comp (Equiv.emptySum (Fin 0 × Fin 3) (Fin m)).symm
    b.degree (fun i j => LieSuperalgebraB.casimirMatrix B b.basis i j) Jacobi.Diagram.rank D.pair
    (Sum.elim default a)
  have hr : (Jacobi.Diagram.rank (n := 0) (m := m)) ∘
      (Equiv.emptySum (Fin 0 × Fin 3) (Fin m)).symm = fun y : Fin m => (y : ℕ) := by
    funext y
    simp [Jacobi.Diagram.rank]
  rw [hr] at key
  exact key.symm

/-- The vectors of the homogeneous basis chosen for the universal weight system are homogeneous,
of the degree shown by the index. -/
theorem homogeneousBasis_mem_part [FiniteDimensional K L] (g : LieSuperalgebraB K L)
    (i : Σ i : ZMod 2, Module.Free.ChooseBasisIndex K (g.part i)) :
    universalWeightSystem.homogeneousBasis g i ∈ g.part i.1 :=
  DirectSum.IsInternal.collectedBasis_mem _ _ i

/-- **The tensor of a chord diagram, multiplied out, is the weight of its Gauss code.**  Let `w`
be a word in which every letter occurs twice, and `D` a diagram without trivalent vertices whose
legs are the places of `w`, two legs being joined only if they carry the same letter.  For a
metrized Lie superalgebra `g` with a homogeneous basis `e`, the sum over the labellings `a` of
the legs of the coefficient of the tensor of `D` at `a` times the product
`e (a 0) ⋯ e (a (m - 1))` in the universal enveloping superalgebra is the weight of the word `w`,
the value of the universal weight system of `g` at the chord diagram with the Gauss code `w`. -/
theorem sum_tensorCoeff_smul_prod_eq_codeWeight [FiniteDimensional K L] (h : g.IsMetrized B)
    (b : g.HomogeneousBasis I) (w : List ℕ) (hw : ∀ a ∈ w, w.count a = 2)
    (D : Jacobi.Diagram (Fin 0) (Fin w.length))
    (hD : ∀ i j : Fin w.length, D.pair (Sum.inr i) = Sum.inr j → w.get j = w.get i) :
    ∑ a : Fin w.length → I,
        g.tensorCoeff B b D a • (List.ofFn fun i => ι g (b.basis (a i))).prod =
      universalWeightSystem.codeWeight g B h.nondegenerate w := by
  have hπ := legPerm_legPerm D
  have hπ' := legPerm_ne D
  have hget : ∀ i, w.get (legPerm D i) = w.get i := fun i => hD i _ (pair_inr_eq D i)
  simp only [tensorCoeff_eq_edgeWeight]
  rw [sum_edgeWeight_smul_prod h b hπ hπ']
  -- the letters of the chords
  have hf : Function.Injective fun a : {x : Fin w.length // x < legPerm D x} => w.get a.1 := by
    intro a a' e
    by_contra hne
    have hne' : a.1 ≠ a'.1 := fun e' => hne (Subtype.ext e')
    have h3 : a'.1 = legPerm D a.1 := by
      by_contra hne3
      have hsub : ({a.1, legPerm D a.1, a'.1} : Finset (Fin w.length)) ⊆
          Finset.univ.filter fun j : Fin w.length => w[j] = w.get a.1 := by
        intro x hx
        rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rcases hx with rfl | rfl | rfl
        · rfl
        · exact hget _
        · exact e.symm
      have hcard : ({a.1, legPerm D a.1, a'.1} : Finset (Fin w.length)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · rw [Finset.mem_singleton]
          exact fun e' => hne3 e'.symm
        · rw [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun e' => hπ' _ e'.symm, hne'⟩
      have := Finset.card_le_card hsub
      rw [hcard, ChordDiagram.card_filter_getElem_eq_count, hw _ (List.get_mem w a.1)] at this
      omega
    have h4 := a'.2
    rw [h3, hπ] at h4
    exact lt_asymm a.2 h4
  have hmap : (List.ofFn (chordAt hπ hπ')).map
      (fun a : {x : Fin w.length // x < legPerm D x} => w.get a.1) = w := by
    rw [List.map_ofFn]
    conv_rhs => rw [← List.ofFn_get w]
    refine congrArg List.ofFn (funext fun i => ?_)
    show w.get (chordAt hπ hπ' i : Fin w.length) = w.get i
    rw [coe_chordAt]
    split_ifs
    · rfl
    · exact hget i
  have hv : ∀ a : {x : Fin w.length // x < legPerm D x},
      (List.ofFn (chordAt hπ hπ')).count a = 2 := by
    intro a
    rw [← List.count_map_of_injective _ _ hf, hmap]
    exact hw _ (List.get_mem w a.1)
  -- the weight of the word, over the basis `b`
  have hmem : ∀ a : {x : Fin w.length // x < legPerm D x},
      w.get a.1 ∈ (List.ofFn (chordAt hπ hπ')).map
        (fun a : {x : Fin w.length // x < legPerm D x} => w.get a.1) := fun a =>
    List.mem_map_of_mem (List.count_pos_iff.mp (by rw [hv a]; norm_num))
  let e : {x : Fin w.length // x < legPerm D x} ≃
      {n // n ∈ (List.ofFn (chordAt hπ hπ')).map
        (fun a : {x : Fin w.length // x < legPerm D x} => w.get a.1)} :=
    Equiv.ofBijective (fun a => ⟨w.get a.1, hmem a⟩)
      ⟨fun a a' h' => hf (congrArg Subtype.val h'), fun ⟨n, hn⟩ => by
        obtain ⟨a, -, rfl⟩ := List.mem_map.mp hn
        exact ⟨a, rfl⟩⟩
  have hatt : ((List.ofFn (chordAt hπ hπ')).map
      (fun a : {x : Fin w.length // x < legPerm D x} => w.get a.1)).attach =
      (List.ofFn (chordAt hπ hπ')).map e := by
    apply List.map_injective_iff.mpr Subtype.val_injective
    rw [List.attach_map_subtype_val, List.map_map]
    rfl
  have key : universalWeightSystem.codeWeight g B h.nondegenerate
      ((List.ofFn (chordAt hπ hπ')).map
        (fun a : {x : Fin w.length // x < legPerm D x} => w.get a.1)) =
      universalWeightSystem.stateSum g b.basis (B.dualBasis h.nondegenerate b.basis) b.degree
        (List.ofFn (chordAt hπ hπ')) := by
    unfold universalWeightSystem.codeWeight
    rw [hatt]
    exact (wordSum_map_equiv g e (universalWeightSystem.homogeneousBasis g)
      (B.dualBasis h.nondegenerate (universalWeightSystem.homogeneousBasis g)) Sigma.fst _
      fun a _ => by convert hv a).trans
      (wordSum_basis_indep g h b.basis b.mem_part (universalWeightSystem.homogeneousBasis g)
        (homogeneousBasis_mem_part g) _ fun a => by convert hv a)
  rw [← key, hmap]

/-- The tensor of a chord diagram, multiplied out, is the weight of its Gauss code: the statement
`LieSuper.sum_tensorCoeff_smul_prod_eq_codeWeight` for legs numbered by any `Fin m` with
`m` the length of the word. -/
theorem sum_tensorCoeff_smul_prod_eq_codeWeight_of_length [FiniteDimensional K L]
    (h : g.IsMetrized B) (b : g.HomogeneousBasis I) (w : List ℕ) (hw : ∀ a ∈ w, w.count a = 2)
    {m : ℕ} (hm : w.length = m) (D : Jacobi.Diagram (Fin 0) (Fin m))
    (hD : ∀ i j : Fin m, D.pair (Sum.inr i) = Sum.inr j →
      w[(j : ℕ)]'(lt_of_lt_of_eq j.2 hm.symm) = w[(i : ℕ)]'(lt_of_lt_of_eq i.2 hm.symm)) :
    ∑ a : Fin m → I,
        g.tensorCoeff B b D a • (List.ofFn fun i => ι g (b.basis (a i))).prod =
      universalWeightSystem.codeWeight g B h.nondegenerate w := by
  subst hm
  exact sum_tensorCoeff_smul_prod_eq_codeWeight h b w hw D hD

end Main

end LieSuper
