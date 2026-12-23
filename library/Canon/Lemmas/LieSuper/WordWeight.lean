/-
Lemmas on the signed state sum of a word in the universal enveloping superalgebra.
-/
import Canon.Lemmas.LieSuper.Casimir
import Canon.Lemmas.LieSuper.Enveloping
import Canon.Lemmas.LieSuper.SuperCenter
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The signed state sum of a word

The signed state sum of a word in which every letter occurs twice, taken over a homogeneous basis
of a metrized Lie superalgebra and its dual basis, commutes with the image of the Lie
superalgebra, and so lies in the supercentre of the universal enveloping superalgebra
(`LieSuper.wordSum_mem_superCenter`). This is the sum that defines
`LieSuper.universalWeightSystem.stateSum` in `Canon.LieSuper.WeightSystem`; the lemmas are stated
for the sum itself.

The word is first *marked*: every place gets the letter and a flag telling whether it is the last
occurrence of the letter. In a marked word every pair (letter, flag) occurs once, so that the
factors of the product along the word are indexed by these pairs.
-/

namespace LieSuper

open Module UniversalEnveloping

section Mark

variable {α : Type*} [DecidableEq α]

/-- The marked word: every letter with the flag of being the last occurrence of that letter. -/
def mark : List α → List (α × Bool)
  | [] => []
  | a :: w => (a, decide (a ∉ w)) :: mark w

theorem mark_cons (a : α) (w : List α) : mark (a :: w) = (a, decide (a ∉ w)) :: mark w :=
  rfl

theorem map_fst_mark (w : List α) : (mark w).map Prod.fst = w := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [mark_cons, List.map_cons, ih]

theorem wordProd_eq {A : Type*} [Monoid A] (x y : α → A) (w : List α) :
    wordProd x y w = ((mark w).map fun s => if s.2 then y s.1 else x s.1).prod := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [mark_cons, List.map_cons, List.prod_cons, ← ih]
    show (if a ∈ w then x a else y a) * wordProd x y w = _
    by_cases h : a ∈ w <;> simp [h]

theorem exists_mark_append (u t : List α) :
    ∃ u', mark (u ++ t) = u' ++ mark t ∧ u'.map Prod.fst = u := by
  induction u with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons c u ih =>
    obtain ⟨u', h1, h2⟩ := ih
    refine ⟨(c, decide (c ∉ u ++ t)) :: u', ?_, ?_⟩
    · rw [List.cons_append, mark_cons, h1]
      rfl
    · rw [List.map_cons, h2]

/-- A marked word in which every letter of the alphabet occurs exactly twice, first with the flag
`false` and then with the flag `true`. -/
def IsMarked (m : List (α × Bool)) : Prop :=
  ∀ a : α, ∃ u v z, m = u ++ (a, false) :: (v ++ (a, true) :: z) ∧
    a ∉ u.map Prod.fst ∧ a ∉ v.map Prod.fst ∧ a ∉ z.map Prod.fst

theorem isMarked_mark (w : List α) (hw : ∀ a : α, w.count a = 2) : IsMarked (mark w) := by
  intro a
  have h1 : a ∈ w := List.count_pos_iff.mp (by rw [hw a]; norm_num)
  obtain ⟨u, t, rfl, hu⟩ := List.eq_append_cons_of_mem h1
  have h2 : t.count a = 1 := by
    have := hw a
    rw [List.count_append, List.count_cons_self, List.count_eq_zero_of_not_mem hu] at this
    omega
  have h3 : a ∈ t := List.count_pos_iff.mp (by rw [h2]; norm_num)
  obtain ⟨v, z, rfl, hv⟩ := List.eq_append_cons_of_mem h3
  have hz : a ∉ z := by
    rw [List.count_append, List.count_cons_self, List.count_eq_zero_of_not_mem hv] at h2
    exact List.count_eq_zero.mp (by omega)
  obtain ⟨u', hu1, hu2⟩ := exists_mark_append u (a :: (v ++ a :: z))
  obtain ⟨v', hv1, hv2⟩ := exists_mark_append v (a :: z)
  refine ⟨u', v', mark z, ?_, ?_, ?_, ?_⟩
  · rw [hu1, mark_cons, hv1, mark_cons]
    simp [hz]
  · rw [hu2]
    exact hu
  · rw [hv2]
    exact hv
  · rw [map_fst_mark]
    exact hz

omit [DecidableEq α] in
theorem not_mem_of_not_mem_map_fst {a : α} {f : Bool} {u : List (α × Bool)}
    (h : a ∉ u.map Prod.fst) : (a, f) ∉ u :=
  fun hm => h (List.mem_map.mpr ⟨(a, f), hm, rfl⟩)

omit [DecidableEq α] in
theorem IsMarked.mem {m : List (α × Bool)} (hm : IsMarked m) (s : α × Bool) : s ∈ m := by
  obtain ⟨a, f⟩ := s
  obtain ⟨u, v, z, rfl, -, -, -⟩ := hm a
  cases f <;> simp

theorem IsMarked.nodup {m : List (α × Bool)} (hm : IsMarked m) : m.Nodup := by
  rw [List.nodup_iff_count_le_one]
  rintro ⟨a, f⟩
  obtain ⟨u, v, z, rfl, hu, hv, hz⟩ := hm a
  have hu' := List.count_eq_zero_of_not_mem (not_mem_of_not_mem_map_fst (f := f) hu)
  have hv' := List.count_eq_zero_of_not_mem (not_mem_of_not_mem_map_fst (f := f) hv)
  have hz' := List.count_eq_zero_of_not_mem (not_mem_of_not_mem_map_fst (f := f) hz)
  rw [List.count_append, List.count_cons, List.count_append, List.count_cons, hu', hv', hz']
  cases f <;> simp

theorem IsMarked.toFinset [Fintype α] {m : List (α × Bool)} (hm : IsMarked m) :
    m.toFinset = Finset.univ :=
  Finset.eq_univ_iff_forall.mpr fun s => List.mem_toFinset.mpr (hm.mem s)

/-- In a marked word the sum of a function of the letters vanishes modulo two. -/
theorem IsMarked.sum_eq_zero [Fintype α] {m : List (α × Bool)} (hm : IsMarked m)
    (q : α → ZMod 2) : (m.map fun s => q s.1).sum = 0 := by
  rw [← List.sum_toFinset _ hm.nodup, hm.toFinset, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [Fintype.sum_bool]
  exact CharTwo.add_self_eq_zero _

end Mark

section Fiber

variable {α J M : Type*} [Fintype α] [DecidableEq α] [Fintype J] [AddCommMonoid M]

/-- Two sums over all labellings are equal if they are equal along every line on which only the
label of one fixed letter varies. -/
theorem sum_eq_sum_of_update (f f' : (α → J) → M) (a : α)
    (h : ∀ ℓ, ∑ j, f (Function.update ℓ a j) = ∑ j, f' (Function.update ℓ a j)) :
    ∑ ℓ, f ℓ = ∑ ℓ, f' ℓ := by
  rw [← (Equiv.funSplitAt a J).symm.sum_comp f, ← (Equiv.funSplitAt a J).symm.sum_comp f',
    Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  by_cases hJ : IsEmpty J
  · rw [Fintype.sum_empty, Fintype.sum_empty]
  · obtain ⟨j₀⟩ := not_isEmpty_iff.mp hJ
    have key : ∀ j, (Equiv.funSplitAt a J).symm (j, ρ) =
        Function.update ((Equiv.funSplitAt a J).symm (j₀, ρ)) a j := by
      intro j
      funext c
      rw [Equiv.funSplitAt_symm_apply]
      by_cases hc : c = a
      · subst hc
        rw [dif_pos rfl, Function.update_self]
      · rw [dif_neg hc, Function.update_of_ne hc, Equiv.funSplitAt_symm_apply, dif_neg hc]
    calc ∑ j, f ((Equiv.funSplitAt a J).symm (j, ρ))
        = ∑ j, f (Function.update ((Equiv.funSplitAt a J).symm (j₀, ρ)) a j) :=
          Finset.sum_congr rfl fun j _ => congrArg f (key j)
      _ = ∑ j, f' (Function.update ((Equiv.funSplitAt a J).symm (j₀, ρ)) a j) := h _
      _ = ∑ j, f' ((Equiv.funSplitAt a J).symm (j, ρ)) :=
          Finset.sum_congr rfl fun j _ => congrArg f' (key j).symm

theorem sum_eq_zero_of_update (f : (α → J) → M) (a : α)
    (h : ∀ ℓ, ∑ j, f (Function.update ℓ a j) = 0) : ∑ ℓ, f ℓ = 0 := by
  rw [sum_eq_sum_of_update f (fun _ => 0) a (fun ℓ => by rw [h ℓ]; simp)]
  simp

end Fiber

section Prod

variable {K L : Type*} [CommRing K] [AddCommGroup L] [Module K L] (g : LieSuperalgebraB K L)
  {β : Type*}

/-- The ordered product in the universal enveloping superalgebra of the images of the vectors of
a family, taken along a list of indices. -/
noncomputable def prodOf (v : β → L) (m : List β) : UniversalEnveloping g :=
  (m.map fun s => ι g (v s)).prod

@[simp]
theorem prodOf_nil (v : β → L) : prodOf g v [] = 1 :=
  rfl

theorem prodOf_cons (v : β → L) (s : β) (m : List β) :
    prodOf g v (s :: m) = ι g (v s) * prodOf g v m := by
  simp [prodOf]

theorem prodOf_append (v : β → L) (m m' : List β) :
    prodOf g v (m ++ m') = prodOf g v m * prodOf g v m' := by
  simp [prodOf]

theorem prodOf_congr {v v' : β → L} {m : List β} (h : ∀ s ∈ m, v s = v' s) :
    prodOf g v m = prodOf g v' m := by
  unfold prodOf
  congr 1
  exact List.map_congr_left fun s hs => by rw [h s hs]

theorem prodOf_update_of_not_mem [DecidableEq β] (v : β → L) (s : β) (Y : L) {m : List β}
    (hs : s ∉ m) : prodOf g (Function.update v s Y) m = prodOf g v m :=
  prodOf_congr g fun t ht => Function.update_of_ne (fun e => hs (by rw [← e]; exact ht)) _ _

/-- The product of homogeneous elements is homogeneous. -/
theorem prodOf_mem_part (v : β → L) (p : β → ZMod 2) (m : List β)
    (hv : ∀ s ∈ m, v s ∈ g.part (p s)) : prodOf g v m ∈ part g (m.map p).sum := by
  induction m with
  | nil => exact SetLike.GradedOne.one_mem
  | cons s m ih =>
    rw [prodOf_cons, List.map_cons, List.sum_cons]
    exact SetLike.GradedMul.mul_mem (ι_mem_part (hv s (by simp)))
      (ih fun t ht => hv t (by simp [ht]))

/-- **The Leibniz rule.** Moving the image of a homogeneous element `X` of degree `d` from the
left to the right of a product of images of homogeneous elements produces the Koszul sign and the
sum of the products in which one factor is bracketed with `X`. -/
theorem leibniz [DecidableEq β] (m : List β) (hm : m.Nodup) (v : β → L) (p : β → ZMod 2)
    (hv : ∀ s ∈ m, v s ∈ g.part (p s)) {d : ZMod 2} {X : L} (hX : X ∈ g.part d) :
    ι g X * prodOf g v m = sign K (d * (m.map p).sum) • (prodOf g v m * ι g X) +
      ∑ s ∈ m.toFinset, sign K (d * ((m.takeWhile fun t => decide (t ≠ s)).map p).sum) •
        prodOf g (Function.update v s (g.bracket X (v s))) m := by
  induction m with
  | nil => simp
  | cons y m ih =>
    have hy : y ∉ m := (List.nodup_cons.mp hm).1
    have hm' : m.Nodup := (List.nodup_cons.mp hm).2
    have ih' := ih hm' fun t ht => hv t (by simp [ht])
    have hrel := ι_mul_ι hX (hv y (by simp))
    rw [← sign_mul] at hrel
    rw [prodOf_cons, ← mul_assoc, hrel, add_mul, smul_mul_assoc, mul_assoc, ih', List.toFinset_cons,
      Finset.sum_insert (by simpa using hy)]
    have e1 : ((y :: m).takeWhile fun t => decide (t ≠ y)) = [] := by
      simp
    have e2 : prodOf g (Function.update v y (g.bracket X (v y))) (y :: m) =
        ι g (g.bracket X (v y)) * prodOf g v m := by
      rw [prodOf_cons, Function.update_self, prodOf_update_of_not_mem g v y _ hy]
    have e3 : ∑ s ∈ m.toFinset,
        sign K (d * (((y :: m).takeWhile fun t => decide (t ≠ s)).map p).sum) •
          prodOf g (Function.update v s (g.bracket X (v s))) (y :: m) =
        sign K (d * p y) • (ι g (v y) * ∑ s ∈ m.toFinset,
          sign K (d * ((m.takeWhile fun t => decide (t ≠ s)).map p).sum) •
            prodOf g (Function.update v s (g.bracket X (v s))) m) := by
      rw [Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hsy : y ≠ s := fun e => hy (e ▸ List.mem_toFinset.mp hs)
      have e4 : ((y :: m).takeWhile fun t => decide (t ≠ s)) =
          y :: m.takeWhile fun t => decide (t ≠ s) := by
        rw [List.takeWhile_cons_of_pos (by simpa using hsy)]
      rw [e4, List.map_cons, List.sum_cons, mul_add, sign_add, prodOf_cons,
        Function.update_of_ne hsy, mul_smul_comm, smul_smul]
    have e5 : sign K (d * (p y + (m.map p).sum)) =
        sign K (d * p y) * sign K (d * (m.map p).sum) := by
      rw [mul_add, sign_add]
    rw [e1, e2, e3, List.map_cons, List.sum_cons, e5]
    simp only [List.map_nil, List.sum_nil, mul_zero, sign_zero, one_smul, mul_add, smul_add,
      mul_smul_comm, smul_smul, mul_assoc]
    abel

end Prod

section Marked

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L] (g : LieSuperalgebraB K L)
  {α J : Type*}

/-- The letters of a marked word with the degrees of their labels. -/
def degs (par : J → ZMod 2) (ℓ : α → J) (m : List (α × Bool)) : List (α × ZMod 2) :=
  m.map fun s => (s.1, par (ℓ s.1))

/-- The vectors attached to the pairs (letter, flag) by a labelling: `x` of the label at the
first occurrence and `y` of the label at the last occurrence. -/
def vec (x y : J → L) (ℓ : α → J) (s : α × Bool) : L :=
  if s.2 then y (ℓ s.1) else x (ℓ s.1)

/-- The vectors attached by a labelling, except that the two occurrences of the letter `a` get
the vectors `Y` and `Y'`. -/
def vec2 [DecidableEq α] (x y : J → L) (ℓ : α → J) (a : α) (Y Y' : L) (s : α × Bool) : L :=
  if s.1 = a then (if s.2 then Y' else Y) else vec x y ℓ s

/-- The bilinear map `(Y, Y') ↦ P₁ Y P₂ Y' P₃` into the universal enveloping superalgebra. -/
noncomputable def chordForm (P₁ P₂ P₃ : UniversalEnveloping g) :
    L →ₗ[K] L →ₗ[K] UniversalEnveloping g :=
  LinearMap.mk₂ K (fun Y Y' => P₁ * (ι g Y * (P₂ * (ι g Y' * P₃))))
    (fun Y₁ Y₂ Y' => by simp only [map_add, add_mul, mul_add])
    (fun c Y Y' => by simp only [map_smul, smul_mul_assoc, mul_smul_comm])
    (fun Y Y₁ Y₂ => by simp only [map_add, add_mul, mul_add])
    (fun c Y Y' => by simp only [map_smul, smul_mul_assoc, mul_smul_comm])

theorem chordForm_apply (P₁ P₂ P₃ : UniversalEnveloping g) (Y Y' : L) :
    chordForm g P₁ P₂ P₃ Y Y' = P₁ * (ι g Y * (P₂ * (ι g Y' * P₃))) :=
  rfl

theorem degs_append (par : J → ZMod 2) (ℓ : α → J) (m m' : List (α × Bool)) :
    degs par ℓ (m ++ m') = degs par ℓ m ++ degs par ℓ m' := by
  simp [degs]

theorem degs_cons (par : J → ZMod 2) (ℓ : α → J) (s : α × Bool) (m : List (α × Bool)) :
    degs par ℓ (s :: m) = (s.1, par (ℓ s.1)) :: degs par ℓ m :=
  rfl

theorem map_fst_degs (par : J → ZMod 2) (ℓ : α → J) (m : List (α × Bool)) :
    (degs par ℓ m).map Prod.fst = m.map Prod.fst := by
  simp [degs]

theorem degSum_degs (par : J → ZMod 2) (ℓ : α → J) (m : List (α × Bool)) :
    degSum (degs par ℓ m) = (m.map fun s => par (ℓ s.1)).sum := by
  simp [degSum, degs, Function.comp_def]

variable [DecidableEq α]

theorem degs_update_of_not_mem (par : J → ZMod 2) (ℓ : α → J) (a : α) (j : J)
    {u : List (α × Bool)} (hu : a ∉ u.map Prod.fst) :
    degs par (Function.update ℓ a j) u = degs par ℓ u := by
  unfold degs
  refine List.map_congr_left fun s hs => ?_
  have hsa : s.1 ≠ a := fun e => hu (List.mem_map.mpr ⟨s, hs, e⟩)
  rw [Function.update_of_ne hsa]

theorem map_update_of_not_mem (par : J → ZMod 2) (ℓ : α → J) (a : α) (j : J)
    {u : List (α × Bool)} (hu : a ∉ u.map Prod.fst) :
    (u.map fun s => par (Function.update ℓ a j s.1)) = u.map fun s => par (ℓ s.1) := by
  refine List.map_congr_left fun s hs => ?_
  have hsa : s.1 ≠ a := fun e => hu (List.mem_map.mpr ⟨s, hs, e⟩)
  rw [Function.update_of_ne hsa]

omit [AddCommGroup L] in
theorem vec_update (x y : J → L) (ℓ : α → J) (a : α) (j : J) :
    vec x y (Function.update ℓ a j) = vec2 x y ℓ a (x j) (y j) := by
  funext s
  unfold vec2 vec
  by_cases hs : s.1 = a
  · rw [if_pos hs, hs, Function.update_self]
  · rw [if_neg hs, Function.update_of_ne hs]

omit [AddCommGroup L] in
theorem update_vec2_false (x y : J → L) (ℓ : α → J) (a : α) (Y₀ Y Y' : L) :
    Function.update (vec2 x y ℓ a Y₀ Y') (a, false) Y = vec2 x y ℓ a Y Y' := by
  funext s
  by_cases hs : s = (a, false)
  · subst hs
    simp [vec2]
  · rw [Function.update_of_ne hs]
    unfold vec2
    by_cases hsa : s.1 = a
    · have h2 : s.2 = true := by
        obtain ⟨s1, s2⟩ := s
        cases s2
        · exact absurd (by simpa using hsa) hs
        · rfl
      simp [hsa, h2]
    · simp [hsa]

omit [AddCommGroup L] in
theorem update_vec2_true (x y : J → L) (ℓ : α → J) (a : α) (Y Y₀ Y' : L) :
    Function.update (vec2 x y ℓ a Y Y₀) (a, true) Y' = vec2 x y ℓ a Y Y' := by
  funext s
  by_cases hs : s = (a, true)
  · subst hs
    simp [vec2]
  · rw [Function.update_of_ne hs]
    unfold vec2
    by_cases hsa : s.1 = a
    · have h2 : s.2 = false := by
        obtain ⟨s1, s2⟩ := s
        cases s2
        · rfl
        · exact absurd (by simpa using hsa) hs
      simp [hsa, h2]
    · simp [hsa]

theorem prodOf_vec2_of_not_mem (x y : J → L) (ℓ : α → J) (a : α) (Y Y' : L)
    {u : List (α × Bool)} (hu : a ∉ u.map Prod.fst) :
    prodOf g (vec2 x y ℓ a Y Y') u = prodOf g (vec x y ℓ) u := by
  refine prodOf_congr g fun s hs => ?_
  have hsa : s.1 ≠ a := fun e => hu (List.mem_map.mpr ⟨s, hs, e⟩)
  simp [vec2, hsa]

/-- The product along a marked word, as a bilinear function of the two vectors of one letter. -/
theorem prodOf_vec2 (x y : J → L) (ℓ : α → J) (a : α) (Y Y' : L) {u v z : List (α × Bool)}
    (hu : a ∉ u.map Prod.fst) (hv : a ∉ v.map Prod.fst) (hz : a ∉ z.map Prod.fst) :
    prodOf g (vec2 x y ℓ a Y Y') (u ++ (a, false) :: (v ++ (a, true) :: z)) =
      chordForm g (prodOf g (vec x y ℓ) u) (prodOf g (vec x y ℓ) v) (prodOf g (vec x y ℓ) z)
        Y Y' := by
  rw [chordForm_apply, prodOf_append, prodOf_cons, prodOf_append, prodOf_cons,
    prodOf_vec2_of_not_mem g x y ℓ a Y Y' hu, prodOf_vec2_of_not_mem g x y ℓ a Y Y' hv,
    prodOf_vec2_of_not_mem g x y ℓ a Y Y' hz]
  simp [vec2]

variable [LinearOrder α]

/-- The Koszul exponent of a marked word, as a function of the label of one letter. -/
theorem koszul_degs_update (par : J → ZMod 2) (ℓ : α → J) (a : α) (j : J)
    {u v z : List (α × Bool)} (hu : a ∉ u.map Prod.fst) (hv : a ∉ v.map Prod.fst)
    (hz : a ∉ z.map Prod.fst) :
    koszul (degs par (Function.update ℓ a j) (u ++ (a, false) :: (v ++ (a, true) :: z))) =
      koszul (degs par ℓ u ++ (degs par ℓ v ++ degs par ℓ z)) +
        par j * degSum (degs par ℓ v) := by
  rw [degs_append, degs_cons, degs_append, degs_cons, degs_update_of_not_mem par ℓ a j hu,
    degs_update_of_not_mem par ℓ a j hv, degs_update_of_not_mem par ℓ a j hz]
  simp only [Function.update_self]
  exact koszul_remove _ _ _ a (par j) (by rw [map_fst_degs]; exact hv)

theorem takeWhile_ne_append {β : Type*} [DecidableEq β] (u t : List β) (s : β) (hs : s ∉ u) :
    (u ++ s :: t).takeWhile (fun x => decide (x ≠ s)) = u := by
  have h : ∀ x ∈ u, (fun x => decide (x ≠ s)) x = true := fun x hx =>
    decide_eq_true (fun e : x = s => hs (by rw [← e]; exact hx))
  rw [List.takeWhile_append_of_pos h]
  simp

omit [DecidableEq α] [LinearOrder α] in
theorem vec_mem (x y : J → L) (par : J → ZMod 2) (hx : ∀ j, x j ∈ g.part (par j))
    (hy : ∀ j, y j ∈ g.part (par j)) (ℓ : α → J) (s : α × Bool) :
    vec x y ℓ s ∈ g.part (par (ℓ s.1)) := by
  unfold vec
  split_ifs
  · exact hy _
  · exact hx _

variable [Fintype α] {I : Type*} [Fintype I] [DecidableEq I] {B : LinearMap.BilinForm K L}

/-- **The state sum of a marked word commutes with the Lie superalgebra.** -/
theorem markedSum_commute (h : g.IsMetrized B) (b : Basis I K L) {par : I → ZMod 2}
    (hb : ∀ i, b i ∈ g.part (par i)) {m : List (α × Bool)} (hm : IsMarked m) {d : ZMod 2}
    {X : L} (hX : X ∈ g.part d) :
    ι g X * ∑ ℓ : α → I, sign K (koszul (degs par ℓ m)) •
        prodOf g (vec b (B.dualBasis h.nondegenerate b) ℓ) m =
      (∑ ℓ : α → I, sign K (koszul (degs par ℓ m)) •
        prodOf g (vec b (B.dualBasis h.nondegenerate b) ℓ) m) * ι g X := by
  set bd := B.dualBasis h.nondegenerate b with hbd
  have hbdm : ∀ i, bd i ∈ g.part (par i) := dualBasis_mem_part h.nondegenerate b h.even hb
  have L1 : ∀ ℓ : α → I, ι g X * prodOf g (vec b bd ℓ) m = prodOf g (vec b bd ℓ) m * ι g X +
      ∑ s : α × Bool, sign K (d * ((m.takeWhile fun t => decide (t ≠ s)).map
        fun t => par (ℓ t.1)).sum) •
        prodOf g (Function.update (vec b bd ℓ) s (g.bracket X (vec b bd ℓ s))) m := by
    intro ℓ
    have := leibniz g m hm.nodup (vec b bd ℓ) (fun s => par (ℓ s.1))
      (fun s _ => vec_mem g b bd par hb hbdm ℓ s) hX
    rw [hm.sum_eq_zero (fun a => par (ℓ a)), mul_zero, sign_zero, one_smul, hm.toFinset] at this
    exact this
  have L2 : ∑ ℓ : α → I, ι g X * (sign K (koszul (degs par ℓ m)) • prodOf g (vec b bd ℓ) m) =
      ∑ ℓ : α → I, (sign K (koszul (degs par ℓ m)) • prodOf g (vec b bd ℓ) m) * ι g X +
      ∑ ℓ : α → I, ∑ s : α × Bool, sign K (koszul (degs par ℓ m)) •
        (sign K (d * ((m.takeWhile fun t => decide (t ≠ s)).map fun t => par (ℓ t.1)).sum) •
          prodOf g (Function.update (vec b bd ℓ) s (g.bracket X (vec b bd ℓ s))) m) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [mul_smul_comm, L1 ℓ, smul_add, smul_mul_assoc, Finset.smul_sum]
  rw [Finset.mul_sum, Finset.sum_mul, L2]
  suffices hzero : ∑ ℓ : α → I, ∑ s : α × Bool, sign K (koszul (degs par ℓ m)) •
      (sign K (d * ((m.takeWhile fun t => decide (t ≠ s)).map fun t => par (ℓ t.1)).sum) •
        prodOf g (Function.update (vec b bd ℓ) s (g.bracket X (vec b bd ℓ s))) m) = 0 by
    rw [hzero, add_zero]
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [Fintype.sum_bool, ← Finset.sum_add_distrib]
  refine sum_eq_zero_of_update _ a fun ℓ => ?_
  obtain ⟨u, v, z, rfl, hu, hv, hz⟩ := hm a
  set κ := koszul (degs par ℓ u ++ (degs par ℓ v ++ degs par ℓ z)) with hκ
  set Qu := (u.map fun t => par (ℓ t.1)).sum with hQu
  set Qv := (v.map fun t => par (ℓ t.1)).sum with hQv
  set F := chordForm g (prodOf g (vec b bd ℓ) u) (prodOf g (vec b bd ℓ) v)
    (prodOf g (vec b bd ℓ) z) with hF
  have hQv' : degSum (degs par ℓ v) = Qv := degSum_degs par ℓ v
  have T1 : ∀ j : I, sign K (koszul (degs par (Function.update ℓ a j)
        (u ++ (a, false) :: (v ++ (a, true) :: z)))) •
      (sign K (d * (((u ++ (a, false) :: (v ++ (a, true) :: z)).takeWhile
        fun t => decide (t ≠ (a, true))).map fun t => par (Function.update ℓ a j t.1)).sum) •
        prodOf g (Function.update (vec b bd (Function.update ℓ a j)) (a, true)
          (g.bracket X (vec b bd (Function.update ℓ a j) (a, true))))
          (u ++ (a, false) :: (v ++ (a, true) :: z))) =
      (sign K (κ + par j * Qv) * sign K (d * (Qu + (par j + Qv)))) •
        F (b j) (g.bracket X (bd j)) := by
    intro j
    have e1 : ((u ++ (a, false) :: (v ++ (a, true) :: z)).takeWhile
        fun t => decide (t ≠ (a, true))) = u ++ (a, false) :: v := by
      have e : u ++ (a, false) :: (v ++ (a, true) :: z) =
          (u ++ (a, false) :: v) ++ (a, true) :: z := by simp
      rw [e]
      refine takeWhile_ne_append _ _ _ ?_
      simp only [List.mem_append, List.mem_cons, Prod.mk.injEq, Bool.true_eq_false, and_false,
        false_or, not_or]
      exact ⟨not_mem_of_not_mem_map_fst hu, not_mem_of_not_mem_map_fst hv⟩
    have e2 : vec b bd (Function.update ℓ a j) (a, true) = bd j := by
      simp [vec]
    rw [koszul_degs_update par ℓ a j hu hv hz, hQv', e1, e2, vec_update, update_vec2_true,
      prodOf_vec2 g b bd ℓ a _ _ hu hv hz, smul_smul, List.map_append, List.map_cons,
      List.sum_append, List.sum_cons, map_update_of_not_mem par ℓ a j hu,
      map_update_of_not_mem par ℓ a j hv, Function.update_self]
  have T2 : ∀ j : I, sign K (koszul (degs par (Function.update ℓ a j)
        (u ++ (a, false) :: (v ++ (a, true) :: z)))) •
      (sign K (d * (((u ++ (a, false) :: (v ++ (a, true) :: z)).takeWhile
        fun t => decide (t ≠ (a, false))).map fun t => par (Function.update ℓ a j t.1)).sum) •
        prodOf g (Function.update (vec b bd (Function.update ℓ a j)) (a, false)
          (g.bracket X (vec b bd (Function.update ℓ a j) (a, false))))
          (u ++ (a, false) :: (v ++ (a, true) :: z))) =
      (sign K (κ + par j * Qv) * sign K (d * Qu)) • F (g.bracket X (b j)) (bd j) := by
    intro j
    have e1 : ((u ++ (a, false) :: (v ++ (a, true) :: z)).takeWhile
        fun t => decide (t ≠ (a, false))) = u :=
      takeWhile_ne_append _ _ _ (not_mem_of_not_mem_map_fst hu)
    have e2 : vec b bd (Function.update ℓ a j) (a, false) = b j := by
      simp [vec]
    rw [koszul_degs_update par ℓ a j hu hv hz, hQv', e1, e2, vec_update, update_vec2_false,
      prodOf_vec2 g b bd ℓ a _ _ hu hv hz, smul_smul, map_update_of_not_mem par ℓ a j hu]
  simp only [T1, T2]
  have key := casimir_invariant h b hb hX F
    (fun p => sign K (κ + p * Qv) * sign K (d * Qu))
    (fun p => sign K (κ + p * Qv) * sign K (d * (Qu + (p + Qv)))) (fun p => by
      rw [← sign_add, ← sign_add, ← sign_add]
      congr 1
      ring)
  rw [← key]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [add_comm]

end Marked

section BasisIndep

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L] (g : LieSuperalgebraB K L)
  {α : Type*} [LinearOrder α] [Fintype α]
  {I I' : Type*} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  {B : LinearMap.BilinForm K L}

omit [DecidableEq I] [DecidableEq I'] in
/-- The sum over the labellings by a sum type that take all their values in the left summand is
the sum over the labellings by the left summand. -/
theorem sum_isRight_iff_empty {M : Type*} [AddCommMonoid M] (t : (α → I ⊕ I') → M) :
    (∑ ℓ : α → I ⊕ I', if (∀ a, (ℓ a).isRight = true ↔ a ∈ (∅ : Finset α)) then t ℓ else 0) =
      ∑ ℓ₀ : α → I, t (Sum.inl ∘ ℓ₀) := by
  symm
  refine Fintype.sum_of_injective (fun ℓ₀ : α → I => (Sum.inl ∘ ℓ₀ : α → I ⊕ I'))
    (fun ℓ₁ ℓ₂ h => funext fun a => Sum.inl_injective (congrFun h a)) _ _ ?_ ?_
  · intro ℓ hℓ
    rw [if_neg]
    intro hP
    have hl : ∀ a, (ℓ a).isLeft = true := fun a => by
      have := hP a
      simpa using this
    exact hℓ ⟨fun a => (ℓ a).getLeft (hl a), funext fun a => by simp⟩
  · intro ℓ₀
    rw [if_pos]
    intro a
    simp

omit [DecidableEq I] [DecidableEq I'] in
/-- The sum over the labellings by a sum type that take all their values in the right summand is
the sum over the labellings by the right summand. -/
theorem sum_isRight_iff_univ {M : Type*} [AddCommMonoid M] (t : (α → I ⊕ I') → M) :
    (∑ ℓ : α → I ⊕ I', if (∀ a, (ℓ a).isRight = true ↔ a ∈ (Finset.univ : Finset α)) then t ℓ
      else 0) = ∑ ℓ₀ : α → I', t (Sum.inr ∘ ℓ₀) := by
  symm
  refine Fintype.sum_of_injective (fun ℓ₀ : α → I' => (Sum.inr ∘ ℓ₀ : α → I ⊕ I'))
    (fun ℓ₁ ℓ₂ h => funext fun a => Sum.inr_injective (congrFun h a)) _ _ ?_ ?_
  · intro ℓ hℓ
    rw [if_neg]
    intro hP
    have hr : ∀ a, (ℓ a).isRight = true := fun a => (hP a).mpr (Finset.mem_univ a)
    exact hℓ ⟨fun a => (ℓ a).getRight (hr a), funext fun a => by simp⟩
  · intro ℓ₀
    rw [if_pos]
    intro a
    simp

/-- **The state sum of a marked word does not depend on the homogeneous basis.** -/
theorem markedSum_basis_indep (h : g.IsMetrized B) (b : Basis I K L) {par : I → ZMod 2}
    (hb : ∀ i, b i ∈ g.part (par i)) (b' : Basis I' K L) {par' : I' → ZMod 2}
    (hb' : ∀ i, b' i ∈ g.part (par' i)) {m : List (α × Bool)} (hm : IsMarked m) :
    ∑ ℓ : α → I', sign K (koszul (degs par' ℓ m)) •
        prodOf g (vec b' (B.dualBasis h.nondegenerate b') ℓ) m =
      ∑ ℓ : α → I, sign K (koszul (degs par ℓ m)) •
        prodOf g (vec b (B.dualBasis h.nondegenerate b) ℓ) m := by
  set bd := B.dualBasis h.nondegenerate b with hbd
  set bd' := B.dualBasis h.nondegenerate b' with hbd'
  set x : I ⊕ I' → L := Sum.elim b b' with hx
  set y : I ⊕ I' → L := Sum.elim bd bd' with hy
  set q : I ⊕ I' → ZMod 2 := Sum.elim par par' with hq
  set t : (α → I ⊕ I') → UniversalEnveloping g := fun ℓ =>
    sign K (koszul (degs q ℓ m)) • prodOf g (vec x y ℓ) m with ht
  have hvec : ∀ (ℓ : α → I ⊕ I') (c : α) (j : I ⊕ I') (u v z : List (α × Bool)),
      m = u ++ (c, false) :: (v ++ (c, true) :: z) → c ∉ u.map Prod.fst → c ∉ v.map Prod.fst →
      c ∉ z.map Prod.fst →
      t (Function.update ℓ c j) =
        sign K (koszul (degs q ℓ u ++ (degs q ℓ v ++ degs q ℓ z)) + q j * degSum (degs q ℓ v)) •
          chordForm g (prodOf g (vec x y ℓ) u) (prodOf g (vec x y ℓ) v) (prodOf g (vec x y ℓ) z)
            (x j) (y j) := by
    intro ℓ c j u v z hm' hu hv hz
    simp only [ht]
    rw [hm', koszul_degs_update q ℓ c j hu hv hz, vec_update, prodOf_vec2 g x y ℓ c _ _ hu hv hz]
  have step : ∀ (A : Finset α) (c : α), c ∉ A →
      (∑ ℓ : α → I ⊕ I', if (∀ a, (ℓ a).isRight = true ↔ a ∈ insert c A) then t ℓ else 0) =
        ∑ ℓ : α → I ⊕ I', if (∀ a, (ℓ a).isRight = true ↔ a ∈ A) then t ℓ else 0 := by
    intro A c hcA
    refine sum_eq_sum_of_update _ _ c fun ℓ => ?_
    by_cases hc : ∀ a, a ≠ c → ((ℓ a).isRight = true ↔ a ∈ A)
    · have h1 : ∀ j : I ⊕ I', (∀ a, (Function.update ℓ c j a).isRight = true ↔ a ∈ insert c A) ↔
          j.isRight = true := by
        intro j
        constructor
        · intro hP
          have := hP c
          rw [Function.update_self] at this
          exact this.mpr (Finset.mem_insert_self c A)
        · intro hj a
          by_cases hac : a = c
          · subst hac
            rw [Function.update_self]
            simp [hj]
          · rw [Function.update_of_ne hac, hc a hac]
            simp [hac]
      have h2 : ∀ j : I ⊕ I', (∀ a, (Function.update ℓ c j a).isRight = true ↔ a ∈ A) ↔
          j.isRight = false := by
        intro j
        constructor
        · intro hP
          have := hP c
          rw [Function.update_self] at this
          cases hj : j.isRight
          · rfl
          · exact absurd (this.mp hj) hcA
        · intro hj a
          by_cases hac : a = c
          · subst hac
            rw [Function.update_self]
            simp [hj, hcA]
          · rw [Function.update_of_ne hac, hc a hac]
      simp only [h1, h2]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [Sum.isRight_inl, Sum.isRight_inr, if_true, Bool.false_eq_true,
        Bool.true_eq_false, if_false, Finset.sum_const_zero, zero_add, add_zero]
      obtain ⟨u, v, z, hm', hu, hv, hz⟩ := hm c
      simp only [hvec ℓ c _ u v z hm' hu hv hz]
      exact casimir_basis_indep h b hb b' hb'
        (chordForm g (prodOf g (vec x y ℓ) u) (prodOf g (vec x y ℓ) v) (prodOf g (vec x y ℓ) z))
        (fun p => sign K (koszul (degs q ℓ u ++ (degs q ℓ v ++ degs q ℓ z)) +
          p * degSum (degs q ℓ v)))
    · have h1 : ∀ j : I ⊕ I', ¬ (∀ a, (Function.update ℓ c j a).isRight = true ↔
          a ∈ insert c A) := by
        intro j hP
        refine hc fun a hac => ?_
        have := hP a
        rw [Function.update_of_ne hac] at this
        rw [this]
        simp [hac]
      have h2 : ∀ j : I ⊕ I', ¬ (∀ a, (Function.update ℓ c j a).isRight = true ↔ a ∈ A) := by
        intro j hP
        refine hc fun a hac => ?_
        have := hP a
        rw [Function.update_of_ne hac] at this
        exact this
      simp only [h1, h2, if_false]
  have all : ∀ A : Finset α,
      (∑ ℓ : α → I ⊕ I', if (∀ a, (ℓ a).isRight = true ↔ a ∈ A) then t ℓ else 0) =
        ∑ ℓ : α → I ⊕ I', if (∀ a, (ℓ a).isRight = true ↔ a ∈ (∅ : Finset α)) then t ℓ else 0 := by
    intro A
    induction A using Finset.induction_on with
    | empty => rfl
    | insert c A hcA ih => rw [step A c hcA, ih]
  have e1 := sum_isRight_iff_univ t
  have e2 := sum_isRight_iff_empty t
  rw [all Finset.univ, e2] at e1
  rw [show (∑ ℓ : α → I', sign K (koszul (degs par' ℓ m)) • prodOf g (vec b' bd' ℓ) m) =
      ∑ ℓ₀ : α → I', t (Sum.inr ∘ ℓ₀) from rfl,
    show (∑ ℓ : α → I, sign K (koszul (degs par ℓ m)) • prodOf g (vec b bd ℓ) m) =
      ∑ ℓ₀ : α → I, t (Sum.inl ∘ ℓ₀) from rfl]
  exact e1.symm

end BasisIndep

section Rotate

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L] (g : LieSuperalgebraB K L)
  {α : Type*} [LinearOrder α] [Fintype α]
  {I : Type*} [Fintype I] [DecidableEq I] {B : LinearMap.BilinForm K L}

omit [Fintype α] in
/-- **Cancellation at the two ends of a chord.** In the Leibniz rule for the product along a
marked word, the two terms in which `X` is bracketed with the vectors at the two occurrences of
the letter `c` cancel after summation over the label of `c`. The Koszul sign may be that of a
longer word `w₀ ++ m` in whose beginning `w₀` the letter `c` does not occur. -/
theorem sum_update_bracket (h : g.IsMetrized B) (b : Basis I K L) {par : I → ZMod 2}
    (hb : ∀ i, b i ∈ g.part (par i)) (c : α) (w₀ u v z : List (α × Bool))
    (hw₀ : c ∉ w₀.map Prod.fst) (hu : c ∉ u.map Prod.fst) (hv : c ∉ v.map Prod.fst)
    (hz : c ∉ z.map Prod.fst) {d : ZMod 2} {X : L} (hX : X ∈ g.part d) (ℓ : α → I) :
    ∑ j : I,
      (sign K (koszul (degs par (Function.update ℓ c j)
          (w₀ ++ (u ++ (c, false) :: (v ++ (c, true) :: z))))) •
        (sign K (d * (((u ++ (c, false) :: (v ++ (c, true) :: z)).takeWhile
          fun t => decide (t ≠ (c, true))).map fun t => par (Function.update ℓ c j t.1)).sum) •
          prodOf g (Function.update (vec b (B.dualBasis h.nondegenerate b) (Function.update ℓ c j))
            (c, true) (g.bracket X (vec b (B.dualBasis h.nondegenerate b)
              (Function.update ℓ c j) (c, true))))
            (u ++ (c, false) :: (v ++ (c, true) :: z))) +
      sign K (koszul (degs par (Function.update ℓ c j)
          (w₀ ++ (u ++ (c, false) :: (v ++ (c, true) :: z))))) •
        (sign K (d * (((u ++ (c, false) :: (v ++ (c, true) :: z)).takeWhile
          fun t => decide (t ≠ (c, false))).map fun t => par (Function.update ℓ c j t.1)).sum) •
          prodOf g (Function.update (vec b (B.dualBasis h.nondegenerate b) (Function.update ℓ c j))
            (c, false) (g.bracket X (vec b (B.dualBasis h.nondegenerate b)
              (Function.update ℓ c j) (c, false))))
            (u ++ (c, false) :: (v ++ (c, true) :: z)))) = 0 := by
  set bd := B.dualBasis h.nondegenerate b with hbd
  have hwu : c ∉ (w₀ ++ u).map Prod.fst := by
    rw [List.map_append, List.mem_append]
    exact fun e => e.elim hw₀ hu
  set κ := koszul (degs par ℓ (w₀ ++ u) ++ (degs par ℓ v ++ degs par ℓ z)) with hκ
  set Qu := (u.map fun t => par (ℓ t.1)).sum with hQu
  set Qv := (v.map fun t => par (ℓ t.1)).sum with hQv
  set F := chordForm g (prodOf g (vec b bd ℓ) u) (prodOf g (vec b bd ℓ) v)
    (prodOf g (vec b bd ℓ) z) with hF
  have hQv' : degSum (degs par ℓ v) = Qv := degSum_degs par ℓ v
  have hk : ∀ j : I, koszul (degs par (Function.update ℓ c j)
      (w₀ ++ (u ++ (c, false) :: (v ++ (c, true) :: z)))) = κ + par j * Qv := by
    intro j
    rw [← List.append_assoc, koszul_degs_update par ℓ c j hwu hv hz, hQv']
  have T1 : ∀ j : I, sign K (koszul (degs par (Function.update ℓ c j)
        (w₀ ++ (u ++ (c, false) :: (v ++ (c, true) :: z))))) •
      (sign K (d * (((u ++ (c, false) :: (v ++ (c, true) :: z)).takeWhile
        fun t => decide (t ≠ (c, true))).map fun t => par (Function.update ℓ c j t.1)).sum) •
        prodOf g (Function.update (vec b bd (Function.update ℓ c j)) (c, true)
          (g.bracket X (vec b bd (Function.update ℓ c j) (c, true))))
          (u ++ (c, false) :: (v ++ (c, true) :: z))) =
      (sign K (κ + par j * Qv) * sign K (d * (Qu + (par j + Qv)))) •
        F (b j) (g.bracket X (bd j)) := by
    intro j
    have e1 : ((u ++ (c, false) :: (v ++ (c, true) :: z)).takeWhile
        fun t => decide (t ≠ (c, true))) = u ++ (c, false) :: v := by
      have e : u ++ (c, false) :: (v ++ (c, true) :: z) =
          (u ++ (c, false) :: v) ++ (c, true) :: z := by simp
      rw [e]
      refine takeWhile_ne_append _ _ _ ?_
      simp only [List.mem_append, List.mem_cons, Prod.mk.injEq, Bool.true_eq_false, and_false,
        false_or, not_or]
      exact ⟨not_mem_of_not_mem_map_fst hu, not_mem_of_not_mem_map_fst hv⟩
    have e2 : vec b bd (Function.update ℓ c j) (c, true) = bd j := by
      simp [vec]
    rw [hk j, e1, e2, vec_update, update_vec2_true,
      prodOf_vec2 g b bd ℓ c _ _ hu hv hz, smul_smul, List.map_append, List.map_cons,
      List.sum_append, List.sum_cons, map_update_of_not_mem par ℓ c j hu,
      map_update_of_not_mem par ℓ c j hv, Function.update_self]
  have T2 : ∀ j : I, sign K (koszul (degs par (Function.update ℓ c j)
        (w₀ ++ (u ++ (c, false) :: (v ++ (c, true) :: z))))) •
      (sign K (d * (((u ++ (c, false) :: (v ++ (c, true) :: z)).takeWhile
        fun t => decide (t ≠ (c, false))).map fun t => par (Function.update ℓ c j t.1)).sum) •
        prodOf g (Function.update (vec b bd (Function.update ℓ c j)) (c, false)
          (g.bracket X (vec b bd (Function.update ℓ c j) (c, false))))
          (u ++ (c, false) :: (v ++ (c, true) :: z))) =
      (sign K (κ + par j * Qv) * sign K (d * Qu)) • F (g.bracket X (b j)) (bd j) := by
    intro j
    have e1 : ((u ++ (c, false) :: (v ++ (c, true) :: z)).takeWhile
        fun t => decide (t ≠ (c, false))) = u :=
      takeWhile_ne_append _ _ _ (not_mem_of_not_mem_map_fst hu)
    have e2 : vec b bd (Function.update ℓ c j) (c, false) = b j := by
      simp [vec]
    rw [hk j, e1, e2, vec_update, update_vec2_false,
      prodOf_vec2 g b bd ℓ c _ _ hu hv hz, smul_smul, map_update_of_not_mem par ℓ c j hu]
  simp only [T1, T2]
  have key := casimir_invariant h b hb hX F
    (fun p => sign K (κ + p * Qv) * sign K (d * Qu))
    (fun p => sign K (κ + p * Qv) * sign K (d * (Qu + (p + Qv)))) (fun p => by
      rw [← sign_add, ← sign_add, ← sign_add]
      congr 1
      ring)
  rw [← key]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [add_comm]

omit [LinearOrder α] [Fintype α] in
/-- The vectors of a marked word that misses the pair `(a, false)`, seen from the pairs. -/
theorem toFinset_eq_erase_of_isMarked [DecidableEq α] [Fintype α] (a : α) (m' : List (α × Bool))
    (hm : IsMarked ((a, false) :: m')) :
    m'.toFinset = Finset.univ.filter fun s => s ≠ (a, false) := by
  have hnd := hm.nodup
  ext s
  simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hs e
    exact (List.nodup_cons.mp hnd).1 (e ▸ hs)
  · intro hs
    exact (List.mem_cons.mp (hm.mem s)).resolve_left hs

/-- **Moving the base point.** The state sum of a marked word that begins with the first
occurrence of the letter `a` does not change when this occurrence is moved to the end of the
word, where it becomes the last occurrence of `a`, if `2` is invertible. -/
theorem markedSum_rotate (h2 : (2 : K) ≠ 0) (h : g.IsMetrized B) (b : Basis I K L)
    {par : I → ZMod 2} (hb : ∀ i, b i ∈ g.part (par i)) (a : α) (v z : List (α × Bool))
    (hv : a ∉ v.map Prod.fst) (hz : a ∉ z.map Prod.fst)
    (hm : IsMarked ((a, false) :: (v ++ (a, true) :: z))) :
    ∑ ℓ : α → I, sign K (koszul (degs par ℓ (v ++ (a, false) :: (z ++ [(a, true)])))) •
        prodOf g (vec b (B.dualBasis h.nondegenerate b) ℓ)
          (v ++ (a, false) :: (z ++ [(a, true)])) =
      ∑ ℓ : α → I, sign K (koszul (degs par ℓ ((a, false) :: (v ++ (a, true) :: z)))) •
        prodOf g (vec b (B.dualBasis h.nondegenerate b) ℓ)
          ((a, false) :: (v ++ (a, true) :: z)) := by
  set bd := B.dualBasis h.nondegenerate b with hbd
  have hbdm : ∀ i, bd i ∈ g.part (par i) := dualBasis_mem_part h.nondegenerate b h.even hb
  have hnil : a ∉ ([] : List (α × Bool)).map Prod.fst := by simp
  have hnd : (v ++ (a, true) :: z).Nodup := (List.nodup_cons.mp hm.nodup).2
  have h2' : (2 : ZMod 2) = 0 := rfl
  have hsq : ∀ p : ZMod 2, p * p = p := by decide
  -- the stretches before and after the second occurrence of `a` have the same degree
  have hdeg : ∀ ℓ : α → I, (z.map fun t => par (ℓ t.1)).sum = (v.map fun t => par (ℓ t.1)).sum := by
    intro ℓ
    have := hm.sum_eq_zero fun c => par (ℓ c)
    simp only [List.map_cons, List.map_append, List.sum_cons, List.sum_append] at this
    linear_combination this - (par (ℓ a) + (v.map fun t => par (ℓ t.1)).sum) * h2'
  -- the Leibniz rule for the first factor
  have L1 : ∀ ℓ : α → I, prodOf g (vec b bd ℓ) ((a, false) :: (v ++ (a, true) :: z)) =
      sign K (par (ℓ a)) • (prodOf g (vec b bd ℓ) (v ++ (a, true) :: z) * ι g (b (ℓ a))) +
      ∑ s ∈ (v ++ (a, true) :: z).toFinset,
        sign K (par (ℓ a) * (((v ++ (a, true) :: z).takeWhile fun t => decide (t ≠ s)).map
          fun t => par (ℓ t.1)).sum) •
          prodOf g (Function.update (vec b bd ℓ) s (g.bracket (b (ℓ a)) (vec b bd ℓ s)))
            (v ++ (a, true) :: z) := by
    intro ℓ
    have key := leibniz g (v ++ (a, true) :: z) hnd (vec b bd ℓ) (fun s => par (ℓ s.1))
      (fun s _ => vec_mem g b bd par hb hbdm ℓ s) (hb (ℓ a))
    have e : vec b bd ℓ (a, false) = b (ℓ a) := by simp [vec]
    have etot : ((v ++ (a, true) :: z).map fun s => par (ℓ s.1)).sum = par (ℓ a) := by
      simp only [List.map_cons, List.map_append, List.sum_cons, List.sum_append]
      rw [hdeg ℓ]
      linear_combination (v.map fun t => par (ℓ t.1)).sum * h2'
    rw [prodOf_cons, e, key, etot, hsq]
  -- the first occurrence of `a`, moved to the end, meets the second occurrence
  have C1 : ∑ ℓ : α → I, sign K (koszul (degs par ℓ (v ++ (a, false) :: (z ++ [(a, true)])))) •
        prodOf g (vec b bd ℓ) (v ++ (a, false) :: (z ++ [(a, true)])) =
      ∑ ℓ : α → I, (sign K (koszul (degs par ℓ ((a, false) :: (v ++ (a, true) :: z)))) *
        sign K (par (ℓ a))) • (prodOf g (vec b bd ℓ) (v ++ (a, true) :: z) * ι g (b (ℓ a))) := by
    refine sum_eq_sum_of_update _ _ a fun ℓ => ?_
    set κ := koszul (degs par ℓ v ++ degs par ℓ z) with hκ
    set Q := (v.map fun t => par (ℓ t.1)).sum with hQ
    set F := chordForm g (prodOf g (vec b bd ℓ) v) (prodOf g (vec b bd ℓ) z) 1 with hF
    have T1 : ∀ j : I, sign K (koszul (degs par (Function.update ℓ a j)
          (v ++ (a, false) :: (z ++ [(a, true)])))) •
        prodOf g (vec b bd (Function.update ℓ a j)) (v ++ (a, false) :: (z ++ [(a, true)])) =
        sign K (κ + par j * Q) • F (b j) (bd j) := by
      intro j
      rw [koszul_degs_update par ℓ a j hv hz hnil, vec_update,
        prodOf_vec2 g b bd ℓ a _ _ hv hz hnil, degSum_degs, hdeg ℓ]
      simp only [degs, List.map_nil, List.append_nil, prodOf_nil]
      rfl
    have T2 : ∀ j : I, (sign K (koszul (degs par (Function.update ℓ a j)
          ((a, false) :: (v ++ (a, true) :: z)))) * sign K (par (Function.update ℓ a j a))) •
        (prodOf g (vec b bd (Function.update ℓ a j)) (v ++ (a, true) :: z) *
          ι g (b (Function.update ℓ a j a))) =
        (sign K (κ + par j * Q) * sign K (par j)) • F (bd j) (b j) := by
      intro j
      have e0 : koszul (degs par (Function.update ℓ a j) ((a, false) :: (v ++ (a, true) :: z))) =
          κ + par j * Q := by
        have := koszul_degs_update par ℓ a j hnil hv hz
        simp only [List.nil_append] at this
        rw [this, degSum_degs]
        rfl
      have e1 : prodOf g (vec b bd (Function.update ℓ a j)) (v ++ (a, true) :: z) =
          prodOf g (vec b bd ℓ) v * (ι g (bd j) * prodOf g (vec b bd ℓ) z) := by
        rw [vec_update, prodOf_append, prodOf_cons, prodOf_vec2_of_not_mem g b bd ℓ a _ _ hv,
          prodOf_vec2_of_not_mem g b bd ℓ a _ _ hz]
        simp [vec2]
      rw [e0, e1, Function.update_self, hF, chordForm_apply]
      simp [mul_assoc]
    simp only [T1, T2]
    exact casimir_symm h b hb F fun p => sign K (κ + p * Q)
  -- the bracket terms of the Leibniz rule cancel
  have C2 : ∑ ℓ : α → I, sign K (koszul (degs par ℓ ((a, false) :: (v ++ (a, true) :: z)))) •
      ∑ s ∈ (v ++ (a, true) :: z).toFinset,
        sign K (par (ℓ a) * (((v ++ (a, true) :: z).takeWhile fun t => decide (t ≠ s)).map
          fun t => par (ℓ t.1)).sum) •
          prodOf g (Function.update (vec b bd ℓ) s (g.bracket (b (ℓ a)) (vec b bd ℓ s)))
            (v ++ (a, true) :: z) = 0 := by
    rw [toFinset_eq_erase_of_isMarked a _ hm]
    simp only [Finset.sum_filter, Finset.smul_sum]
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [Fintype.sum_bool]
    by_cases hca : c = a
    · rw [hca]
      have h1 : (a, true) ≠ (a, false) := by simp
      have h1' : ¬ ((a, false) : α × Bool) ≠ (a, false) := fun e => e rfl
      simp only [if_pos h1, if_neg h1', smul_zero, Finset.sum_const_zero, add_zero]
      refine sum_eq_zero_of_update _ a fun ℓ => ?_
      set κ := koszul (degs par ℓ v ++ degs par ℓ z) with hκ
      set Q := (v.map fun t => par (ℓ t.1)).sum with hQ
      have T3 : ∀ j : I, sign K (koszul (degs par (Function.update ℓ a j)
            ((a, false) :: (v ++ (a, true) :: z)))) •
          (sign K (par (Function.update ℓ a j a) * (((v ++ (a, true) :: z).takeWhile
            fun t => decide (t ≠ (a, true))).map fun t => par (Function.update ℓ a j t.1)).sum) •
            prodOf g (Function.update (vec b bd (Function.update ℓ a j)) (a, true)
              (g.bracket (b (Function.update ℓ a j a)) (vec b bd (Function.update ℓ a j) (a, true))))
              (v ++ (a, true) :: z)) =
          sign K κ • (prodOf g (vec b bd ℓ) v *
            (ι g (g.bracket (b j) (bd j)) * prodOf g (vec b bd ℓ) z)) := by
        intro j
        have e0 : koszul (degs par (Function.update ℓ a j)
            ((a, false) :: (v ++ (a, true) :: z))) = κ + par j * Q := by
          have := koszul_degs_update par ℓ a j hnil hv hz
          simp only [List.nil_append] at this
          rw [this, degSum_degs]
          rfl
        have e1 : ((v ++ (a, true) :: z).takeWhile fun t => decide (t ≠ (a, true))) = v :=
          takeWhile_ne_append _ _ _ (not_mem_of_not_mem_map_fst hv)
        have e2 : vec b bd (Function.update ℓ a j) (a, true) = bd j := by
          simp [vec]
        have e3 : ∀ Y : L, prodOf g (Function.update (vec b bd (Function.update ℓ a j)) (a, true) Y)
            (v ++ (a, true) :: z) =
            prodOf g (vec b bd ℓ) v * (ι g Y * prodOf g (vec b bd ℓ) z) := by
          intro Y
          rw [vec_update, update_vec2_true, prodOf_append, prodOf_cons,
            prodOf_vec2_of_not_mem g b bd ℓ a _ _ hv, prodOf_vec2_of_not_mem g b bd ℓ a _ _ hz]
          simp [vec2]
        have e4 : sign K (κ + par j * Q) * sign K (par j * Q) = sign K κ := by
          rw [← sign_add]
          congr 1
          linear_combination (par j * Q) * h2'
        rw [e0, e1, e2, e3, Function.update_self, map_update_of_not_mem par ℓ a j hv, smul_smul,
          e4]
      simp only [T3]
      have hbr := casimir_bracket h2 h b hb fun _ => (1 : K)
      simp only [one_smul] at hbr
      rw [← Finset.smul_sum, ← Finset.mul_sum, ← Finset.sum_mul, ← map_sum, hbr, map_zero,
        zero_mul, mul_zero, smul_zero]
    · have h1 : (c, true) ≠ (a, false) := by simp
      have h3 : (c, false) ≠ (a, false) := by simp [hca]
      simp only [if_pos h1, if_pos h3]
      rw [← Finset.sum_add_distrib]
      refine sum_eq_zero_of_update _ c fun ℓ => ?_
      obtain ⟨u, v', z', hdec, hu, hv', hz'⟩ := hm c
      cases u with
      | nil =>
        simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at hdec
        exact absurd hdec.1.1.symm hca
      | cons s u' =>
        simp only [List.cons_append, List.cons.injEq] at hdec
        obtain ⟨hs, hdec⟩ := hdec
        have hu' : c ∉ u'.map Prod.fst := fun e => hu (by simp [e])
        have hw₀ : c ∉ ([(a, false)] : List (α × Bool)).map Prod.fst := by simp [hca]
        have key := sum_update_bracket g h b hb c [(a, false)] u' v' z' hw₀ hu' hv' hz'
          (hb (ℓ a)) ℓ
        rw [hdec]
        simp only [Function.update_of_ne (Ne.symm hca)]
        exact key
  rw [C1]
  symm
  calc ∑ ℓ : α → I, sign K (koszul (degs par ℓ ((a, false) :: (v ++ (a, true) :: z)))) •
        prodOf g (vec b bd ℓ) ((a, false) :: (v ++ (a, true) :: z))
      = ∑ ℓ : α → I, ((sign K (koszul (degs par ℓ ((a, false) :: (v ++ (a, true) :: z)))) *
          sign K (par (ℓ a))) • (prodOf g (vec b bd ℓ) (v ++ (a, true) :: z) * ι g (b (ℓ a))) +
        sign K (koszul (degs par ℓ ((a, false) :: (v ++ (a, true) :: z)))) •
          ∑ s ∈ (v ++ (a, true) :: z).toFinset,
            sign K (par (ℓ a) * (((v ++ (a, true) :: z).takeWhile fun t => decide (t ≠ s)).map
              fun t => par (ℓ t.1)).sum) •
              prodOf g (Function.update (vec b bd ℓ) s (g.bracket (b (ℓ a)) (vec b bd ℓ s)))
                (v ++ (a, true) :: z)) :=
        Finset.sum_congr rfl fun ℓ _ => by rw [L1 ℓ, smul_add, smul_smul]
    _ = _ := by rw [Finset.sum_add_distrib, C2, add_zero]

end Rotate

section Rename

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- In a word in which every letter occurs twice, the Koszul exponent does not depend on the
order of the alphabet: renaming the letters injectively does not change it. -/
theorem koszul_map_of_injective (e : α → β) (he : Function.Injective e) (q : α → ZMod 2) :
    ∀ (n : ℕ) (w : List α), w.length = n → (∀ a ∈ w, w.count a = 2) →
      koszul (w.map fun a => (e a, q a)) = koszul (w.map fun a => (a, q a)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hn hw
    cases w with
    | nil => rfl
    | cons a w' =>
      have h1 : a ∈ w' := by
        have := hw a (by simp)
        rw [List.count_cons_self] at this
        exact List.count_pos_iff.mp (by omega)
      obtain ⟨v, z, rfl, hv⟩ := List.eq_append_cons_of_mem h1
      have hz : a ∉ z := by
        have := hw a (by simp)
        rw [List.count_cons_self, List.count_append, List.count_cons_self,
          List.count_eq_zero_of_not_mem hv] at this
        exact List.count_eq_zero.mp (by omega)
      have hvz : ∀ c ∈ v ++ z, (v ++ z).count c = 2 := by
        intro c hc
        have hca : a ≠ c := by
          rintro rfl
          rcases List.mem_append.mp hc with h | h
          · exact hv h
          · exact hz h
        have := hw c (by simp only [List.mem_cons, List.mem_append] at hc ⊢; tauto)
        rw [List.count_cons_of_ne hca, List.count_append, List.count_cons_of_ne hca,
          ← List.count_append] at this
        exact this
      have key := ih (v ++ z).length (by simp at hn ⊢; omega) (v ++ z) rfl hvz
      have e1 := koszul_remove [] (v.map fun c => (e c, q c)) (z.map fun c => (e c, q c))
        (e a) (q a) (by
          simp only [List.map_map, List.mem_map, Function.comp]
          rintro ⟨c, hc, hce⟩
          exact hv (he hce ▸ hc))
      have e2 := koszul_remove [] (v.map fun c => (c, q c)) (z.map fun c => (c, q c)) a (q a) (by
          simp only [List.map_map, List.mem_map, Function.comp]
          rintro ⟨c, hc, hce⟩
          exact hv (hce ▸ hc))
      simp only [List.nil_append] at e1 e2
      simp only [List.map_cons, List.map_append] at key ⊢
      rw [e1, e2, key]
      congr 1
      simp [degSum, Function.comp_def]

end Rename

/-- The ordered product along a word with its letters renamed injectively. -/
theorem wordProd_map {α β A : Type*} [DecidableEq α] [DecidableEq β] [Monoid A] (e : α → β)
    (he : Function.Injective e) (x y : β → A) (w : List α) :
    wordProd x y (w.map e) = wordProd (fun a => x (e a)) (fun a => y (e a)) w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    show (if e a ∈ w.map e then x (e a) else y (e a)) * wordProd x y (w.map e) =
      (if a ∈ w then x (e a) else y (e a)) * _
    rw [ih]
    simp only [List.mem_map_of_injective he]

section RenameSum

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L] (g : LieSuperalgebraB K L)
  {α β J : Type*} [LinearOrder α] [Fintype α] [LinearOrder β] [Fintype β] [Fintype J]

/-- The signed state sum of a word in which every letter occurs twice does not change when the
alphabet is replaced by an equivalent one, whatever the orders of the two alphabets. -/
theorem wordSum_map_equiv (e : α ≃ β) (x y : J → L) (par : J → ZMod 2) (w : List α)
    (hw : ∀ a ∈ w, w.count a = 2) :
    ∑ ℓ : β → J, sign K (koszul ((w.map e).map fun b => (b, par (ℓ b)))) •
        wordProd (fun b => ι g (x (ℓ b))) (fun b => ι g (y (ℓ b))) (w.map e) =
      ∑ ℓ : α → J, sign K (koszul (w.map fun a => (a, par (ℓ a)))) •
        wordProd (fun a => ι g (x (ℓ a))) (fun a => ι g (y (ℓ a))) w := by
  rw [← (Equiv.arrowCongr e (Equiv.refl J)).sum_comp]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  have h1 : ∀ b, (Equiv.arrowCongr e (Equiv.refl J)) ℓ b = ℓ (e.symm b) := fun b => rfl
  rw [wordProd_map e e.injective]
  simp only [h1, Equiv.symm_apply_apply, List.map_map, Function.comp_def]
  rw [koszul_map_of_injective e e.injective (fun a => par (ℓ a)) _ w rfl hw]

end RenameSum

section StateSum

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L] (g : LieSuperalgebraB K L)
  {α J : Type*} [LinearOrder α] [Fintype α] [Fintype J]

/-- The signed state sum of a word is the sum over the labellings of the signed products along
the marked word. -/
theorem wordSum_eq (x y : J → L) (par : J → ZMod 2) (w : List α) :
    ∑ ℓ : α → J, sign K (koszul (w.map fun a => (a, par (ℓ a)))) •
        wordProd (fun a => ι g (x (ℓ a))) (fun a => ι g (y (ℓ a))) w =
      ∑ ℓ : α → J, sign K (koszul (degs par ℓ (mark w))) • prodOf g (vec x y ℓ) (mark w) := by
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  have e1 : (w.map fun a => (a, par (ℓ a))) = degs par ℓ (mark w) := by
    conv_lhs => rw [← map_fst_mark w, List.map_map]
    rfl
  have e2 : wordProd (fun a => ι g (x (ℓ a))) (fun a => ι g (y (ℓ a))) w =
      prodOf g (vec x y ℓ) (mark w) := by
    rw [wordProd_eq]
    unfold prodOf
    congr 1
    refine List.map_congr_left fun s _ => ?_
    unfold vec
    split_ifs <;> rfl
  rw [e1, e2]

/-- The signed state sum of a word in which every letter occurs twice is even. -/
theorem wordSum_mem_part_zero (x y : J → L) (par : J → ZMod 2)
    (hx : ∀ j, x j ∈ g.part (par j)) (hy : ∀ j, y j ∈ g.part (par j)) (w : List α)
    (hw : ∀ a : α, w.count a = 2) :
    ∑ ℓ : α → J, sign K (koszul (w.map fun a => (a, par (ℓ a)))) •
      wordProd (fun a => ι g (x (ℓ a))) (fun a => ι g (y (ℓ a))) w ∈ part g 0 := by
  rw [wordSum_eq]
  refine Submodule.sum_mem _ fun ℓ _ => Submodule.smul_mem _ _ ?_
  have h := prodOf_mem_part g (vec x y ℓ) (fun s => par (ℓ s.1)) (mark w)
    (fun s _ => vec_mem g x y par hx hy ℓ s)
  rw [(isMarked_mark w hw).sum_eq_zero fun a => par (ℓ a)] at h
  exact h

variable {I : Type*} [Fintype I] [DecidableEq I] {B : LinearMap.BilinForm K L}

/-- **The signed state sum is supercentral.** Taken over a homogeneous basis of a metrized Lie
superalgebra and its dual basis, the signed state sum of a word in which every letter occurs
twice lies in the supercentre of the universal enveloping superalgebra. -/
theorem wordSum_mem_superCenter (h : g.IsMetrized B) (b : Basis I K L) {par : I → ZMod 2}
    (hb : ∀ i, b i ∈ g.part (par i)) (w : List α) (hw : ∀ a : α, w.count a = 2) :
    ∑ ℓ : α → I, sign K (koszul (w.map fun a => (a, par (ℓ a)))) •
      wordProd (fun a => ι g (b (ℓ a)))
        (fun a => ι g (B.dualBasis h.nondegenerate b (ℓ a))) w ∈ superCenter (part g) := by
  refine mem_superCenter_of_mem_zero
    (wordSum_mem_part_zero g _ _ par hb (dualBasis_mem_part h.nondegenerate b h.even hb) w hw)
    (commute_of_commute_ι fun i X hX => ?_)
  rw [wordSum_eq]
  exact markedSum_commute g h b hb (isMarked_mark w hw) hX

end StateSum

section FourTerm

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L] (g : LieSuperalgebraB K L)
  {α : Type*} [LinearOrder α] [Fintype α]
  {I : Type*} [Fintype I] [DecidableEq I] {B : LinearMap.BilinForm K L}

omit [AddCommGroup L] [Module K L] in
/-- Exchanging two neighbouring factors that commute up to a sign and a correction term. -/
theorem smul_mul_swap_sub {A : Type*} [Ring A] [Algebra K A] (s σ : K) (hs : s * s = 1)
    (C x y t z : A) (hxy : x * y = s • (y * x) + z) :
    (σ * s) • (C * (x * (y * t))) - σ • (C * (y * (x * t))) = (σ * s) • (C * (z * t)) := by
  rw [← mul_assoc x y t, hxy, add_mul, smul_mul_assoc, mul_add, mul_smul_comm, smul_add, smul_smul,
    mul_assoc σ s s, hs, mul_one, mul_assoc y x t]
  abel

/-- **The four-term relation for marked words.** The letter `c` stands first, and its second
occurrence stands just before or just after the first occurrence of the letter `a`, or just
before or just after the second occurrence of `a`; the alternating sum of the four state sums
vanishes. -/
theorem markedSum_fourTerm (h : g.IsMetrized B) (b : Basis I K L) {par : I → ZMod 2}
    (hb : ∀ i, b i ∈ g.part (par i)) (a c : α) (hac : a ≠ c) (P Q R : List (α × Bool))
    (haP : a ∉ P.map Prod.fst) (haQ : a ∉ Q.map Prod.fst) (haR : a ∉ R.map Prod.fst)
    (hcP : c ∉ P.map Prod.fst) (hcQ : c ∉ Q.map Prod.fst) :
    (∑ ℓ : α → I, sign K (koszul (degs par ℓ
          ((c, false) :: (P ++ (c, true) :: (a, false) :: (Q ++ (a, true) :: R))))) •
        prodOf g (vec b (B.dualBasis h.nondegenerate b) ℓ)
          ((c, false) :: (P ++ (c, true) :: (a, false) :: (Q ++ (a, true) :: R)))) -
      (∑ ℓ : α → I, sign K (koszul (degs par ℓ
          ((c, false) :: (P ++ (a, false) :: (c, true) :: (Q ++ (a, true) :: R))))) •
        prodOf g (vec b (B.dualBasis h.nondegenerate b) ℓ)
          ((c, false) :: (P ++ (a, false) :: (c, true) :: (Q ++ (a, true) :: R)))) +
      (∑ ℓ : α → I, sign K (koszul (degs par ℓ
          ((c, false) :: (P ++ (a, false) :: (Q ++ (c, true) :: (a, true) :: R))))) •
        prodOf g (vec b (B.dualBasis h.nondegenerate b) ℓ)
          ((c, false) :: (P ++ (a, false) :: (Q ++ (c, true) :: (a, true) :: R)))) -
      (∑ ℓ : α → I, sign K (koszul (degs par ℓ
          ((c, false) :: (P ++ (a, false) :: (Q ++ (a, true) :: (c, true) :: R))))) •
        prodOf g (vec b (B.dualBasis h.nondegenerate b) ℓ)
          ((c, false) :: (P ++ (a, false) :: (Q ++ (a, true) :: (c, true) :: R)))) = 0 := by
  set bd := B.dualBasis h.nondegenerate b with hbd
  have hbdm : ∀ i, bd i ∈ g.part (par i) := dualBasis_mem_part h.nondegenerate b h.even hb
  have v1 : ∀ ℓ : α → I, vec b bd ℓ (c, false) = b (ℓ c) := fun ℓ => rfl
  have v2 : ∀ ℓ : α → I, vec b bd ℓ (c, true) = bd (ℓ c) := fun ℓ => rfl
  have v3 : ∀ ℓ : α → I, vec b bd ℓ (a, false) = b (ℓ a) := fun ℓ => rfl
  have v4 : ∀ ℓ : α → I, vec b bd ℓ (a, true) = bd (ℓ a) := fun ℓ => rfl
  -- the second occurrence of `c` jumps over the first occurrence of `a`
  have S12 : ∀ ℓ : α → I,
      sign K (koszul (degs par ℓ
          ((c, false) :: (P ++ (c, true) :: (a, false) :: (Q ++ (a, true) :: R))))) •
        prodOf g (vec b bd ℓ) ((c, false) :: (P ++ (c, true) :: (a, false) :: (Q ++ (a, true) :: R))) -
      sign K (koszul (degs par ℓ
          ((c, false) :: (P ++ (a, false) :: (c, true) :: (Q ++ (a, true) :: R))))) •
        prodOf g (vec b bd ℓ) ((c, false) :: (P ++ (a, false) :: (c, true) :: (Q ++ (a, true) :: R))) =
      sign K (koszul (degs par ℓ
          ((c, false) :: (P ++ (c, true) :: (a, false) :: (Q ++ (a, true) :: R))))) •
        (ι g (b (ℓ c)) * (prodOf g (vec b bd ℓ) P * (ι g (g.bracket (bd (ℓ c)) (b (ℓ a))) *
          (prodOf g (vec b bd ℓ) Q * (ι g (bd (ℓ a)) * prodOf g (vec b bd ℓ) R))))) := by
    intro ℓ
    have hk : koszul (degs par ℓ
          ((c, false) :: (P ++ (c, true) :: (a, false) :: (Q ++ (a, true) :: R)))) =
        koszul (degs par ℓ
          ((c, false) :: (P ++ (a, false) :: (c, true) :: (Q ++ (a, true) :: R)))) +
          par (ℓ c) * par (ℓ a) := by
      simp only [degs_cons, degs_append]
      exact koszul_swap ((c, par (ℓ c)) :: degs par ℓ P) _ (c, par (ℓ c)) (a, par (ℓ a))
        (Ne.symm hac)
    have hrel := ι_mul_ι (hbdm (ℓ c)) (hb (ℓ a))
    rw [← sign_mul] at hrel
    have key := smul_mul_swap_sub (sign K (par (ℓ c) * par (ℓ a)))
      (sign K (koszul (degs par ℓ
        ((c, false) :: (P ++ (a, false) :: (c, true) :: (Q ++ (a, true) :: R))))))
      (sign_mul_self K _) (ι g (b (ℓ c)) * prodOf g (vec b bd ℓ) P) _ _
      (prodOf g (vec b bd ℓ) Q * (ι g (bd (ℓ a)) * prodOf g (vec b bd ℓ) R)) _ hrel
    rw [hk, sign_add]
    simp only [prodOf_cons, prodOf_append, v1, v2, v3, v4]
    simp only [mul_assoc] at key ⊢
    exact key
  -- the second occurrence of `c` jumps over the second occurrence of `a`
  have S34 : ∀ ℓ : α → I,
      sign K (koszul (degs par ℓ
          ((c, false) :: (P ++ (a, false) :: (Q ++ (c, true) :: (a, true) :: R))))) •
        prodOf g (vec b bd ℓ) ((c, false) :: (P ++ (a, false) :: (Q ++ (c, true) :: (a, true) :: R))) -
      sign K (koszul (degs par ℓ
          ((c, false) :: (P ++ (a, false) :: (Q ++ (a, true) :: (c, true) :: R))))) •
        prodOf g (vec b bd ℓ) ((c, false) :: (P ++ (a, false) :: (Q ++ (a, true) :: (c, true) :: R))) =
      sign K (koszul (degs par ℓ
          ((c, false) :: (P ++ (a, false) :: (Q ++ (c, true) :: (a, true) :: R))))) •
        (ι g (b (ℓ c)) * (prodOf g (vec b bd ℓ) P * (ι g (b (ℓ a)) *
          (prodOf g (vec b bd ℓ) Q * (ι g (g.bracket (bd (ℓ c)) (bd (ℓ a))) *
            prodOf g (vec b bd ℓ) R))))) := by
    intro ℓ
    have hk : koszul (degs par ℓ
          ((c, false) :: (P ++ (a, false) :: (Q ++ (c, true) :: (a, true) :: R)))) =
        koszul (degs par ℓ
          ((c, false) :: (P ++ (a, false) :: (Q ++ (a, true) :: (c, true) :: R)))) +
          par (ℓ c) * par (ℓ a) := by
      simp only [degs_cons, degs_append]
      have e : ∀ X : List (α × ZMod 2), (c, par (ℓ c)) :: (degs par ℓ P ++ (a, par (ℓ a)) ::
          (degs par ℓ Q ++ X)) =
          ((c, par (ℓ c)) :: (degs par ℓ P ++ (a, par (ℓ a)) :: degs par ℓ Q)) ++ X := by
        intro X
        simp
      rw [e, e]
      exact koszul_swap _ _ (c, par (ℓ c)) (a, par (ℓ a)) (Ne.symm hac)
    have hrel := ι_mul_ι (hbdm (ℓ c)) (hbdm (ℓ a))
    rw [← sign_mul] at hrel
    have key := smul_mul_swap_sub (sign K (par (ℓ c) * par (ℓ a)))
      (sign K (koszul (degs par ℓ
        ((c, false) :: (P ++ (a, false) :: (Q ++ (a, true) :: (c, true) :: R))))))
      (sign_mul_self K _)
      (ι g (b (ℓ c)) * (prodOf g (vec b bd ℓ) P * (ι g (b (ℓ a)) * prodOf g (vec b bd ℓ) Q))) _ _
      (prodOf g (vec b bd ℓ) R) _ hrel
    rw [hk, sign_add]
    simp only [prodOf_cons, prodOf_append, v1, v2, v3, v4]
    simp only [mul_assoc] at key ⊢
    exact key
  -- the two bracket terms cancel after summation over the label of `a`
  have S2 : ∑ ℓ : α → I,
      (sign K (koszul (degs par ℓ
          ((c, false) :: (P ++ (c, true) :: (a, false) :: (Q ++ (a, true) :: R))))) •
        (ι g (b (ℓ c)) * (prodOf g (vec b bd ℓ) P * (ι g (g.bracket (bd (ℓ c)) (b (ℓ a))) *
          (prodOf g (vec b bd ℓ) Q * (ι g (bd (ℓ a)) * prodOf g (vec b bd ℓ) R))))) +
      sign K (koszul (degs par ℓ
          ((c, false) :: (P ++ (a, false) :: (Q ++ (c, true) :: (a, true) :: R))))) •
        (ι g (b (ℓ c)) * (prodOf g (vec b bd ℓ) P * (ι g (b (ℓ a)) *
          (prodOf g (vec b bd ℓ) Q * (ι g (g.bracket (bd (ℓ c)) (bd (ℓ a))) *
            prodOf g (vec b bd ℓ) R)))))) = 0 := by
    refine sum_eq_zero_of_update _ a fun ℓ => ?_
    have hnil : degs par ℓ ([] : List (α × Bool)) = [] := rfl
    have hcdP : c ∉ (degs par ℓ P).map Prod.fst := by rw [map_fst_degs]; exact hcP
    have hcdPQ : c ∉ (degs par ℓ P ++ degs par ℓ Q).map Prod.fst := by
      rw [List.map_append, map_fst_degs, map_fst_degs, List.mem_append]
      exact fun e => e.elim hcP hcQ
    have hu1 : a ∉ ((c, false) :: (P ++ [(c, true)])).map Prod.fst := by
      simp only [List.map_cons, List.map_append, List.map_nil, List.mem_cons, List.mem_append,
        List.not_mem_nil, or_false, not_or]
      exact ⟨hac, haP, hac⟩
    have hu3 : a ∉ ((c, false) :: P).map Prod.fst := by
      simp only [List.map_cons, List.mem_cons, not_or]
      exact ⟨hac, haP⟩
    have hv3 : a ∉ (Q ++ [(c, true)]).map Prod.fst := by
      simp only [List.map_cons, List.map_append, List.map_nil, List.mem_cons, List.mem_append,
        List.not_mem_nil, or_false, not_or]
      exact ⟨haQ, hac⟩
    have hk1 : ∀ j : I, koszul (degs par (Function.update ℓ a j)
        ((c, false) :: (P ++ (c, true) :: (a, false) :: (Q ++ (a, true) :: R)))) =
        koszul (degs par ℓ P ++ (degs par ℓ Q ++ degs par ℓ R)) +
          par (ℓ c) * degSum (degs par ℓ P) + par j * degSum (degs par ℓ Q) := by
      intro j
      have e : (c, false) :: (P ++ (c, true) :: (a, false) :: (Q ++ (a, true) :: R)) =
          ((c, false) :: (P ++ [(c, true)])) ++ (a, false) :: (Q ++ (a, true) :: R) := by simp
      have e' := koszul_remove [] (degs par ℓ P) (degs par ℓ Q ++ degs par ℓ R) c (par (ℓ c)) hcdP
      rw [e, koszul_degs_update par ℓ a j hu1 haQ haR]
      simp only [degs_cons, degs_append, hnil, List.nil_append, List.cons_append,
        List.append_assoc] at e' ⊢
      rw [e']
    have hk3 : ∀ j : I, koszul (degs par (Function.update ℓ a j)
        ((c, false) :: (P ++ (a, false) :: (Q ++ (c, true) :: (a, true) :: R)))) =
        koszul (degs par ℓ P ++ (degs par ℓ Q ++ degs par ℓ R)) +
          par (ℓ c) * (degSum (degs par ℓ P) + degSum (degs par ℓ Q)) +
          par j * (degSum (degs par ℓ Q) + par (ℓ c)) := by
      intro j
      have e : (c, false) :: (P ++ (a, false) :: (Q ++ (c, true) :: (a, true) :: R)) =
          ((c, false) :: P) ++ (a, false) :: ((Q ++ [(c, true)]) ++ (a, true) :: R) := by simp
      have e' := koszul_remove [] (degs par ℓ P ++ degs par ℓ Q) (degs par ℓ R) c (par (ℓ c))
        hcdPQ
      rw [e, koszul_degs_update par ℓ a j hu3 hv3 haR]
      simp only [degs_cons, degs_append, hnil, List.nil_append, List.cons_append,
        List.append_assoc, degSum_append, degSum_cons, degSum_nil,
        add_zero] at e' ⊢
      rw [e']
    have hc' : ∀ j : I, Function.update ℓ a j c = ℓ c := fun j =>
      Function.update_of_ne (Ne.symm hac) _ _
    have hP' : ∀ j : I, prodOf g (vec b bd (Function.update ℓ a j)) P =
        prodOf g (vec b bd ℓ) P := fun j => by
      rw [vec_update, prodOf_vec2_of_not_mem g b bd ℓ a _ _ haP]
    have hQ' : ∀ j : I, prodOf g (vec b bd (Function.update ℓ a j)) Q =
        prodOf g (vec b bd ℓ) Q := fun j => by
      rw [vec_update, prodOf_vec2_of_not_mem g b bd ℓ a _ _ haQ]
    have hR' : ∀ j : I, prodOf g (vec b bd (Function.update ℓ a j)) R =
        prodOf g (vec b bd ℓ) R := fun j => by
      rw [vec_update, prodOf_vec2_of_not_mem g b bd ℓ a _ _ haR]
    set κ := koszul (degs par ℓ P ++ (degs par ℓ Q ++ degs par ℓ R)) with hκ
    set F := chordForm g (ι g (b (ℓ c)) * prodOf g (vec b bd ℓ) P) (prodOf g (vec b bd ℓ) Q)
      (prodOf g (vec b bd ℓ) R) with hF
    have T1 : ∀ j : I, sign K (koszul (degs par (Function.update ℓ a j)
          ((c, false) :: (P ++ (c, true) :: (a, false) :: (Q ++ (a, true) :: R))))) •
        (ι g (b (Function.update ℓ a j c)) * (prodOf g (vec b bd (Function.update ℓ a j)) P *
          (ι g (g.bracket (bd (Function.update ℓ a j c)) (b (Function.update ℓ a j a))) *
          (prodOf g (vec b bd (Function.update ℓ a j)) Q * (ι g (bd (Function.update ℓ a j a)) *
            prodOf g (vec b bd (Function.update ℓ a j)) R))))) =
        sign K (κ + par (ℓ c) * degSum (degs par ℓ P) + par j * degSum (degs par ℓ Q)) •
          F (g.bracket (bd (ℓ c)) (b j)) (bd j) := by
      intro j
      rw [hk1 j, hc' j, Function.update_self, hP' j, hQ' j, hR' j, hF, chordForm_apply]
      simp only [mul_assoc]
    have T3 : ∀ j : I, sign K (koszul (degs par (Function.update ℓ a j)
          ((c, false) :: (P ++ (a, false) :: (Q ++ (c, true) :: (a, true) :: R))))) •
        (ι g (b (Function.update ℓ a j c)) * (prodOf g (vec b bd (Function.update ℓ a j)) P *
          (ι g (b (Function.update ℓ a j a)) * (prodOf g (vec b bd (Function.update ℓ a j)) Q *
          (ι g (g.bracket (bd (Function.update ℓ a j c)) (bd (Function.update ℓ a j a))) *
            prodOf g (vec b bd (Function.update ℓ a j)) R))))) =
        sign K (κ + par (ℓ c) * (degSum (degs par ℓ P) + degSum (degs par ℓ Q)) +
            par j * (degSum (degs par ℓ Q) + par (ℓ c))) •
          F (b j) (g.bracket (bd (ℓ c)) (bd j)) := by
      intro j
      rw [hk3 j, hc' j, Function.update_self, hP' j, hQ' j, hR' j, hF, chordForm_apply]
      simp only [mul_assoc]
    simp only [T1, T3]
    exact casimir_invariant h b hb (hbdm (ℓ c)) F
      (fun q => sign K (κ + par (ℓ c) * degSum (degs par ℓ P) + q * degSum (degs par ℓ Q)))
      (fun q => sign K (κ + par (ℓ c) * (degSum (degs par ℓ P) + degSum (degs par ℓ Q)) +
        q * (degSum (degs par ℓ Q) + par (ℓ c)))) fun q => by
        rw [← sign_add]
        congr 1
        ring
  rw [← S2]
  simp only [Finset.sum_add_distrib, ← S12, ← S34, Finset.sum_sub_distrib]
  abel

end FourTerm

section MarkAppend

variable {α : Type*} [DecidableEq α]

/-- The marks of the beginning of a word depend on the rest of the word only through the letters
that occur in it. -/
theorem exists_mark_append_congr (u t t' : List α) (h : ∀ c ∈ u, (c ∈ t ↔ c ∈ t')) :
    ∃ U, mark (u ++ t) = U ++ mark t ∧ mark (u ++ t') = U ++ mark t' ∧ U.map Prod.fst = u := by
  induction u with
  | nil => exact ⟨[], rfl, rfl, rfl⟩
  | cons c u ih =>
    obtain ⟨U, h1, h2, h3⟩ := ih fun c' hc' => h c' (List.mem_cons_of_mem _ hc')
    refine ⟨(c, decide (c ∉ u ++ t)) :: U, ?_, ?_, ?_⟩
    · rw [List.cons_append, mark_cons, h1]
      rfl
    · have e : decide (c ∉ u ++ t') = decide (c ∉ u ++ t) := by
        congr 1
        simp only [List.mem_append, h c List.mem_cons_self]
      rw [List.cons_append, mark_cons, h2, e]
      rfl
    · rw [List.map_cons, h3]

/-- The marked words of a word that begins with the letter `a`, which occurs twice, and of the
word in which this first letter is moved to the end. -/
theorem exists_mark_rotate (a : α) (w : List α) (hw : (a :: w).count a = 2) :
    ∃ v z, mark (a :: w) = (a, false) :: (v ++ (a, true) :: z) ∧
      mark (w ++ [a]) = v ++ (a, false) :: (z ++ [(a, true)]) ∧
      a ∉ v.map Prod.fst ∧ a ∉ z.map Prod.fst := by
  rw [List.count_cons_self] at hw
  have h1 : a ∈ w := List.count_pos_iff.mp (by omega)
  obtain ⟨p, s, rfl, hp⟩ := List.eq_append_cons_of_mem h1
  have hs : a ∉ s := by
    rw [List.count_append, List.count_cons_self, List.count_eq_zero_of_not_mem hp] at hw
    exact List.count_eq_zero.mp (by omega)
  obtain ⟨U₁, e1, e2, e3⟩ := exists_mark_append_congr p (a :: s) (a :: (s ++ [a]))
    fun c _ => by
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
      tauto
  obtain ⟨U₂, f1, f2, f3⟩ := exists_mark_append_congr s [] [a] fun c hc => by
    simp only [List.not_mem_nil, List.mem_singleton, false_iff]
    rintro rfl
    exact hs hc
  have f1' : mark s = U₂ := by
    rw [List.append_nil] at f1
    rw [f1]
    exact List.append_nil _
  have g1 : mark (a :: s) = (a, true) :: mark s := by
    rw [mark_cons]
    simp [hs]
  have g2 : mark (a :: (s ++ [a])) = (a, false) :: mark (s ++ [a]) := by
    rw [mark_cons]
    simp
  have g3 : mark [a] = [(a, true)] := by
    simp [mark]
  refine ⟨U₁, mark s, ?_, ?_, ?_, ?_⟩
  · rw [mark_cons, e1, g1]
    simp
  · rw [List.append_assoc, List.cons_append, e2, g2, f2, g3, f1']
  · rw [e3]
    exact hp
  · rw [map_fst_mark]
    exact hs

end MarkAppend

section StateSumMore

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L] (g : LieSuperalgebraB K L)
  {α : Type*} [LinearOrder α] [Fintype α]
  {I : Type*} [Fintype I] [DecidableEq I] {B : LinearMap.BilinForm K L}

/-- **The signed state sum does not depend on the homogeneous basis.** -/
theorem wordSum_basis_indep {I' : Type*} [Fintype I'] [DecidableEq I'] (h : g.IsMetrized B)
    (b : Basis I K L) {par : I → ZMod 2} (hb : ∀ i, b i ∈ g.part (par i)) (b' : Basis I' K L)
    {par' : I' → ZMod 2} (hb' : ∀ i, b' i ∈ g.part (par' i)) (w : List α)
    (hw : ∀ a : α, w.count a = 2) :
    ∑ ℓ : α → I', sign K (koszul (w.map fun a => (a, par' (ℓ a)))) •
        wordProd (fun a => ι g (b' (ℓ a)))
          (fun a => ι g (B.dualBasis h.nondegenerate b' (ℓ a))) w =
      ∑ ℓ : α → I, sign K (koszul (w.map fun a => (a, par (ℓ a)))) •
        wordProd (fun a => ι g (b (ℓ a)))
          (fun a => ι g (B.dualBasis h.nondegenerate b (ℓ a))) w := by
  rw [wordSum_eq, wordSum_eq]
  exact markedSum_basis_indep g h b hb b' hb' (isMarked_mark w hw)

/-- **The signed state sum does not depend on the base point.** Taken over a homogeneous basis of
a metrized Lie superalgebra and its dual basis, the signed state sum of a word in which every
letter occurs twice does not change when the word is rotated, if `2` is invertible. -/
theorem wordSum_rotate (h2 : (2 : K) ≠ 0) (h : g.IsMetrized B) (b : Basis I K L)
    {par : I → ZMod 2} (hb : ∀ i, b i ∈ g.part (par i)) (w : List α)
    (hw : ∀ a : α, w.count a = 2) (n : ℕ) :
    ∑ ℓ : α → I, sign K (koszul ((w.rotate n).map fun a => (a, par (ℓ a)))) •
        wordProd (fun a => ι g (b (ℓ a)))
          (fun a => ι g (B.dualBasis h.nondegenerate b (ℓ a))) (w.rotate n) =
      ∑ ℓ : α → I, sign K (koszul (w.map fun a => (a, par (ℓ a)))) •
        wordProd (fun a => ι g (b (ℓ a)))
          (fun a => ι g (B.dualBasis h.nondegenerate b (ℓ a))) w := by
  induction n with
  | zero => rw [List.rotate_zero]
  | succ n ih =>
    rw [← ih, ← List.rotate_rotate]
    have hw' : ∀ a : α, (w.rotate n).count a = 2 := fun a => by
      rw [(List.rotate_perm w n).count_eq, hw a]
    generalize w.rotate n = w' at hw'
    cases w' with
    | nil => rfl
    | cons a w' =>
      rw [List.rotate_cons_succ, List.rotate_zero, wordSum_eq, wordSum_eq]
      obtain ⟨v, z, e1, e2, hv, hz⟩ := exists_mark_rotate a w' (hw' a)
      have hm := isMarked_mark (a :: w') hw'
      rw [e1] at hm ⊢
      rw [e2]
      exact markedSum_rotate g h2 h b hb a v z hv hz hm

end StateSumMore

section MarkCtx

variable {α : Type*} [DecidableEq α]

/-- The marks of a word `u` that is followed by the word `t`: a letter of `u` gets the flag
`true` when it occurs neither later in `u` nor in `t`. -/
def markCtx (t : List α) : List α → List (α × Bool)
  | [] => []
  | c :: u => (c, decide (c ∉ u ++ t)) :: markCtx t u

theorem mark_append (u t : List α) : mark (u ++ t) = markCtx t u ++ mark t := by
  induction u with
  | nil => rfl
  | cons c u ih =>
    rw [List.cons_append, mark_cons, ih]
    rfl

/-- The marks of a word that is followed by another word depend on the second word only through
the letters that occur in it. -/
theorem markCtx_congr {u t t' : List α} (h : ∀ c ∈ u, (c ∈ t ↔ c ∈ t')) :
    markCtx t u = markCtx t' u := by
  induction u with
  | nil => rfl
  | cons c u ih =>
    have e : decide (c ∉ u ++ t) = decide (c ∉ u ++ t') := by
      congr 1
      simp only [List.mem_append, h c List.mem_cons_self]
    show (c, decide (c ∉ u ++ t)) :: markCtx t u = (c, decide (c ∉ u ++ t')) :: markCtx t' u
    rw [e, ih fun c' hc' => h c' (List.mem_cons_of_mem _ hc')]

theorem map_fst_markCtx (t u : List α) : (markCtx t u).map Prod.fst = u := by
  induction u with
  | nil => rfl
  | cons c u ih =>
    show c :: (markCtx t u).map Prod.fst = c :: u
    rw [ih]

end MarkCtx

section FourTermWord

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L] (g : LieSuperalgebraB K L)
  {α : Type*} [LinearOrder α] [Fintype α]
  {I : Type*} [Fintype I] [DecidableEq I] {B : LinearMap.BilinForm K L}

/-- **The four-term relation for the signed state sum.** The words are read from a base point
just before one end point of the chord `c`; the other end point of `c` stands just before or just
after the first end point of the chord `a`, or just before or just after the second end point of
`a`. The alternating sum of the four state sums, taken over a homogeneous basis of a metrized Lie
superalgebra and its dual basis, vanishes. -/
theorem wordSum_fourTerm (h : g.IsMetrized B) (b : Basis I K L) {par : I → ZMod 2}
    (hb : ∀ i, b i ∈ g.part (par i)) (a c : α) (hac : a ≠ c) (P Q R : List α)
    (haP : a ∉ P) (haQ : a ∉ Q) (haR : a ∉ R) (hcP : c ∉ P) (hcQ : c ∉ Q) (hcR : c ∉ R) :
    (∑ ℓ : α → I, sign K (koszul ((c :: (P ++ c :: a :: (Q ++ a :: R))).map
          fun x => (x, par (ℓ x)))) •
        wordProd (fun x => ι g (b (ℓ x))) (fun x => ι g (B.dualBasis h.nondegenerate b (ℓ x)))
          (c :: (P ++ c :: a :: (Q ++ a :: R)))) -
      (∑ ℓ : α → I, sign K (koszul ((c :: (P ++ a :: c :: (Q ++ a :: R))).map
          fun x => (x, par (ℓ x)))) •
        wordProd (fun x => ι g (b (ℓ x))) (fun x => ι g (B.dualBasis h.nondegenerate b (ℓ x)))
          (c :: (P ++ a :: c :: (Q ++ a :: R)))) +
      (∑ ℓ : α → I, sign K (koszul ((c :: (P ++ a :: (Q ++ c :: a :: R))).map
          fun x => (x, par (ℓ x)))) •
        wordProd (fun x => ι g (b (ℓ x))) (fun x => ι g (B.dualBasis h.nondegenerate b (ℓ x)))
          (c :: (P ++ a :: (Q ++ c :: a :: R)))) -
      (∑ ℓ : α → I, sign K (koszul ((c :: (P ++ a :: (Q ++ a :: c :: R))).map
          fun x => (x, par (ℓ x)))) •
        wordProd (fun x => ι g (b (ℓ x))) (fun x => ι g (B.dualBasis h.nondegenerate b (ℓ x)))
          (c :: (P ++ a :: (Q ++ a :: c :: R)))) = 0 := by
  have hca : c ≠ a := Ne.symm hac
  have m1 : mark (c :: (P ++ c :: a :: (Q ++ a :: R))) =
      (c, false) :: (markCtx (c :: a :: (Q ++ a :: R)) P ++ (c, true) :: (a, false) ::
        (markCtx (a :: R) Q ++ (a, true) :: mark R)) := by
    rw [mark_cons, mark_append, mark_cons, mark_cons, mark_append, mark_cons]
    simp [hca, hcQ, hcR, haR]
  have m2 : mark (c :: (P ++ a :: c :: (Q ++ a :: R))) =
      (c, false) :: (markCtx (c :: a :: (Q ++ a :: R)) P ++ (a, false) :: (c, true) ::
        (markCtx (a :: R) Q ++ (a, true) :: mark R)) := by
    rw [mark_cons, mark_append, mark_cons, mark_cons, mark_append, mark_cons,
      markCtx_congr (t := a :: c :: (Q ++ a :: R)) (t' := c :: a :: (Q ++ a :: R)) fun x _ => by
        simp only [List.mem_cons]
        tauto]
    simp [hca, hcQ, hcR, haR]
  have m3 : mark (c :: (P ++ a :: (Q ++ c :: a :: R))) =
      (c, false) :: (markCtx (c :: a :: (Q ++ a :: R)) P ++ (a, false) ::
        (markCtx (a :: R) Q ++ (c, true) :: (a, true) :: mark R)) := by
    rw [mark_cons, mark_append, mark_cons, mark_append, mark_cons, mark_cons,
      markCtx_congr (t := a :: (Q ++ c :: a :: R)) (t' := c :: a :: (Q ++ a :: R)) fun x _ => by
        simp only [List.mem_cons, List.mem_append]
        tauto,
      markCtx_congr (t := c :: a :: R) (t' := a :: R) fun x hx => by
        simp only [List.mem_cons]
        constructor
        · rintro (rfl | h)
          · exact absurd hx hcQ
          · exact h
        · exact Or.inr]
    simp [hca, hcR, haR]
  have m4 : mark (c :: (P ++ a :: (Q ++ a :: c :: R))) =
      (c, false) :: (markCtx (c :: a :: (Q ++ a :: R)) P ++ (a, false) ::
        (markCtx (a :: R) Q ++ (a, true) :: (c, true) :: mark R)) := by
    rw [mark_cons, mark_append, mark_cons, mark_append, mark_cons, mark_cons,
      markCtx_congr (t := a :: (Q ++ a :: c :: R)) (t' := c :: a :: (Q ++ a :: R)) fun x _ => by
        simp only [List.mem_cons, List.mem_append]
        tauto,
      markCtx_congr (t := a :: c :: R) (t' := a :: R) fun x hx => by
        simp only [List.mem_cons]
        constructor
        · rintro (h | rfl | h)
          · exact Or.inl h
          · exact absurd hx hcQ
          · exact Or.inr h
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)]
    simp [hca, hcR, haR, hac]
  rw [wordSum_eq, wordSum_eq, wordSum_eq, wordSum_eq, m1, m2, m3, m4]
  exact markedSum_fourTerm g h b hb a c hac _ _ _
    (by rw [map_fst_markCtx]; exact haP) (by rw [map_fst_markCtx]; exact haQ)
    (by rw [map_fst_mark]; exact haR) (by rw [map_fst_markCtx]; exact hcP)
    (by rw [map_fst_markCtx]; exact hcQ)

end FourTermWord

end LieSuper
