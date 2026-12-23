import Canon.InfinityCat.DeltaMonoidal
import Canon.Lemmas.HigherCat.Bar
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Equiv.Sum

/-!
# n-uple simplicial sets that are monoids in each direction

In an n-uple simplicial set that is a monoid in each of its `n` directions, the level
`(a_1, …, a_n)` is the product of `a_1 ⋯ a_n` copies of the level `(1, …, 1)`, one for each cell
of the grid with `a_i` steps in direction `i`. Conversely this property says that it is a monoid
in each direction.

## Main definitions and results

* `HigherCat.gridCell`: a cell of a grid, as a map of multi-indices.
* `HigherCat.forall_bijective_cellValues_iff`: the two conditions agree.
-/

universe w

open CategoryTheory Simplicial Opposite InfinityCat.DeltaN

namespace HigherCat

variable {n : ℕ}

/-- A cell of a grid, as the map of multi-indices that includes it. -/
def gridCell (a : Fin n → SimplexCategory) (c : Cell a) :
    (fun _ : Fin n => (⦋1⦌ : SimplexCategory)) ⟶ a :=
  fun i => SimplexCategory.mkOfSucc (c i)

/-- The vertices of a cell. -/
theorem gridCell_val (a : Fin n → SimplexCategory) (c : Cell a) (i : Fin n) (v : Fin 2) :
    ((gridCell a c i).toOrderHom v : ℕ) = c i + v := by
  have key : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
  rcases key v with rfl | rfl
  · exact (congrArg Fin.val (SimplexCategory.mkOfSucc_homToOrderHom_zero (c i)))
  · exact (congrArg Fin.val (SimplexCategory.mkOfSucc_homToOrderHom_one (c i)))

section Split

variable (i : Fin n) (a : Fin n → SimplexCategory) (p q : ℕ)

/-- The cells of a grid with `p + q` steps in direction `i` are those of its two parts. -/
def splitCells : Cell ((sliceFunctor i a).obj ⦋p⦌) ⊕ Cell ((sliceFunctor i a).obj ⦋q⦌) →
    Cell ((sliceFunctor i a).obj ⦋p + q⦌) :=
  Sum.elim
    (fun c j => ⟨c j, by
      have h := (c j).2
      have h' := sliceFunctor_len_front i a p q j
      have h'' := sliceFunctor_len i a ⦋p + q⦌ j
      by_cases hj : j = i
      · rw [if_pos hj] at h' h''
        exact h.trans_le (h'.le.trans ((Nat.le_add_right p q).trans h''.ge))
      · rw [if_neg hj] at h'
        omega⟩)
    fun c j => ⟨c j + if j = i then p else 0, by
      have h := (c j).2
      have h' := sliceFunctor_len_back i a p q j
      omega⟩

/-- The cells of the first part, in the whole grid. -/
theorem gridCell_comp_front (c : Cell ((sliceFunctor i a).obj ⦋p⦌)) :
    gridCell _ c ≫ (sliceFunctor i a).map
        (SimplexCategory.subinterval (n := p + q) 0 p (by omega)) =
      gridCell _ (splitCells i a p q (Sum.inl c)) := by
  funext j
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun v => Fin.ext ?_))
  refine (sliceFunctor_map_front_val i a p q j _).trans ?_
  exact (gridCell_val _ c j v).trans (gridCell_val _ (splitCells i a p q (Sum.inl c)) j v).symm

/-- The cells of the second part, in the whole grid. -/
theorem gridCell_comp_back (c : Cell ((sliceFunctor i a).obj ⦋q⦌)) :
    gridCell _ c ≫ (sliceFunctor i a).map
        (SimplexCategory.subinterval (n := p + q) p q le_rfl) =
      gridCell _ (splitCells i a p q (Sum.inr c)) := by
  funext j
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun v => Fin.ext ?_))
  refine (sliceFunctor_map_back_val i a p q j _).trans ?_
  refine Eq.trans ?_ (gridCell_val _ (splitCells i a p q (Sum.inr c)) j v).symm
  refine (congrArg (· + _) (gridCell_val _ c j v)).trans ?_
  exact Nat.add_right_comm _ _ _

/-- Every cell lies in exactly one part. -/
theorem bijective_splitCells : Function.Bijective (splitCells i a p q) := by
  have hi : ((sliceFunctor i a).obj ⦋p⦌ i).len = p := by rw [sliceFunctor_len, if_pos rfl]
  refine ⟨?_, fun c => ?_⟩
  · rintro (c | c) (d | d) h
    · exact congrArg Sum.inl (funext fun j => Fin.ext (congrArg (fun e => (e j : ℕ)) h))
    · have h' : (c i : ℕ) = d i + if i = i then p else 0 := congrArg (fun e => (e i : ℕ)) h
      have := (c i).2
      rw [if_pos rfl] at h'
      omega
    · have h' : (c i : ℕ) + (if i = i then p else 0) = d i := congrArg (fun e => (e i : ℕ)) h
      have := (d i).2
      rw [if_pos rfl] at h'
      omega
    · exact congrArg Sum.inr (funext fun j => Fin.ext (Nat.add_right_cancel
        (congrArg (fun e => (e j : ℕ)) h)))
  · by_cases hc : (c i : ℕ) < p
    · refine ⟨Sum.inl fun j => ⟨c j, ?_⟩, rfl⟩
      have h := (c j).2
      have h' := sliceFunctor_len_front i a p q j
      by_cases hj : j = i
      · subst hj
        omega
      · rw [if_neg hj] at h'
        omega
    · refine ⟨Sum.inr fun j => ⟨c j - if j = i then p else 0, ?_⟩, funext fun j => Fin.ext ?_⟩
      · have h := (c j).2
        have h' := sliceFunctor_len_back i a p q j
        by_cases hj : j = i
        · subst hj
          rw [if_pos rfl] at h' ⊢
          omega
        · rw [if_neg hj] at h' ⊢
          omega
      · change (c j : ℕ) - (if j = i then p else 0) + (if j = i then p else 0) = c j
        by_cases hj : j = i
        · subst hj
          rw [if_pos rfl]
          omega
        · rw [if_neg hj]
          omega

end Split

/-- Inserting an entry that is there changes nothing. -/
theorem sliceFunctor_obj_eq {i : Fin n} {a : Fin n → SimplexCategory} {m : ℕ}
    (h : (a i).len = m) : (sliceFunctor i a).obj ⦋m⦌ = a := by
  refine funext fun j => SimplexCategory.ext ?_
  rw [sliceFunctor_len]
  split_ifs with hj
  · rw [hj, h]
  · rfl

/-- A grid without steps in one direction has no cells. -/
theorem isEmpty_gridCell {a : Fin n → SimplexCategory} {i : Fin n} (h : a i = ⦋0⦌) :
    IsEmpty (Cell a) :=
  ⟨fun c => Nat.not_lt_zero _ ((c i).2.trans_eq (congrArg SimplexCategory.len h))⟩

section Values

variable (Ψ : (Fin n → SimplexCategory)ᵒᵖ ⥤ Type w)

/-- The values of an element at the cells of a grid. -/
def cellValues (a : Fin n → SimplexCategory) (z : Ψ.obj (op a)) (c : Cell a) :
    Ψ.obj (op fun _ => ⦋1⦌) :=
  Ψ.map (gridCell a c).op z

/-- The two parts of an element over a grid with `p + q` steps in direction `i`. -/
def splitValues (i : Fin n) (a : Fin n → SimplexCategory) (p q : ℕ)
    (z : Ψ.obj (op ((sliceFunctor i a).obj ⦋p + q⦌))) :
    Ψ.obj (op ((sliceFunctor i a).obj ⦋p⦌)) × Ψ.obj (op ((sliceFunctor i a).obj ⦋q⦌)) :=
  (Ψ.map ((sliceFunctor i a).map
      (SimplexCategory.subinterval (n := p + q) 0 p (by omega))).op z,
    Ψ.map ((sliceFunctor i a).map (SimplexCategory.subinterval (n := p + q) p q le_rfl)).op z)

/-- A grid cut in two parts: its level is a product over its cells exactly when it is the product
of the levels of the parts. -/
theorem bijective_cellValues_iff {i : Fin n} {a : Fin n → SimplexCategory} {p q : ℕ}
    (hp : Function.Bijective (cellValues Ψ ((sliceFunctor i a).obj ⦋p⦌)))
    (hq : Function.Bijective (cellValues Ψ ((sliceFunctor i a).obj ⦋q⦌))) :
    Function.Bijective (cellValues Ψ ((sliceFunctor i a).obj ⦋p + q⦌)) ↔
      Function.Bijective (splitValues Ψ i a p q) := by
  let e := (Equiv.ofBijective _ (bijective_splitCells i a p q)).arrowCongr
    (Equiv.refl (Ψ.obj (op fun _ => ⦋1⦌)))
  have h : e.symm ∘ cellValues Ψ ((sliceFunctor i a).obj ⦋p + q⦌) =
      (Equiv.sumArrowEquivProdArrow _ _ _).symm ∘
        Prod.map (cellValues Ψ _) (cellValues Ψ _) ∘ splitValues Ψ i a p q := by
    funext z c
    rcases c with c | c
    · change Ψ.map (gridCell _ (splitCells i a p q (Sum.inl c))).op z =
        Ψ.map (gridCell _ c).op (Ψ.map _ z)
      rw [← gridCell_comp_front, op_comp, Functor.map_comp_apply]
    · change Ψ.map (gridCell _ (splitCells i a p q (Sum.inr c))).op z =
        Ψ.map (gridCell _ c).op (Ψ.map _ z)
      rw [← gridCell_comp_back, op_comp, Functor.map_comp_apply]
  rw [← e.symm.comp_bijective, h, Equiv.comp_bijective,
    Function.Bijective.of_comp_iff' (hp.prodMap hq)]

/-- **Monoids in each direction.** The level at `a` is the product of copies of the level at
`(1, …, 1)` over the cells, for every `a`, exactly when the levels with an index `0` are points
and the levels with an index `p + q` are the products of those with the indices `p` and `q`. -/
theorem forall_bijective_cellValues_iff :
    (∀ a, Function.Bijective (cellValues Ψ a)) ↔
      (∀ i a, a i = ⦋0⦌ → Nonempty (Unique (Ψ.obj (op a)))) ∧
        ∀ i a p q, Function.Bijective (splitValues Ψ i a p q) := by
  constructor
  · refine fun h => ⟨fun i a ha => ?_, fun i a p q =>
      (bijective_cellValues_iff Ψ (h _) (h _)).1 (h _)⟩
    have : IsEmpty (Cell a) := isEmpty_gridCell ha
    exact ⟨(Equiv.ofBijective _ (h a)).unique⟩
  · rintro ⟨h₀, h⟩ a
    induction hN : ∑ i, (a i).len using Nat.strong_induction_on generalizing a with
    | _ N ih =>
      by_cases h0 : ∃ i, (a i).len = 0
      · obtain ⟨i, hi⟩ := h0
        have hi' : a i = ⦋0⦌ := SimplexCategory.ext hi
        have : IsEmpty (Cell a) := isEmpty_gridCell hi'
        obtain ⟨hu⟩ := h₀ i a hi'
        exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨default, Subsingleton.elim _ _⟩⟩
      by_cases h2 : ∃ i p, (a i).len = p + 1 ∧ p ≠ 0
      · obtain ⟨i, p, hi, hp⟩ := h2
        rw [← sliceFunctor_obj_eq hi]
        have hlen : ∀ r, r < p + 1 → ∑ j, ((sliceFunctor i a).obj ⦋r⦌ j).len < N := fun r hr => by
          rw [← hN]
          refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
          · rw [sliceFunctor_len]
            split_ifs with hj
            · subst hj
              exact (hr.trans_eq hi.symm).le
            · exact le_rfl
          · rw [sliceFunctor_len, if_pos rfl]
            exact hr.trans_eq hi.symm
        exact (bijective_cellValues_iff Ψ (ih _ (hlen p (Nat.lt_succ_self p)) _ rfl)
          (ih _ (hlen 1 (by omega)) _ rfl)).2 (h i a p 1)
      · obtain rfl : a = fun _ => ⦋1⦌ := funext fun i => SimplexCategory.ext (by
          change (a i).len = 1
          by_contra h1
          have h : (a i).len ≠ 0 := fun e => h0 ⟨i, e⟩
          exact h2 ⟨i, (a i).len - 1, by omega, by omega⟩)
        have : Unique (Cell fun _ : Fin n => (⦋1⦌ : SimplexCategory)) :=
          inferInstanceAs (Unique (Fin n → Fin 1))
        have hc (c) : gridCell (fun _ : Fin n => ⦋1⦌) c = 𝟙 _ := funext fun i =>
          SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun v => Fin.ext
            ((gridCell_val _ c i v).trans
              ((congrArg (· + (v : ℕ)) (Fin.val_eq_zero (c i))).trans (Nat.zero_add _)))))
        have hv (z) (c) : cellValues Ψ (fun _ => ⦋1⦌) z c = z := by
          rw [cellValues, hc, op_id, Functor.map_id_apply]
        exact ⟨fun z z' h => (hv z default).symm.trans ((congrFun h default).trans (hv z' default)),
          fun w => ⟨w default, funext fun c => (hv _ c).trans (congrArg w (Subsingleton.elim _ _))⟩⟩

end Values

end HigherCat
