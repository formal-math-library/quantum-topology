import Canon.Lemmas.HigherCat.Bar
import Canon.Lemmas.HigherCat.DiscreteComplete
import Canon.Lemmas.HigherCat.DiscreteSegal
import Canon.HigherCat.NFold
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# The k-fold bar construction as a k-fold Segal space

The k-fold bar construction of an additive commutative monoid `A`, with each set of
multi-simplices regarded as a discrete space, is a k-uple simplicial space `bar k A`. It is a
k-fold Segal space with Kan levels, and each of its levels with an index `0` is a single point:
it is the k-fold delooping of the discrete space `A`.

## Main definitions and results

* `HigherCat.bar k A`: the k-uple simplicial space.
* `HigherCat.bar_isNFoldSegal`: it is a k-fold Segal space.
* `HigherCat.bar_freeze_iso`: behind a `0` it is the constant diagram at the point.
* `HigherCat.isWeakEquivalence_toUnit_bar`: its levels with a `0` are weakly contractible.
* `HigherCat.isWeakEquivalence_toUnit_bar_cube_iff`: its level `(1, …, 1)` is the discrete
  space `A`, weakly contractible only when `A` has at most one element.
* `HigherCat.isWeakEquivalence_toUnit_discrete_iff`: a discrete space is weakly contractible
  exactly when it has one point.
* `HigherCat.not_isCompleteSegalSpace_bar_slice`: for a non-trivial commutative group the bar
  construction is not complete in any direction.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

/-- The map from a discrete simplicial set to the point is induced by the map of sets. -/
theorem toUnit_discrete (S : Type u) :
    toUnit (discrete.obj S) = discrete.map (↾fun _ : S => PUnit.unit) :=
  toUnit_unique _ _

/-- A discrete simplicial set is weakly contractible exactly when it has exactly one point. -/
theorem isWeakEquivalence_toUnit_discrete_iff (S : Type u) :
    IsWeakEquivalence (toUnit (discrete.obj S)) ↔ Nonempty (Unique S) := by
  rw [toUnit_discrete]
  refine (isWeakEquivalence_discrete_map_iff _).trans ⟨fun h => ?_, ?_⟩
  · exact ⟨(Equiv.ofBijective _ h).unique⟩
  · rintro ⟨h⟩
    exact ⟨fun a b _ => Subsingleton.elim a b, fun _ => ⟨default, rfl⟩⟩

variable (k : ℕ) (A : Type u) [AddCommMonoid A]

/-- The k-fold bar construction of an additive commutative monoid, as a k-uple simplicial space
all of whose levels are discrete. -/
def bar : NUpleSimplicialSpace.{u} k :=
  barSet k A ⋙ discrete

variable {k}

/-- The levels of the bar construction are Kan complexes. -/
theorem bar_kanComplex (m : Fin k → SimplexCategory) :
    SSet.KanComplex ((bar k A).obj (op m)) :=
  discrete_kanComplex _

/-- The bar construction satisfies the Segal condition in each of its directions. -/
theorem bar_isNUpleSegal : IsNUpleSegal (bar k A) := fun i m =>
  ⟨fun _ => discrete_kanComplex _,
    (forall_isHomotopyPullback_comp_discrete_iff_isStrictSegal
      ((sliceFunctor i m).op ⋙ barSet k A : SSet.{u})).2 (barSet_slice_isStrictSegal A i m)⟩

/-- A level of the bar construction with an index `0` is weakly contractible. -/
theorem isWeakEquivalence_toUnit_bar {m : Fin k → SimplexCategory} {i : Fin k}
    (h : (m i).len = 0) : IsWeakEquivalence (toUnit ((bar k A).obj (op m))) :=
  (isWeakEquivalence_toUnit_discrete_iff _).2
    ⟨⟨⟨barSet.zero A m⟩, barSet.eq_zero_of_len_eq_zero h⟩⟩

/-- The level `(1, …, 1)` of the bar construction, the discrete space `A`, is weakly
contractible exactly when `A` has at most one element. -/
theorem isWeakEquivalence_toUnit_bar_cube_iff :
    IsWeakEquivalence (toUnit ((bar k A).obj (op fun _ => ⦋1⦌))) ↔ Subsingleton A := by
  refine (isWeakEquivalence_toUnit_discrete_iff _).trans ⟨?_, fun h => ?_⟩
  · rintro ⟨h⟩
    exact ⟨fun a b => (barSet.cubeEquiv (k := k) A).symm.injective
      ((h.uniq _).trans (h.uniq _).symm)⟩
  · exact ⟨⟨⟨barSet.zero A _⟩, fun f =>
      (barSet.cubeEquiv (k := k) A).injective (Subsingleton.elim _ _)⟩⟩

/-- Behind a `0` the bar construction is essentially constant. -/
theorem bar_isEssentiallyConstant_freeze (i : Fin k) (m : Fin k → SimplexCategory) :
    IsEssentiallyConstant ((freezeFunctor i m).op ⋙ bar k A) := by
  intro x
  refine (isWeakEquivalence_discrete_map_iff _).2 ⟨fun a b _ => ?_, fun b => ⟨barSet.zero A _, ?_⟩⟩
  · exact (barSet.eq_zero_of_len_eq_zero (freezeFunctor_len_self i m (zeroIndex k)) a).trans
      (barSet.eq_zero_of_len_eq_zero (freezeFunctor_len_self i m (zeroIndex k)) b).symm
  · exact (barSet.eq_zero_of_len_eq_zero (freezeFunctor_len_self i m x) _).trans
      (barSet.eq_zero_of_len_eq_zero (freezeFunctor_len_self i m x) b).symm

/-- The bar construction is a k-fold Segal space. -/
theorem bar_isNFoldSegal : IsNFoldSegal (bar k A) :=
  ⟨bar_isNUpleSegal A, bar_isEssentiallyConstant_freeze A⟩

/-- A level of the bar construction with an index `0` is in bijection with the one-point set. -/
def barSet.equivPUnit {m : Fin k → SimplexCategory} {i : Fin k} (h : (m i).len = 0) :
    (barSet k A).obj (op m) ≃ PUnit.{u + 1} where
  toFun _ := PUnit.unit
  invFun _ := barSet.zero A m
  left_inv f := (barSet.eq_zero_of_len_eq_zero h f).symm
  right_inv _ := rfl

/-- Behind a `0` at any place, the bar construction is the constant diagram at the point. -/
def bar_freeze_iso (i : Fin k) (m : Fin k → SimplexCategory) :
    (freezeFunctor i m).op ⋙ bar k A ≅
      NUpleSimplicialSpace.const k ((SimplicialObject.const (Type u)).obj PUnit) :=
  NatIso.ofComponents
    (fun x => discrete.mapIso
      (Equiv.toIso (barSet.equivPUnit A (freezeFunctor_len_self i m x.unop))))
    (fun f => by
      ext n x
      rfl)

/-! ### The bar construction of a group is not complete -/

/-- The lowest vertex of a grid. -/
def GridVertex.low (m : Fin k → SimplexCategory) : GridVertex m := fun _ => 0

/-- The highest vertex of a grid. -/
def GridVertex.high (m : Fin k → SimplexCategory) : GridVertex m := fun _ => Fin.last _

section NotComplete

variable {A}

/-- A labelling of a grid with a single cell is determined by the label of the cell, its value
on the pair of opposite corners. -/
theorem barSet.ext_of_len_eq_one {m : Fin k → SimplexCategory} (hm : ∀ j, (m j).len = 1)
    {x y : (barSet k A).obj (op m)}
    (h : x.1 (GridVertex.low m) (GridVertex.high m) =
      y.1 (GridVertex.low m) (GridVertex.high m)) : x = y := by
  apply Subtype.ext
  funext p q
  by_cases hpq : ∀ j, p j < q j
  · have hp : p = GridVertex.low m := by
      funext j
      apply Fin.ext
      have h1 : (p j : ℕ) < q j := hpq j
      have h2 : (q j : ℕ) < (m j).len + 1 := (q j).2
      have := hm j
      show (p j : ℕ) = 0
      omega
    have hq : q = GridVertex.high m := by
      funext j
      apply Fin.ext
      have h1 : (p j : ℕ) < q j := hpq j
      have h2 : (q j : ℕ) < (m j).len + 1 := (q j).2
      have := hm j
      show (q j : ℕ) = (m j).len
      omega
    rw [hp, hq]
    exact h
  · obtain ⟨j, hj⟩ := not_forall.1 hpq
    have hj := not_lt.1 hj
    rw [x.2.1 p q ⟨j, hj⟩, y.2.1 p q ⟨j, hj⟩]

/-- Every element of `A` is the label of a labelling of a grid with a single cell. -/
theorem barSet.exists_apply_low_high_eq {m : Fin k → SimplexCategory}
    (hm : ∀ j, (m j).len = 1) (a : A) :
    ∃ x : (barSet k A).obj (op m), x.1 (GridVertex.low m) (GridVertex.high m) = a := by
  obtain rfl : m = fun _ => ⦋1⦌ := funext fun j => SimplexCategory.ext (hm j)
  exact ⟨barSet.ofCube A a, if_pos fun j => Fin.zero_lt_one⟩

/-- In a slice of the bar construction in direction `i`, over a grid with a single cell in
every other direction, the label of the long edge of a `2`-simplex is the sum of the labels of
its two short edges. -/
theorem barSet_slice_apply_δ_one (i : Fin k) (m : Fin k → SimplexCategory)
    (hm : ∀ j, j ≠ i → (m j).len = 1)
    (τ : ((sliceFunctor i m).op ⋙ barSet k A).obj (op ⦋1 + 1⦌)) :
    (((sliceFunctor i m).op ⋙ barSet k A).map (SimplexCategory.δ (1 : Fin 3)).op τ).1
        (GridVertex.low _) (GridVertex.high _) =
      (((sliceFunctor i m).op ⋙ barSet k A).map
          (SimplexCategory.subinterval (n := 1 + 1) 0 1 (by omega)).op τ).1
          (GridVertex.low _) (GridVertex.high _) +
        (((sliceFunctor i m).op ⋙ barSet k A).map
          (SimplexCategory.subinterval (n := 1 + 1) 1 1 le_rfl).op τ).1
          (GridVertex.low _) (GridVertex.high _) := by
  have hM : ∀ j, ((sliceFunctor i m).obj ⦋1⦌ j).len = 1 := fun j => by
    rw [sliceFunctor_len]
    split
    · rfl
    · exact hm j ‹_›
  have key := barSet.apply_eq_add
    ((sliceFunctor i m).map (SimplexCategory.subinterval (n := 1 + 1) 0 1 (by omega)))
    ((sliceFunctor i m).map (SimplexCategory.subinterval (n := 1 + 1) 1 1 le_rfl)) i 1
    (sliceFunctor_map_front_val i m 1 1) (sliceFunctor_map_back_val i m 1 1)
    (sliceFunctor_len_front i m 1 1) (sliceFunctor_len_back i m 1 1) τ
    (GridVertex.map ((sliceFunctor i m).map (SimplexCategory.δ (1 : Fin 3)))
      (GridVertex.low ((sliceFunctor i m).obj ⦋1⦌)))
    (GridVertex.map ((sliceFunctor i m).map (SimplexCategory.δ (1 : Fin 3)))
      (GridVertex.high ((sliceFunctor i m).obj ⦋1⦌)))
  -- the values of the two corners
  have hp : ∀ j, ((GridVertex.map ((sliceFunctor i m).map (SimplexCategory.δ (1 : Fin 3)))
      (GridVertex.low ((sliceFunctor i m).obj ⦋1⦌)) j : Fin _) : ℕ) = 0 := by
    intro j
    by_cases h : j = i
    · subst h
      have hv : ((GridVertex.low ((sliceFunctor j m).obj ⦋1⦌) j : Fin _) : ℕ) <
          (⦋1⦌ : SimplexCategory).len + 1 := Nat.succ_pos _
      exact (sliceFunctor_map_val_self j m (SimplexCategory.δ (1 : Fin 3)) _ hv).trans rfl
    · exact sliceFunctor_map_val_of_ne i m _ h _
  have hq : ∀ j, ((GridVertex.map ((sliceFunctor i m).map (SimplexCategory.δ (1 : Fin 3)))
      (GridVertex.high ((sliceFunctor i m).obj ⦋1⦌)) j : Fin _) : ℕ) = if j = i then 2 else 1 := by
    intro j
    by_cases h : j = i
    · subst h
      rw [if_pos rfl]
      have h1 : ((GridVertex.high ((sliceFunctor j m).obj ⦋1⦌) j : Fin _) : ℕ) = 1 := hM j
      have hv : ((GridVertex.high ((sliceFunctor j m).obj ⦋1⦌) j : Fin _) : ℕ) <
          (⦋1⦌ : SimplexCategory).len + 1 := by
        rw [h1]
        exact Nat.lt_succ_self 1
      refine (sliceFunctor_map_val_self j m (SimplexCategory.δ (1 : Fin 3)) _ hv).trans ?_
      have e : (⟨_, hv⟩ : Fin ((⦋1⦌ : SimplexCategory).len + 1)) = (1 : Fin 2) := Fin.ext h1
      rw [e]
      rfl
    · rw [if_neg h]
      exact (sliceFunctor_map_val_of_ne i m _ h _).trans (hM j)
  have e₁ : GridVertex.retract ((sliceFunctor i m).obj ⦋1⦌) (fun _ => 0)
      (GridVertex.map ((sliceFunctor i m).map (SimplexCategory.δ (1 : Fin 3)))
        (GridVertex.low ((sliceFunctor i m).obj ⦋1⦌))) = GridVertex.low _ := by
    funext j
    apply Fin.ext
    have := hp j
    simp only [GridVertex.retract, GridVertex.low] at this ⊢
    show min _ _ = 0
    omega
  have e₂ : GridVertex.retract ((sliceFunctor i m).obj ⦋1⦌) (fun _ => 0)
      (GridVertex.map ((sliceFunctor i m).map (SimplexCategory.δ (1 : Fin 3)))
        (GridVertex.high ((sliceFunctor i m).obj ⦋1⦌))) = GridVertex.high _ := by
    funext j
    apply Fin.ext
    have h1 := hq j
    have h2 := hM j
    show min ((GridVertex.map ((sliceFunctor i m).map (SimplexCategory.δ (1 : Fin 3)))
      (GridVertex.high ((sliceFunctor i m).obj ⦋1⦌)) j : ℕ) - 0)
        ((sliceFunctor i m).obj ⦋1⦌ j).len = ((sliceFunctor i m).obj ⦋1⦌ j).len
    rw [h1, h2]
    split <;> rfl
  have e₃ : GridVertex.retract ((sliceFunctor i m).obj ⦋1⦌) (fun j => if j = i then 1 else 0)
      (GridVertex.map ((sliceFunctor i m).map (SimplexCategory.δ (1 : Fin 3)))
        (GridVertex.low ((sliceFunctor i m).obj ⦋1⦌))) = GridVertex.low _ := by
    funext j
    apply Fin.ext
    have := hp j
    simp only [GridVertex.retract, GridVertex.low] at this ⊢
    show min _ _ = 0
    omega
  have e₄ : GridVertex.retract ((sliceFunctor i m).obj ⦋1⦌) (fun j => if j = i then 1 else 0)
      (GridVertex.map ((sliceFunctor i m).map (SimplexCategory.δ (1 : Fin 3)))
        (GridVertex.high ((sliceFunctor i m).obj ⦋1⦌))) = GridVertex.high _ := by
    funext j
    apply Fin.ext
    have h1 := hq j
    have h2 := hM j
    show min ((GridVertex.map ((sliceFunctor i m).map (SimplexCategory.δ (1 : Fin 3)))
      (GridVertex.high ((sliceFunctor i m).obj ⦋1⦌)) j : ℕ) - if j = i then 1 else 0)
        ((sliceFunctor i m).obj ⦋1⦌ j).len = ((sliceFunctor i m).obj ⦋1⦌ j).len
    rw [h1, h2]
    split <;> rfl
  rw [e₁, e₂, e₃, e₄] at key
  exact key

/-- A degenerate edge of a slice of the bar construction is labelled by zero. -/
theorem barSet_slice_σ_apply (i : Fin k) (m : Fin k → SimplexCategory)
    (v : ((sliceFunctor i m).op ⋙ barSet k A).obj (op ⦋0⦌))
    (p q : GridVertex ((sliceFunctor i m).obj ⦋1⦌)) :
    (((sliceFunctor i m).op ⋙ barSet k A).map (SimplexCategory.σ (0 : Fin 1)).op v).1 p q = 0 := by
  have h0 : ((sliceFunctor i m).obj ⦋0⦌ i).len = 0 := by
    rw [sliceFunctor_len, if_pos rfl]
  have hv := barSet.eq_zero_of_len_eq_zero h0 v
  subst hv
  rfl

/-- The front edge of the `2`-simplex is its face opposite to the vertex `2`. -/
theorem subinterval_zero_one_eq_δ :
    SimplexCategory.subinterval (n := 1 + 1) 0 1 (by omega) = SimplexCategory.δ (2 : Fin 3) := by
  decide

/-- The back edge of the `2`-simplex is its face opposite to the vertex `0`. -/
theorem subinterval_one_one_eq_δ :
    SimplexCategory.subinterval (n := 1 + 1) 1 1 le_rfl = SimplexCategory.δ (0 : Fin 3) := by
  decide

end NotComplete

/-- The bar construction of a non-trivial commutative group is not complete in any of its
directions: over a grid with a single cell in the other directions, the slice in direction `i`
is the nerve of the group, in which every arrow is invertible and only the arrow labelled by
zero is an identity. -/
theorem not_isCompleteSegalSpace_bar_slice (G : Type u) [AddCommGroup G] [Nontrivial G]
    (i : Fin k) (m : Fin k → SimplexCategory) (hm : ∀ j, j ≠ i → (m j).len = 1) :
    ¬ IsCompleteSegalSpace ((bar k G).slice i m) := by
  intro h
  have h' : IsCompleteSegalSpace
      (((sliceFunctor i m).op ⋙ barSet k G : SSet.{u}) ⋙ discrete) := h
  have hM : ∀ j, ((sliceFunctor i m).obj ⦋1⦌ j).len = 1 := fun j => by
    rw [sliceFunctor_len]
    split
    · rfl
    · exact hm j ‹_›
  obtain ⟨a, ha⟩ := exists_ne (0 : G)
  obtain ⟨e, he⟩ := barSet.exists_apply_low_high_eq (A := G) hM a
  obtain ⟨e', he'⟩ := barSet.exists_apply_low_high_eq (A := G) hM (-a)
  obtain ⟨τ, ⟨hτ₁, hτ₂⟩, -⟩ := barSet_slice_existsUnique_glue G i m 1 1 e e'
  obtain ⟨τ', ⟨hτ'₁, hτ'₂⟩, -⟩ := barSet_slice_existsUnique_glue G i m 1 1 e' e
  have hinv : IsInvertible (((sliceFunctor i m).op ⋙ barSet k G : SSet.{u}) ⋙ discrete) e := by
    rw [isInvertible_comp_discrete_iff_exists_compStruct]
    refine ⟨(exists_compStruct_edgeOfSimplex_id_iff _ e).2 ⟨τ, ?_, ?_⟩,
      (exists_compStruct_id_edgeOfSimplex_iff _ e).2 ⟨τ', ?_, ?_⟩⟩
    · have : ((sliceFunctor i m).op ⋙ barSet k G).map (SimplexCategory.δ (2 : Fin 3)).op τ =
          e := by
        rw [← subinterval_zero_one_eq_δ]
        exact hτ₁
      exact this
    · refine barSet.ext_of_len_eq_one hM ?_
      exact ((barSet_slice_apply_δ_one i m hm τ).trans
        (by rw [hτ₁, hτ₂]; exact (congrArg₂ (· + ·) he he').trans (add_neg_cancel a))).trans
          (barSet_slice_σ_apply i m _ _ _).symm
    · have : ((sliceFunctor i m).op ⋙ barSet k G).map (SimplexCategory.δ (0 : Fin 3)).op τ' =
          e := by
        rw [← subinterval_one_one_eq_δ]
        exact hτ'₂
      exact this
    · refine barSet.ext_of_len_eq_one hM ?_
      exact ((barSet_slice_apply_δ_one i m hm τ').trans
        (by rw [hτ'₁, hτ'₂]; exact (congrArg₂ (· + ·) he' he).trans (neg_add_cancel a))).trans
          (barSet_slice_σ_apply i m _ _ _).symm
  obtain ⟨v, hv⟩ :=
    (((isCompleteSegalSpace_comp_discrete_iff_forall_isInvertible _).1 h').2 e).1 hinv
  apply ha
  rw [← he, ← hv]
  exact barSet_slice_σ_apply i m v _ _

end HigherCat
