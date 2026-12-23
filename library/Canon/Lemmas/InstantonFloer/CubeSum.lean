/-
Direct sums of abelian groups over the vertices of the cubes of dimension zero and one.
-/
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi

/-!
# Direct sums over the vertices of a point and of an interval

The cube `{0, 1}^N` has one vertex for `N = 0` and the two vertices `![0]` and `![1]` for
`N = 1`.  A direct sum over one index is its summand, and the direct sum of one group `Q` over
the two vertices of the interval is `Q × Q`.

## Main definitions and results

* `SingularInstanton.of_const_apply`: the components of an element of one summand of a direct
  sum of copies of a group.
* `SingularInstanton.sumUniqueEquiv`: a direct sum over one index is its summand.
* `SingularInstanton.sumIntervalEquiv`: the direct sum of a group over the two vertices of the
  interval is the group of pairs `(a, b)`, with `a` at the vertex `![1]` and `b` at `![0]`.
-/

namespace SingularInstanton

/-- The components of an element of one summand of a direct sum of copies of a group. -/
theorem of_const_apply {ι : Type} [DecidableEq ι] {Q : Type} [AddCommMonoid Q] (v w : ι)
    (c : Q) : DirectSum.of (fun _ : ι => Q) v c w = if w = v then c else 0 := by
  split_ifs with h
  · subst h
    exact DirectSum.of_eq_same (β := fun _ : ι => Q) w c
  · exact DirectSum.of_eq_of_ne (β := fun _ : ι => Q) v w c h

/-- A direct sum over one index is its summand: `c` goes to the element with the component
`c`, and an element of the sum goes to its component. -/
def sumUniqueEquiv (ι : Type) [Unique ι] [DecidableEq ι] (M : ι → Type)
    [∀ i, AddCommGroup (M i)] : M default ≃+ DirectSum ι M where
  toFun := DirectSum.of M default
  invFun z := z default
  left_inv c := DirectSum.of_eq_same default c
  right_inv z := by
    ext i
    obtain rfl : i = default := Subsingleton.elim _ _
    exact DirectSum.of_eq_same default _
  map_add' := map_add _

@[simp]
theorem sumUniqueEquiv_apply (ι : Type) [Unique ι] [DecidableEq ι] (M : ι → Type)
    [∀ i, AddCommGroup (M i)] (c : M default) :
    sumUniqueEquiv ι M c = DirectSum.of M default c :=
  rfl

@[simp]
theorem sumUniqueEquiv_symm_apply (ι : Type) [Unique ι] [DecidableEq ι] (M : ι → Type)
    [∀ i, AddCommGroup (M i)] (z : DirectSum ι M) : (sumUniqueEquiv ι M).symm z = z default :=
  rfl

/-- The interval has the two vertices `![0]` and `![1]`. -/
theorem cube_one_cases (v : Fin 1 → Fin 2) : v = ![0] ∨ v = ![1] := by
  revert v
  decide

/-- A property of the vertices of the interval holds for all of them when it holds for `![0]`
and for `![1]`. -/
theorem forall_cube_one {p : (Fin 1 → Fin 2) → Prop} : (∀ v, p v) ↔ p ![0] ∧ p ![1] :=
  ⟨fun h => ⟨h _, h _⟩, fun h v => by
    rcases cube_one_cases v with rfl | rfl
    · exact h.1
    · exact h.2⟩

/-- The direct sum of the group `Q` over the two vertices of the interval is the group of pairs
`(a, b)`, with `a` at the vertex `![1]` and `b` at the vertex `![0]`. -/
def sumIntervalEquiv (Q : Type) [AddCommGroup Q] :
    Q × Q ≃+ DirectSum (Fin 1 → Fin 2) fun _ => Q where
  toFun p := DirectSum.of (fun _ : Fin 1 → Fin 2 => Q) ![1] p.1 +
    DirectSum.of (fun _ : Fin 1 → Fin 2 => Q) ![0] p.2
  invFun z := (z ![1], z ![0])
  left_inv p := by
    refine Prod.ext ?_ ?_
    · show (DirectSum.of (fun _ : Fin 1 → Fin 2 => Q) ![1] p.1 +
        DirectSum.of (fun _ : Fin 1 → Fin 2 => Q) ![0] p.2) ![1] = p.1
      rw [DirectSum.add_apply, of_const_apply, of_const_apply, if_pos rfl, if_neg (by decide),
        add_zero]
    · show (DirectSum.of (fun _ : Fin 1 → Fin 2 => Q) ![1] p.1 +
        DirectSum.of (fun _ : Fin 1 → Fin 2 => Q) ![0] p.2) ![0] = p.2
      rw [DirectSum.add_apply, of_const_apply, of_const_apply, if_neg (by decide), if_pos rfl,
        zero_add]
  right_inv z := by
    ext v
    rcases cube_one_cases v with rfl | rfl
    · rw [DirectSum.add_apply, of_const_apply, of_const_apply, if_neg (by decide), if_pos rfl,
        zero_add]
    · rw [DirectSum.add_apply, of_const_apply, of_const_apply, if_pos rfl, if_neg (by decide),
        add_zero]
  map_add' p p' := by
    show DirectSum.of (fun _ : Fin 1 → Fin 2 => Q) ![1] (p.1 + p'.1) +
        DirectSum.of (fun _ : Fin 1 → Fin 2 => Q) ![0] (p.2 + p'.2) =
      DirectSum.of (fun _ : Fin 1 → Fin 2 => Q) ![1] p.1 +
          DirectSum.of (fun _ : Fin 1 → Fin 2 => Q) ![0] p.2 +
        (DirectSum.of (fun _ : Fin 1 → Fin 2 => Q) ![1] p'.1 +
          DirectSum.of (fun _ : Fin 1 → Fin 2 => Q) ![0] p'.2)
    rw [map_add, map_add]
    exact add_add_add_comm _ _ _ _

/-- The component at the vertex `![1]` of the element of the pair `p` is its first entry. -/
@[simp]
theorem sumIntervalEquiv_apply_one (Q : Type) [AddCommGroup Q] (p : Q × Q) :
    sumIntervalEquiv Q p ![1] = p.1 :=
  congrArg Prod.fst ((sumIntervalEquiv Q).symm_apply_apply p)

/-- The component at the vertex `![0]` of the element of the pair `p` is its second entry. -/
@[simp]
theorem sumIntervalEquiv_apply_zero (Q : Type) [AddCommGroup Q] (p : Q × Q) :
    sumIntervalEquiv Q p ![0] = p.2 :=
  congrArg Prod.snd ((sumIntervalEquiv Q).symm_apply_apply p)

/-- The pair of an element of the summand of the vertex `v`: the element at the place of `v`
and `0` at the other place. -/
theorem sumIntervalEquiv_symm_of (Q : Type) [AddCommGroup Q] (v : Fin 1 → Fin 2) (c : Q) :
    (sumIntervalEquiv Q).symm (DirectSum.of (fun _ : Fin 1 → Fin 2 => Q) v c) =
      (if v = ![1] then c else 0, if v = ![0] then c else 0) := by
  show ((DirectSum.of (fun _ : Fin 1 → Fin 2 => Q) v c) ![1],
    (DirectSum.of (fun _ : Fin 1 → Fin 2 => Q) v c) ![0]) = _
  rw [of_const_apply, of_const_apply]
  exact Prod.ext (if_congr eq_comm rfl rfl) (if_congr eq_comm rfl rfl)

end SingularInstanton
