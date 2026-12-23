/-
The tensor product of morphisms of the matrix model `Canon.FusionMat.Basic` is functorial, and
the associativity morphisms are natural.  Nothing is assumed of the fusion rules or of the
F-symbols.
-/
import Canon.Lemmas.FusionMat.Channel
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

universe u v

open CategoryTheory

namespace FusionMat

open scoped Classical

variable {k : Type v} [CommRing k] {S : Type u}

attribute [local instance] Obj.fintype

variable [Fintype S] [DecidableEq S] (N : S → S → S → Prop) [∀ s t u, Decidable (N s t u)]

/-- The matrix of a tensor product of morphisms. -/
theorem tensorHom_val {X X' Y Y' : Obj k S} (f : X ⟶ X') (g : Y ⟶ Y') :
    (tensorHom N f g).1 = tensorMat N f.1 g.1 := rfl

omit [Fintype S] in
/-- The entries of the matrix of a tensor product. -/
theorem tensorMat_apply {X X' Y Y' : Obj k S} (M : Matrix X.1 X'.1 k) (M' : Matrix Y.1 Y'.1 k)
    (i : X.1) (j : Y.1) (u : S) (i' : X'.1) (j' : Y'.1) (u' : S) :
    tensorMat N M M' (i, j, u) (i', j', u') =
      if u = u' ∧ tensorLabel N (X.2.2 i) (Y.2.2 j) u ≠ none then M i i' * M' j j' else 0 := rfl

omit [CommRing k] [DecidableEq S] in
/-- The labels of a tensor product. -/
theorem tensorObj_lbl (X Y : Obj k S) (i : X.1) (j : Y.1) (u : S) :
    (tensorObj N X Y).2.2 (i, j, u) = tensorLabel N (X.2.2 i) (Y.2.2 j) u := rfl

/-- The tensor product of two identities is the identity. -/
theorem tensorHom_id (X Y : Obj k S) : tensorHom N (𝟙 X) (𝟙 Y) = 𝟙 (tensorObj N X Y) := by
  apply hom_ext
  rintro ⟨i, j, u⟩ ⟨i', j', u'⟩
  rw [tensorHom_val, tensorMat_apply, id_val, id_val, id_val, tensorObj_lbl, Prod.mk.injEq,
    Prod.mk.injEq]
  by_cases hi : i = i' <;> by_cases hj : j = j' <;> by_cases hu : u = u' <;>
    simp [hi, hj, hu]
  subst hi hj hu
  rcases hX : X.2.2 i with _ | s <;> rcases hY : Y.2.2 j with _ | t <;> simp [tensorLabel]

/-- The tensor product of morphisms respects composition. -/
theorem tensorHom_comp {X X' X'' Y Y' Y'' : Obj k S} (f : X ⟶ X') (f' : X' ⟶ X'') (g : Y ⟶ Y')
    (g' : Y' ⟶ Y'') :
    tensorHom N (f ≫ f') (g ≫ g') = tensorHom N f g ≫ tensorHom N f' g' := by
  apply hom_ext
  rintro ⟨i, j, u⟩ ⟨i'', j'', u''⟩
  rw [tensorHom_val, tensorMat_apply, comp_val, comp_val, comp_val]
  simp only [Fintype.sum_prod_type, tensorHom_val, tensorMat_apply]
  by_cases hc : u = u'' ∧ tensorLabel N (X.2.2 i) (Y.2.2 j) u ≠ none
  · obtain ⟨rfl, hne⟩ := hc
    rw [if_pos ⟨rfl, hne⟩, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single u]
    · by_cases h1 : X.2.2 i = X'.2.2 a ∧ X.2.2 i ≠ none
      · by_cases h2 : Y.2.2 j = Y'.2.2 b ∧ Y.2.2 j ≠ none
        · rw [if_pos ⟨rfl, hne⟩, if_pos ⟨rfl, by rw [← h1.1, ← h2.1]; exact hne⟩]
          ring
        · rw [val_eq_zero g h2]
          simp
      · rw [val_eq_zero f h1]
        simp
    · intro w _ hw
      rw [if_neg (fun h => hw h.1.symm), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ u) h
  · rw [if_neg hc]
    symm
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero
      fun w _ => ?_
    by_cases h1 : u = w ∧ tensorLabel N (X.2.2 i) (Y.2.2 j) u ≠ none
    · by_cases h2 : w = u'' ∧ tensorLabel N (X'.2.2 a) (Y'.2.2 b) w ≠ none
      · exact absurd ⟨h1.1.trans h2.1, h1.2⟩ hc
      · rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

/-- The tensor product with a zero morphism on the left is zero. -/
theorem tensorHom_zero_left {X X' Y Y' : Obj k S} (g : Y ⟶ Y') :
    tensorHom N (0 : X ⟶ X') g = 0 := by
  apply hom_ext
  rintro ⟨i, j, u⟩ ⟨i', j', u'⟩
  rw [tensorHom_val, tensorMat_apply, zero_val, zero_val, zero_mul, ite_self]

/-- The tensor product with a zero morphism on the right is zero. -/
theorem tensorHom_zero_right {X X' Y Y' : Obj k S} (f : X ⟶ X') :
    tensorHom N f (0 : Y ⟶ Y') = 0 := by
  apply hom_ext
  rintro ⟨i, j, u⟩ ⟨i', j', u'⟩
  rw [tensorHom_val, tensorMat_apply, zero_val, zero_val, mul_zero, ite_self]

/-- The tensor product of morphisms is additive in the first morphism. -/
theorem tensorHom_add_left {X X' Y Y' : Obj k S} (f f' : X ⟶ X') (g : Y ⟶ Y') :
    tensorHom N (f + f') g = tensorHom N f g + tensorHom N f' g := by
  apply hom_ext
  rintro ⟨i, j, u⟩ ⟨i', j', u'⟩
  rw [add_val, tensorHom_val, tensorHom_val, tensorHom_val, tensorMat_apply, tensorMat_apply,
    tensorMat_apply, add_val]
  split_ifs
  · ring
  · ring

/-- The tensor product of morphisms is additive in the second morphism. -/
theorem tensorHom_add_right {X X' Y Y' : Obj k S} (f : X ⟶ X') (g g' : Y ⟶ Y') :
    tensorHom N f (g + g') = tensorHom N f g + tensorHom N f g' := by
  apply hom_ext
  rintro ⟨i, j, u⟩ ⟨i', j', u'⟩
  rw [add_val, tensorHom_val, tensorHom_val, tensorHom_val, tensorMat_apply, tensorMat_apply,
    tensorMat_apply, add_val]
  split_ifs
  · ring
  · ring

/-- The tensor product of morphisms is homogeneous in the first morphism. -/
theorem tensorHom_smul_left {X X' Y Y' : Obj k S} (c : k) (f : X ⟶ X') (g : Y ⟶ Y') :
    tensorHom N (c • f) g = c • tensorHom N f g := by
  apply hom_ext
  rintro ⟨i, j, u⟩ ⟨i', j', u'⟩
  rw [smul_val, tensorHom_val, tensorHom_val, tensorMat_apply, tensorMat_apply, smul_val]
  split_ifs
  · ring
  · ring

/-- The tensor product of morphisms is homogeneous in the second morphism. -/
theorem tensorHom_smul_right {X X' Y Y' : Obj k S} (c : k) (f : X ⟶ X') (g : Y ⟶ Y') :
    tensorHom N f (c • g) = c • tensorHom N f g := by
  apply hom_ext
  rintro ⟨i, j, u⟩ ⟨i', j', u'⟩
  rw [smul_val, tensorHom_val, tensorHom_val, tensorMat_apply, tensorMat_apply, smul_val]
  split_ifs
  · ring
  · ring

/-- The matrix of an associativity morphism. -/
theorem assocHom_val (F : S → S → S → S → S → S → k) (X Y Z : Obj k S) :
    (assocHom N F X Y Z).1 = assocMat N F X Y Z := rfl

omit [Fintype S] in
/-- The entries of the matrix of an associativity morphism. -/
theorem assocMat_apply (F : S → S → S → S → S → S → k) (X Y Z : Obj k S) (i : X.1) (j : Y.1)
    (x : S) (l : Z.1) (v : S) (i' : X.1) (j' : Y.1) (l' : Z.1) (y v' : S) :
    assocMat N F X Y Z ((i, j, x), l, v) (i', (j', l', y), v') =
      if i = i' ∧ j = j' ∧ l = l' ∧ v = v' then adm N F (X.2.2 i) (Y.2.2 j) (Z.2.2 l) v x y
      else 0 := rfl

omit [Fintype S] [DecidableEq S] in
/-- Where an F-symbol is admissible, the four summands that it relates are non-zero. -/
theorem adm_labels {F : S → S → S → S → S → S → k} {a b c : Option S} {v x y : S}
    (h : adm N F a b c v x y ≠ 0) :
    tensorLabel N a b x ≠ none ∧ tensorLabel N (tensorLabel N a b x) c v ≠ none ∧
      tensorLabel N b c y ≠ none ∧ tensorLabel N a (tensorLabel N b c y) v ≠ none := by
  obtain ⟨s, t, u, rfl, rfl, rfl, h1, h2, h3, h4⟩ := adm_ne_zero N h
  simp [tensorLabel, h1, h2, h3, h4]

/-- The associativity morphisms are natural. -/
theorem assocHom_naturality (F : S → S → S → S → S → S → k) {X X' Y Y' Z Z' : Obj k S}
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    tensorHom N (tensorHom N f g) h ≫ assocHom N F X' Y' Z' =
      assocHom N F X Y Z ≫ tensorHom N f (tensorHom N g h) := by
  apply hom_ext
  rintro ⟨⟨i, j, x⟩, l, v⟩ ⟨i', ⟨j', l', y⟩, v'⟩
  rw [comp_val, comp_val, Fintype.sum_eq_single ((i', j', x), l', v'),
    Fintype.sum_eq_single (i, (j, l, y), v)]
  · rw [tensorHom_val, tensorHom_val, tensorHom_val, tensorHom_val, assocHom_val, assocHom_val,
      tensorMat_apply, tensorMat_apply, tensorMat_apply, tensorMat_apply, assocMat_apply,
      assocMat_apply, tensorObj_lbl, tensorObj_lbl]
    by_cases hv : v = v'
    swap
    · simp [hv]
    subst hv
    by_cases h1 : X.2.2 i = X'.2.2 i' ∧ X.2.2 i ≠ none
    swap
    · simp [val_eq_zero f h1]
    by_cases h2 : Y.2.2 j = Y'.2.2 j' ∧ Y.2.2 j ≠ none
    swap
    · simp [val_eq_zero g h2]
    by_cases h3 : Z.2.2 l = Z'.2.2 l' ∧ Z.2.2 l ≠ none
    swap
    · simp [val_eq_zero h h3]
    rw [← h1.1, ← h2.1, ← h3.1]
    by_cases hadm : adm N F (X.2.2 i) (Y.2.2 j) (Z.2.2 l) v x y = 0
    · simp [hadm]
    · obtain ⟨e1, e2, e3, e4⟩ := adm_labels N hadm
      simp only [and_self, if_true, e1, e2, e3, e4, ne_eq, not_false_eq_true]
      ring
  · rintro ⟨a, ⟨b, c, y1⟩, v1⟩ hm
    rw [assocHom_val, tensorHom_val, tensorHom_val, assocMat_apply, tensorMat_apply,
      tensorMat_apply]
    by_cases hα : i = a ∧ j = b ∧ l = c ∧ v = v1
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := hα
      by_cases hy : y1 = y
      · subst hy
        exact absurd rfl hm
      · simp [hy]
    · rw [if_neg hα, zero_mul]
  · rintro ⟨⟨a, b, x1⟩, c, v1⟩ hm
    rw [assocHom_val, tensorHom_val, tensorHom_val, assocMat_apply, tensorMat_apply,
      tensorMat_apply]
    by_cases hα : a = i' ∧ b = j' ∧ c = l' ∧ v1 = v'
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := hα
      by_cases hx : x = x1
      · subst hx
        exact absurd rfl hm
      · simp [hx]
    · rw [if_neg hα, mul_zero]

end FusionMat
