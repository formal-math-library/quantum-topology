/-
In the matrix model `Canon.FusionMat.Basic`: the unit morphisms are natural, they are mutually
inverse when the unit label is a unit for the fusion rules, and they satisfy the triangle
identity when the F-symbols are normalised.
-/
import Canon.Lemmas.FusionMat.Associator
import Canon.Lemmas.FusionMat.Channel

universe u v

open CategoryTheory

namespace FusionMat

open scoped Classical

variable {k : Type v} [CommRing k] {S : Type u}

attribute [local instance] Obj.fintype

variable [Fintype S] [DecidableEq S] (N : S → S → S → Prop) [∀ s t u, Decidable (N s t u)]
variable {F : S → S → S → S → S → S → k} {e : S}

/-- The entries of the unit morphism `𝟙 ⊗ X ⟶ X`. -/
theorem lUnitorHom_val (e : S) (X : Obj k S) (a : (unitObj (k := k) e).1) (i : X.1) (u : S)
    (i' : X.1) :
    (lUnitorHom N e X).1 (a, i, u) i' = if i = i' ∧ X.2.2 i = some u ∧ N e u u then 1 else 0 :=
  rfl

/-- The entries of the unit morphism `X ⟶ 𝟙 ⊗ X`. -/
theorem lUnitorInv_val (e : S) (X : Obj k S) (a : (unitObj (k := k) e).1) (i : X.1) (u : S)
    (i' : X.1) :
    (lUnitorInv N e X).1 i' (a, i, u) = if i = i' ∧ X.2.2 i = some u ∧ N e u u then 1 else 0 :=
  rfl

/-- The entries of the unit morphism `X ⊗ 𝟙 ⟶ X`. -/
theorem rUnitorHom_val (e : S) (X : Obj k S) (a : (unitObj (k := k) e).1) (i : X.1) (u : S)
    (i' : X.1) :
    (rUnitorHom N e X).1 (i, a, u) i' = if i = i' ∧ X.2.2 i = some u ∧ N u e u then 1 else 0 :=
  rfl

/-- The entries of the unit morphism `X ⟶ X ⊗ 𝟙`. -/
theorem rUnitorInv_val (e : S) (X : Obj k S) (a : (unitObj (k := k) e).1) (i : X.1) (u : S)
    (i' : X.1) :
    (rUnitorInv N e X).1 i' (i, a, u) = if i = i' ∧ X.2.2 i = some u ∧ N u e u then 1 else 0 :=
  rfl

/-- The unit morphism `𝟙 ⊗ X ⟶ X` followed by its inverse is the identity. -/
theorem lUnitorHom_lUnitorInv (hl : ∀ s u, N e s u ↔ s = u) (X : Obj k S) :
    lUnitorHom N e X ≫ lUnitorInv N e X = 𝟙 (tensorObj N (unitObj e) X) := by
  apply hom_ext
  rintro ⟨a, i, u⟩ ⟨a', i', u'⟩
  obtain rfl : a = a' := rfl
  rw [comp_val, id_val, tensorObj_lbl, unitObj_lbl, Fintype.sum_eq_single i]
  · rw [lUnitorHom_val, lUnitorInv_val]
    by_cases hi : i' = i
    · subst hi
      rcases hX : X.2.2 i' with _ | s
      · simp [tensorLabel]
      · by_cases hu : u = u'
        · subst hu
          by_cases hs : s = u <;> simp [tensorLabel, hl, hs]
        · by_cases hs : s = u
          · subst hs
            simp [hu]
          · simp [hs, hu]
    · have : ¬i = i' := fun h => hi h.symm
      simp [hi, this]
  · intro j hj
    rw [lUnitorHom_val, if_neg (fun h => hj h.1.symm), zero_mul]

/-- The inverse unit morphism `X ⟶ 𝟙 ⊗ X` followed by the unit morphism is the identity. -/
theorem lUnitorInv_lUnitorHom (hl : ∀ s u, N e s u ↔ s = u) (X : Obj k S) :
    lUnitorInv N e X ≫ lUnitorHom N e X = 𝟙 X := by
  apply hom_ext
  intro i' i''
  rw [comp_val, id_val]
  rcases hX : X.2.2 i' with _ | s
  · rw [if_neg (fun h => h.2 rfl)]
    refine Finset.sum_eq_zero ?_
    rintro ⟨a, i, u⟩ -
    rw [lUnitorInv_val, if_neg, zero_mul]
    rintro ⟨rfl, h, -⟩
    rw [hX] at h
    exact absurd h (by simp)
  · rw [Fintype.sum_eq_single (star e, i', s)]
    · rw [lUnitorInv_val, lUnitorHom_val]
      simp [hX, hl]
    · rintro ⟨a, i, u⟩ hm
      rw [lUnitorInv_val, if_neg, zero_mul]
      rintro ⟨rfl, h, -⟩
      rw [hX] at h
      exact hm (by rw [Option.some.inj h, eq_star a])

/-- The unit morphism `X ⊗ 𝟙 ⟶ X` followed by its inverse is the identity. -/
theorem rUnitorHom_rUnitorInv (hr : ∀ s u, N s e u ↔ s = u) (X : Obj k S) :
    rUnitorHom N e X ≫ rUnitorInv N e X = 𝟙 (tensorObj N X (unitObj e)) := by
  apply hom_ext
  rintro ⟨i, a, u⟩ ⟨i', a', u'⟩
  obtain rfl : a = a' := rfl
  rw [comp_val, id_val, tensorObj_lbl, unitObj_lbl, Fintype.sum_eq_single i]
  · rw [rUnitorHom_val, rUnitorInv_val]
    by_cases hi : i' = i
    · subst hi
      rcases hX : X.2.2 i' with _ | s
      · simp [tensorLabel]
      · by_cases hu : u = u'
        · subst hu
          by_cases hs : s = u <;> simp [tensorLabel, hr, hs]
        · by_cases hs : s = u
          · subst hs
            simp [hu]
          · simp [hs, hu]
    · have : ¬i = i' := fun h => hi h.symm
      simp [hi, this]
  · intro j hj
    rw [rUnitorHom_val, if_neg (fun h => hj h.1.symm), zero_mul]

/-- The inverse unit morphism `X ⟶ X ⊗ 𝟙` followed by the unit morphism is the identity. -/
theorem rUnitorInv_rUnitorHom (hr : ∀ s u, N s e u ↔ s = u) (X : Obj k S) :
    rUnitorInv N e X ≫ rUnitorHom N e X = 𝟙 X := by
  apply hom_ext
  intro i' i''
  rw [comp_val, id_val]
  rcases hX : X.2.2 i' with _ | s
  · rw [if_neg (fun h => h.2 rfl)]
    refine Finset.sum_eq_zero ?_
    rintro ⟨i, a, u⟩ -
    rw [rUnitorInv_val, if_neg, zero_mul]
    rintro ⟨rfl, h, -⟩
    rw [hX] at h
    exact absurd h (by simp)
  · rw [Fintype.sum_eq_single (i', star e, s)]
    · rw [rUnitorInv_val, rUnitorHom_val]
      simp [hX, hr]
    · rintro ⟨i, a, u⟩ hm
      rw [rUnitorInv_val, if_neg, zero_mul]
      rintro ⟨rfl, h, -⟩
      rw [hX] at h
      exact hm (by rw [Option.some.inj h, eq_star a])

/-- The unit morphisms `𝟙 ⊗ X ⟶ X` are natural. -/
theorem lUnitorHom_naturality (e : S) {X Y : Obj k S} (f : X ⟶ Y) :
    tensorHom N (𝟙 (unitObj e)) f ≫ lUnitorHom N e Y = lUnitorHom N e X ≫ f := by
  apply hom_ext
  rintro ⟨a, i, u⟩ j'
  rw [comp_val, comp_val, Fintype.sum_eq_single (a, j', u), Fintype.sum_eq_single i]
  · rw [tensorHom_val, tensorMat_apply, id_val, lUnitorHom_val, lUnitorHom_val]
    by_cases h : X.2.2 i = Y.2.2 j' ∧ X.2.2 i ≠ none
    · obtain ⟨h1, h2⟩ := h
      rw [← h1]
      rcases hX : X.2.2 i with _ | s
      · exact absurd hX h2
      · by_cases hs : s = u
        · subst hs
          by_cases hN : N e s s <;> simp [tensorLabel, hN, unitObj_lbl]
        · simp [hs]
    · simp [val_eq_zero f h]
  · intro i1 hi1
    rw [lUnitorHom_val, if_neg (fun h => hi1 h.1.symm), zero_mul]
  · rintro ⟨a1, j1, u1⟩ hm
    rw [tensorHom_val, tensorMat_apply, lUnitorHom_val]
    by_cases h1 : u = u1
    · by_cases h2 : j1 = j'
      · subst h1 h2
        exact absurd rfl hm
      · simp [h2]
    · simp [h1]

/-- The unit morphisms `X ⊗ 𝟙 ⟶ X` are natural. -/
theorem rUnitorHom_naturality (e : S) {X Y : Obj k S} (f : X ⟶ Y) :
    tensorHom N f (𝟙 (unitObj e)) ≫ rUnitorHom N e Y = rUnitorHom N e X ≫ f := by
  apply hom_ext
  rintro ⟨i, a, u⟩ j'
  rw [comp_val, comp_val, Fintype.sum_eq_single (j', a, u), Fintype.sum_eq_single i]
  · rw [tensorHom_val, tensorMat_apply, id_val, rUnitorHom_val, rUnitorHom_val]
    by_cases h : X.2.2 i = Y.2.2 j' ∧ X.2.2 i ≠ none
    · obtain ⟨h1, h2⟩ := h
      rw [← h1]
      rcases hX : X.2.2 i with _ | s
      · exact absurd hX h2
      · by_cases hs : s = u
        · subst hs
          by_cases hN : N s e s <;> simp [tensorLabel, hN, unitObj_lbl]
        · simp [hs]
    · simp [val_eq_zero f h]
  · intro i1 hi1
    rw [rUnitorHom_val, if_neg (fun h => hi1 h.1.symm), zero_mul]
  · rintro ⟨j1, a1, u1⟩ hm
    rw [tensorHom_val, tensorMat_apply, rUnitorHom_val]
    by_cases h1 : u = u1
    · by_cases h2 : j1 = j'
      · subst h1 h2
        exact absurd rfl hm
      · simp [h2]
    · simp [h1]

/-- The triangle identity for the associativity and unit morphisms of the matrix model. -/
theorem triangle (hN : FSymbol.Normalized N e F) (hl : ∀ s u, N e s u ↔ s = u)
    (hr : ∀ s u, N s e u ↔ s = u) (X Y : Obj k S) :
    assocHom N F X (unitObj e) Y ≫ tensorHom N (𝟙 X) (lUnitorHom N e Y) =
      tensorHom N (rUnitorHom N e X) (𝟙 Y) := by
  apply hom_ext
  rintro ⟨⟨i, a, x⟩, j, v⟩ ⟨i', j', v'⟩
  rw [tensorHom_val N (rUnitorHom N e X) (𝟙 Y), tensorMat_apply, rUnitorHom_val, id_val,
    tensorObj_lbl, unitObj_lbl, comp_val]
  rcases hY : Y.2.2 j with _ | t
  · rw [Finset.sum_eq_zero]
    · simp
    · rintro ⟨i1, ⟨a1, j1, y⟩, v1⟩ -
      rw [assocHom_val, assocMat_apply, tensorHom_val, tensorMat_apply, lUnitorHom_val]
      by_cases h : i = i1 ∧ a = a1 ∧ j = j1 ∧ v = v1
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        simp [hY, adm_none_right]
      · rw [if_neg h, zero_mul]
  · rw [Fintype.sum_eq_single (i, (a, j, t), v)]
    · rw [assocHom_val, assocMat_apply, tensorHom_val, tensorMat_apply, lUnitorHom_val, id_val,
        tensorObj_lbl, hY]
      rcases hX : X.2.2 i with _ | s
      · simp [adm_none_left]
      · by_cases hi : i = i'
        swap
        · simp [hi]
        by_cases hj : j = j'
        swap
        · simp [hj]
        by_cases hv : v = v'
        swap
        · simp [hv]
        by_cases hs : s = x
        swap
        · simp [adm, tensorLabel, hl, hr, hs, unitObj_lbl]
        subst hi hj hv hs
        by_cases hst : N s t v
        · simp [adm, tensorLabel, hl, hr, hst, hN s t v hst, unitObj_lbl]
        · simp [adm, tensorLabel, hl, hr, hst, unitObj_lbl]
    · rintro ⟨i1, ⟨a1, j1, y⟩, v1⟩ hm
      rw [assocHom_val, assocMat_apply, tensorHom_val, tensorMat_apply, lUnitorHom_val]
      by_cases h : i = i1 ∧ a = a1 ∧ j = j1 ∧ v = v1
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        by_cases hy : y = t
        · subst hy
          exact absurd rfl hm
        · have : ¬t = y := fun h => hy h.symm
          simp [hY, this]
      · rw [if_neg h, zero_mul]

end FusionMat
