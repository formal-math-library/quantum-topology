import Canon.Lemmas.InfinityCat.Operators.Combine

/-!
# Tensor product, associator, unitors and braiding of a category of operators

The tensor product of maps and the structure isomorphisms are each the only morphism that agrees
with a combination of operations.  Here are the morphisms and their equations on combinations.

## Main results

* `InfinityCat.Operators.combine_tensorMap`, `InfinityCat.Operators.combine_assocIso`,
  `InfinityCat.Operators.combine_unitLeft`, `InfinityCat.Operators.combine_unitRight`,
  `InfinityCat.Operators.combine_swap`: the equations.
-/

universe w u v

open CategoryTheory

namespace InfinityCat

namespace Operators

variable {E : Type u} [Category.{v} E] {P : E ⥤ FinPtd.{w}}

@[simp, reassoc]
theorem colourHom_comp_val {x y z : Colour P} (u : x ⟶ y) (v : y ⟶ z) :
    (u ≫ v).1 = u.1 ≫ v.1 :=
  rfl

@[simp]
theorem colourHom_id_val (x : Colour P) : (𝟙 x : x ⟶ x).1 = 𝟙 x.1 :=
  rfl

/-- The selection of an identity is the identity, so that it meets no other. -/
theorem disjoint_noPoint_selection {a : E} {x : Colour P} (hP : IsOperatorCategory P)
    (f : a ⟶ x.1) : Disjoint (selection (unitOp hP a)) (selection f) := by
  rw [selection_unitOp]
  exact disjoint_noPoint_left _

/-- The operation to the unit meets no other. -/
theorem disjoint_selection_noPoint {a : E} {x : Colour P} (hP : IsOperatorCategory P)
    (f : a ⟶ x.1) : Disjoint (selection f) (selection (unitOp hP a)) := by
  rw [selection_unitOp]
  exact disjoint_noPoint_right _

variable (hP : IsOperatorCategory P)

theorem disjoint_pairProj (x y : Colour P) :
    Disjoint (selection (pairFst hP x y))
      (selection (pairSnd hP x y)) := by
  obtain ⟨ha, hπ⟩ := pairObj_spec hP x y
  have h := fun i => selection_proj (x := ![x, y]) hπ ha i
  exact (congrArg₂ Disjoint (h 0) (h 1)).mpr ((disjoint_rho (by decide)).comp _)

/-- The coCartesian arrow to the tensor product is the combination of the projections. -/
theorem combine_pairProj (x y : Colour P)
    (H : Disjoint (selection (pairFst hP x y))
      (selection (pairSnd hP x y))) :
    combine hP (pairFst hP x y) (pairSnd hP x y) H = mul hP x y :=
  (combine_eq hP H (Category.id_comp _) (Category.id_comp _)).trans (Category.id_comp _)

/-- The tensor product of two maps. -/
noncomputable def tensorMap {x x' y y' : Colour P} (u : x ⟶ x') (v : y ⟶ y') :
    tensorColour hP x y ⟶ tensorColour hP x' y' :=
  desc (isUniversalArrow_mul hP x y)
    (combine hP (pairFst hP x y ≫ u.1) (pairSnd hP x y ≫ v.1)
      (by simpa using disjoint_pairProj hP x y))
    (by
      rw [selection_combine, selection_mul]
      congr 1 <;> exact (selection_comp_colourHom _ _).symm)

/-- The tensor product of maps acts on combinations componentwise. -/
@[reassoc]
theorem combine_tensorMap {a : E} {x x' y y' : Colour P} (f : a ⟶ x.1) (g : a ⟶ y.1)
    (H : Disjoint (selection f) (selection g)) (u : x ⟶ x') (v : y ⟶ y') :
    combine hP f g H ≫ (tensorMap hP u v).1 =
      combine hP (f ≫ u.1) (g ≫ v.1) (by simpa using H) := by
  obtain ⟨e₀, e₁⟩ := (exists_pairing hP f g H).choose_spec
  rw [combine, Category.assoc, tensorMap, fac_desc, comp_combine]
  exact combine_congr hP ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ u.1) e₀))
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ v.1) e₁)) _

/-- Morphisms out of a tensor product are equal if they agree on the universal combination. -/
theorem tensorColour_hom_ext {x y z : Colour P} {u v : tensorColour hP x y ⟶ z}
    (h : combine hP (pairFst hP x y) (pairSnd hP x y)
        (disjoint_pairProj hP x y) ≫ u.1 =
      combine hP (pairFst hP x y) (pairSnd hP x y)
        (disjoint_pairProj hP x y) ≫ v.1) : u = v := by
  rw [combine_pairProj] at h
  exact colourHom_ext (isUniversalArrow_mul hP x y) h

/-- The tuple of three objects. -/
noncomputable def tripleObj (x y z : Colour P) : E :=
  (hP.exists_tuple (fun i : Fin 3 => (![x, y, z] i).1) fun i => (![x, y, z] i).2).choose

/-- The projections of the triple. -/
noncomputable def tripleProj (x y z : Colour P) (i : Fin 3) :
    tripleObj hP x y z ⟶ (![x, y, z] i).1 :=
  (hP.exists_tuple (fun i : Fin 3 => (![x, y, z] i).1)
    fun i => (![x, y, z] i).2).choose_spec.choose i

theorem tripleObj_spec (x y z : Colour P) :
    P.obj (tripleObj hP x y z) = FinPtd.of 3 ∧ IsOperatorTuple P (tripleProj hP x y z) :=
  (hP.exists_tuple (fun i : Fin 3 => (![x, y, z] i).1)
    fun i => (![x, y, z] i).2).choose_spec.choose_spec

/-- The first projection of a triple. -/
noncomputable def tripleFst (x y z : Colour P) : tripleObj hP x y z ⟶ x.1 :=
  tripleProj hP x y z 0

/-- The middle projection of a triple. -/
noncomputable def tripleMid (x y z : Colour P) : tripleObj hP x y z ⟶ y.1 :=
  tripleProj hP x y z 1

/-- The last projection of a triple. -/
noncomputable def tripleLast (x y z : Colour P) : tripleObj hP x y z ⟶ z.1 :=
  tripleProj hP x y z 2

theorem disjoint_tripleProj (x y z : Colour P) {i j : Fin 3} (h : i ≠ j) :
    Disjoint (selection (tripleProj hP x y z i)) (selection (tripleProj hP x y z j)) := by
  obtain ⟨ha, hπ⟩ := tripleObj_spec hP x y z
  rw [selection_proj (x := ![x, y, z]) hπ ha i, selection_proj (x := ![x, y, z]) hπ ha j]
  exact (disjoint_rho h).comp _

theorem disjoint_tripleFst_tripleMid (x y z : Colour P) :
    Disjoint (selection (tripleFst hP x y z)) (selection (tripleMid hP x y z)) :=
  disjoint_tripleProj hP x y z (i := 0) (j := 1) (by decide)

theorem disjoint_tripleFst_tripleLast (x y z : Colour P) :
    Disjoint (selection (tripleFst hP x y z)) (selection (tripleLast hP x y z)) :=
  disjoint_tripleProj hP x y z (i := 0) (j := 2) (by decide)

theorem disjoint_tripleMid_tripleLast (x y z : Colour P) :
    Disjoint (selection (tripleMid hP x y z)) (selection (tripleLast hP x y z)) :=
  disjoint_tripleProj hP x y z (i := 1) (j := 2) (by decide)

/-- The universal operation to `(x ⊗ y) ⊗ z`. -/
noncomputable def bracketLeft (x y z : Colour P) :
    tripleObj hP x y z ⟶ (tensorColour hP (tensorColour hP x y) z).1 :=
  combine hP (combine hP (tripleFst hP x y z) (tripleMid hP x y z)
      (disjoint_tripleFst_tripleMid hP x y z)) (tripleLast hP x y z) (by
      rw [selection_combine, disjoint_union_left]
      exact ⟨disjoint_tripleFst_tripleLast hP x y z, disjoint_tripleMid_tripleLast hP x y z⟩)

/-- The universal operation to `x ⊗ (y ⊗ z)`. -/
noncomputable def bracketRight (x y z : Colour P) :
    tripleObj hP x y z ⟶ (tensorColour hP x (tensorColour hP y z)).1 :=
  combine hP (tripleFst hP x y z) (combine hP (tripleMid hP x y z) (tripleLast hP x y z)
      (disjoint_tripleMid_tripleLast hP x y z)) (by
      rw [selection_combine, disjoint_union_right]
      exact ⟨disjoint_tripleFst_tripleMid hP x y z, disjoint_tripleFst_tripleLast hP x y z⟩)

/-- The associator. -/
noncomputable def assocIso (x y z : Colour P) :
    tensorColour hP (tensorColour hP x y) z ≅ tensorColour hP x (tensorColour hP y z) :=
  descIso (f := bracketLeft hP x y z) (g := bracketRight hP x y z)
    (isUniversalArrow_combine hP _ (isUniversalArrow_combine hP _
      ((tripleObj_spec hP x y z).2.isUniversalArrow 0)
      ((tripleObj_spec hP x y z).2.isUniversalArrow 1))
      ((tripleObj_spec hP x y z).2.isUniversalArrow 2))
    (isUniversalArrow_combine hP _ ((tripleObj_spec hP x y z).2.isUniversalArrow 0)
      (isUniversalArrow_combine hP _ ((tripleObj_spec hP x y z).2.isUniversalArrow 1)
        ((tripleObj_spec hP x y z).2.isUniversalArrow 2)))
    (by simp [bracketLeft, bracketRight, union_assoc])

theorem bracketLeft_assocIso (x y z : Colour P) :
    bracketLeft hP x y z ≫ (assocIso hP x y z).hom.1 = bracketRight hP x y z := by
  simp only [assocIso, descIso]
  exact fac_desc

/-- The associator rebrackets combinations. -/
@[reassoc]
theorem combine_assocIso {a : E} {x y z : Colour P} (f : a ⟶ x.1) (g : a ⟶ y.1) (h : a ⟶ z.1)
    (H₁ : Disjoint (selection f) (selection g))
    (H₂ : Disjoint (selection (combine hP f g H₁)) (selection h)) :
    combine hP (combine hP f g H₁) h H₂ ≫ (assocIso hP x y z).hom.1 =
      combine hP f (combine hP g h (disjoint_union_left.1 (selection_combine hP f g H₁ ▸ H₂)).2)
        (by
          rw [selection_combine, disjoint_union_right]
          exact ⟨H₁, (disjoint_union_left.1 (selection_combine hP f g H₁ ▸ H₂)).1⟩) := by
  obtain ⟨hfh, hgh⟩ := disjoint_union_left.1 (selection_combine hP f g H₁ ▸ H₂)
  obtain ⟨q, hq⟩ := exists_into_tuple hP (tripleObj_spec hP x y z).2 (tripleObj_spec hP x y z).1
    (Fin.cons (α := fun i : Fin 3 => a ⟶ (![x, y, z] i).1) f
      (Fin.cons g (Fin.cons h fun i => i.elim0))) (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl hij
        | exact H₁ | exact H₁.symm | exact hfh | exact hfh.symm | exact hgh | exact hgh.symm)
  have e₁ : q ≫ bracketLeft hP x y z = combine hP (combine hP f g H₁) h H₂ :=
    (comp_combine hP _ _ _ _).trans (combine_congr hP ((comp_combine hP _ _ _ _).trans
      (combine_congr hP (hq 0) (hq 1) _)) (hq 2) _)
  have e₂ : q ≫ bracketRight hP x y z = combine hP f (combine hP g h hgh) (by
      rw [selection_combine, disjoint_union_right]; exact ⟨H₁, hfh⟩) :=
    (comp_combine hP _ _ _ _).trans (combine_congr hP (hq 0) ((comp_combine hP _ _ _ _).trans
      (combine_congr hP (hq 1) (hq 2) _)) _)
  rw [← e₁, ← e₂, Category.assoc]
  exact congrArg (q ≫ ·) (bracketLeft_assocIso hP x y z)

/-- The left unitor. -/
noncomputable def unitLeft (x : Colour P) : tensorColour hP (unitColour hP) x ≅ x :=
  (descIso (y := tensorColour hP (unitColour hP) x)
    (f := 𝟙 x.1) (g := combine hP (unitOp hP x.1) (y := x) (𝟙 x.1)
      (disjoint_noPoint_selection hP _))
    (isUniversalArrow_of_isIso _)
    (isUniversalArrow_combine hP _ (isUniversalArrow_unitOp hP _) (isUniversalArrow_of_isIso _))
    (by simp)).symm

theorem combine_id_unitLeft (x : Colour P) :
    combine hP (unitOp hP x.1) (y := x) (𝟙 x.1) (disjoint_noPoint_selection hP _) ≫
      (unitLeft hP x).hom.1 = 𝟙 x.1 := by
  simp [unitLeft, descIso]

/-- The left unitor removes the operation to the unit. -/
@[reassoc]
theorem combine_unitLeft {a : E} {x : Colour P} (f : a ⟶ x.1)
    (H : Disjoint (selection (unitOp hP a)) (selection f)) :
    combine hP (unitOp hP a) f H ≫ (unitLeft hP x).hom.1 = f := by
  have e : f ≫ combine hP (unitOp hP x.1) (y := x) (𝟙 x.1) (disjoint_noPoint_selection hP _) =
      combine hP (unitOp hP a) f H :=
    (comp_combine hP f _ _ _).trans
      (combine_congr hP (comp_unitOp hP f) (Category.comp_id f) _)
  rw [← e, Category.assoc]
  exact (congrArg (f ≫ ·) (combine_id_unitLeft hP x)).trans (Category.comp_id f)

/-- The right unitor. -/
noncomputable def unitRight (x : Colour P) : tensorColour hP x (unitColour hP) ≅ x :=
  (descIso (y := tensorColour hP x (unitColour hP))
    (f := 𝟙 x.1) (g := combine hP (x := x) (𝟙 x.1) (unitOp hP x.1)
      (disjoint_selection_noPoint hP _))
    (isUniversalArrow_of_isIso _)
    (isUniversalArrow_combine hP _ (isUniversalArrow_of_isIso _) (isUniversalArrow_unitOp hP _))
    (by simp)).symm

theorem combine_id_unitRight (x : Colour P) :
    combine hP (x := x) (𝟙 x.1) (unitOp hP x.1) (disjoint_selection_noPoint hP _) ≫
      (unitRight hP x).hom.1 = 𝟙 x.1 := by
  simp [unitRight, descIso]

/-- The right unitor removes the operation to the unit. -/
@[reassoc]
theorem combine_unitRight {a : E} {x : Colour P} (f : a ⟶ x.1)
    (H : Disjoint (selection f) (selection (unitOp hP a))) :
    combine hP f (unitOp hP a) H ≫ (unitRight hP x).hom.1 = f := by
  have e : f ≫ combine hP (x := x) (𝟙 x.1) (unitOp hP x.1) (disjoint_selection_noPoint hP _) =
      combine hP f (unitOp hP a) H :=
    (comp_combine hP f _ _ _).trans
      (combine_congr hP (Category.comp_id f) (comp_unitOp hP f) _)
  rw [← e, Category.assoc]
  exact (congrArg (f ≫ ·) (combine_id_unitRight hP x)).trans (Category.comp_id f)

/-- The braiding, as a morphism. -/
noncomputable def swapHom (x y : Colour P) : tensorColour hP x y ⟶ tensorColour hP y x :=
  desc (isUniversalArrow_mul hP x y)
    (combine hP (pairSnd hP x y) (pairFst hP x y)
      (disjoint_pairProj hP x y).symm)
    (by rw [selection_combine, selection_mul, union_comm])

/-- The braiding exchanges the operations of a combination. -/
@[reassoc]
theorem combine_swap {a : E} {x y : Colour P} (f : a ⟶ x.1) (g : a ⟶ y.1)
    (H : Disjoint (selection f) (selection g)) :
    combine hP f g H ≫ (swapHom hP x y).1 = combine hP g f H.symm := by
  obtain ⟨e₀, e₁⟩ := (exists_pairing hP f g H).choose_spec
  rw [combine, Category.assoc, swapHom, fac_desc, comp_combine]
  exact combine_congr hP e₁ e₀ _

end Operators

end InfinityCat
