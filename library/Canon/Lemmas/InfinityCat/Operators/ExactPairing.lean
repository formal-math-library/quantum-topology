import Canon.Lemmas.InfinityCat.Operators.DualPair

/-!
# Exact pairings give dual pairs

An exact pairing in the symmetric monoidal category of a category of operators gives a dual pair:
the witnesses are the chosen tuples and the combinations of their projections.  So duals in the
homotopy category can be moved along monoidal functors, tensored and retracted, and read back.

## Main results

* `InfinityCat.Operators.isDualPair_of_exactPairing`: an exact pairing gives a dual pair.
-/

universe w u v

open CategoryTheory MonoidalCategory

namespace InfinityCat

namespace Operators

variable {E : Type u} [Category.{v} E] {P : E ⥤ FinPtd.{w}}

section

variable (hP : IsOperatorCategory P)

theorem selection_pairFst (x y : Colour P) :
    selection (pairFst hP x y) = eqToHom (pairObj_spec hP x y).1 ≫ FinPtd.rho.{w} 2 0 :=
  selection_proj (x := ![x, y]) (pairObj_spec hP x y).2 (pairObj_spec hP x y).1 0

theorem selection_pairSnd (x y : Colour P) :
    selection (pairSnd hP x y) = eqToHom (pairObj_spec hP x y).1 ≫ FinPtd.rho.{w} 2 1 :=
  selection_proj (x := ![x, y]) (pairObj_spec hP x y).2 (pairObj_spec hP x y).1 1

@[simp]
theorem comp_noPoint {m m' : FinPtd.{w}} (χ : m' ⟶ m) : χ ≫ noPoint m = noPoint m' := by
  funext k
  change (χ k).bind (fun _ => none) = none
  simp

/-- The witnesses of a zigzag for a triangle identity, on the chosen tuples. -/
theorem isZigzag_of_triangle (X Y : Colour P) {T : Colour P} (eT : T ≅ tensorColour hP X Y)
    (η' : unitColour hP ⟶ tensorColour hP X Y)
    (ε' : tensorColour hP Y X ⟶ unitColour hP)
    (tri : tensorMap hP η' (𝟙 X) ≫ (assocIso hP X Y X).hom ≫ tensorMap hP (𝟙 X) ε' =
      (unitLeft hP X).hom ≫ (unitRight hP X).inv)
    {c : pairObj hP X Y ⟶ T.1} (hc : c ≫ eT.hom.1 = mul hP X Y)
    {η : emptyObj hP ⟶ T.1} (hη : η ≫ eT.hom.1 = unitOp hP _ ≫ η'.1)
    {ε : pairObj hP Y X ⟶ (unitColour hP).1} (hε : ε = mul hP Y X ≫ ε'.1) :
    IsZigzag P (unitOp hP (emptyObj hP))
      (Fin.cons (α := fun i : Fin 2 => pairObj hP X Y ⟶ ![X.1, Y.1] i) (pairFst hP X Y)
        (Fin.cons (pairSnd hP X Y) fun i => i.elim0))
      (Fin.cons (α := fun i : Fin 2 => pairObj hP Y X ⟶ ![Y.1, X.1] i) (pairFst hP Y X)
        (Fin.cons (pairSnd hP Y X) fun i => i.elim0))
      c η ε := by
  subst hε
  obtain ⟨hw, hω⟩ := tripleObj_spec hP X Y X
  let ω₀ := tripleFst hP X Y X
  let ω₁ := tripleMid hP X Y X
  let ω₂ := tripleLast hP X Y X
  have sω : ∀ i : Fin 3, selection (tripleProj hP X Y X i) =
      eqToHom hw ≫ FinPtd.rho.{w} 3 i :=
    fun i => selection_proj (x := ![X, Y, X]) hω hw i
  have d₀₁ := disjoint_tripleFst_tripleMid hP X Y X
  have d₁₂ := disjoint_tripleMid_tripleLast hP X Y X
  have d₀₂ := disjoint_tripleFst_tripleLast hP X Y X
  obtain ⟨e, he₀, he₁⟩ := exists_pairing hP ω₀ ω₁ d₀₁
  obtain ⟨e', he'₀, he'₁⟩ := exists_pairing hP ω₁ ω₂ d₁₂
  have Ha' : Disjoint (selection (combine hP ω₀ ω₁ d₀₁)) (selection ω₂) := by
    rw [selection_combine, disjoint_union_left]; exact ⟨d₀₂, d₁₂⟩
  have hcT : combine hP ω₀ ω₁ d₀₁ ≫ eT.inv.1 = e ≫ c := by
    rw [combine_eq hP d₀₁ he₀ he₁, Category.assoc, ← hc, Category.assoc, ← colourHom_comp_val,
      Iso.hom_inv_id, colourHom_id_val, Category.comp_id]
  have Ha : Disjoint (selection (combine hP ω₀ ω₁ d₀₁ ≫ eT.inv.1)) (selection ω₂) := by
    rw [selection_comp_colourHom]; exact Ha'
  obtain ⟨a, ha₀, ha₁⟩ := exists_pairing hP (combine hP ω₀ ω₁ d₀₁ ≫ eT.inv.1) ω₂ Ha
  have Hb : Disjoint (selection ω₀) (selection (combine hP ω₁ ω₂ d₁₂ ≫ ε'.1)) := by
    rw [selection_comp_colourHom, selection_combine, disjoint_union_right]; exact ⟨d₀₁, d₀₂⟩
  obtain ⟨b, hb₀, hb₁⟩ := exists_pairing hP ω₀ (combine hP ω₁ ω₂ d₁₂ ≫ ε'.1) Hb
  let o : X.1 ⟶ emptyObj hP := (existsUnique_toEmpty hP X.1).choose
  have Hι : Disjoint (selection (x := X) (𝟙 X.1)) (selection (unitOp hP X.1)) :=
    disjoint_selection_noPoint hP _
  obtain ⟨ι, hι₀, hι₁⟩ := exists_pairing hP (x := X) (𝟙 X.1) (unitOp hP X.1) Hι
  have Hj : Disjoint (selection (unitOp hP X.1 ≫ η'.1)) (selection (x := X) (𝟙 X.1)) := by
    rw [selection_comp_colourHom]; exact disjoint_noPoint_selection hP _
  have Hj' : Disjoint (selection (o ≫ η)) (selection (x := X) (𝟙 X.1)) := by
    have e : selection (o ≫ η) = selection ((o ≫ η) ≫ eT.hom.1) :=
      (selection_comp_colourHom _ _).symm
    rw [e, Category.assoc, hη, ← Category.assoc, comp_unitOp]
    exact Hj
  obtain ⟨j, hj₀, hj₁⟩ := exists_pairing hP (x := T) (y := X) (o ≫ η) (𝟙 X.1) Hj'
  have idsel : selection (x := X) (𝟙 X.1) =
      eqToHom X.2 ≫ (show FinPtd.of.{w} 1 ⟶ FinPtd.of 1 from 𝟙 _) := by simp [selection]
  have key : combine hP (combine hP ω₀ ω₁ d₀₁ ≫ eT.inv.1) ω₂ Ha ≫
      (tensorMap hP eT.hom (𝟙 X) ≫ (assocIso hP X Y X).hom ≫ tensorMap hP (𝟙 X) ε' ≫ (unitRight hP X).hom).1 =
      combine hP ω₀ (combine hP ω₁ ω₂ d₁₂ ≫ ε'.1) Hb ≫ (unitRight hP X).hom.1 := by
    have hinv : eT.inv.1 ≫ eT.hom.1 = 𝟙 (tensorColour hP X Y).1 := by
      rw [← colourHom_comp_val, Iso.inv_hom_id]; rfl
    simp [combine_assocIso_assoc, combine_tensorMap_assoc, hinv]
  refine ⟨tripleObj hP X Y X, pairObj hP T X, pairObj hP X (unitColour hP),
    Fin.cons (α := fun i : Fin 3 => tripleObj hP X Y X ⟶ ![X.1, Y.1, X.1] i) ω₀
      (Fin.cons ω₁ (Fin.cons ω₂ fun i => i.elim0)),
    Fin.cons (α := fun i : Fin 2 => pairObj hP T X ⟶ ![T.1, X.1] i) (pairFst hP T X)
      (Fin.cons (pairSnd hP T X) fun i => i.elim0),
    Fin.cons (α := fun i : Fin 2 => pairObj hP X (unitColour hP) ⟶ ![X.1, (unitColour hP).1] i)
      (pairFst hP X (unitColour hP)) (Fin.cons (pairSnd hP X (unitColour hP)) fun i => i.elim0),
    e, e', a, b, o, ι, j, mul hP X (unitColour hP) ≫ (unitRight hP X).hom.1,
    mul hP T X ≫
      (tensorMap hP eT.hom (𝟙 X) ≫ (assocIso hP X Y X).hom ≫ tensorMap hP (𝟙 X) ε' ≫ (unitRight hP X).hom).1,
    ⟨?_, ?_, ?_⟩, ⟨?_, he₀, he₁⟩, ⟨?_, he'₀, he'₁⟩, ⟨?_, ?_, ha₁⟩, ⟨?_, hb₀, ?_⟩, ?_,
    ⟨?_, hι₀, ?_⟩, ⟨?_, ?_, hj₁⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro i; fin_cases i
    exacts [hω 0, hω 1, hω 2]
  · intro i; fin_cases i
    exacts [(pairObj_spec hP T X).2 0, (pairObj_spec hP T X).2 1]
  · intro i; fin_cases i
    exacts [(pairObj_spec hP X (unitColour hP)).2 0, (pairObj_spec hP X (unitColour hP)).2 1]
  · refine isHomLift_of_components (x := ![X, Y]) (pairObj_spec hP X Y).2
      (pairObj_spec hP X Y).1 hw e fun i => ?_
    fin_cases i
    · refine (congrArg selection he₀).trans ((sω 0).trans ?_)
      congr 1
      funext (l : Fin 3)
      fin_cases l <;> rfl
    · refine (congrArg selection he₁).trans ((sω 1).trans ?_)
      congr 1
      funext (l : Fin 3)
      fin_cases l <;> rfl
  · refine isHomLift_of_components (x := ![Y, X]) (pairObj_spec hP Y X).2
      (pairObj_spec hP Y X).1 hw e' fun i => ?_
    fin_cases i
    · refine (congrArg selection he'₀).trans ((sω 1).trans ?_)
      congr 1
      funext (l : Fin 3)
      fin_cases l <;> rfl
    · refine (congrArg selection he'₁).trans ((sω 2).trans ?_)
      congr 1
      funext (l : Fin 3)
      fin_cases l <;> rfl
  · refine isHomLift_of_components (x := ![T, X]) (pairObj_spec hP T X).2
      (pairObj_spec hP T X).1 hw a fun i => ?_
    fin_cases i
    · refine ((congrArg selection ha₀).trans ((selection_comp_colourHom _ _).trans
        (selection_combine hP _ _ _))).trans ?_
      refine (congrArg₂ union (sω 0) (sω 1)).trans ?_
      rw [← comp_union]
      congr 1
      funext (l : Fin 3)
      fin_cases l <;> rfl
    · refine (congrArg selection ha₁).trans ((sω 2).trans ?_)
      congr 1
      funext (l : Fin 3)
      fin_cases l <;> rfl
  · exact ha₀.trans hcT
  · refine isHomLift_of_components (x := ![X, unitColour hP])
      (pairObj_spec hP X (unitColour hP)).2 (pairObj_spec hP X (unitColour hP)).1 hw b fun i => ?_
    fin_cases i
    · refine (congrArg selection hb₀).trans ((sω 0).trans ?_)
      congr 1
      funext (l : Fin 3)
      fin_cases l <;> rfl
    · refine ((congrArg selection hb₁).trans ((selection_comp_colourHom _ _).trans
        (selection_combine hP _ _ _))).trans ?_
      refine (congrArg₂ union (sω 1) (sω 2)).trans ?_
      rw [← comp_union]
      congr 1
      funext (l : Fin 3)
      fin_cases l <;> rfl
  · refine hb₁.trans ?_
    rw [combine_eq hP d₁₂ he'₀ he'₁, Category.assoc]
  · refine IsHomLift.of_fac' P _ o X.2 (obj_emptyObj hP) ?_
    rw [← cancel_mono (eqToHom (obj_emptyObj hP))]
    funext (l : Fin (P.obj X.1).card)
    exact Subsingleton.elim (α := Option (Fin 0)) _ _
  · refine isHomLift_of_components (x := ![X, unitColour hP])
      (pairObj_spec hP X (unitColour hP)).2 (pairObj_spec hP X (unitColour hP)).1 X.2 ι
      fun i => ?_
    fin_cases i
    · refine (congrArg selection hι₀).trans (idsel.trans ?_)
      congr 1
      funext (l : Fin 1)
      fin_cases l; rfl
    · refine ((congrArg selection hι₁).trans (selection_unitOp hP _)).trans
        ((comp_noPoint (eqToHom X.2)).symm.trans ?_)
      congr 1
      funext (l : Fin 1)
      fin_cases l; rfl
  · exact hι₁.trans (comp_unitOp hP o).symm
  · refine isHomLift_of_components (x := ![T, X]) (pairObj_spec hP T X).2
      (pairObj_spec hP T X).1 X.2 j fun i => ?_
    fin_cases i
    · have e : selection (o ≫ η) = noPoint _ := by
        rw [← selection_comp_colourHom (o ≫ η) eT.hom, Category.assoc, hη, ← Category.assoc,
          comp_unitOp, selection_comp_colourHom, selection_unitOp]
      refine ((congrArg selection hj₀).trans e).trans
        ((comp_noPoint (eqToHom X.2)).symm.trans ?_)
      congr 1
      funext (l : Fin 1)
      fin_cases l; rfl
    · refine (congrArg selection hj₁).trans (idsel.trans ?_)
      congr 1
      funext (l : Fin 1)
      fin_cases l; rfl
  · exact hj₀
  · refine isHomLift_of_selection _ (pairObj_spec hP X (unitColour hP)).1 ?_
    rw [selection_comp_colourHom, selection_mul, selection_pairFst, selection_pairSnd,
      ← comp_union, ← fold_two]
  · rw [← Category.assoc, ← combine_eq hP Hι hι₀ hι₁]
    exact combine_unitRight hP _ _
  · refine isHomLift_of_selection _ (pairObj_spec hP T X).1 ?_
    rw [selection_comp_colourHom, selection_mul, selection_pairFst, selection_pairSnd,
      ← comp_union, ← fold_two]
  · rw [← Category.assoc, ← combine_eq hP Ha ha₀ ha₁, key, ← Category.assoc,
      ← combine_eq hP Hb hb₀ hb₁]
  · rw [← Category.assoc, ← combine_eq hP Hj' hj₀ hj₁]
    have e₁ : (o ≫ η) ≫ eT.hom.1 = unitOp hP X.1 ≫ η'.1 := by
      rw [Category.assoc, hη, ← Category.assoc, comp_unitOp]
    have e : combine hP (unitOp hP X.1 ≫ η'.1) (y := X) (𝟙 X.1) Hj =
        combine hP (unitOp hP X.1) (y := X) (𝟙 X.1) (disjoint_noPoint_selection hP _) ≫
          (tensorMap hP η' (𝟙 X)).1 := by
      rw [combine_tensorMap]; simp
    have tri' : tensorMap hP η' (𝟙 X) ≫ (assocIso hP X Y X).hom ≫ tensorMap hP (𝟙 X) ε' ≫
        (unitRight hP X).hom = (unitLeft hP X).hom := by
      rw [reassoc_of% tri, Iso.inv_hom_id, Category.comp_id]
    rw [colourHom_comp_val, combine_tensorMap_assoc,
      combine_congr hP e₁ (show 𝟙 X.1 ≫ (𝟙 X : X ⟶ X).1 = 𝟙 X.1 from Category.comp_id _), e, Category.assoc, ← colourHom_comp_val,
      tri', combine_unitLeft]

/-- An exact pairing of objects over `{*, 1}` is a dual pair. -/
theorem isDualPair_of_exactPairing (x y : Colours hP) [ExactPairing x y] :
    IsDualPair P x.1 y.1 := by
  let X : Colour P := x
  let Y : Colour P := y
  let η' : unitColour hP ⟶ tensorColour hP X Y := η_ x y
  let ε' : tensorColour hP Y X ⟶ unitColour hP := ε_ x y
  let π₀ := pairFst hP X Y
  let π₁ := pairSnd hP X Y
  let κ₀ := pairFst hP Y X
  let κ₁ := pairSnd hP Y X
  obtain ⟨s, hs₀, hs₁⟩ := exists_pairing hP π₁ π₀ (disjoint_pairProj hP X Y).symm
  obtain ⟨s', hs'₀, hs'₁⟩ := exists_pairing hP κ₁ κ₀ (disjoint_pairProj hP Y X).symm
  have first : tensorMap hP η' (𝟙 X) ≫ (assocIso hP X Y X).hom ≫ tensorMap hP (𝟙 X) ε' =
      (unitLeft hP X).hom ≫ (unitRight hP X).inv := ExactPairing.evaluation_coevaluation x y
  have second' : (η_ x y ≫ (β_ x y).hom) ▷ y ≫ (α_ y x y).hom ≫
      y ◁ ((β_ x y).hom ≫ ε_ x y) = (λ_ y).hom ≫ (ρ_ y).inv := by
    have rotate : (β_ (x ⊗ y) y).hom ≫ (α_ y x y).inv ≫ (β_ (y ⊗ x) y).hom =
        (β_ x y).hom ▷ y ≫ (α_ y x y).hom ≫ y ◁ (β_ x y).hom := swap_rotate hP x y
    rw [MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      ← reassoc_of% rotate]
    rw [← Category.assoc (η_ x y ▷ y), BraidedCategory.braiding_naturality_left, Category.assoc,
      ← BraidedCategory.braiding_naturality_left, reassoc_of% ExactPairing.coevaluation_evaluation]
    simp [braiding_tensorUnit_left]
  let β : tensorColour hP X Y ≅ tensorColour hP Y X :=
    ⟨swapHom hP X Y, swapHom hP Y X, swapHom_swapHom hP X Y, swapHom_swapHom hP Y X⟩
  refine ⟨x.2, y.2, emptyObj hP, (unitColour hP).1, pairObj hP Y X, unitOp hP (emptyObj hP),
    Fin.cons (α := fun i : Fin 2 => pairObj hP Y X ⟶ ![Y.1, X.1] i) κ₀
      (Fin.cons κ₁ fun i => i.elim0),
    mul hP Y X ≫ ε'.1, (tensorColour hP X Y).1, pairObj hP X Y,
    Fin.cons (α := fun i : Fin 2 => pairObj hP X Y ⟶ ![X.1, Y.1] i) π₀
      (Fin.cons π₁ fun i => i.elim0),
    mul hP X Y, unitOp hP (emptyObj hP) ≫ η'.1, s, s', ⟨?_, ?_⟩,
    ?_, ?_, ?_, ?_, ⟨?_, hs₀, hs₁⟩, ⟨?_, hs'₀, hs'₁⟩, ?_, ?_⟩
  · intro i; fin_cases i
    exacts [(pairObj_spec hP X Y).2 0, (pairObj_spec hP X Y).2 1]
  · intro i; fin_cases i
    exacts [(pairObj_spec hP Y X).2 0, (pairObj_spec hP Y X).2 1]
  · refine (isUniversalArrow_unitOp hP _).isStronglyCocartesian
      (isHomLift_of_selection _ (obj_emptyObj hP) ?_)
    funext (l : Fin (P.obj (emptyObj hP)).card)
    exact (Fin.cast (congrArg FinPtd.card (obj_emptyObj hP)) l).elim0
  · refine (isUniversalArrow_mul hP X Y).isStronglyCocartesian
      (isHomLift_of_selection _ (pairObj_spec hP X Y).1 ?_)
    exact selection_liftOp hP _ _
  · refine isHomLift_of_selection (x := tensorColour hP X Y) _ (obj_emptyObj hP) ?_
    funext (l : Fin (P.obj (emptyObj hP)).card)
    exact (Fin.cast (congrArg FinPtd.card (obj_emptyObj hP)) l).elim0
  · refine isHomLift_of_selection (x := unitColour hP) _ (pairObj_spec hP Y X).1 ?_
    rw [selection_comp_colourHom]
    exact selection_liftOp hP _ _
  · refine isHomLift_of_components (x := ![Y, X]) (pairObj_spec hP Y X).2
      (pairObj_spec hP Y X).1 (pairObj_spec hP X Y).1 s fun i => ?_
    fin_cases i
    · refine (congrArg selection hs₀).trans ((selection_pairSnd hP X Y).trans ?_)
      congr 1; funext (l : Fin 2); fin_cases l <;> rfl
    · refine (congrArg selection hs₁).trans ((selection_pairFst hP X Y).trans ?_)
      congr 1; funext (l : Fin 2); fin_cases l <;> rfl
  · refine isHomLift_of_components (x := ![X, Y]) (pairObj_spec hP X Y).2
      (pairObj_spec hP X Y).1 (pairObj_spec hP Y X).1 s' fun i => ?_
    fin_cases i
    · refine (congrArg selection hs'₀).trans ((selection_pairSnd hP Y X).trans ?_)
      congr 1; funext (l : Fin 2); fin_cases l <;> rfl
    · refine (congrArg selection hs'₁).trans ((selection_pairFst hP Y X).trans ?_)
      congr 1; funext (l : Fin 2); fin_cases l <;> rfl
  · exact isZigzag_of_triangle hP X Y (Iso.refl _) η' ε' first (Category.comp_id _)
      (Category.comp_id _) rfl
  · refine isZigzag_of_triangle hP Y X β (η' ≫ β.hom) (swapHom hP X Y ≫ ε') second' ?_ ?_ ?_
    · change (s' ≫ mul hP X Y) ≫ (swapHom hP X Y).1 = mul hP Y X
      rw [← combine_eq hP (disjoint_pairProj hP Y X).symm hs'₀ hs'₁, combine_swap,
        combine_pairProj]
    · exact Category.assoc _ _ _
    · change s ≫ mul hP Y X ≫ ε'.1 = mul hP X Y ≫ (swapHom hP X Y).1 ≫ ε'.1
      rw [← Category.assoc, ← combine_eq hP (disjoint_pairProj hP X Y).symm hs₀ hs₁,
        ← combine_pairProj hP X Y
        (disjoint_pairProj hP X Y), combine_swap_assoc]

end

end Operators

end InfinityCat
