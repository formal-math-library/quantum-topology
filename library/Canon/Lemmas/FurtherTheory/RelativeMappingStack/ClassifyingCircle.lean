import Canon.Lemmas.DerivedGeometry.RelativeMappingExamples

/-!
# Homotopies of maps of a circle to the classifying space of a group

A map of a circle made of two arcs to the nerve of a group is a pair of elements.  Two such maps
are homotopic exactly when the quotients of the pairs are conjugate, so the homotopy classes of
free loops in the classifying space are the conjugacy classes.

## Main results

* `FurtherTheory.RelativeMappingStack.exists_homotopy_iff_isConj`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial SSet Opposite
open DerivedGeometry.classifyingPrestack

noncomputable section

namespace FurtherTheory.RelativeMappingStack

variable {G : Type (u + 1)} [Group G]

/-- The map to the nerve of a group whose edge from `v` to `w` has the element
`P w * (P v)⁻¹`. -/
def potentialMap {Z : SSet.{u + 1}} (P : Z _⦋0⦌ → G) : Z ⟶ nerve (SingleObj G) where
  app n := ↾fun σ =>
    { obj := fun _ => SingleObj.star G
      map := fun {i j} _ =>
        P (Z.map (SimplexCategory.const ⦋0⦌ n.unop j).op σ) *
          (P (Z.map (SimplexCategory.const ⦋0⦌ n.unop i).op σ))⁻¹
      map_id := fun i => mul_inv_cancel _
      map_comp := fun {i j l} _ _ => by
        change _ = _ * _
        group }
  naturality n m f := by
    ext σ
    refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j _ => ?_
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    change P (Z.map _ (Z.map f σ)) * (P (Z.map _ (Z.map f σ)))⁻¹ = P (Z.map _ σ) * (P (Z.map _ σ))⁻¹
    simp only [← Functor.map_comp_apply]
    rfl

/-- The element of an edge given as a map out of the interval. -/
def mapElement (e : (Δ[1] : SSet.{u + 1}) ⟶ nerve (SingleObj G)) : G :=
  element (e.app _ (yonedaEquiv (𝟙 Δ[1])))

/-- An edge is determined by its element. -/
theorem mapElement_injective : Function.Injective (mapElement (G := G)) := fun e e' h =>
  yonedaEquiv.injective (by
    exact element_injective h)

/-- The element of an edge of a potential map. -/
theorem mapElement_potentialMap {Z : SSet.{u + 1}} (P : Z _⦋0⦌ → G) (g : Δ[1] ⟶ Z) :
    mapElement (g ≫ potentialMap P) =
      P (g.app _ (endVertex 1)) * (P (g.app _ (endVertex 0)))⁻¹ := by
  let one : (Δ[1] : SSet.{u + 1}) _⦋1⦌ := yonedaEquiv (𝟙 Δ[1])
  change P (Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)).op (g.app _ one)) *
    (P (Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)).op (g.app _ one)))⁻¹ = _
  have h (i : Fin 2) : Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op (g.app _ one) =
      g.app _ (endVertex i) := by
    rw [← NatTrans.naturality_apply]
    congr 1
  rw [h, h]

/-- A side of a square at an end of the first coordinate. -/
abbrev side (i : Fin 2) : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1] ⊗ Δ[1] :=
  lift (SSet.const (endVertex i)) (𝟙 _)

/-- A side of a square at an end of the second coordinate. -/
abbrev level (j : Fin 2) : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1] ⊗ Δ[1] :=
  lift (𝟙 _) (SSet.const (endVertex j))

/-- The two ways round a square in the nerve of a group have one product. -/
theorem square_relation (Q : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ nerve (SingleObj G)) :
    mapElement (side 1 ≫ Q) * mapElement (level 0 ≫ Q) =
      mapElement (level 1 ≫ Q) * mapElement (side 0 ≫ Q) := by
  let D : SSet.{u + 1} := Δ[1]
  let one : D _⦋1⦌ := yonedaEquiv (𝟙 _)
  let el : (D ⊗ D) _⦋1⦌ → G := fun a => element (Q.app _ a)
  have hlong : ∀ p : (D ⊗ D) _⦋2⦌,
      el ((D ⊗ D).δ 1 p) = el ((D ⊗ D).δ 0 p) * el ((D ⊗ D).δ 2 p) := by
    intro p
    have hn : ∀ i, el ((D ⊗ D).δ i p) =
        element ((nerve (SingleObj G)).δ i (Q.app _ p)) :=
      fun i => congrArg element (SSet.δ_naturality_apply Q i p)
    rw [hn, hn, hn]
    exact element_comp _
  have hs (i : Fin 2) : mapElement (side i ≫ Q) = el (D.σ 0 (endVertex i), one) :=
    congrArg element (congrArg (Q.app _) (Prod.ext
      (by apply SSet.stdSimplex.ext; intro j; fin_cases i <;> fin_cases j <;> rfl) rfl))
  have hl (i : Fin 2) : mapElement (level i ≫ Q) = el (one, D.σ 0 (endVertex i)) :=
    congrArg element (congrArg (Q.app _) (Prod.ext rfl
      (by apply SSet.stdSimplex.ext; intro j; fin_cases i <;> fin_cases j <;> rfl)))
  have hA := hlong (D.σ 1 one, D.σ 0 one)
  have hB := hlong (D.σ 0 one, D.σ 1 one)
  have a₁ : (D ⊗ D).δ 1 ((D.σ 1 one, D.σ 0 one) : (D ⊗ D) _⦋2⦌) = (one, one) := by
    refine Prod.ext ?_ ?_ <;> apply SSet.stdSimplex.ext <;> intro i <;> fin_cases i <;> rfl
  have b₁ : (D ⊗ D).δ 1 ((D.σ 0 one, D.σ 1 one) : (D ⊗ D) _⦋2⦌) = (one, one) := by
    refine Prod.ext ?_ ?_ <;> apply SSet.stdSimplex.ext <;> intro i <;> fin_cases i <;> rfl
  have a₂ : (D ⊗ D).δ 2 ((D.σ 1 one, D.σ 0 one) : (D ⊗ D) _⦋2⦌) =
      (one, D.σ 0 (endVertex 0)) := by
    refine Prod.ext ?_ ?_ <;> apply SSet.stdSimplex.ext <;> intro i <;> fin_cases i <;> rfl
  have a₀ : (D ⊗ D).δ 0 ((D.σ 1 one, D.σ 0 one) : (D ⊗ D) _⦋2⦌) =
      (D.σ 0 (endVertex 1), one) := by
    refine Prod.ext ?_ ?_ <;> apply SSet.stdSimplex.ext <;> intro i <;> fin_cases i <;> rfl
  have b₂ : (D ⊗ D).δ 2 ((D.σ 0 one, D.σ 1 one) : (D ⊗ D) _⦋2⦌) =
      (D.σ 0 (endVertex 0), one) := by
    refine Prod.ext ?_ ?_ <;> apply SSet.stdSimplex.ext <;> intro i <;> fin_cases i <;> rfl
  have b₀ : (D ⊗ D).δ 0 ((D.σ 0 one, D.σ 1 one) : (D ⊗ D) _⦋2⦌) =
      (one, D.σ 0 (endVertex 1)) := by
    refine Prod.ext ?_ ?_ <;> apply SSet.stdSimplex.ext <;> intro i <;> fin_cases i <;> rfl
  rw [a₁, a₀, a₂] at hA
  rw [b₁, b₀, b₂] at hB
  rw [hs, hl, hl, hs, ← hA, ← hB]

/-- Some square has given elements on three of its sides, and the fourth is then forced. -/
theorem exists_square (a h b : G) :
    ∃ Q : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ nerve (SingleObj G),
      mapElement (level 0 ≫ Q) = a ∧ mapElement (side 0 ≫ Q) = h ∧
        mapElement (side 1 ≫ Q) = b := by
  let P : ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) _⦋0⦌ → G := fun p =>
    if stdSimplex.obj₀Equiv p.1 = 0 then (if stdSimplex.obj₀Equiv p.2 = 0 then 1 else h)
    else (if stdSimplex.obj₀Equiv p.2 = 0 then a else b * a)
  refine ⟨potentialMap P, ?_, ?_, ?_⟩
  · rw [mapElement_potentialMap]
    change P (endVertex 1, endVertex 0) * (P (endVertex 0, endVertex 0))⁻¹ = a
    simp only [P, Equiv.apply_symm_apply]
    simp
  · rw [mapElement_potentialMap]
    change P (endVertex 0, endVertex 1) * (P (endVertex 0, endVertex 0))⁻¹ = h
    simp only [P, Equiv.apply_symm_apply]
    simp
  · rw [mapElement_potentialMap]
    change P (endVertex 1, endVertex 1) * (P (endVertex 1, endVertex 0))⁻¹ = b
    simp only [P, Equiv.apply_symm_apply]
    simp

/-- The two ends of an arc. -/
abbrev arcEnds : (Δ[0] : SSet.{u + 1}) ⨿ Δ[0] ⟶ Δ[1] :=
  coprod.desc (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (SSet.const (stdSimplex.obj₀Equiv.symm 1))

/-- A circle made of two arcs. -/
abbrev arcCircle : SSet.{u + 1} := pushout arcEnds.{u} arcEnds.{u}

/-- The quotient of the elements of the two arcs. -/
def quotient (Φ : arcCircle.{u} ⟶ nerve (SingleObj G)) : G :=
  (mapElement (pushout.inl _ _ ≫ Φ))⁻¹ * mapElement (pushout.inr _ _ ≫ Φ)

/-- Every pair of elements is the pair of elements of a map of the circle. -/
theorem exists_circle (a b : G) :
    ∃ Φ : arcCircle.{u} ⟶ nerve (SingleObj G),
      mapElement (pushout.inl _ _ ≫ Φ) = a ∧ mapElement (pushout.inr _ _ ≫ Φ) = b := by
  have hpt : ∀ x y : (Δ[0] : SSet.{u + 1}) ⟶ nerve (SingleObj G), x = y := fun x y =>
    yonedaEquiv.injective (ComposableArrows.ext₀ rfl)
  have he : ∀ g : G, mapElement (edge g) = g := fun g => rfl
  exact ⟨pushout.desc (edge a) (edge b) (by apply coprod.hom_ext <;> exact hpt _ _),
    (congrArg mapElement (pushout.inl_desc _ _ _)).trans (he a),
    (congrArg mapElement (pushout.inr_desc _ _ _)).trans (he b)⟩

/-- Two maps of a circle to the classifying space are homotopic exactly when their quotients are
conjugate. -/
theorem exists_homotopy_iff_isConj (Φ Φ' : arcCircle.{u} ⟶ nerve (SingleObj G)) :
    (∃ H : arcCircle.{u} ⊗ Δ[1] ⟶ nerve (SingleObj G),
      lift (𝟙 _) (SSet.const (endVertex 0)) ≫ H = Φ ∧
        lift (𝟙 _) (SSet.const (endVertex 1)) ≫ H = Φ') ↔ IsConj (quotient Φ) (quotient Φ') := by
  constructor
  · rintro ⟨H, rfl, rfl⟩
    let Qa := pushout.inl arcEnds.{u} arcEnds.{u} ▷ Δ[1] ≫ H
    let Qb := pushout.inr arcEnds.{u} arcEnds.{u} ▷ Δ[1] ≫ H
    have hlevel : ∀ (g : (Δ[1] : SSet.{u + 1}) ⟶ arcCircle.{u}) (j : Fin 2),
        level j ≫ g ▷ Δ[1] ≫ H = g ≫ lift (𝟙 _) (SSet.const (endVertex j)) ≫ H := fun g j => by
      rw [← Category.assoc, lift_whiskerRight, ← Category.assoc g]
      congr 1
    have hside : ∀ (i : Fin 2), side i ≫ Qa = side i ≫ Qb := fun i => by
      have h := pushout.condition (f := arcEnds.{u}) (g := arcEnds.{u})
      have hv : SSet.const (endVertex i) ≫ pushout.inl arcEnds.{u} arcEnds.{u} =
          (SSet.const (endVertex i) : Δ[1] ⟶ Δ[1]) ≫ pushout.inr arcEnds.{u} arcEnds.{u} := by
        have e : (SSet.const (endVertex i) : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1]) =
            stdSimplex.isTerminalObj₀.from _ ≫
              (SSet.const (endVertex i) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) :=
          (SSet.comp_const _ _).symm
        rw [e, Category.assoc, Category.assoc]
        congr 1
        match i with
        | 0 => simpa only [arcEnds, coprod.inl_desc_assoc] using coprod.inl ≫= h
        | 1 => simpa only [arcEnds, coprod.inr_desc_assoc] using coprod.inr ≫= h
      simp only [Qa, Qb, ← Category.assoc, side, lift_whiskerRight, hv]
    have ra := square_relation Qa
    have rb := square_relation Qb
    rw [← hside, ← hside] at rb
    simp only [Qa, hlevel] at ra
    simp only [Qb, hlevel] at rb
    refine isConj_iff.2 ⟨mapElement (side 0 ≫ Qa), ?_⟩
    simp only [quotient]
    generalize mapElement (side 1 ≫ Qa) = h' at *
    generalize mapElement (side 0 ≫ Qa) = h at *
    generalize hA : mapElement (pushout.inl _ _ ≫
        lift (𝟙 _) (SSet.const (endVertex 0)) ≫ H) = A at *
    generalize hB : mapElement (pushout.inr _ _ ≫
        lift (𝟙 _) (SSet.const (endVertex 0)) ≫ H) = B at *
    generalize hA' : mapElement (pushout.inl _ _ ≫
        lift (𝟙 _) (SSet.const (endVertex 1)) ≫ H) = A' at *
    generalize hB' : mapElement (pushout.inr _ _ ≫
        lift (𝟙 _) (SSet.const (endVertex 1)) ≫ H) = B' at *
    rw [eq_mul_inv_of_mul_eq ra.symm, eq_mul_inv_of_mul_eq rb.symm]
    group
  · intro hc
    obtain ⟨h, hh⟩ := isConj_iff.1 hc
    let a := mapElement (pushout.inl _ _ ≫ Φ)
    let b := mapElement (pushout.inr _ _ ≫ Φ)
    let a' := mapElement (pushout.inl _ _ ≫ Φ')
    let b' := mapElement (pushout.inr _ _ ≫ Φ')
    obtain ⟨Qa, la, sa₀, sa₁⟩ := exists_square a h (a' * h * a⁻¹)
    obtain ⟨Qb, lb, sb₀, sb₁⟩ := exists_square b h (a' * h * a⁻¹)
    have ra := square_relation Qa
    have rb := square_relation Qb
    rw [la, sa₀, sa₁] at ra
    rw [lb, sb₀, sb₁] at rb
    have la' : mapElement (level 1 ≫ Qa) = a' := by
      refine mul_right_cancel (b := h) ?_
      rw [← ra]
      group
    have lb' : mapElement (level 1 ≫ Qb) = b' := by
      have e : b' = a' * (h * (a⁻¹ * b) * h⁻¹) := by
        change _ = a' * (h * quotient Φ * h⁻¹)
        rw [hh]
        simp [quotient, a', b']
      refine mul_right_cancel (b := h) ?_
      rw [← rb, e]
      group
    have hs : ∀ i : Fin 2, side i ≫ Qa = side i ≫ Qb := fun i => mapElement_injective (by
      fin_cases i
      · exact sa₀.trans sb₀.symm
      · exact sa₁.trans sb₁.symm)
    have hw : ∀ (i : Fin 2) (Q : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ nerve (SingleObj G)),
        (SSet.const (endVertex i) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ▷ Δ[1] ≫ Q =
          snd _ _ ≫ side i ≫ Q := fun i Q => by
      rw [← Category.assoc (snd _ _)]
      congr 1
    let cur (Q : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ nerve (SingleObj G)) :=
      MonoidalClosed.curry ((β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom ≫ Q)
    have cond : arcEnds.{u} ≫ cur Qa = arcEnds.{u} ≫ cur Qb := by
      apply coprod.hom_ext
      · rw [← Category.assoc, ← Category.assoc, arcEnds, coprod.inl_desc]
        simp only [cur, ← MonoidalClosed.curry_natural_left]
        congr 1
        rw [BraidedCategory.braiding_naturality_right_assoc,
          BraidedCategory.braiding_naturality_right_assoc]
        exact congrArg (_ ≫ ·) ((hw 0 Qa).trans (((congrArg (_ ≫ ·) (hs 0))).trans (hw 0 Qb).symm))
      · rw [← Category.assoc, ← Category.assoc, arcEnds, coprod.inr_desc]
        simp only [cur, ← MonoidalClosed.curry_natural_left]
        congr 1
        rw [BraidedCategory.braiding_naturality_right_assoc,
          BraidedCategory.braiding_naturality_right_assoc]
        exact congrArg (_ ≫ ·) ((hw 1 Qa).trans (((congrArg (_ ≫ ·) (hs 1))).trans (hw 1 Qb).symm))
    let H : arcCircle.{u} ⊗ Δ[1] ⟶ nerve (SingleObj G) :=
      (β_ _ _).hom ≫ MonoidalClosed.uncurry (pushout.desc (cur Qa) (cur Qb) cond)
    have hl : pushout.inl arcEnds.{u} arcEnds.{u} ▷ Δ[1] ≫ H = Qa := by
      simp only [H]
      rw [BraidedCategory.braiding_naturality_left_assoc, ← MonoidalClosed.uncurry_natural_left,
        pushout.inl_desc, MonoidalClosed.uncurry_curry, SymmetricCategory.symmetry_assoc]
    have hr : pushout.inr arcEnds.{u} arcEnds.{u} ▷ Δ[1] ≫ H = Qb := by
      simp only [H]
      rw [BraidedCategory.braiding_naturality_left_assoc, ← MonoidalClosed.uncurry_natural_left,
        pushout.inr_desc, MonoidalClosed.uncurry_curry, SymmetricCategory.symmetry_assoc]
    have hlevel : ∀ (g : (Δ[1] : SSet.{u + 1}) ⟶ arcCircle.{u}) (j : Fin 2),
        g ≫ lift (𝟙 _) (SSet.const (endVertex j)) ≫ H = level j ≫ g ▷ Δ[1] ≫ H := fun g j => by
      rw [← Category.assoc (level j), lift_whiskerRight, ← Category.assoc g]
      congr 1
    refine ⟨H, ?_, ?_⟩
    · apply pushout.hom_ext <;> apply mapElement_injective
      · rw [hlevel, hl]; exact la
      · rw [hlevel, hr]; exact lb
    · apply pushout.hom_ext <;> apply mapElement_injective
      · rw [hlevel, hl]; exact la'
      · rw [hlevel, hr]; exact lb'

end FurtherTheory.RelativeMappingStack

end
