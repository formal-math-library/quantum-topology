/-
Brundan's isomorphism from the four checks on generators and relations.
-/
import Canon.Lemmas.KacMoody.Brundan.Subst
import Canon.Bicategory.Isomorphism
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Brundan's isomorphism, assembled

The 2-categories `KacMoody.A` and `KacMoody.U` are presented on the same objects and letters.
This file reduces the isomorphism between them to four statements about the assignments
`KacMoody.imgAU` and `KacMoody.imgUA` of spans of diagrams to generators:

* the substitution along `imgAU` sends the inversion relations `KacMoody.invRel` of `A` to
  relations of `U`;
* the substitution along `imgUA` sends the relations `KacMoody.extendedRel` of `U` to relations of
  `A`;
* the two composites fix the further generators of `A` and of `U` up to relations.

Given these, `KacMoody.exists_strictPseudofunctor_bijective_of` produces the strict 2-functor
with all the properties in the statement of the theorem: it is an isomorphism, linear, keeps
and reflects degrees, matches the generators, and `F_i` is left dual to `E_i` in `A`.
-/

universe u v w u₁ u₂ u₃ u₄

open CategoryTheory PresentedBicategory

namespace PresentedBicategory

variable {X : Type u₁} {L : Type u₂} {G : Type u₃} {k : Type u₄} [CommRing k]
  {act : L → X → X} {reg : G → X} {dom cod : G → List L}
  {R : X → List L → List L → Set (PreCell k L G)}

/-- Classes of the same span of diagrams between equal words are equal, as elements of
possibly different types. -/
theorem Hom₂.mk_heq {a : X} {x y x' y' : List L} (hx : x = x') (hy : y = y')
    {m m' : PreCell k L G} (h : m = m') (hm : m ∈ cells k act reg dom cod a x y)
    (hm' : m' ∈ cells k act reg dom cod a x' y') :
    HEq (Hom₂.mk R m hm) (Hom₂.mk R m' hm') := by
  subst hx hy h
  rfl

open Bicategory in
/-- In a presented 2-category, two spans of diagrams `η` from the empty word to `g f` and `ε`
from `f g` to the empty word that satisfy the two zigzag identities up to relations are the
unit and the counit of an adjunction in which `f` is left adjoint to `g`. -/
def adjunctionOfCells {a b : PresentedBicategory k act reg dom cod R} (f : a ⟶ b) (g : b ⟶ a)
    (η ε : PreCell k L G) (hη : η ∈ cells k act reg dom cod a.as [] (g.1 ++ f.1))
    (hε : ε ∈ cells k act reg dom cod b.as (f.1 ++ g.1) [])
    (h₁ : whisk k f.1 [] η * whisk k [] f.1 ε - 1 ∈ ideal k act reg dom cod R a.as f.1 f.1)
    (h₂ : whisk k [] g.1 η * whisk k g.1 [] ε - 1 ∈ ideal k act reg dom cod R b.as g.1 g.1) :
    Bicategory.Adjunction f g where
  unit := cell (𝟙 a) (f ≫ g) η hη
  counit := cell (g ≫ f) (𝟙 b) ε hε
  left_triangle := by
    have e : leftZigzag (cell (𝟙 a) (f ≫ g) η hη) (cell (g ≫ f) (𝟙 b) ε hε) =
        cell (𝟙 a) (f ≫ g) η hη ▷ f ≫ (α_ f g f).hom ≫ f ◁ cell (g ≫ f) (𝟙 b) ε hε := by
      rw [leftZigzag, bicategoricalComp]
      simp [BicategoricalCoherence.iso]
    rw [e, cell_whiskerRight, associator_hom_eq_cell, whiskerLeft_cell, cell_comp_cell,
      cell_comp_cell, leftUnitor_hom_eq_cell, rightUnitor_inv_eq_cell, cell_comp_cell,
      cell_eq_cell_iff]
    simpa using h₁
  right_triangle := by
    have e : rightZigzag (cell (𝟙 a) (f ≫ g) η hη) (cell (g ≫ f) (𝟙 b) ε hε) =
        g ◁ cell (𝟙 a) (f ≫ g) η hη ≫ (α_ g f g).inv ≫ cell (g ≫ f) (𝟙 b) ε hε ▷ g := by
      rw [rightZigzag, bicategoricalComp]
      simp [BicategoricalCoherence.iso]
    rw [e, whiskerLeft_cell, associator_inv_eq_cell, cell_whiskerRight, cell_comp_cell,
      cell_comp_cell, rightUnitor_hom_eq_cell, leftUnitor_inv_eq_cell, cell_comp_cell,
      cell_eq_cell_iff]
    simpa using h₂

end PresentedBicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] (C : QuantumGroup.CartanDatum I)
  (α : I → X) (h : I → X →+ ℤ) (hα : ∀ i j, h i (α j) = C.cartan i j)
  (k : Type w) [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)

/-- The relations of `A` between two words over a base weight: the interchange law, the common
relations and the inversion relations. -/
abbrev A.rel (lam : X) (x y : List (Letter I)) :
    Submodule k (PreCell k (Letter I) (Gen I X (InvGen h))) :=
  ideal k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
    (fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y) lam x y

/-- The relations of `U` between two words over a base weight: the interchange law, the common
relations and the relations `KacMoody.extendedRel`. -/
abbrev U.rel (lam : X) (x y : List (Letter I)) :
    Submodule k (PreCell k (Letter I) (Gen I X (LeftGen I X))) :=
  ideal k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
    (fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y) lam x y

variable {α h k Q c}

/-- The substitution along `imgAU` sends all the relations of `A` to relations of `U`, when it
does so for the inversion relations. -/
theorem subst_imgAU_mem_rel
    (H1 : ∀ lam x y ρ, ρ ∈ invRel k α h lam x y → subst (imgAU k α h c) ρ ∈ U.rel α h k Q c lam x y)
    (lam : X) (x y : List (Letter I)) (ρ : PreCell k (Letter I) (Gen I X (InvGen h)))
    (hρ : ρ ∈ coreRel k α Q lam x y ∪ invRel k α h lam x y)
    (_hc : ρ ∈ cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
      lam x y) :
    subst (imgAU k α h c) ρ ∈ U.rel α h k Q c lam x y := by
  rcases hρ with hρ | hρ
  · have h1 : subst (imgAU k α h c) ρ ∈ coreRel k α Q lam x y := subst_imgAU_mem_coreRel Q hρ
    exact mem_ideal_of_mem (Or.inl h1) (coreRel_subset_cells Q lam x y h1)
  · exact H1 lam x y ρ hρ

/-- The substitution along `imgUA` sends all the relations of `U` to relations of `A`, when it
does so for the relations `KacMoody.extendedRel`. -/
theorem subst_imgUA_mem_rel
    (H2 : ∀ lam x y ρ, ρ ∈ extendedRel k α h c lam x y →
      subst (imgUA k α h c) ρ ∈ A.rel α h k Q lam x y)
    (lam : X) (x y : List (Letter I)) (ρ : PreCell k (Letter I) (Gen I X (LeftGen I X)))
    (hρ : ρ ∈ coreRel k α Q lam x y ∪ extendedRel k α h c lam x y)
    (_hc : ρ ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam x y) :
    subst (imgUA k α h c) ρ ∈ A.rel α h k Q lam x y := by
  rcases hρ with hρ | hρ
  · have h1 : subst (imgUA k α h c) ρ ∈ coreRel k α Q lam x y := subst_imgUA_mem_coreRel Q hρ
    exact mem_ideal_of_mem (Or.inl h1) (coreRel_subset_cells Q lam x y h1)
  · exact H2 lam x y ρ hρ

/-- The composite of the two substitutions fixes every generator of `A` up to relations, when
it does so for the further generators. -/
theorem subst_imgUA_imgAU_sub_mem_rel
    (H3 : ∀ e : InvGen h, subst (imgUA k α h c) (imgAU k α h c (Gen.extra e)) -
      FreeAlgebra.ι k (([] : List (Letter I)), Gen.extra e, ([] : List (Letter I))) ∈
        A.rel α h k Q (invReg h e) (invDom h e) (invCod h e))
    (g : Gen I X (InvGen h)) :
    subst (imgUA k α h c) (imgAU k α h c g) -
      FreeAlgebra.ι k (([] : List (Letter I)), g, ([] : List (Letter I))) ∈
        A.rel α h k Q (Gen.reg (invReg h) g) (Gen.dom (invDom h) g) (Gen.cod (invCod h) g) := by
  rcases g with ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | e
  · have e1 : subst (imgUA k α h c) (imgAU k α h c (Sum.inl (i, lam))) -
        FreeAlgebra.ι k (([] : List (Letter I)), Sum.inl (i, lam), ([] : List (Letter I))) = 0 := by
      have e2 := subst_imgUA_gen_dot (k := k) (α := α) (h := h) (c := c) lam [] i []
      exact sub_eq_zero.2 e2
    rw [e1]
    exact zero_mem _
  · have e1 : subst (imgUA k α h c) (imgAU k α h c (Sum.inr (Sum.inl (i, j, lam)))) -
        FreeAlgebra.ι k (([] : List (Letter I)), Sum.inr (Sum.inl (i, j, lam)),
          ([] : List (Letter I))) = 0 := by
      have e2 := subst_imgUA_gen_cross (k := k) (α := α) (h := h) (c := c) lam [] i j []
      exact sub_eq_zero.2 e2
    rw [e1]
    exact zero_mem _
  · have e1 : subst (imgUA k α h c) (imgAU k α h c (Sum.inr (Sum.inr (Sum.inl (i, lam))))) -
        FreeAlgebra.ι k (([] : List (Letter I)), Sum.inr (Sum.inr (Sum.inl (i, lam))),
          ([] : List (Letter I))) = 0 := by
      have e2 := subst_imgUA_gen_unit (k := k) (α := α) (h := h) (c := c) lam [] i []
      exact sub_eq_zero.2 e2
    rw [e1]
    exact zero_mem _
  · have e1 : subst (imgUA k α h c)
          (imgAU k α h c (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, lam)))))) -
        FreeAlgebra.ι k (([] : List (Letter I)), Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, lam)))),
          ([] : List (Letter I))) = 0 := by
      have e2 := subst_imgUA_gen_counit (k := k) (α := α) (h := h) (c := c) lam [] i []
      exact sub_eq_zero.2 e2
    rw [e1]
    exact zero_mem _
  · exact H3 e

/-- The composite of the two substitutions fixes every generator of `U` up to relations, when
it does so for the cups and caps of the second duality. -/
theorem subst_imgAU_imgUA_sub_mem_rel
    (H4 : ∀ e : LeftGen I X, subst (imgAU k α h c) (imgUA k α h c (Gen.extra e)) -
      FreeAlgebra.ι k (([] : List (Letter I)), Gen.extra e, ([] : List (Letter I))) ∈
        U.rel α h k Q c (leftReg e) (leftDom e) (leftCod e))
    (g : Gen I X (LeftGen I X)) :
    subst (imgAU k α h c) (imgUA k α h c g) -
      FreeAlgebra.ι k (([] : List (Letter I)), g, ([] : List (Letter I))) ∈
        U.rel α h k Q c (Gen.reg leftReg g) (Gen.dom leftDom g) (Gen.cod leftCod g) := by
  rcases g with ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | e
  · have e1 : subst (imgAU k α h c) (imgUA k α h c (Sum.inl (i, lam))) -
        FreeAlgebra.ι k (([] : List (Letter I)), Sum.inl (i, lam), ([] : List (Letter I))) = 0 := by
      have e2 := subst_imgAU_gen_dot (k := k) (α := α) (h := h) (c := c) lam [] i []
      exact sub_eq_zero.2 e2
    rw [e1]
    exact zero_mem _
  · have e1 : subst (imgAU k α h c) (imgUA k α h c (Sum.inr (Sum.inl (i, j, lam)))) -
        FreeAlgebra.ι k (([] : List (Letter I)), Sum.inr (Sum.inl (i, j, lam)),
          ([] : List (Letter I))) = 0 := by
      have e2 := subst_imgAU_gen_cross (k := k) (α := α) (h := h) (c := c) lam [] i j []
      exact sub_eq_zero.2 e2
    rw [e1]
    exact zero_mem _
  · have e1 : subst (imgAU k α h c) (imgUA k α h c (Sum.inr (Sum.inr (Sum.inl (i, lam))))) -
        FreeAlgebra.ι k (([] : List (Letter I)), Sum.inr (Sum.inr (Sum.inl (i, lam))),
          ([] : List (Letter I))) = 0 := by
      have e2 := subst_imgAU_gen_unit (k := k) (α := α) (h := h) (c := c) lam [] i []
      exact sub_eq_zero.2 e2
    rw [e1]
    exact zero_mem _
  · have e1 : subst (imgAU k α h c)
          (imgUA k α h c (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, lam)))))) -
        FreeAlgebra.ι k (([] : List (Letter I)), Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, lam)))),
          ([] : List (Letter I))) = 0 := by
      have e2 := subst_imgAU_gen_counit (k := k) (α := α) (h := h) (c := c) lam [] i []
      exact sub_eq_zero.2 e2
    rw [e1]
    exact zero_mem _
  · exact H4 e

open CategoryTheory.Bicategory in
/-- If the substitution along `imgUA` sends the relations `extendedRel` of `U` to relations of `A`,
then in `A` each `F_i`, read as a 1-morphism from `λ + α_i` to `λ`, is left dual to `E_i 1_λ`:
the images of the cup `η'` and the cap `ε'` of the second duality of `U` are a unit and a
counit, homogeneous of opposite degrees. -/
theorem exists_adjunction_F_E_of
    (hQ₀ : ∀ i, Q i i = 0)
    (hQ : ∀ i j, i ≠ j →
      MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j] (Q i j)
        (-(2 * C.pairing i j)))
    (H2 : ∀ lam x y ρ, ρ ∈ extendedRel k α h c lam x y →
      subst (imgUA k α h c) ρ ∈ A.rel α h k Q lam x y)
    (i : I) (lam : X) :
    ∃ (adj : Bicategory.Adjunction
        (A.F k α h Q i (lam + α i) lam (add_sub_cancel_right lam (α i)))
        (A.E k α h Q i lam (lam + α i) rfl)) (n : ℤ),
      adj.unit ∈ (A.grading k α h Q C hα hQ₀ hQ).deg _ _ n ∧
      adj.counit ∈ (A.grading k α h Q C hα hQ₀ hQ).deg _ _ (-n) := by
  have hhA : ∀ (lam : X) (x y : List (Letter I)) (ρ : PreCell k (Letter I) (Gen I X (InvGen h))),
      ρ ∈ coreRel k α Q lam x y ∪ invRel k α h lam x y →
      ρ ∈ cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
        lam x y → ∃ n, ρ ∈ PreCell.homogeneousPart k (Gen.deg C h (invDeg C h)) n :=
    fun lam x y _ hρ _ => hρ.elim (coreRel_homogeneous (invDeg C h) hα
      (isHomogeneous_of_isWeightedHomogeneous C hQ) hQ₀ lam x y) (invRel_homogeneous hα lam x y)
  have hu : imgUA k α h c (Gen.lunit i (lam + α i)) ∈ cells k (act α) (Gen.reg (invReg h))
      (Gen.dom (invDom h)) (Gen.cod (invCod h)) (lam + α i) [] ([(1, i)] ++ [(-1, i)]) :=
    imgUA_mem_cells k α h c (Gen.lunit i (lam + α i))
  have hc' : imgUA k α h c (Gen.lcounit i lam) ∈ cells k (act α) (Gen.reg (invReg h))
      (Gen.dom (invDom h)) (Gen.cod (invCod h)) lam ([(-1, i)] ++ [(1, i)]) [] :=
    imgUA_mem_cells k α h c (Gen.lcounit i lam)
  have z1 : whisk k [(-1, i)] [] (imgUA k α h c (Gen.lunit i (lam + α i))) *
      whisk k [] [(-1, i)] (imgUA k α h c (Gen.lcounit i lam)) - 1 ∈
        A.rel α h k Q (lam + α i) [(-1, i)] [(-1, i)] := by
    have e := H2 (lam + α i) [(-1, i)] [(-1, i)] _ (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩))
    rw [map_sub, map_mul, map_one, subst_imgUA_gen_lunit, subst_imgUA_gen_lcounit] at e
    have e2 : wordAct (act α) [(-1, i)] (lam + α i) = lam := by simp [wordAct]
    rw [e2] at e
    exact e
  have z2 : whisk k [] [(1, i)] (imgUA k α h c (Gen.lunit i (lam + α i))) *
      whisk k [(1, i)] [] (imgUA k α h c (Gen.lcounit i lam)) - 1 ∈
        A.rel α h k Q lam [(1, i)] [(1, i)] := by
    have e := H2 lam [(1, i)] [(1, i)] _ (Or.inl ⟨i, rfl, rfl, rfl⟩)
    rw [map_sub, map_mul, map_one, subst_imgUA_gen_lunit, subst_imgUA_gen_lcounit] at e
    have e2 : wordAct (act α) [(1, i)] lam = lam + α i := by simp [wordAct]
    rw [e2] at e
    exact e
  refine ⟨adjunctionOfCells (R := fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y)
    (a := mk (lam + α i)) (b := mk lam) (homMk [(-1, i)] (by simp [wordAct]))
    (homMk [(1, i)] (by simp [wordAct])) (imgUA k α h c (Gen.lunit i (lam + α i)))
    (imgUA k α h c (Gen.lcounit i lam)) hu hc' z1 z2, (C.d i : ℤ) * (1 - h i (lam + α i)), ?_, ?_⟩
  · have d1 : imgUA k α h c (Gen.lunit i (lam + α i)) ∈
        PreCell.homogeneousPart k (Gen.deg C h (invDeg C h))
          ((C.d i : ℤ) * (1 - h i (lam + α i))) :=
      imgUA_mem_homogeneousPart (Gen.lunit i (lam + α i))
    exact (mem_grading_deg_iff (Gen.deg C h (invDeg C h)) hhA).2 ⟨_, hu, d1, rfl⟩
  · have d2 : imgUA k α h c (Gen.lcounit i lam) ∈
        PreCell.homogeneousPart k (Gen.deg C h (invDeg C h))
          (-((C.d i : ℤ) * (1 - h i (lam + α i)))) := by
      refine mem_homogeneousPart_of_eq (imgUA_mem_homogeneousPart (Gen.lcounit i lam)) ?_
      simp only [Gen.deg, Gen.lcounit, Gen.extra, leftDeg, map_add, hα, C.cartan_diag]
      ring
    exact (mem_grading_deg_iff (Gen.deg C h (invDeg C h)) hhA).2 ⟨_, hc', d2, rfl⟩

variable [Fact (IsBubbleCompatible α h Q c)]

open CategoryTheory.Bicategory in
/-- **Brundan's isomorphism from the four checks.** If the substitution along `imgAU` sends the
inversion relations of `A` to relations of `U`, the substitution along `imgUA` sends the
relations `extendedRel` of `U` to relations of `A`, and the two composites fix the further
generators up to relations, then the substitution functor along `imgAU` is an isomorphism of
2-categories from `A` to `U` that is `k`-linear, keeps and reflects degrees, sends the weights,
the generating 1-morphisms, the dots, the crossings and the units and counits of the first
duality to those of the same name, and in `A` each `F_i` is also left dual to `E_i`, by a unit
and a counit of opposite degrees. -/
theorem exists_strictPseudofunctor_bijective_of
    (hQ₀ : ∀ i, Q i i = 0)
    (hQ : ∀ i j, i ≠ j →
      MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j] (Q i j)
        (-(2 * C.pairing i j)))
    (H1 : ∀ lam x y ρ, ρ ∈ invRel k α h lam x y → subst (imgAU k α h c) ρ ∈ U.rel α h k Q c lam x y)
    (H2 : ∀ lam x y ρ, ρ ∈ extendedRel k α h c lam x y →
      subst (imgUA k α h c) ρ ∈ A.rel α h k Q lam x y)
    (H3 : ∀ e : InvGen h, subst (imgUA k α h c) (imgAU k α h c (Gen.extra e)) -
      FreeAlgebra.ι k (([] : List (Letter I)), Gen.extra e, ([] : List (Letter I))) ∈
        A.rel α h k Q (invReg h e) (invDom h e) (invCod h e))
    (H4 : ∀ e : LeftGen I X, subst (imgAU k α h c) (imgUA k α h c (Gen.extra e)) -
      FreeAlgebra.ι k (([] : List (Letter I)), Gen.extra e, ([] : List (Letter I))) ∈
        U.rel α h k Q c (leftReg e) (leftDom e) (leftCod e)) :
    ∃ Φ : StrictPseudofunctor (A k α h Q) (U k α h Q c),
      Φ.IsIsomorphism ∧
      (∀ (a b : A k α h Q) (f g : a ⟶ b) (r : k) (η θ : f ⟶ g),
        Φ.map₂ (r • η + θ) = r • Φ.map₂ η + Φ.map₂ θ) ∧
      (∀ (a b : A k α h Q) (f g : a ⟶ b) (n : ℤ) (η : f ⟶ g),
        η ∈ (A.grading k α h Q C hα hQ₀ hQ).deg f g n ↔
          Φ.map₂ η ∈ (U.grading k α h Q c C hα hQ₀ hQ).deg (Φ.map f) (Φ.map g) n) ∧
      (∀ lam : X, Φ.obj (A.obj k α h Q lam) = U.obj k α h Q c lam) ∧
      (∀ (i : I) (lam : X),
        HEq (Φ.map (A.E k α h Q i lam (lam + α i) rfl)) (U.E k α h Q c i lam (lam + α i) rfl) ∧
        HEq (Φ.map (A.F k α h Q i lam (lam - α i) rfl)) (U.F k α h Q c i lam (lam - α i) rfl) ∧
        HEq (Φ.map₂ (A.dot k α h Q i lam)) (U.dot k α h Q c i lam) ∧
        HEq (Φ.map₂ (A.unit k α h Q i lam)) (U.unit k α h Q c i lam) ∧
        HEq (Φ.map₂ (A.counit k α h Q i lam)) (U.counit k α h Q c i lam)) ∧
      (∀ (i j : I) (lam : X),
        HEq (Φ.map₂ (A.cross k α h Q i j lam)) (U.cross k α h Q c i j lam)) ∧
      ∀ (i : I) (lam : X),
        ∃ (adj : Bicategory.Adjunction
            (A.F k α h Q i (lam + α i) lam (add_sub_cancel_right lam (α i)))
            (A.E k α h Q i lam (lam + α i) rfl)) (n : ℤ),
          adj.unit ∈ (A.grading k α h Q C hα hQ₀ hQ).deg _ _ n ∧
          adj.counit ∈ (A.grading k α h Q C hα hQ₀ hQ).deg _ _ (-n) := by
  have hRA := subst_imgAU_mem_rel (Q := Q) H1
  have hRU := subst_imgUA_mem_rel (Q := Q) H2
  have h3 := subst_imgUA_imgAU_sub_mem_rel (Q := Q) H3
  have h4 := subst_imgAU_imgUA_sub_mem_rel (Q := Q) H4
  have hhA : ∀ (lam : X) (x y : List (Letter I)) (ρ : PreCell k (Letter I) (Gen I X (InvGen h))),
      ρ ∈ coreRel k α Q lam x y ∪ invRel k α h lam x y →
      ρ ∈ cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
        lam x y → ∃ n, ρ ∈ PreCell.homogeneousPart k (Gen.deg C h (invDeg C h)) n :=
    fun lam x y _ hρ _ => hρ.elim (coreRel_homogeneous (invDeg C h) hα
      (isHomogeneous_of_isWeightedHomogeneous C hQ) hQ₀ lam x y) (invRel_homogeneous hα lam x y)
  have hhU : ∀ (lam : X) (x y : List (Letter I))
      (ρ : PreCell k (Letter I) (Gen I X (LeftGen I X))),
      ρ ∈ coreRel k α Q lam x y ∪ extendedRel k α h c lam x y →
      ρ ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam x y →
        ∃ n, ρ ∈ PreCell.homogeneousPart k (Gen.deg C h (leftDeg C h)) n :=
    fun lam x y _ hρ _ => hρ.elim (coreRel_homogeneous (leftDeg C h) hα
      (isHomogeneous_of_isWeightedHomogeneous C hQ) hQ₀ lam x y)
      (extendedRel_homogeneous hα c lam x y)
  let Φ : StrictPseudofunctor (A k α h Q) (U k α h Q c) :=
    substFunctor (imgAU k α h c) (imgAU_mem_cells k α h c) hRA
  let Ψ : StrictPseudofunctor (U k α h Q c) (A k α h Q) :=
    substFunctor (imgUA k α h c) (imgUA_mem_cells k α h c) hRU
  refine ⟨Φ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact substFunctor_isIsomorphism (imgAU k α h c) (imgAU_mem_cells k α h c) hRA
      (imgUA k α h c) (imgUA_mem_cells k α h c) hRU h3 h4
  · intro a b f g r η θ
    exact substFunctor_map₂_smul_add (imgAU k α h c) (imgAU_mem_cells k α h c) hRA r η θ
  · intro a b f g n η
    constructor
    · intro hη
      exact substFunctor_map₂_mem_deg (imgAU k α h c) (imgAU_mem_cells k α h c) hRA hhA hhU
        (imgAU_mem_homogeneousPart hα) hη
    · intro hη
      have h5 := substFunctor_map₂_mem_deg (imgUA k α h c) (imgUA_mem_cells k α h c) hRU hhU hhA
        (imgUA_mem_homogeneousPart (C := C)) hη
      rw [substFunctor_map₂_map₂ (imgAU k α h c) (imgAU_mem_cells k α h c) hRA
        (imgUA k α h c) (imgUA_mem_cells k α h c) hRU h3 η] at h5
      exact h5
  · intro lam
    rfl
  · intro i lam
    refine ⟨HEq.rfl, HEq.rfl, ?_, ?_, ?_⟩
    · refine heq_of_eq ?_
      change Φ.map₂ (Presented.dot i lam) = Presented.dot i lam
      rw [Presented.dot_eq_cell, Presented.dot_eq_cell]
      exact cell_congr (subst_imgAU_gen_dot lam [] i [])
    · refine heq_of_eq ?_
      change Φ.map₂ (Presented.unit i lam) = Presented.unit i lam
      rw [Presented.unit_eq_cell, Presented.unit_eq_cell]
      exact cell_congr (subst_imgAU_gen_unit lam [] i [])
    · refine heq_of_eq ?_
      rw [A.counit_eq_cell, U.counit_eq_cell]
      exact cell_congr (subst_imgAU_gen_counit lam [] i [])
  · intro i j lam
    change HEq (Φ.map₂ (Presented.cross i j lam)) (Presented.cross i j lam)
    rw [Presented.cross_eq_cell, Presented.cross_eq_cell]
    refine Hom₂.mk_heq rfl ?_ (subst_imgAU_gen_cross lam [] i j []) _ _
    simp only [comp_val, eqToHom_val]
    rfl
  · exact fun i lam => exists_adjunction_F_E_of C hα hQ₀ hQ H2 i lam

end KacMoody
