import Canon.Lemmas.InfinityCat.Operators.OperatorMapComp
import Canon.Lemmas.InfinityCat.Operators.TensorTripleUniversal
import Canon.Lemmas.LanglandsSpectral.HK.Family.UniversalTuple

/-!
# Universal arrows out of tuples reflected by counits

For a map of categories of operators `R` whose functor on objects over `{*, 1}` has a right
adjoint with invertible projection maps, let a map of a tuple's image to a tuple be a counit in
one component and invertible in the others.  An operation out of the first tuple that merges all
its components is universal as soon as its image is compared by a counit with a universal one out
of the second.

See more: Lurie, *Higher algebra*, Section 2.1.3; Ben-Zvi, Francis and Nadler, *Integral
transforms and Drinfeld centers*, Proposition 3.10.

## Main results

* `LanglandsTheory.Sections.isHomLift_of_component_comparison`: such a map lies over the identity.
* `LanglandsTheory.Sections.isUniversalArrow_of_counit_component`: the universality.
-/

universe w u u' v v'

open CategoryTheory MonoidalCategory InfinityCat InfinityCat.Operators

namespace LanglandsTheory.Sections

variable {E : Type u} [Category.{v} E] {P : E ⥤ FinPtd.{w}}
  {E' : Type u'} [Category.{v'} E'] {Q : E' ⥤ FinPtd.{w}}
  (R : OperatorMap Q P) {n : ℕ} {y : E'} {z : Fin n → Colour Q} {π : ∀ i, y ⟶ (z i).1}
  {x : E} {z' : Fin n → Colour P} {π' : ∀ i, x ⟶ (z' i).1}

/-- A map from the image of a tuple to a tuple that matches the projections up to maps of the
components lies over the identity. -/
theorem isHomLift_of_component_comparison (hπ : IsOperatorTuple Q π)
    (hy : Q.obj y = FinPtd.of n) (hπ' : IsOperatorTuple P π') (hx : P.obj x = FinPtd.of n)
    (e : R.functor.obj y ⟶ x) (c : ∀ i, R.colour (z i) ⟶ z' i)
    (he : ∀ i, e ≫ π' i = R.op (π i) ≫ (c i).1) :
    P.IsHomLift (𝟙 (FinPtd.of.{w} n)) e :=
  isHomLift_of_components hπ' hx ((R.obj_eq y).trans hy) e fun i => by
    rw [he i, selection_comp_colourHom, selection_op, selection_proj hπ hy i]
    simp

variable (hP : IsOperatorCategory P) (hQ : IsOperatorCategory Q)

/-- **A merge of a tuple is universal** if its image is compared by a counit with a universal
merge of a tuple that differs from the image by a counit in one component and equivalences in the
others, provided that the projection maps are invertible. -/
theorem isUniversalArrow_of_counit_component {Γ : Colours hP ⥤ Colours hQ}
    (adj : colourFunctor hQ hP R ⊣ Γ) (hproj : ∀ Z A, IsIso (adj.projectionMap Z A))
    {n : ℕ} {z : Fin (n + 1) → Colour Q} {π : ∀ i, y ⟶ (z i).1}
    (hπ : IsOperatorTuple Q π) (hy : Q.obj y = FinPtd.of (n + 1))
    {z' : Fin (n + 1) → Colour P} {π' : ∀ i, x ⟶ (z' i).1}
    (hπ' : IsOperatorTuple P π') (hx : P.obj x = FinPtd.of (n + 1))
    (e : R.functor.obj y ⟶ x) (c : ∀ i, R.colour (z i) ⟶ z' i)
    (he : ∀ i, e ≫ π' i = R.op (π i) ≫ (c i).1) (i₀ : Fin (n + 1))
    (hiso : ∀ i, i ≠ i₀ → IsIso (c i))
    (hc : ∀ V : Colours hQ, Function.Bijective fun t : V ⟶ z i₀ =>
      ((colourFunctor hQ hP R).map t ≫ c i₀ : (colourFunctor hQ hP R).obj V ⟶ z' i₀))
    {ψ : FinPtd.of.{w} (n + 1) ⟶ FinPtd.of 1}
    (hψ : ∀ i : Fin (n + 1), ψ i = some (0 : Fin 1))
    {N : Colour Q} {θ : y ⟶ N.1} (hθ : Q.IsHomLift ψ θ)
    {M : Colour P} {θ' : x ⟶ M.1} (hθ'ψ : P.IsHomLift ψ θ') (hθ' : IsUniversalArrow P θ')
    (c' : R.colour N ⟶ M)
    (hc' : ∀ V : Colours hQ, Function.Bijective fun t : V ⟶ N =>
      ((colourFunctor hQ hP R).map t ≫ c' : (colourFunctor hQ hP R).obj V ⟶ M))
    (h : R.op θ ≫ c'.1 = e ≫ θ') : IsUniversalArrow Q θ := by
  have he₁ := isHomLift_of_component_comparison R hπ hy hπ' hx e c he
  let χ : FinPtd.of.{w} (n + 1) ⟶ FinPtd.of 1 := fun i =>
    if i = i₀ then none else some (0 : Fin 1)
  have hdis : Disjoint χ (FinPtd.rho.{w} (n + 1) i₀) := fun (k : Fin (n + 1)) => by
    change χ k = none ∨ (if k = i₀ then some (0 : Fin 1) else none) = none
    by_cases hk : k = i₀ <;> simp [χ, hk]
  have hunion : union χ (FinPtd.rho.{w} (n + 1) i₀) = ψ := funext fun (k : Fin (n + 1)) => by
    change (χ k).or (if k = i₀ then some (0 : Fin 1) else none) = ψ k
    by_cases hk : k = i₀ <;> simp [χ, hk, hψ]
  -- the other components, merged
  obtain ⟨Z₀, q, hq⟩ := hQ.exists_lift y (eqToHom hy ≫ χ)
  let Z : Colour Q := ⟨Z₀, IsHomLift.codomain_eq Q (eqToHom hy ≫ χ) q⟩
  obtain ⟨W₀, q', hq'⟩ := hP.exists_lift x (eqToHom hx ≫ χ)
  let W : Colour P := ⟨W₀, IsHomLift.codomain_eq P (eqToHom hx ≫ χ) q'⟩
  have hsq : selection (x := Z) q = eqToHom hy ≫ χ :=
    (selection_of_isHomLift (x := Z) q hq.toIsHomLift).trans (by simp)
  have hsq' : selection (x := W) q' = eqToHom hx ≫ χ :=
    (selection_of_isHomLift (x := W) q' hq'.toIsHomLift).trans (by simp)
  have hqu := isUniversalArrow_of_isStronglyCocartesian hq
  have hq'u := isUniversalArrow_of_isStronglyCocartesian hq'
  have heq'u : IsUniversalArrow P (e ≫ q') := by
    refine LanglandsSpectral.isUniversalArrow_comp_op hP hP (OperatorMap.id P) hπ' hx e
      i₀.succAbove Fin.succAbove_right_injective (fun j => ?_) (Y := W) hq'u χ
      (isHomLift_of_selection _ hx hsq') fun i hi => ?_
    · have := hiso _ (Fin.succAbove_ne i₀ j)
      have : IsIso (c (i₀.succAbove j)).1 :=
        Functor.Fiber.fiberInclusion.map_isIso (c (i₀.succAbove j))
      change IsUniversalArrow P (e ≫ π' (i₀.succAbove j))
      rw [he]
      exact (R.preservesUniversal _ (hπ.isUniversalArrow _)).comp (isUniversalArrow_of_isIso _)
    · have : i = i₀ := by
        by_contra hne
        obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne
        exact hi j hj
      simp [χ, this]
  have hse : P.map e ≫ eqToHom hx = eqToHom ((R.obj_eq y).trans hy) := by
    rw [IsHomLift.fac' P (𝟙 (FinPtd.of.{w} (n + 1))) e]
    simp
  have hs : selection (R.op (x := Z) q) = selection (x := W) (e ≫ q') := by
    rw [selection_op, selection_comp, hsq, hsq', reassoc_of% hse]
    simp
  let g : R.colour Z ≅ W :=
    descIso (R.preservesUniversal _ hqu : IsUniversalArrow P (R.op (x := Z) q)) heq'u hs
  have hg : R.op (x := Z) q ≫ g.hom.1 = e ≫ q' := fac_descIso
  have H : Disjoint (selection (x := Z) q) (selection (π i₀)) := by
    rw [hsq, selection_proj hπ hy i₀]
    exact hdis.comp _
  have H' : Disjoint (selection (x := W) q') (selection (π' i₀)) := by
    rw [hsq', selection_proj hπ' hx i₀]
    exact hdis.comp _
  let p : y ⟶ (tensorColour hQ Z (z i₀)).1 := combine hQ q (π i₀) H
  have hp : IsUniversalArrow Q p := isUniversalArrow_combine hQ H hqu (hπ.isUniversalArrow i₀)
  have hsp : selection p = selection θ := by
    rw [selection_combine, hsq, selection_proj hπ hy i₀, ← comp_union, hunion,
      selection_of_isHomLift θ hθ]
  let d : tensorColour hQ Z (z i₀) ⟶ N := desc hp θ hsp
  have hd : p ≫ d.1 = θ := fac_desc
  let j : tensorColour hP W (z' i₀) ≅ M :=
    descIso (isUniversalArrow_combine hP H' hq'u (hπ'.isUniversalArrow i₀)) hθ' (by
      rw [selection_combine, hsq', selection_proj hπ' hx i₀, ← comp_union, hunion,
        selection_of_isHomLift θ' hθ'ψ])
  let i : tensorColour hP (R.colour Z) (R.colour (z i₀)) ≅ R.colour (tensorColour hQ Z (z i₀)) :=
    tensorComparison hQ hP R Z (z i₀)
  have hD : (colourFunctor hQ hP R).map d ≫ c' = i.inv ≫ tensorMap hP g.hom (c i₀) ≫ j.hom := by
    refine (Iso.eq_inv_comp i).2 ?_
    refine colourHom_ext (isUniversalArrow_combine hP (disjoint_op R H)
      (R.preservesUniversal _ hqu) (R.preservesUniversal _ (hπ.isUniversalArrow i₀))) ?_
    refine ((combine_tensorComparison_assoc hQ hP R (x := Z) (y := z i₀) q (π i₀) H _).trans
      ?_).trans (combine_tensorMap_assoc hP _ _ _ g.hom (c i₀) j.hom.1).symm
    rw [combine_congr hP hg (he i₀).symm,
      ← comp_combine hP e (x := W) (y := z' i₀) q' (π' i₀) H', Category.assoc,
      fac_descIso, ← h]
    change R.functor.map p ≫ R.functor.map d.1 ≫ c'.1 = _
    rw [← Category.assoc, ← R.functor.map_comp, hd]
  have : IsIso ((adj.homEquiv _ _) (c i₀)) := (adj.isIso_homEquiv_iff_bijective (c i₀)).2 hc
  have := hproj Z (z' i₀)
  have h₁ := adj.isIso_homEquiv_whiskerLeft (c i₀) Z
  let k : tensorColour hP (R.colour Z) (z' i₀) ⟶ M := tensorMap hP g.hom (𝟙 _) ≫ j.hom
  have hk : IsIso k :=
    @IsIso.comp_isIso _ _ _ _ _ (tensorMap hP g.hom (𝟙 (z' i₀))) j.hom
      ⟨tensorMap hP g.inv (𝟙 _), by simp [tensorMap_comp, tensorMap_id],
        by simp [tensorMap_comp, tensorMap_id]⟩ inferInstance
  have hsplit : tensorMap hP g.hom (c i₀) ≫ j.hom = tensorMap hP (𝟙 _) (c i₀) ≫ k := by
    rw [← Category.assoc (tensorMap hP (𝟙 _) (c i₀)), tensorMap_comp]
    simp
  have hD' : (colourFunctor hQ hP R).map d ≫ c' =
      (i.inv ≫ tensorMap hP (𝟙 _) (c i₀)) ≫ k :=
    hD.trans ((congrArg (i.inv ≫ ·) hsplit).trans (Category.assoc _ _ _).symm)
  have h₂ : IsIso (adj.homEquiv _ _
      ((colourFunctor hQ hP R).map d ≫ c' : (colourFunctor hQ hP R).obj _ ⟶ M)) :=
    (congrArg (fun t => IsIso (adj.homEquiv _ _ t)) hD').mpr
      ((congrArg (fun t => IsIso t) (adj.homEquiv_naturality_right _ k)).mpr
        (@IsIso.comp_isIso _ _ _ _ _ _ _ h₁
          (@CategoryTheory.Functor.map_isIso _ _ _ _ _ _ Γ k hk)))
  have hc'' : IsIso ((adj.homEquiv _ _) c') := (adj.isIso_homEquiv_iff_bijective c').2 hc'
  have : IsIso d := @IsIso.of_isIso_comp_right _ _ _ _ _ d (adj.homEquiv _ _ c') hc''
    ((congrArg (fun t => IsIso t) (adj.homEquiv_naturality_left d c')).mp h₂)
  have : IsIso d.1 := Functor.Fiber.fiberInclusion.map_isIso d
  rw [← hd]
  exact hp.comp (isUniversalArrow_of_isIso _)

end LanglandsTheory.Sections
