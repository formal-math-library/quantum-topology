import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Canon.Lemmas.InfinityCat.Operators.MonoidalFunctor
import Canon.Lemmas.InfinityCat.Operators.Operations
import Canon.Lemmas.LanglandsSpectral.HK.Family.UniversalOver

/-!
# Universal arrows into tuples

For a map of categories of operators, an arrow into the image of a tuple all of whose components
but one are universal is universal over the map that merges the tuple, as soon as the remaining
component factors through an arrow that stays universal after tensoring with every object.  For
pullbacks along maps of spaces this is the projection formula, by which a push-forward of one
factor of an exterior product pushes forward the product.

## Main results

* `LanglandsSpectral.isUniversalOver_of_full_faithful`
* `LanglandsSpectral.isUniversalOver_of_components`
-/

universe w u u' v v'

open CategoryTheory MonoidalCategory InfinityCat InfinityCat.Operators Functor.LaxMonoidal

namespace LanglandsSpectral

variable {E : Type u} [Category.{v} E] {P : E ⥤ FinPtd.{w}}
  {E' : Type u'} [Category.{v'} E'] {Q : E' ⥤ FinPtd.{w}}

/-- Along a fully faithful functor over pointed sets a universal arrow is universal over every
map. -/
theorem isUniversalOver_of_full_faithful {R : E' ⥤ E} [R.Full] [R.Faithful] (hR : R ⋙ P = Q)
    {x : E} {y : E'} {a b c : FinPtd.{w}} {φ : a ⟶ b} {ψ : b ⟶ c} {θ : x ⟶ R.obj y}
    (hφ : P.IsHomLift φ θ) (hθ : IsUniversalArrow P θ) : IsUniversalOver P Q R φ ψ θ := by
  subst hR
  intro W g hg
  have := hθ.isStronglyCocartesian hφ
  obtain ⟨k, ⟨hk, e⟩, huniq⟩ :=
    Functor.IsStronglyCocartesian.universal_property P φ θ ψ (φ ≫ ψ) rfl g
  obtain ⟨f, rfl⟩ := R.map_surjective k
  have hlift : ∀ f' : y ⟶ W, (R ⋙ P).IsHomLift ψ f' ↔ P.IsHomLift ψ (R.map f') := fun f' =>
    ⟨fun h => IsHomLift.of_fac P _ _ (IsHomLift.domain_eq (R ⋙ P) ψ f')
        (IsHomLift.codomain_eq (R ⋙ P) ψ f') (IsHomLift.fac (R ⋙ P) ψ f'),
      fun h => IsHomLift.of_fac (R ⋙ P) _ _ (IsHomLift.domain_eq P ψ (R.map f'))
        (IsHomLift.codomain_eq P ψ (R.map f')) (IsHomLift.fac P ψ (R.map f'))⟩
  exact ⟨f, ⟨(hlift f).2 hk, e⟩, fun f' h =>
    R.map_injective (huniq _ ⟨(hlift f').1 h.1, h.2⟩)⟩

/-- An arrow whose composite with a universal arrow before it is universal is universal. -/
theorem isUniversalArrow_of_comp {a b c : E} {f : a ⟶ b} {g : b ⟶ c} (hf : IsUniversalArrow P f)
    (hfg : IsUniversalArrow P (f ≫ g)) : IsUniversalArrow P g := by
  have := hf.isStronglyCocartesian (IsHomLift.map P f)
  have := hfg.isStronglyCocartesian (inferInstance : P.IsHomLift (P.map f ≫ P.map g) (f ≫ g))
  exact isUniversalArrow_of_isStronglyCocartesian
    (Functor.IsStronglyCocartesian.of_comp P (f := P.map f) (φ := f) :
      P.IsStronglyCocartesian (P.map g) g)

variable (hP : IsOperatorCategory P) (hQ : IsOperatorCategory Q) (R : OperatorMap Q P)
  {x : E} {y : E'} {a : FinPtd.{w}}

/-- An arrow whose pairing with two universal projections is an arrow that stays universal after
tensoring and a universal one is universal over their union. -/
theorem isUniversalOver_of_pair {b : FinPtd.{w}} {φ : a ⟶ b} {ψ : b ⟶ FinPtd.of.{w} 1}
    (θ : x ⟶ R.functor.obj y) (hθ : P.IsHomLift φ θ) {Y₁ Y₂ : Colour Q} (p₁ : y ⟶ Y₁.1)
    (p₂ : y ⟶ Y₂.1) (H : Disjoint (selection p₁) (selection p₂))
    (hp₁ : IsUniversalArrow Q p₁) (hp₂ : IsUniversalArrow Q p₂)
    (hψ : Q.IsHomLift ψ (combine hQ p₁ p₂ H)) {X₁ : Colour P} {u₁ : x ⟶ X₁.1}
    (hu₁ : IsUniversalArrow P u₁) (Θ : X₁ ⟶ R.colour Y₁) (e₁ : u₁ ≫ Θ.1 = θ ≫ R.op p₁)
    (h₂ : IsUniversalArrow P (θ ≫ R.op p₂))
    (hΘ : (colourFunctor hQ hP R).IsUniversalArrowTo
      (MonoidalCategoryStruct.whiskerRight (C := Colours hP) Θ
          ((colourFunctor hQ hP R).obj Y₂) ≫ μ (colourFunctor hQ hP R) Y₁ Y₂)) :
    IsUniversalOver P Q R.functor φ ψ θ := by
  have H' : Disjoint (selection u₁) (selection (θ ≫ R.op p₂)) := by
    rw [← selection_comp_colourHom u₁ Θ, e₁, selection_comp, selection_comp]
    exact (disjoint_op R H).comp _
  have hκ := isUniversalArrow_combine hP H' hu₁ h₂
  let T : tensorColour hP X₁ (R.colour Y₂) ⟶ R.colour (tensorColour hQ Y₁ Y₂) :=
    tensorMap hP Θ (𝟙 (R.colour Y₂)) ≫ (tensorComparison hQ hP R Y₁ Y₂).hom
  have hT : combine hP u₁ (θ ≫ R.op p₂) H' ≫ T.1 = θ ≫ R.op (combine hQ p₁ p₂ H) := by
    refine ((combine_tensorMap_assoc hP _ _ _ Θ (𝟙 (R.colour Y₂)) _).trans ?_)
    refine (congrArg (· ≫ _) (combine_congr hP e₁ (Category.comp_id _) _)).trans ?_
    refine (congrArg (· ≫ _) (comp_combine hP θ (R.op p₁) (R.op p₂)
      (disjoint_op R H)).symm).trans ?_
    exact (Category.assoc _ _ _).trans
      (congrArg (θ ≫ ·) (combine_tensorComparison hQ hP R p₁ p₂ H))
  intro W g hg
  have hW : P.obj (R.functor.obj W) = FinPtd.of 1 := IsHomLift.codomain_eq P (φ ≫ ψ) g
  let W' : Colour Q := ⟨W, (R.obj_eq W).symm.trans hW⟩
  have hsel : selection (combine hP u₁ (θ ≫ R.op p₂) H') =
      selection (x := R.colour W') g := by
    rw [← selection_comp_colourHom _ T, hT]
    have hψ' : P.IsHomLift ψ (R.op (combine hQ p₁ p₂ H)) := by
      refine IsHomLift.of_fac' P ψ _
        ((R.obj_eq y).trans (IsHomLift.domain_eq Q ψ (combine hQ p₁ p₂ H)))
        ((R.obj_eq _).trans (IsHomLift.codomain_eq Q ψ (combine hQ p₁ p₂ H))) ?_
      rw [OperatorMap.op, R.map_eq, IsHomLift.fac' Q ψ (combine hQ p₁ p₂ H)]
      simp
    rw [selection_of_isHomLift (x := R.colour (tensorColour hQ Y₁ Y₂))
        (θ ≫ R.op (combine hQ p₁ p₂ H)) (inferInstance : P.IsHomLift (φ ≫ ψ) _),
      selection_of_isHomLift (x := R.colour W') g hg]
  let k : tensorColour hP X₁ (R.colour Y₂) ⟶ R.colour W' := desc hκ g hsel
  obtain ⟨k', hk'⟩ := (hΘ W').2 k
  have key : ∀ k'' : tensorColour hQ Y₁ Y₂ ⟶ W',
      θ ≫ R.functor.map (combine hQ p₁ p₂ H ≫ k''.1) =
        combine hP u₁ (θ ≫ R.op p₂) H' ≫ (T ≫ (colourFunctor hQ hP R).map k'').1 := fun k'' => by
    rw [R.functor.map_comp, ← Category.assoc, ← hT, Category.assoc]
    rfl
  change tensorColour hQ Y₁ Y₂ ⟶ W' at k'
  refine ⟨combine hQ p₁ p₂ H ≫ k'.1, ⟨?_, ?_⟩, fun f hf => ?_⟩
  · have : Q.IsHomLift (𝟙 (FinPtd.of.{w} 1)) k'.1 := k'.2
    simpa using (inferInstance : Q.IsHomLift (ψ ≫ 𝟙 _) (combine hQ p₁ p₂ H ≫ k'.1))
  · refine (key k').trans ?_
    exact (congrArg (fun t : tensorColour hP X₁ (R.colour Y₂) ⟶ R.colour W' =>
      combine hP u₁ (θ ≫ R.op p₂) H' ≫ t.1) hk').trans fac_desc
  · have hd : selection (combine hQ p₁ p₂ H) = selection (x := W') f := by
      rw [selection_of_isHomLift _ hψ, selection_of_isHomLift (x := W') f hf.1]
    let k'' := desc (isUniversalArrow_combine hQ H hp₁ hp₂) (y := W') f hd
    have hf' : combine hQ p₁ p₂ H ≫ k''.1 = f := fac_desc
    rw [← hf']
    refine congrArg (fun t : tensorColour hQ Y₁ Y₂ ⟶ W' => combine hQ p₁ p₂ H ≫ t.1)
      ((hΘ W').1 ?_)
    refine Eq.trans ?_ hk'.symm
    refine colourHom_ext hκ ?_
    refine Eq.trans (b := g) ((key k'').symm.trans ?_) (Eq.symm ?_)
    · rw [hf']
      exact hf.2
    · exact fac_desc

variable {n : ℕ} {z : Fin n → Colour Q} {π : ∀ i, y ⟶ (z i).1}

include hP hQ in
/-- An arrow into the image of a tuple is universal after a universal arrow out of the tuple that
only selects components over which it is universal. -/
theorem isUniversalArrow_comp_op (hπ : IsOperatorTuple Q π) (hy : Q.obj y = FinPtd.of n)
    (θ : x ⟶ R.functor.obj y) {m : ℕ} (e : Fin m → Fin n) (he : Function.Injective e)
    (hθ : ∀ j, IsUniversalArrow P (θ ≫ R.op (π (e j)))) {Y : Colour Q} {p : y ⟶ Y.1}
    (hp : IsUniversalArrow Q p) (χ : FinPtd.of.{w} n ⟶ FinPtd.of 1) (hχ : Q.IsHomLift χ p)
    (hsel : ∀ i, (∀ j, e j ≠ i) → χ i = none) : IsUniversalArrow P (θ ≫ R.op p) := by
  classical
  obtain ⟨y', π', hy', hπ'⟩ := hQ.exists_tuple (fun j => (z (e j)).1) fun j => (z (e j)).2
  let δ : FinPtd.of.{w} n ⟶ FinPtd.of m := fun i =>
    if h : ∃ j, e j = i then some h.choose else none
  have hδ : ∀ j, δ ≫ FinPtd.rho.{w} m j = FinPtd.rho.{w} n (e j) := fun j => by
    funext (i : Fin n)
    change (δ i).bind (FinPtd.rho.{w} m j) = FinPtd.rho.{w} n (e j) i
    by_cases h : ∃ j', e j' = i
    · have := h.choose_spec
      simp only [δ, dif_pos h, Option.bind_some, FinPtd.rho]
      grind [Function.Injective]
    · simp only [δ, dif_neg h, Option.bind_none, FinPtd.rho]
      grind
  obtain ⟨h, ⟨hh, hcomp⟩, -⟩ := hQ.existsUnique_components π' hy' hπ' y (eqToHom hy ≫ δ)
    (fun j => π (e j)) fun j => by
      have := (hπ (e j)).toIsHomLift
      refine IsHomLift.of_fac' Q _ _ rfl (z (e j)).2 ?_
      simp [IsHomLift.fac' Q (FinPtd.rho.{w} n (e j)) (π (e j)), reassoc_of% (hδ j)]
  have hu : IsUniversalArrow Q h :=
    hπ'.isUniversalArrow_of_components hQ hy' h fun j => hcomp j ▸ hπ.isUniversalArrow (e j)
  let χ' : FinPtd.of.{w} m ⟶ FinPtd.of 1 := fun j => χ (e j)
  have hfac : δ ≫ χ' = χ := funext fun (i : Fin n) => by
    change (δ i).bind χ' = χ i
    by_cases h : ∃ j', e j' = i
    · simp only [δ, dif_pos h, Option.bind_some, χ', h.choose_spec]
    · simp only [δ, dif_neg h, Option.bind_none]
      exact (hsel i (not_exists.1 h)).symm
  obtain ⟨p', ⟨hp'φ, hp'⟩, -⟩ := hu Y.1 p (eqToHom hy' ≫ χ' ≫ eqToHom Y.2.symm) (by
    simp [IsHomLift.fac' Q (eqToHom hy ≫ δ) h, IsHomLift.fac' Q χ p, reassoc_of% hfac])
  have hup : IsUniversalArrow Q p' := by
    refine isUniversalArrow_of_comp hu ?_
    rw [hp']
    exact hp
  rw [← hp', OperatorMap.op, R.functor.map_comp, ← Category.assoc]
  refine IsUniversalArrow.comp ?_ (R.preservesUniversal _ hup)
  have hRπ' : IsOperatorTuple P fun j => R.functor.map (π' j) := fun j => by
    refine (R.preservesUniversal _ (hπ'.isUniversalArrow j)).isStronglyCocartesian ?_
    have := (hπ' j).toIsHomLift
    refine IsHomLift.of_fac' P _ _ ((R.obj_eq y').trans hy')
      ((R.obj_eq _).trans (z (e j)).2) ?_
    rw [R.map_eq, IsHomLift.fac' Q (FinPtd.rho.{w} m j) (π' j)]
    simp
  refine hRπ'.isUniversalArrow_of_components hP ((R.obj_eq y').trans hy') _ fun j => ?_
  rw [Category.assoc, ← R.functor.map_comp, hcomp j]
  exact hθ j

/-- **An arrow into the image of a tuple with one component that is not universal** is universal
over the merge of the tuple, when that component is universal up to an arrow that stays universal
after tensoring with every object. -/
theorem isUniversalOver_of_components {n : ℕ} {z : Fin (n + 1) → Colour Q}
    {π : ∀ i, y ⟶ (z i).1} (hπ : IsOperatorTuple Q π) (hy : Q.obj y = FinPtd.of (n + 1))
    {φ : a ⟶ FinPtd.of.{w} (n + 1)} {ψ : FinPtd.of.{w} (n + 1) ⟶ FinPtd.of 1}
    (hψ : ∀ i : Fin (n + 1), ψ i = some (0 : Fin 1)) (θ : x ⟶ R.functor.obj y)
    (hθ : P.IsHomLift φ θ) (i₀ : Fin (n + 1))
    (hothers : ∀ i, i ≠ i₀ → IsUniversalArrow P (θ ≫ R.op (π i))) {X₁ : Colour P}
    {u₁ : x ⟶ X₁.1} (hu₁ : IsUniversalArrow P u₁) (Θ : X₁ ⟶ R.colour (z i₀))
    (e₁ : u₁ ≫ Θ.1 = θ ≫ R.op (π i₀))
    (hΘ : ∀ Z, (colourFunctor hQ hP R).IsUniversalArrowTo
      (MonoidalCategoryStruct.whiskerRight (C := Colours hP) Θ ((colourFunctor hQ hP R).obj Z) ≫
        μ (colourFunctor hQ hP R) (z i₀) Z)) :
    IsUniversalOver P Q R.functor φ ψ θ := by
  let χ : FinPtd.of.{w} (n + 1) ⟶ FinPtd.of 1 := fun i =>
    if i = i₀ then none else some (0 : Fin 1)
  obtain ⟨Y, p, hp⟩ := hQ.exists_lift y (eqToHom hy ≫ χ)
  let Y₂ : Colour Q := ⟨Y, IsHomLift.codomain_eq Q (eqToHom hy ≫ χ) p⟩
  have hup := isUniversalArrow_of_isStronglyCocartesian hp
  have hpχ : Q.IsHomLift χ p := by
    have := hp.toIsHomLift
    refine IsHomLift.of_fac' Q χ p hy Y₂.2 ?_
    rw [IsHomLift.fac' Q (eqToHom hy ≫ χ) p]
    simp
  have hs₂ : selection (x := Y₂) p = eqToHom hy ≫ χ := selection_of_isHomLift (x := Y₂) p hpχ
  have hs₁ := selection_proj hπ hy i₀
  have hH : Disjoint (FinPtd.rho.{w} (n + 1) i₀) χ := fun (k : Fin (n + 1)) => by
    change (if k = i₀ then some (0 : Fin 1) else none) = none ∨ χ k = none
    by_cases h : k = i₀ <;> simp [χ, h]
  have H : Disjoint (selection (π i₀)) (selection (x := Y₂) p) := by
    rw [hs₁, hs₂]
    exact hH.comp _
  refine isUniversalOver_of_pair hP hQ R θ hθ (π i₀) (Y₂ := Y₂) p H
    (hπ.isUniversalArrow i₀) hup ?_ hu₁ Θ e₁ ?_ (hΘ Y₂)
  · refine isHomLift_of_selection _ hy ?_
    rw [selection_combine, hs₁, hs₂, ← comp_union]
    refine congrArg (eqToHom hy ≫ ·) (funext fun (k : Fin (n + 1)) => ?_)
    change (if k = i₀ then some (0 : Fin 1) else none).or (χ k) = ψ k
    by_cases h : k = i₀ <;> simp [χ, h, hψ]
  · refine isUniversalArrow_comp_op hP hQ R hπ hy θ i₀.succAbove Fin.succAbove_right_injective
      (fun j => hothers _ (Fin.succAbove_ne i₀ j)) (Y := Y₂) hup χ hpχ fun i hi => ?_
    have : i = i₀ := by
      by_contra h
      obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq h
      exact hi j hj
    simp [χ, this]

end LanglandsSpectral
