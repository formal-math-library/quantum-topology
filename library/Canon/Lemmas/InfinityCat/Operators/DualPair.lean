import Canon.Lemmas.InfinityCat.Operators.Operations
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Dual pairs give exact pairings

A dual pair of objects over `{*, 1}` in a category of operators is an exact pairing in the
symmetric monoidal category of these objects: the evaluation and the coevaluation descend along
the coCartesian arrows, a zigzag becomes a triangle identity, and the symmetric zigzag becomes
the other one.

## Main results

* `InfinityCat.Operators.zigzag_of_isZigzag`: a zigzag gives a triangle identity.
* `InfinityCat.Operators.nonempty_exactPairing_of_isDualPair`: a dual pair gives an exact pairing.
-/

universe w u v

open CategoryTheory MonoidalCategory

namespace InfinityCat

namespace Operators

variable {E : Type u} [Category.{v} E] {P : E ⥤ FinPtd.{w}}

section

variable (hP : IsOperatorCategory P)

/-- The middle part of the two triangle identities agree: both permute three factors in the same
way. -/
theorem swap_rotate (x y : Colour P) :
    swapHom hP (tensorColour hP x y) y ≫ (assocIso hP y x y).inv ≫
        swapHom hP (tensorColour hP y x) y =
      tensorMap hP (swapHom hP x y) (𝟙 y) ≫ (assocIso hP y x y).hom ≫
        tensorMap hP (𝟙 y) (swapHom hP x y) := by
  have key : ∀ {a : E} (f : a ⟶ y.1) (g : a ⟶ x.1) (h : a ⟶ y.1)
      (H₁ : Disjoint (selection g) (selection h))
      (H₂ : Disjoint (selection f) (selection (combine hP g h H₁))),
      combine hP f (combine hP g h H₁) H₂ ≫ (assocIso hP y x y).inv.1 =
        combine hP (combine hP f g (by
            rw [selection_combine, disjoint_union_right] at H₂; exact H₂.1)) h (by
            rw [selection_combine, disjoint_union_left]
            rw [selection_combine, disjoint_union_right] at H₂
            exact ⟨H₂.2, H₁⟩) := by
    intro a f g h H₁ H₂
    have H₂' := H₂
    rw [selection_combine, disjoint_union_right] at H₂'
    have H₃ : Disjoint (selection (combine hP f g H₂'.1)) (selection h) := by
      rw [selection_combine, disjoint_union_left]; exact ⟨H₂'.2, H₁⟩
    rw [← combine_assocIso hP f g h H₂'.1 H₃, Category.assoc, ← colourHom_comp_val,
      Iso.hom_inv_id, colourHom_id_val, Category.comp_id]
  refine colourHom_ext (isUniversalArrow_bracketLeft hP x y y) ?_
  simp [bracketLeft, combine_tensorMap, combine_tensorMap_assoc, combine_assocIso_assoc,
    combine_swap, combine_swap_assoc, reassoc_of% @key]

/-- A zigzag of a coevaluation and an evaluation that descend to `η` and `ε` gives the triangle
identity for these. -/
theorem zigzag_of_isZigzag {X Y U T : Colour P} {z p q : E} 
    {h : z ⟶ U.1} (π : ∀ i : Fin 2, p ⟶ ![X.1, Y.1] i) (κ : ∀ i : Fin 2, q ⟶ ![Y.1, X.1] i)
    {c : p ⟶ T.1} {η : z ⟶ T.1} {ε : q ⟶ U.1} (eU : U ≅ unitColour hP)
    (eT : T ≅ tensorColour hP X Y) (η' : unitColour hP ⟶ tensorColour hP X Y)
    (ε' : tensorColour hP Y X ⟶ unitColour hP) (hh : h ≫ eU.hom.1 = unitOp hP z)
    (hη : unitOp hP z ≫ η'.1 = η ≫ eT.hom.1)
    (Hπ : Disjoint (selection (x := X) (π 0)) (selection (x := Y) (π 1)))
    (hc : c ≫ eT.hom.1 = combine hP (x := X) (y := Y) (π 0) (π 1) Hπ)
    (Hκ : Disjoint (selection (x := Y) (κ 0)) (selection (x := X) (κ 1)))
    (hε : combine hP (x := Y) (y := X) (κ 0) (κ 1) Hκ ≫ ε'.1 = ε ≫ eU.hom.1)
    (hzig : IsZigzag P h π κ c η ε) :
    tensorMap hP η' (𝟙 X) ≫ (assocIso hP X Y X).hom ≫ tensorMap hP (𝟙 X) ε' =
      (unitLeft hP X).hom ≫ (unitRight hP X).inv := by
  obtain ⟨w, tx, xu, ω, τ, σ, e, e', a, b, o, ι, j, r, k, ⟨hω, hτ, hσ⟩, ⟨-, he₀, he₁⟩,
    ⟨-, he'₀, he'₁⟩, ⟨-, ha₀, ha₁⟩, ⟨-, hb₀, hb₁⟩, -, ⟨-, hι₀, hι₁⟩, ⟨-, hj₀, hj₁⟩, ⟨hr, hιr⟩,
    ⟨hk, hak, hjk⟩⟩ := hzig
  let ω₀ : w ⟶ X.1 := ω 0
  let ω₁ : w ⟶ Y.1 := ω 1
  let ω₂ : w ⟶ X.1 := ω 2
  let τ₀ : tx ⟶ T.1 := τ 0
  let τ₁ : tx ⟶ X.1 := τ 1
  let σ₀ : xu ⟶ X.1 := σ 0
  let σ₁ : xu ⟶ U.1 := σ 1
  have hw : P.obj w = FinPtd.of 3 :=
    have := (hω 0).toIsHomLift; IsHomLift.domain_eq P (FinPtd.rho.{_} 3 0) (ω 0)
  have htx : P.obj tx = FinPtd.of 2 :=
    have := (hτ 0).toIsHomLift; IsHomLift.domain_eq P (FinPtd.rho.{_} 2 0) (τ 0)
  have hxu : P.obj xu = FinPtd.of 2 :=
    have := (hσ 0).toIsHomLift; IsHomLift.domain_eq P (FinPtd.rho.{_} 2 0) (σ 0)
  have sτ₀ : selection τ₀ = eqToHom htx ≫ FinPtd.rho.{_} 2 0 :=
    selection_of_isHomLift τ₀ (hτ 0).toIsHomLift
  have sτ₁ : selection τ₁ = eqToHom htx ≫ FinPtd.rho.{_} 2 1 :=
    selection_of_isHomLift τ₁ (hτ 1).toIsHomLift
  have sσ₀ : selection σ₀ = eqToHom hxu ≫ FinPtd.rho.{_} 2 0 :=
    selection_of_isHomLift σ₀ (hσ 0).toIsHomLift
  have sσ₁ : selection σ₁ = eqToHom hxu ≫ FinPtd.rho.{_} 2 1 :=
    selection_of_isHomLift σ₁ (hσ 1).toIsHomLift
  have Hτ : Disjoint (selection (τ₀ ≫ eT.hom.1)) (selection τ₁) := by
    rw [selection_comp_colourHom, sτ₀, sτ₁]
    exact (disjoint_rho (by decide)).comp _
  have Hσ : Disjoint (selection σ₀) (selection (σ₁ ≫ eU.hom.1)) := by
    rw [selection_comp_colourHom, sσ₀, sσ₁]
    exact (disjoint_rho (by decide)).comp _
  have dτ : ∀ {d : E} (g : d ⟶ tx),
      Disjoint (selection (g ≫ τ₀ ≫ eT.hom.1)) (selection (g ≫ τ₁)) := fun g => by
    rw [selection_comp g (τ₀ ≫ eT.hom.1), selection_comp g τ₁]
    exact Hτ.comp _
  have dσ : ∀ {d : E} (g : d ⟶ xu),
      Disjoint (selection (g ≫ σ₀)) (selection (g ≫ σ₁ ≫ eU.hom.1)) := fun g => by
    rw [selection_comp g σ₀, selection_comp g (σ₁ ≫ eU.hom.1)]
    exact Hσ.comp _
  have ha₁' : a ≫ τ₁ = ω₂ := ha₁
  have hb₀' : b ≫ σ₀ = ω₀ := hb₀
  have hj₁' : j ≫ τ₁ = 𝟙 X.1 := hj₁
  have uτ : IsUniversalArrow P (combine hP (τ₀ ≫ eT.hom.1) τ₁ Hτ) :=
    isUniversalArrow_combine hP _ ((hτ.isUniversalArrow 0).comp
      (@isUniversalArrow_of_isIso _ _ P _ _ eT.hom.1
        (inferInstanceAs (IsIso (Functor.Fiber.fiberInclusion.map eT.hom)))))
      (hτ.isUniversalArrow 1)
  have uσ : IsUniversalArrow P (combine hP σ₀ (σ₁ ≫ eU.hom.1) Hσ) :=
    isUniversalArrow_combine hP _ (hσ.isUniversalArrow 0) ((hσ.isUniversalArrow 1).comp
      (@isUniversalArrow_of_isIso _ _ P _ _ eU.hom.1
        (inferInstanceAs (IsIso (Functor.Fiber.fiberInclusion.map eU.hom)))))
  let r' := desc uσ (y := X) r (by
    rw [selection_combine, selection_comp_colourHom, sσ₀, sσ₁, ← comp_union, ← fold_two,
      selection_of_isHomLift r hr])
  let k' := desc uτ (y := X) k (by
    rw [selection_combine, selection_comp_colourHom, sτ₀, sτ₁, ← comp_union, ← fold_two,
      selection_of_isHomLift k hk])
  have ho : (o ≫ h) ≫ eU.hom.1 = unitOp hP X.1 := by rw [Category.assoc, hh, comp_unitOp]
  have hr' : r' = (unitRight hP X).hom := by
    refine colourHom_ext (isUniversalArrow_combine_unitRight hP X) ?_
    rw [combine_unitRight]
    have e₁ : ι ≫ combine hP σ₀ (σ₁ ≫ eU.hom.1) Hσ =
        combine hP (x := X) (𝟙 X.1) (unitOp hP X.1) (disjoint_selection_noPoint hP _) :=
      (comp_combine hP _ _ _ _).trans (combine_congr hP hι₀
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ eU.hom.1) hι₁).trans ho)) _)
    rw [← e₁, Category.assoc, fac_desc (g := r)]
    exact hιr
  have hk' : k' = (assocIso hP X Y X).hom ≫ tensorMap hP (𝟙 X) ε' ≫ r' := by
    have sω : ∀ (i : Fin 3) (Z : Colour P) (f : w ⟶ Z.1),
        P.IsHomLift (FinPtd.rho.{_} 3 i) f →
          selection f = eqToHom hw ≫ FinPtd.rho.{_} 3 i :=
      fun i Z f hf => selection_of_isHomLift f hf
    have d : ∀ i j : Fin 3, i ≠ j → Disjoint (eqToHom hw ≫ FinPtd.rho.{_} 3 i)
        (eqToHom hw ≫ FinPtd.rho.{_} 3 j) := fun i j hij => (disjoint_rho hij).comp _
    have s₀ := sω 0 X ω₀ (hω 0).toIsHomLift
    have s₁ := sω 1 Y ω₁ (hω 1).toIsHomLift
    have s₂ := sω 2 X ω₂ (hω 2).toIsHomLift
    have H₁ : Disjoint (selection ω₀) (selection ω₁) := by rw [s₀, s₁]; exact d 0 1 (by decide)
    have H₂ : Disjoint (selection (combine hP ω₀ ω₁ H₁)) (selection ω₂) := by
      rw [selection_combine, disjoint_union_left, s₀, s₁, s₂]
      exact ⟨d 0 2 (by decide), d 1 2 (by decide)⟩
    have H₃ : Disjoint (selection ω₁) (selection ω₂) := by rw [s₁, s₂]; exact d 1 2 (by decide)
    refine colourHom_ext (f := combine hP (combine hP ω₀ ω₁ H₁) ω₂ H₂)
      (isUniversalArrow_combine hP _ (isUniversalArrow_combine hP _ (hω.isUniversalArrow 0)
        (hω.isUniversalArrow 1)) (hω.isUniversalArrow 2)) ?_
    have ec : a ≫ τ₀ ≫ eT.hom.1 = combine hP ω₀ ω₁ H₁ := by
      rw [← Category.assoc]
      refine (congrArg (· ≫ eT.hom.1) ha₀).trans ?_
      rw [Category.assoc, hc]
      exact (comp_combine hP _ _ _ _).trans (combine_congr hP he₀ he₁ _)
    have eb : b ≫ σ₁ ≫ eU.hom.1 = combine hP ω₁ ω₂ H₃ ≫ ε'.1 := by
      rw [← Category.assoc]
      refine (congrArg (· ≫ eU.hom.1) hb₁).trans ?_
      rw [Category.assoc, ← hε, ← Category.assoc]
      exact congrArg (· ≫ ε'.1)
        ((comp_combine hP _ _ _ _).trans (combine_congr hP he'₀ he'₁ _))
    have hka : combine hP (combine hP ω₀ ω₁ H₁) ω₂ H₂ ≫ k'.1 = a ≫ k := by
      rw [← combine_congr hP ec ha₁' (dτ _), ← comp_combine hP a _ _ Hτ, Category.assoc,
        fac_desc]
    rw [hka, hak]
    simp only [colourHom_comp_val]
    rw [combine_assocIso_assoc, combine_tensorMap_assoc]
    simp only [colourHom_id_val, Category.comp_id]
    rw [← combine_congr hP hb₀' eb (dσ _), ← comp_combine hP b _ _ Hσ, Category.assoc,
      fac_desc]
  have hj : tensorMap hP η' (𝟙 X) ≫ k' = (unitLeft hP X).hom := by
    refine colourHom_ext (isUniversalArrow_combine_unitLeft hP X) ?_
    rw [combine_unitLeft]
    simp only [colourHom_comp_val, combine_tensorMap_assoc, colourHom_id_val, Category.comp_id]
    have eη : j ≫ τ₀ ≫ eT.hom.1 = unitOp hP X.1 ≫ η'.1 := by
      rw [← Category.assoc]
      refine (congrArg (· ≫ eT.hom.1) hj₀).trans ?_
      rw [Category.assoc, ← hη, ← Category.assoc, comp_unitOp]
    rw [← combine_congr hP eη hj₁' (dτ _),
      ← comp_combine hP j _ _ Hτ, Category.assoc, fac_desc]
    exact hjk
  rw [hk', hr'] at hj
  rw [← cancel_mono (unitRight hP X).hom]
  simpa [Category.assoc] using hj

/-- A dual pair of objects over `{*, 1}` is an exact pairing. -/
theorem nonempty_exactPairing_of_isDualPair (x y : Colours hP)
    (h : IsDualPair P x.1 y.1) : Nonempty (ExactPairing x y) := by
  obtain ⟨hx, hy, z, u, q, h, κ, ε, t, p, π, c, η, s, s', ⟨hπ, hκ⟩, hh, hc, hη, hε, ⟨hs, hs₀, hs₁⟩,
    ⟨hs', hs'₀, hs'₁⟩, hzig, hzig'⟩ := h
  let X : Colour P := x
  let Y : Colour P := y
  let U : Colour P := ⟨u, have := hh.toIsHomLift; IsHomLift.codomain_eq P (FinPtd.fold.{_} 0) h⟩
  let T : Colour P := ⟨t, have := hc.toIsHomLift; IsHomLift.codomain_eq P (FinPtd.fold.{_} 2) c⟩
  have hz : P.obj z = FinPtd.of 0 :=
    have := hh.toIsHomLift; IsHomLift.domain_eq P (FinPtd.fold.{_} 0) h
  have hempty : ∀ (V : Colour P) (f : z ⟶ V.1), selection f = noPoint (P.obj z) := by
    intro V f
    funext (k : Fin (P.obj z).card)
    exact (Fin.cast (congrArg FinPtd.card hz) k).elim0
  let π₀ : p ⟶ X.1 := π 0
  let π₁ : p ⟶ Y.1 := π 1
  let κ₀ : q ⟶ Y.1 := κ 0
  let κ₁ : q ⟶ X.1 := κ 1
  let h' : z ⟶ U.1 := h
  let η₀ : z ⟶ T.1 := η
  let c' : p ⟶ T.1 := c
  let ε₀ : q ⟶ U.1 := ε
  have sπ₀ := selection_of_isHomLift π₀ (hπ 0).toIsHomLift
  have sπ₁ := selection_of_isHomLift π₁ (hπ 1).toIsHomLift
  have sκ₀ := selection_of_isHomLift κ₀ (hκ 0).toIsHomLift
  have sκ₁ := selection_of_isHomLift κ₁ (hκ 1).toIsHomLift
  have Hπ : Disjoint (selection π₀) (selection π₁) := by
    rw [sπ₀, sπ₁]; exact (disjoint_rho (by decide)).comp _
  have Hκ : Disjoint (selection κ₀) (selection κ₁) := by
    rw [sκ₀, sκ₁]; exact (disjoint_rho (by decide)).comp _
  have sc : selection c' = selection (combine hP π₀ π₁ Hπ) := by
    rw [selection_combine, sπ₀, sπ₁, ← comp_union, ← fold_two,
      selection_of_isHomLift c' hc.toIsHomLift]
  let eU : U ≅ unitColour hP :=
    descIso (f := h') (g := unitOp hP z) (isUniversalArrow_of_isStronglyCocartesian hh)
      (isUniversalArrow_unitOp hP z) (by rw [hempty U h', selection_unitOp])
  let eT : T ≅ tensorColour hP X Y :=
    descIso (f := c') (g := combine hP π₀ π₁ Hπ) (isUniversalArrow_of_isStronglyCocartesian hc)
      (isUniversalArrow_combine hP _ (hπ.isUniversalArrow 0) (hπ.isUniversalArrow 1)) sc
  let η' : unitColour hP ⟶ tensorColour hP X Y :=
    desc (isUniversalArrow_unitOp hP z) (η₀ ≫ eT.hom.1)
      (by rw [selection_comp_colourHom, hempty T η₀, selection_unitOp])
  let ε' : tensorColour hP Y X ⟶ unitColour hP :=
    desc (f := combine hP κ₀ κ₁ Hκ)
      (isUniversalArrow_combine hP _ (hκ.isUniversalArrow 0) (hκ.isUniversalArrow 1))
      (ε₀ ≫ eU.hom.1) (by
        rw [selection_comp_colourHom, selection_combine, sκ₀, sκ₁, ← comp_union, ← fold_two,
          selection_of_isHomLift ε₀ hε])
  have hU : h' ≫ eU.hom.1 = unitOp hP z := by simp only [eU, fac_descIso]
  have hT : c' ≫ eT.hom.1 = combine hP π₀ π₁ Hπ := by simp only [eT, fac_descIso]
  have fη : unitOp hP z ≫ η'.1 = η₀ ≫ eT.hom.1 := by simp only [η', fac_desc]
  have fε : combine hP κ₀ κ₁ Hκ ≫ ε'.1 = ε₀ ≫ eU.hom.1 := by simp only [ε', fac_desc]
  have first := zigzag_of_isZigzag hP (X := X) (Y := Y) (U := U) (T := T) π κ eU eT η' ε' hU fη
    Hπ hT Hκ fε hzig
  let β : tensorColour hP X Y ≅ tensorColour hP Y X :=
    ⟨swapHom hP X Y, swapHom hP Y X, swapHom_swapHom hP X Y, swapHom_swapHom hP Y X⟩
  have second := zigzag_of_isZigzag hP (X := Y) (Y := X) (U := U) (T := T) (c := s' ≫ c)
    (ε := s ≫ ε) κ π eU (eT ≪≫ β) (η' ≫ β.hom) (swapHom hP X Y ≫ ε') hU
    (by
      change unitOp hP z ≫ η'.1 ≫ (swapHom hP X Y).1 = η₀ ≫ eT.hom.1 ≫ (swapHom hP X Y).1
      rw [← Category.assoc, fη, Category.assoc])
    Hκ (by
      change (s' ≫ c') ≫ eT.hom.1 ≫ (swapHom hP X Y).1 = _
      rw [Category.assoc, reassoc_of% hT, combine_swap, comp_combine]
      exact combine_congr hP hs'₁ hs'₀ _)
    Hπ (by
      change combine hP π₀ π₁ Hπ ≫ (swapHom hP X Y).1 ≫ ε'.1 = (s ≫ ε₀) ≫ eU.hom.1
      rw [combine_swap_assoc, Category.assoc, ← fε, ← Category.assoc s, comp_combine]
      exact congrArg (· ≫ ε'.1) (combine_congr hP hs₀.symm hs₁.symm _))
    hzig'
  refine ⟨⟨η', ε', ?_, first⟩⟩
  have rotate : (β_ (x ⊗ y) y).hom ≫ (α_ y x y).inv ≫ (β_ (y ⊗ x) y).hom =
      (β_ x y).hom ▷ y ≫ (α_ y x y).hom ≫ y ◁ (β_ x y).hom := swap_rotate hP x y
  let η'' : 𝟙_ (Colours hP) ⟶ x ⊗ y := η'
  let ε'' : y ⊗ x ⟶ 𝟙_ (Colours hP) := ε'
  have second' : (η'' ≫ (β_ x y).hom) ▷ y ≫ (α_ y x y).hom ≫
      y ◁ ((β_ x y).hom ≫ ε'') = (λ_ y).hom ≫ (ρ_ y).inv := second
  have eη : y ◁ η'' = (β_ y (𝟙_ _)).hom ≫ η'' ▷ y ≫ (β_ (x ⊗ y) y).hom := by
    rw [BraidedCategory.braiding_naturality_left, SymmetricCategory.symmetry_assoc]
  have eε : ε'' ▷ y = (β_ (y ⊗ x) y).hom ≫ y ◁ ε'' ≫ (β_ y (𝟙_ _)).hom := by
    rw [BraidedCategory.braiding_naturality_right, SymmetricCategory.symmetry_assoc]
  change y ◁ η'' ≫ (α_ y x y).inv ≫ ε'' ▷ y = (ρ_ y).hom ≫ (λ_ y).inv
  rw [eη, eε]
  simp only [Category.assoc]
  rw [reassoc_of% rotate, ← MonoidalCategory.whiskerLeft_comp_assoc,
    ← MonoidalCategory.comp_whiskerRight_assoc, reassoc_of% second']
  simp [braiding_tensorUnit_right]

end

end Operators

end InfinityCat
