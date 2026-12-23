/-
The value of a coupon with one leg bent down beside it.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.HookPiece

/-!
# A coupon with one leg bent down

A flat drawing has one coupon without lower legs.  One of its two legs rises to the top, the other
one turns and ends at the bottom.  Cut between the coupon and the turn, the drawing is the coupon
beside a strand and a maximum beside a strand.

## Main results

* `FurtherNotions.KirbyValue.arrow_presentedVal_hook_left`: the first leg is bent down on the left.
* `FurtherNotions.KirbyValue.arrow_presentedVal_hook_right`: the second leg is bent down on the right.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB TangleB.RibbonCat Autonomous
  Autonomous.WordCat DefectTQFT.FrobeniusNetwork

universe v u

noncomputable section

namespace FurtherNotions.KirbyValue

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {A B : Boundary C} {D : Diagram A B}

/-- The value between rows of one point, from the value between their words. -/
theorem arrow_presentedVal_of_planarValue (hθ : TensorCat.IsRibbon θ) (hA : A.IsCentred)
    (hB : B.IsCentred) {p q : C × Bool} (eA : A.colWord = [p]) (eB : B.colWord = [q])
    (g : signedObj p ⟶ signedObj q)
    (hg : planarValue hθ D hA hB = (castIso signedObj eA).hom ≫ (ρ_ (signedObj p)).hom ≫ g ≫
      (ρ_ (signedObj q)).inv ≫ (castIso signedObj eB).inv) :
    Arrow.mk (D.presentedVal hθ hA hB) = Arrow.mk g := by
  have key (Z : Boundary C) (z : C × Bool) (eZ : Z.colWord = [z]) : ∃ e : Z.evalObj = signedObj z,
      Z.evalObjIso.hom ≫ (castIso signedObj eZ).hom = eqToHom e ≫ (ρ_ (signedObj z)).inv := by
    have hZ : Z.evalObj = signedObj z := by
      have h := Z.map_ptObj_pointList
      rw [eZ] at h
      show tensorList (Z.pointList.map Boundary.ptObj) = signedObj z
      rw [h]
      rfl
    exact ⟨hZ, by
      have := Boundary.tensorListIso_of_eq_singleton signedObj Z.map_ptObj_pointList eZ hZ
      simpa [Boundary.evalObjIso] using this⟩
  obtain ⟨e, he⟩ := key A p eA
  obtain ⟨e', he'⟩ := key B q eB
  have h : D.presentedVal hθ hA hB = eqToHom e ≫ g ≫ eqToHom e'.symm := by
    have h1 : D.presentedVal hθ hA hB =
        A.evalObjIso.hom ≫ planarValue hθ D hA hB ≫ B.evalObjIso.inv := by
      simp [planarValue]
    have h2 : (ρ_ (signedObj q)).inv ≫ (castIso signedObj eB).inv ≫ B.evalObjIso.inv =
        eqToHom e'.symm := by
      rw [← cancel_mono B.evalObjIso.hom, ← cancel_mono (castIso signedObj eB).hom]
      simp [he']
    rw [h1, hg]
    simp only [Category.assoc]
    rw [h2, reassoc_of% he]
    simp
  rw [h]
  have key' : ∀ {P P' Q Q' : C} (eP : P' = P) (eQ : Q = Q') (f : P ⟶ Q),
      Arrow.mk (eqToHom eP ≫ f ≫ eqToHom eQ) = Arrow.mk f := by
    intro P P' Q Q' eP eQ f
    subst eP eQ
    simp
  exact key' e e'.symm g

omit [MonoidalCategory C] [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C]
  [BraidedCategory C] in
/-- Two bands between words, composed. -/
theorem comp_bands {P Q R P' Q' R' P'' R'' : C} (a : P ≅ P') (b : Q ≅ Q') (c : R ≅ R')
    (x : P' ≅ P'') (y : R' ≅ R'') {f : P' ⟶ Q'} {f' : Q' ⟶ R'} {g : P'' ⟶ R''}
    (h : f ≫ f' = x.hom ≫ g ≫ y.inv) :
    (a.hom ≫ f ≫ b.inv) ≫ b.hom ≫ f' ≫ c.inv = a.hom ≫ x.hom ≫ g ≫ y.inv ≫ c.inv := by
  simp [reassoc_of% h]

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- The comparison of the two products of a list of two letters. -/
theorem tensorListIso_pair_hom (p q : C × Bool) : (tensorListIso signedObj [p, q]).hom =
    signedObj p ◁ (ρ_ (signedObj q)).inv := by
  show 𝟙 _ ≫ signedObj p ◁ ((ρ_ (signedObj q)).inv ≫ signedObj q ◁ 𝟙 (𝟙_ C)) = _
  simp

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The bands of a coupon with its first leg bent down on the left. -/
theorem hook_bands_left (θ : 𝟭 C ≅ 𝟭 C) (X Y : C) (s n : Bool)
    (g : 𝟙_ C ⟶ signedObj (X, s) ⊗ signedObj (Y, n)) :
    listWhiskerLeft signedObj [(X, !s)] ((appIso signedObj [] []).hom ≫
        ((tensorListIso signedObj []).inv ≫ g ≫ (tensorListIso signedObj [(X, s), (Y, n)]).hom) ▷
          listObj signedObj [] ≫ (appIso signedObj [(X, s), (Y, n)] []).inv) ≫
      listWhiskerLeft signedObj [] ((appIso signedObj [(X, !s), (X, s)] [(Y, n)]).hom ≫
        (valuation θ X).gen (.cap s) ▷ listObj signedObj [(Y, n)] ≫
          (appIso signedObj [] [(Y, n)]).inv) =
    (ρ_ (signedObj (X, !s))).hom ≫ ((ρ_ (signedObj (X, !s))).inv ≫ signedObj (X, !s) ◁ g ≫
      (α_ (signedObj (X, !s)) (signedObj (X, s)) (signedObj (Y, n))).inv ≫
        ((valuation θ X).pairing s).evaluation' ▷ signedObj (Y, n) ≫ (λ_ _).hom) ≫
      (ρ_ (signedObj (Y, n))).inv := by
  have hε : (valuation θ X).gen (.cap s) = signedObj (X, !s) ◁ (ρ_ (signedObj (X, s))).hom ≫
    ((valuation θ X).pairing s).evaluation' := rfl
  rw [hε, tensorListIso_pair_hom]
  simp only [listWhiskerLeft, appIso_cons, appIso_nil, Iso.trans_hom, Iso.trans_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.symm_hom, Iso.symm_inv, tensorListIso_nil,
    Iso.refl_inv]
  dsimp only [valuation_obj]
  monoidal

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The bands of a coupon with its second leg bent down on the right. -/
theorem hook_bands_right (θ : 𝟭 C ≅ 𝟭 C) (X Y : C) (s n : Bool)
    (g : 𝟙_ C ⟶ signedObj (Y, n) ⊗ signedObj (X, !s)) :
    listWhiskerLeft signedObj [] ((appIso signedObj [] [(X, s)]).hom ≫
        ((tensorListIso signedObj []).inv ≫ g ≫ (tensorListIso signedObj [(Y, n), (X, !s)]).hom) ▷
          listObj signedObj [(X, s)] ≫ (appIso signedObj [(Y, n), (X, !s)] [(X, s)]).inv) ≫
      listWhiskerLeft signedObj [(Y, n)] ((appIso signedObj [(X, !s), (X, s)] []).hom ≫
        (valuation θ X).gen (.cap s) ▷ listObj signedObj [] ≫ (appIso signedObj [] []).inv) =
    (ρ_ (signedObj (X, s))).hom ≫ ((λ_ (signedObj (X, s))).inv ≫ g ▷ signedObj (X, s) ≫
      (α_ (signedObj (Y, n)) (signedObj (X, !s)) (signedObj (X, s))).hom ≫
        signedObj (Y, n) ◁ ((valuation θ X).pairing s).evaluation' ≫ (ρ_ _).hom) ≫
      (ρ_ (signedObj (Y, n))).inv := by
  have hε : (valuation θ X).gen (.cap s) = signedObj (X, !s) ◁ (ρ_ (signedObj (X, s))).hom ≫
    ((valuation θ X).pairing s).evaluation' := rfl
  rw [hε, tensorListIso_pair_hom]
  simp only [listWhiskerLeft, appIso_cons, appIso_nil, Iso.trans_hom, Iso.trans_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.symm_hom, Iso.symm_inv, tensorListIso_nil,
    Iso.refl_inv]
  dsimp only [valuation_obj]
  monoidal

/-- **A coupon whose first leg is bent down on the left.** -/
theorem arrow_presentedVal_hook_left (hθ : TensorCat.IsRibbon θ) (hD : D.IsFlat)
    (hA : A.IsCentred) (hB : B.IsCentred) {c₀ : Fin D.graph.coupons} (hc₀ : ∀ c, c = c₀)
    (hrect : ∃ l r lo hi : ℝ, l < r ∧ lo < hi ∧
      ∀ q ∈ unitSquare, D.plaque c₀ q = (1 / 2, l + (r - l) * q.1, lo + (hi - lo) * q.2))
    {b b' : Fin D.graph.ribbons × Bool} (h0 : D.graph.legs c₀ false = [])
    (h1 : D.graph.legs c₀ true = [b, b']) (hne : b.1 ≠ b'.1) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hlow : ∀ q ∈ unitSquare, (D.plaque c₀ q).2.2 ∈ Ioo 0 t) {u v w : ℝ}
    (hxs : D.IsCrossingList t [(b.1, u), (b.1, v), (b'.1, w)])
    (hmono : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 ≤ t → (deriv (D.strand r) s).2.2 ≠ 0)
    (hone : HasOneHorizontalBetween D t 1) {X Y : C} {s n : Bool}
    (hu : D.crossEnd (b.1, u) = (X, !s)) (hv : D.crossEnd (b.1, v) = (X, s))
    (hw : D.crossEnd (b'.1, w) = (Y, n)) (eA : A.colWord = [(X, !s)]) (eB : B.colWord = [(Y, n)])
    (g : 𝟙_ C ⟶ signedObj (X, s) ⊗ signedObj (Y, n))
    (hg : Arrow.mk g = Arrow.mk (D.colouring.coupon c₀)) :
    Arrow.mk (D.presentedVal hθ hA hB) = Arrow.mk ((ρ_ (signedObj (X, !s))).inv ≫
      signedObj (X, !s) ◁ g ≫ (α_ (signedObj (X, !s)) (signedObj (X, s)) (signedObj (Y, n))).inv ≫
        ((valuation θ X).pairing s).evaluation' ▷ signedObj (Y, n) ≫ (λ_ _).hom) := by
  obtain ⟨hcut, Z, hZ, hsec, hpts⟩ := hxs.exists_section hD ht
  have cut0 : D.toSurface.IsCut 0 := by simpa [level] using D.toSurface.isCut_level false
  have cut1 : D.toSurface.IsCut 1 := by simpa [level] using D.toSurface.isCut_level true
  have sec0 : A.toSurface.IsSection D.toSurface.figure 0 := by
    simpa [level] using D.toSurface.isSection_level false
  have sec1 : B.toSurface.IsSection D.toSurface.figure 1 := by
    simpa [level] using D.toSurface.isSection_level true
  have hDD : IsPiece D D 0 1 := by
    rw [IsPiece, ← D.figure_toSurface, SurfaceDiagram.slabPart_figure]
  obtain ⟨T₀, hT₀⟩ := D.exists_piece cut0 hcut le_rfl ht.1 ht.2.le sec0 hsec
  obtain ⟨T₁, hT₁⟩ := D.exists_piece hcut cut1 ht.1.le ht.2 le_rfl hsec sec1
  have wZ : Z.colWord = [(X, !s), (X, s), (Y, n)] := by
    rw [Boundary.colWord, hpts]
    simp [hu, hv, hw]
  have v₀ := planarValue_eq_coupon hθ hT₀ hD ht.1 (fun r s hs hst => hmono r s hs hst.2)
    hlow (fun c _ _ _ => hc₀ c) hrect hA hZ true hxs hpts (p₀ := b') (qs := [b]) (ps := []) h1
    [(X, !s)] [] [(X, s), (Y, n)] [] (by
      rintro (_ | _ | _ | i) hi e
      · exact absurd e hne
      · exact absurd e hne
      · rfl
      · simp at hi; omega) (by simp [h0]) (by simp [h1]) eA wZ g hg
  have v₁ := hT₁.planarValue_eq_cap hθ hD ht.2 (fun c q hq hc => by
      obtain rfl := hc₀ c
      exact (hlow q hq).2.not_ge hc.1) hone hZ hB hxs hpts [] [(Y, n)] X s wZ eB (by
      rintro (_ | _ | i) hi e
      · rfl
      · exact absurd e hne
      · simp at hi; omega)
  refine arrow_presentedVal_of_planarValue hθ hA hB eA eB _ ?_
  rw [planarValue_glue hθ ht.1 ht.2 hT₀ hT₁ hDD hA hZ hB, v₀, v₁]
  exact comp_bands _ _ _ _ _ (hook_bands_left θ X Y s n g)

/-- **A coupon whose second leg is bent down on the right.** -/
theorem arrow_presentedVal_hook_right (hθ : TensorCat.IsRibbon θ) (hD : D.IsFlat)
    (hA : A.IsCentred) (hB : B.IsCentred) {c₀ : Fin D.graph.coupons} (hc₀ : ∀ c, c = c₀)
    (hrect : ∃ l r lo hi : ℝ, l < r ∧ lo < hi ∧
      ∀ q ∈ unitSquare, D.plaque c₀ q = (1 / 2, l + (r - l) * q.1, lo + (hi - lo) * q.2))
    {b b' : Fin D.graph.ribbons × Bool} (h0 : D.graph.legs c₀ false = [])
    (h1 : D.graph.legs c₀ true = [b', b]) (hne : b.1 ≠ b'.1) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hlow : ∀ q ∈ unitSquare, (D.plaque c₀ q).2.2 ∈ Ioo 0 t) {u v w : ℝ}
    (hxs : D.IsCrossingList t [(b'.1, w), (b.1, v), (b.1, u)])
    (hmono : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 ≤ t → (deriv (D.strand r) s).2.2 ≠ 0)
    (hone : HasOneHorizontalBetween D t 1) {X Y : C} {s n : Bool}
    (hu : D.crossEnd (b.1, u) = (X, s)) (hv : D.crossEnd (b.1, v) = (X, !s))
    (hw : D.crossEnd (b'.1, w) = (Y, n)) (eA : A.colWord = [(X, s)]) (eB : B.colWord = [(Y, n)])
    (g : 𝟙_ C ⟶ signedObj (Y, n) ⊗ signedObj (X, !s))
    (hg : Arrow.mk g = Arrow.mk (D.colouring.coupon c₀)) :
    Arrow.mk (D.presentedVal hθ hA hB) = Arrow.mk ((λ_ (signedObj (X, s))).inv ≫
      g ▷ signedObj (X, s) ≫ (α_ (signedObj (Y, n)) (signedObj (X, !s)) (signedObj (X, s))).hom ≫
        signedObj (Y, n) ◁ ((valuation θ X).pairing s).evaluation' ≫ (ρ_ _).hom) := by
  obtain ⟨hcut, Z, hZ, hsec, hpts⟩ := hxs.exists_section hD ht
  have cut0 : D.toSurface.IsCut 0 := by simpa [level] using D.toSurface.isCut_level false
  have cut1 : D.toSurface.IsCut 1 := by simpa [level] using D.toSurface.isCut_level true
  have sec0 : A.toSurface.IsSection D.toSurface.figure 0 := by
    simpa [level] using D.toSurface.isSection_level false
  have sec1 : B.toSurface.IsSection D.toSurface.figure 1 := by
    simpa [level] using D.toSurface.isSection_level true
  have hDD : IsPiece D D 0 1 := by
    rw [IsPiece, ← D.figure_toSurface, SurfaceDiagram.slabPart_figure]
  obtain ⟨T₀, hT₀⟩ := D.exists_piece cut0 hcut le_rfl ht.1 ht.2.le sec0 hsec
  obtain ⟨T₁, hT₁⟩ := D.exists_piece hcut cut1 ht.1.le ht.2 le_rfl hsec sec1
  have wZ : Z.colWord = [(Y, n), (X, !s), (X, s)] := by
    rw [Boundary.colWord, hpts]
    simp [hu, hv, hw]
  have v₀ := planarValue_eq_coupon hθ hT₀ hD ht.1 (fun r s hs hst => hmono r s hs hst.2)
    hlow (fun c _ _ _ => hc₀ c) hrect hA hZ true hxs hpts (p₀ := b') (qs := []) (ps := [b]) h1
    [] [] [(Y, n), (X, !s)] [(X, s)] (by
      rintro (_ | _ | _ | i) hi e
      · rfl
      · exact absurd e hne
      · exact absurd e hne
      · simp at hi; omega) (by simp [h0]) (by simp [h1]) eA wZ g hg
  have v₁ := hT₁.planarValue_eq_cap hθ hD ht.2 (fun c q hq hc => by
      obtain rfl := hc₀ c
      exact (hlow q hq).2.not_ge hc.1) hone hZ hB hxs hpts [(Y, n)] [] X s wZ eB (by
      rintro (_ | _ | i) hi e
      · exact absurd e.symm hne
      · rfl
      · simp at hi; omega)
  refine arrow_presentedVal_of_planarValue hθ hA hB eA eB _ ?_
  rw [planarValue_glue hθ ht.1 ht.2 hT₀ hT₁ hDD hA hZ hB, v₀, v₁]
  exact comp_bands _ _ _ _ _ (hook_bands_right θ X Y s n g)

end FurtherNotions.KirbyValue

end
