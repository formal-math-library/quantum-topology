/-
Crossings on top of a word cancel.
-/
import Canon.Lemmas.FoamCategories.Kirby.CrossingWordInverse
import Canon.Lemmas.FoamCategories.Kirby.Planar.SeamLoop
import Canon.Lemmas.FoamCategories.Kirby.Planar.SlideTransfer

/-!
# Crossings on top cancel

A word followed by crossings and the reversed crossings is the word, moved by the number of
crossings.  So two crossingless words that move into each other below the same crossings have the
same smoothings, and slides between points below pass to the word without the crossings on top.

## Main results

* `FoamCat.isShiftEquiv_cancel`: crossings and the reversed crossings.
* `FoamCat.HasSmoothing.of_wordMove_append`: smoothings below equal crossings.
* `FoamCat.SlidesPlaces.cancel_crossings`: slides below crossings.
* `FoamCat.pair_of_slidesPlaces`: slides of a crossingless word are along arcs.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

open TemperleyLiebB (Diagram)

variable {k : Type} [CommRing k] {n b : ℕ} {w u C : List PlanarPiece}

/-- **Crossings and the reversed crossings on top of a word** are the word, moved. -/
theorem isShiftEquiv_cancel (hb : wordAfter n w = b) (hC : IsCrossingWord b C) :
    IsShiftEquiv k (C.length : ℤ) (wordComplex k n (w ++ C ++ inverseWord C))
      (wordComplex k n w) := by
  subst hb
  set b := wordAfter n w
  obtain ⟨e⟩ := StackClass.mk_eq_mk.1 
    ((StackClass.mk_stack (crossingWordKom (k := k) hC.inverseWord)
    (crossingWordKom hC)).trans ((mk_wordComplex_mul_inverseWord (k := k) hC).trans
      (mk_shift_congr (R := k) (X := BddTangleComplex.id) (Y := straightKom k b)
        (diagramIsoOneSummand (Smoothing.ofDiagram (Diagram.id b))) (C.length : ℤ))))
  have h₁ : IsShiftEquiv k (C.length : ℤ)
      ((crossingWordKom (k := k) hC.inverseWord).stack (crossingWordKom hC)) (straightKom k b) :=
    ⟨rfl, ⟨e⟩⟩
  have hcast : ∀ {b' : ℕ} (h : b' = b) (X : TangleKom k (b + b')),
      IsShiftEquiv k 0 (castTop h X) X := by
    rintro _ rfl X
    exact .of_iso (Iso.refl _)
  have h₂ : IsShiftEquiv k (C.length : ℤ) (((crossingWordKom (k := k) hC.inverseWord).stack
      (crossingWordKom hC)).stack (wordComplex k n w))
      ((straightKom k b).stack (wordComplex k n w)) := by
    simpa using h₁.stack (Y := wordComplex k n w) rfl (.of_iso (Iso.refl _))
  have h₃ : ∀ {b' : ℕ} (h : b' = b) (Y : TangleKom k (n + b')),
      IsShiftEquiv k 0 ((wordComplex k b' (inverseWord C)).stack Y)
        ((crossingWordKom (k := k) hC.inverseWord).stack (castTop h Y)) := by
    rintro _ rfl Y
    have hc := IsShiftEquiv.stack rfl (hcast hC.inverseWord.wordAfter_eq
      (wordComplex k _ (inverseWord C))).symm (.of_iso (Iso.refl Y.1))
    simpa [crossingWordKom, castTop] using hc
  have hA : (((crossingWordKom (k := k) hC.inverseWord).stack (crossingWordKom hC)).stack
        (wordComplex k n w)).1 ≅ ((crossingWordKom (k := k) hC.inverseWord).stack
        ((crossingWordKom hC).stack (wordComplex k n w))).1 :=
    (stackComplexAssocIso (Or.inl rfl) (crossingWordKom (k := k) hC.inverseWord).2
      (crossingWordKom (k := k) hC).2 (wordComplex k n w).2).symm
  have h₀ := (isShiftEquiv_wordComplex_append (k := k) n (w ++ C) (inverseWord C)).trans
    (((isShiftEquiv_wordComplex_append (k := k) n w C).stack_word (inverseWord C)).trans
      (h₃ hC.wordAfter_eq _))
  rw [castTop_stack] at h₀
  simpa using (h₀.trans (.of_iso hA.symm)).trans
    (h₂.trans (.of_iso (stackUnitAboveIso (wordComplex k n w))))

/-- **Crossingless words below equal crossings** that move into each other have one smoothing. -/
theorem HasSmoothing.of_wordMove_append {D : Diagram n b} {l : ℕ}
    (hu : HasSmoothing k n u D l) (hw : wordCrossings w = 0) (hb : wordAfter n w = b)
    (hC : IsCrossingWord b C) (h : WordMove n (w ++ C) (u ++ C)) : HasSmoothing k n w D l := by
  have hub := hu.wordAfter_eq
  obtain ⟨hu0, O, hO, hl, e⟩ := hu
  obtain ⟨d, hd, e'⟩ := (h.append (inverseWord C)).exists_isShiftEquiv (k := k)
  obtain rfl : d = 0 := by
    simp only [wordCrossings_append, hw, hu0] at hd
    omega
  exact ⟨hw, O, hO, hl, by
    simpa using ((isShiftEquiv_cancel hb hC).symm.trans e').trans
      ((isShiftEquiv_cancel hub hC).trans e)⟩

/-- **Slides between points below pass to the word without the crossings on top.** -/
theorem SlidesPlaces.cancel_crossings {i i' e : ℕ} (hb : wordAfter n w = b)
    (hC : IsCrossingWord b C)
    (hd : SlidesPlaces (wordComplex k n (w ++ C)) (.inl i) (.inl i') e) :
    SlidesPlaces (wordComplex k n w) (.inl i) (.inl i') e :=
  ((hd.stack_lower (X := wordComplex k _ (inverseWord C))).word_append).of_shiftEquiv
    (isShiftEquiv_cancel hb hC).symm

/-- Slides of a word are those of any word that moves to it. -/
theorem SlidesPlaces.of_wordMove {x y : ℕ ⊕ ℕ} {e : ℕ}
    (hd : SlidesPlaces (wordComplex k n u) x y e) (h : WordMove n w u) :
    SlidesPlaces (wordComplex k n w) x y e :=
  let ⟨_, _, e'⟩ := h.exists_isShiftEquiv (k := k)
  hd.of_shiftEquiv e'

/-- **Slides of a crossingless word are along arcs.** -/
theorem pair_of_slidesPlaces [Nontrivial k] {D : Diagram n b} {l e : ℕ} {x y : Fin n ⊕ Fin b}
    (hs : HasSmoothing k n w D l)
    (hd : SlidesPlaces (wordComplex k n w) (Sum.map Fin.val Fin.val x)
      (Sum.map Fin.val Fin.val y) e)
    (hne : x ≠ y) : D.1 x = y := by
  obtain ⟨-, O, hO, -, eq⟩ := hs
  obtain ⟨x', y', hx, hy, hd'⟩ := hd.of_shiftEquiv eq.symm
  obtain rfl := place_injective hx
  obtain rfl := place_injective hy
  refine (boundaryEquiv n b).injective ((pair_boundaryEquiv hO x').symm.trans
    (pair_eq_of_homMk_dotAt_eq (k := k) (s := (-1) ^ e) ?_
      fun h => hne ((boundaryEquiv n b).injective h)))
  have hk : ∀ z, oneSummandHom (c := ComplexShape.up ℤ) 0 (smoothingDot O z 0) =
      (singleShiftIso (k := k) O 0 0 0 (s := 0) rfl).inv ≫
        movedDot (TangleKom.single (k := k) O 0 0) z 0 0 ≫
          (singleShiftIso (k := k) O 0 (0 + 2) 0 (s := 0 + 2) (zero_add _).symm).hom := fun z =>
    (((singleShiftIso (k := k) O 0 0 0 (s := 0) rfl).inv_hom_id_assoc _).symm.trans
      (congrArg (_ ≫ ·) (singleShiftIso_dot (k := k) O z 0 0 0 (s := 0) rfl).symm))
  let ι := (singleShiftIso (k := k) O 0 0 0 (s := 0) rfl).inv
  let π := (singleShiftIso (k := k) O 0 (0 + 2) 0 (s := 0 + 2) (zero_add _).symm).hom
  have hk' := fun z => (congrArg toHtpy.map (hk z)).trans ((toHtpy.map_comp ι _).trans
    (congrArg (toHtpy.map ι ≫ ·) (toHtpy.map_comp _ π)))
  have h0 : toHtpy.map (oneSummandHom (c := ComplexShape.up ℤ) 0
      (smoothingDot (k := k) O (boundaryEquiv n b x') 0)) = toHtpy.map
      (oneSummandHom (c := ComplexShape.up ℤ) 0
        (((-1 : ℤ) ^ e) • smoothingDot (k := k) O (boundaryEquiv n b y') 0)) := by
    refine (hk' _).trans (Eq.trans ?_ ((congrArg toHtpy.map (HomologicalComplex.hom_ext _
      (((-1 : ℤ) ^ e) • oneSummandHom (c := ComplexShape.up ℤ) 0
        (smoothingDot (k := k) O (boundaryEquiv n b y') 0)) fun _ => rfl)).trans
      ((toHtpy.map_zsmul).trans (congrArg (((-1 : ℤ) ^ e) • ·) (hk' _)))).symm)
    rw [hd' 0 0, Preadditive.zsmul_comp]
    exact Preadditive.comp_zsmul _ _ _
  exact congrArg InducedWideCategory.Hom.hom ((map_oneSummandHom_bijective 0).1 h0)

end FoamCat

end
