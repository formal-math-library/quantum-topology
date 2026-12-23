import Canon.Lemmas.FoamCategories.Webster.Proofs.RibbonTangleOf
import Canon.Lemmas.FoamCategories.Webster.Proofs.SliceReadings
import Canon.Lemmas.RibbonTangleFunctor.Proofs.Reversal
import Canon.Lemmas.RibbonTangleFunctor.Recolouring

/-!
# Isotopic diagrams draw isotopic tangles

A diagram of a coloured framed tangle draws an oriented, coloured ribbon tangle in space. Two
diagrams are isotopic in the sense of `FoamCat.Webster.Diagram.Isotopic`, that is, their classes in
the category of coloured ribbon graphs are equal, exactly when the ribbon tangles that they draw are
isotopic in space.

An end `(c, true)` of a ribbon graph belongs to a ribbon that is directed downwards. So a tangle is
read as a ribbon graph after all its ribbons are reversed.

## Main definitions

* `FoamCat.Webster.reversed`: the ribbon tangle in the form in which it is read.

## Main results

* `FoamCat.Webster.Diagram.DrawsRibbon.reads`: the tangle that a diagram draws is read as its class.
* `FoamCat.Webster.Diagram.isotopic_iff_isotopic_ribbonTangle`: isotopy of diagrams is isotopy of
  the tangles in space.
-/

open CategoryTheory MonoidalCategory RibbonDiagramB TangleStacking unitInterval
open ComparisonTheorems.RibbonTangleFunctor

noncomputable section

universe v u w

namespace FoamCat.Webster

variable {V : Type u} {P : Type w} (obj : P → V)

/-- The ribbon tangle `K` with objects as colours and with all ribbons reversed. -/
def reversed (K : RibbonTangle P) : RibbonTangle V :=
  reverse (recolour obj K)

/-- The letter of a ribbon end with an object as colour and with the opposite direction. -/
def reversedLetter (a : P × Bool) : V × Bool := (obj a.1, !a.2)

variable {obj}

/-- The letters at the bottom of a reversed tangle. -/
theorem source_reversed (K : RibbonTangle P) :
    (reversed obj K).source = K.source.map (reversedLetter obj) :=
  List.map_map ..

/-- The letters at the top of a reversed tangle. -/
theorem target_reversed (K : RibbonTangle P) :
    (reversed obj K).target = K.target.map (reversedLetter obj) :=
  List.map_map ..

/-! ### Slices -/

/-- Vertical ribbons stay vertical ribbons if they are reversed. -/
theorem reversed_verticalOn (l : List (P × Bool)) :
    (reversed obj (verticalOn l)).Isotopic (verticalOn (l.map (reversedLetter obj))) := by
  have hlen : l.length = (l.map (reversedLetter obj)).length := (List.length_map ..).symm
  refine IsDrawnBy.isotopic (s := l.map (reversedLetter obj)) (t := l.map (reversedLetter obj))
    (g := fun (i : Fin (l.map (reversedLetter obj)).length) (p : I × I) =>
      (verticalOn (l.map (reversedLetter obj))).toFun (.inl (i, p)))
    ⟨source_reversed _, target_reversed _, rfl, finCongr hlen, fun b p => ?_⟩
    ⟨rfl, rfl, rfl, Equiv.refl _, fun _ _ => rfl⟩
  have h : ((l.map (reversedLetter obj)).get (finCongr hlen b)).2 = !(l.get b).2 :=
    congrArg Prod.snd (List.getElem_map (reversedLetter obj))
  change ribbonEnd b (l.get b).2 (dirHeight (l.get b).2 (σ p.1)) (σ p.2) =
    ribbonEnd b ((l.map (reversedLetter obj)).get (finCongr hlen b)).2
      (dirHeight ((l.map (reversedLetter obj)).get (finCongr hlen b)).2 p.1) p.2
  rw [h, ribbonEnd_symm]
  congr 1
  cases (l.get b).2 <;> simp [dirHeight]

/-- Reversed vertical ribbons are an identity. -/
theorem mk_reversed_verticalOn (l : List (P × Bool)) {x : TangObjCS V}
    (h : (reversed obj (verticalOn l)).source = x ∧ (reversed obj (verticalOn l)).target = x) :
    TangHomCS.mk ⟨reversed obj (verticalOn l), h⟩ = 𝟙 x := by
  obtain rfl : l.map (reversedLetter obj) = x := (source_reversed _).symm.trans h.1
  exact (TangHomCS.mk_eq_mk_iff _ _).2 (isotopicCS_of_isotopic (reversed_verticalOn l))

/-- A tangle that begins with a tangle between vertical ribbons is the composite of this one,
between identities, with the rest. -/
theorem mk_reversed_of_beginsWith {L R : List (P × Bool)} {E B K : RibbonTangle P}
    (h : BeginsWith L R E B K) {x y z₁ z₂ w : TangObjCS V}
    (hE : (reversed obj E).source = x ∧ (reversed obj E).target = y)
    (hB : (reversed obj B).source = z₁ ⊗ y ⊗ z₂ ∧ (reversed obj B).target = w)
    (hK : (reversed obj K).source = z₁ ⊗ x ⊗ z₂ ∧ (reversed obj K).target = w)
    (hL : L.map (reversedLetter obj) = z₁) (hR : R.map (reversedLetter obj) = z₂) :
    (TangHomCS.mk ⟨reversed obj K, hK⟩ : z₁ ⊗ x ⊗ z₂ ⟶ w) =
      (z₁ ◁ (TangHomCS.mk ⟨reversed obj E, hE⟩ : x ⟶ y) ▷ z₂) ≫
        TangHomCS.mk ⟨reversed obj B, hB⟩ := by
  obtain ⟨A₁, A₂, ⟨hs₁, ht₁, h₁⟩, ⟨hs₂, ht₂, h₂⟩, -, -, h⟩ := h
  have hVL : (reversed obj (verticalOn L)).source = z₁ ∧
      (reversed obj (verticalOn L)).target = z₁ :=
    ⟨(source_reversed _).trans hL, (target_reversed _).trans hL⟩
  have hVR : (reversed obj (verticalOn R)).source = z₂ ∧
      (reversed obj (verticalOn R)).target = z₂ :=
    ⟨(source_reversed _).trans hR, (target_reversed _).trans hR⟩
  have hA₁ : (reversed obj A₁).source = z₁ ⊗ x ∧ (reversed obj A₁).target = z₁ ⊗ y := by
    constructor
    · rw [source_reversed, hs₁, List.map_append, hL, ← source_reversed, hE.1]; rfl
    · rw [target_reversed, ht₁, List.map_append, hL, ← target_reversed, hE.2]; rfl
  have hA₂ : (reversed obj A₂).source = (z₁ ⊗ x) ⊗ z₂ ∧
      (reversed obj A₂).target = (z₁ ⊗ y) ⊗ z₂ := by
    constructor
    · rw [source_reversed, hs₂, List.map_append, hR, ← source_reversed, hA₁.1]; rfl
    · rw [target_reversed, ht₂, List.map_append, hR, ← target_reversed, hA₁.2]; rfl
  have e₁ : z₁ ◁ (TangHomCS.mk ⟨reversed obj E, hE⟩ : x ⟶ y) =
      TangHomCS.mk ⟨reversed obj A₁, hA₁⟩ := by
    rw [← tensorHomCS_mk_of_isJuxtaposition ⟨_, hVL⟩ ⟨_, hE⟩ ⟨_, hA₁⟩
      (isJuxtaposition_reverse (isJuxtaposition_recolour h₁)), mk_reversed_verticalOn]
    rfl
  have e₂ : (z₁ ◁ (TangHomCS.mk ⟨reversed obj E, hE⟩ : x ⟶ y)) ▷ z₂ =
      TangHomCS.mk ⟨reversed obj A₂, hA₂⟩ := by
    rw [← tensorHomCS_mk_of_isJuxtaposition ⟨_, hA₁⟩ ⟨_, hVR⟩ ⟨_, hA₂⟩
      (isJuxtaposition_reverse (isJuxtaposition_recolour h₂)), mk_reversed_verticalOn, e₁]
    rfl
  have hi : (α_ z₁ x z₂).inv = eqToHom (tensorObjCS_assoc z₁ x z₂).symm := rfl
  have hh : (α_ z₁ y z₂).hom = eqToHom (tensorObjCS_assoc z₁ y z₂) := rfl
  have e₃ := TangHomCS.eqToHom_comp_mk_comp_eqToHom (x := (z₁ ⊗ x) ⊗ z₂) (x' := z₁ ⊗ x ⊗ z₂)
    (y := (z₁ ⊗ y) ⊗ z₂) (y' := z₁ ⊗ y ⊗ z₂) (tensorObjCS_assoc z₁ x z₂).symm
    (tensorObjCS_assoc z₁ y z₂) ⟨reversed obj A₂, hA₂⟩
  have e₄ := TangHomCS.mk_comp (x := z₁ ⊗ x ⊗ z₂) (y := z₁ ⊗ y ⊗ z₂) (z := w)
    ⟨reversed obj A₂, hA₂.1.trans (tensorObjCS_assoc z₁ x z₂),
      hA₂.2.trans (tensorObjCS_assoc z₁ y z₂)⟩ ⟨reversed obj B, hB⟩ ⟨reversed obj K, hK⟩
    (isStacking_reverse (isStacking_recolour h))
  rw [whisker_assoc_symm, e₂, hi, hh, ← e₄]
  exact congrArg (fun f : z₁ ⊗ x ⊗ z₂ ⟶ z₁ ⊗ y ⊗ z₂ =>
    CategoryStruct.comp f (TangHomCS.mk ⟨reversed obj B, hB⟩ : z₁ ⊗ y ⊗ z₂ ⟶ w)) e₃.symm

/-! ### Readings -/

/-- The row of a diagram with the objects of its colours. -/
theorem rowList_eq_map {n : ℕ} (r : Fin n → P × Bool) :
    rowList obj r = (rowList id r).map fun a => (obj a.1, a.2) := by
  simp [rowList, Function.comp_def, signed]

/-- The reversed letters are those of the row with objects as colours. -/
theorem map_reversedLetter (l : List (P × Bool)) :
    l.map (reversedLetter obj) = word (listRow (l.map fun a => (obj a.1, a.2))) := by
  rw [word_listRow, List.map_map]
  rfl

variable [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- A tangle that begins with an elementary tangle between vertical ribbons is read as the slice of
this one, followed by the rest. -/
theorem reads_of_beginsWith {L R : List (P × Bool)} {E B K : RibbonTangle P}
    (h : BeginsWith L R E B K) (hB : B.source = L ++ (E.target ++ R))
    {M M' L' R' N N' : List (V × Bool)} {Z : GraphCat V} {f : graphRow M ⟶ graphRow M'}
    {g : graphRow N' ⟶ Z} {x y x' y' : TangObjCS V}
    (hE : (reversed obj E).source = x' ∧ (reversed obj E).target = y')
    (hf : Reads (TangHomCS.mk ⟨reversed obj E, hE⟩) f)
    (hM : word (listRow M) = x') (hM' : word (listRow M') = y')
    (hg : ∀ {x y : TangObjCS V} (hB : (reversed obj B).source = x ∧ (reversed obj B).target = y),
      Reads (TangHomCS.mk ⟨reversed obj B, hB⟩) g)
    (hL : L' = L.map fun a => (obj a.1, a.2)) (hR : R' = R.map fun a => (obj a.1, a.2))
    (hN : N = L' ++ (M ++ R')) (hN' : N' = L' ++ (M' ++ R'))
    (hK : (reversed obj K).source = x ∧ (reversed obj K).target = y) :
    Reads (TangHomCS.mk ⟨reversed obj K, hK⟩) (slice f hN hN' ≫ g) := by
  subst hM hM'
  have hz₁ : L.map (reversedLetter obj) = word (listRow L') := by rw [hL, map_reversedLetter]
  have hz₂ : R.map (reversedLetter obj) = word (listRow R') := by rw [hR, map_reversedLetter]
  have hx : (reversed obj K).source =
      word (listRow L') ++ (word (listRow M) ++ word (listRow R')) := by
    rw [source_reversed, h.source_eq, List.map_append, List.map_append, hz₁, hz₂,
      ← source_reversed, hE.1]
  have hB' : (reversed obj B).source =
      word (listRow L') ++ (word (listRow M') ++ word (listRow R')) := by
    rw [source_reversed, hB, List.map_append, List.map_append, hz₁, hz₂, ← target_reversed, hE.2]
  have ht : (reversed obj B).target = y := by
    rw [target_reversed, ← h.target_eq, ← target_reversed, hK.2]
  obtain rfl := hx.symm.trans hK.1
  have := mk_reversed_of_beginsWith h hE ⟨hB', ht⟩ ⟨hx, hK.2⟩ hz₁ hz₂
  exact this ▸ (reads_slice hf rfl rfl rfl rfl hN hN').comp (hg _)

/-- **The ribbon tangle that a diagram draws is read as the class of the diagram.** -/
theorem Diagram.DrawsRibbon.reads {n m : ℕ} {r : Fin n → P × Bool} {s : Fin m → P × Bool}
    {T : Diagram r s} {K : RibbonTangle P} (h : T.DrawsRibbon K) {x y : TangObjCS V}
    (hK : (reversed obj K).source = x ∧ (reversed obj K).target = y) :
    Reads (TangHomCS.mk ⟨reversed obj K, hK⟩) (T.tangleClass obj) := by
  induction T generalizing K x y with
  | nil r =>
    obtain rfl : K = _ := h
    obtain rfl : x = y := hK.1.symm.trans hK.2
    rw [mk_reversed_verticalOn]
    refine reads_id ?_
    rw [rowObj, graphRow, rowList_eq_map, ← map_reversedLetter, ← hK.1]
    exact (source_reversed (verticalOn (rowList id r))).symm
  | positive r i T ih =>
    obtain ⟨E, B, hB, hE, hK'⟩ := h
    have hE' : IsCrossing (reversed obj E) true
        (obj (r (KLRAlgebra.hi i)).1, !(r (KLRAlgebra.hi i)).2)
        (obj (r (KLRAlgebra.lo i)).1, !(r (KLRAlgebra.lo i)).2) :=
      IsCrossing.reverse (IsDrawnBy.recolour (f := obj) hE)
    refine reads_of_beginsWith hK' ?_ ⟨hE'.1, hE'.2.1⟩
      (reads_crossing (a := signed obj (r (KLRAlgebra.hi i)))
        (b := signed obj (r (KLRAlgebra.lo i))) hE') rfl rfl (ih hB)
      (by rw [rowList_eq_map, List.map_take]) (by rw [rowList_eq_map, List.map_drop]) _ _ hK
    rw [hB.source_eq, hE.2.1]
    exact rowList_crossingPerm id r i
  | negative r i T ih =>
    obtain ⟨E, B, hB, hE, hK'⟩ := h
    have hE' : IsCrossing (reversed obj E) false
        (obj (r (KLRAlgebra.lo i)).1, !(r (KLRAlgebra.lo i)).2)
        (obj (r (KLRAlgebra.hi i)).1, !(r (KLRAlgebra.hi i)).2) :=
      IsCrossing.reverse (IsDrawnBy.recolour (f := obj) hE)
    refine reads_of_beginsWith hK' ?_ ⟨hE'.1, hE'.2.1⟩
      (reads_crossingInv (a := signed obj (r (KLRAlgebra.hi i)))
        (b := signed obj (r (KLRAlgebra.lo i))) hE') rfl rfl (ih hB)
      (by rw [rowList_eq_map, List.map_take]) (by rw [rowList_eq_map, List.map_drop]) _ _ hK
    rw [hB.source_eq, hE.2.1]
    exact rowList_eq_append_crossing r i
  | cup r j h' T ih =>
    obtain ⟨E, B, hB, hE, hK'⟩ := h
    have hE' : IsCup (reversed obj E) (obj (r j.castSucc).1, (r j.castSucc).2) := by
      have h₁ : IsCup (recolour obj E) (obj (r j.succ).1, (r j.succ).2) :=
        IsDrawnBy.recolour (f := obj) hE
      have h₂ : IsCup (reversed obj E) (obj (r j.succ).1, !(r j.succ).2) := IsCup.reverse h₁
      rwa [h', Bool.not_not] at h₂
    refine reads_of_beginsWith hK' ?_ ⟨hE'.1, hE'.2.1⟩ (reads_cupClass hE') rfl
      (by rw [word_listRow]; simp) (ih hB) (by rw [rowList_eq_map, List.map_take])
      (by rw [rowList_eq_map, List.map_drop]) _ _ hK
    rw [hB.source_eq, hE.2.1, show ((r j.succ).1, !(r j.succ).2) = r j.castSucc by simp [h']]
    exact rowList_eq_append_arc r j
  | cap r j _ T ih =>
    obtain ⟨E, B, hB, hE, hK'⟩ := h
    have hE' : IsCap (reversed obj E) (obj (r j.castSucc).1, !(r j.castSucc).2) := by
      have h₁ : IsCap (recolour obj E) (obj (r j.castSucc).1, (r j.castSucc).2) :=
        IsDrawnBy.recolour (f := obj) hE
      exact IsCap.reverse h₁
    refine reads_of_beginsWith hK' ?_ ⟨hE'.1, hE'.2.1⟩ (reads_capClass hE')
      (by rw [word_listRow]; simp) rfl (ih hB) (by rw [rowList_eq_map, List.map_take])
      (by rw [rowList_eq_map, List.map_drop]) _ _ hK
    rw [hB.source_eq, hE.2.1]
    exact rowList_gapSkip id r j

/-- **Two diagrams are isotopic exactly when the oriented, coloured ribbon tangles in space that
they draw are isotopic.** -/
theorem Diagram.isotopic_iff_isotopic_ribbonTangle (hobj : Function.Injective obj) {n m : ℕ}
    {r : Fin n → P × Bool} {s : Fin m → P × Bool} {T T' : Diagram r s} {K K' : RibbonTangle P}
    (hK : T.DrawsRibbon K) (hK' : T'.DrawsRibbon K') : T.Isotopic obj T' ↔ K.Isotopic K' := by
  have hs : (reversed obj K').source = (reversed obj K).source := by
    rw [source_reversed, source_reversed, hK.source_eq, hK'.source_eq]
  have ht : (reversed obj K').target = (reversed obj K).target := by
    rw [target_reversed, target_reversed, hK.target_eq, hK'.target_eq]
  exact (Reads.eq_iff (hK.reads ⟨rfl, rfl⟩) (hK'.reads ⟨hs, ht⟩)).symm.trans
    ((TangHomCS.mk_eq_mk_iff _ _).trans (isotopicCS_iff_isotopic.trans
      (reverse_isotopic_iff.trans (recolour_isotopic_iff hobj))))

end FoamCat.Webster

end
