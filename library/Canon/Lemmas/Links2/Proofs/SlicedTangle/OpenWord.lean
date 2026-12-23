import Canon.Bridge.Proofs.Knot.MorseWord.TracedSlices
import Canon.Lemmas.Braid.Dehornoy.SigmaWord
import Canon.Lemmas.BraidRep.Basic
import Canon.Lemmas.ModifiedTrace.BraidClosure
import Canon.Lemmas.Tangle.Ribbon.FTRibbon
import Canon.Lemmas.Tangle.Ribbon.TwistBlock
import Canon.Other.Proofs.Lemmas.FiniteType.BraidClosure.Splice
import Canon.Tangle.LongKnotOfBraidWord

/-!
# Closed braids with the first strand cut open

For a braid word `w` the proofs draw the closed braid with its first strand cut open as a word of
slices, `Canon.SlicedTangle.openWord w`: nested cups, the crossings of the letters and nested caps.
The official long knot `TangleB.FT.longKnotOfBraidWord w` is the class of framed tangles that arises
when all strands of the braid but the first are closed by a partial trace. The word of slices draws
a framed tangle of this class.

The slices are read as slabs (`Canon.SlicedTangle.slabOfSlice`), and a word of slabs draws a class
of framed tangles by `TangleB.FT.classFunctor`.

## Main results

* `Published2.Links.SlicedTangle.longKnotOfBraidWord_eq`: the cut closed word draws the long knot.
-/

noncomputable section

namespace Published2.Links.SlicedTangle

open CategoryTheory MonoidalCategory BraidRep TangleB
open TangleB.RibbonCat (ofWord ofList pt sig)
open Autonomous.WordCat (Slab Gen IsPath)

section Unit

variable {C : Type*} [Category C] [MonoidalCategory C] (X Y : C) [ExactPairing X Y]

/-- The coevaluation of a pairing tensored with the pairing of the unit object. -/
theorem coevaluation_tensor_unit :
    @ExactPairing.coevaluation C _ _ (X ⊗ 𝟙_ C) (𝟙_ C ⊗ Y) ExactPairing.tensor =
      η_ X Y ≫ ((ρ_ X).inv ⊗ₘ (λ_ Y).inv) := by
  unfold ExactPairing.coevaluation
  delta ExactPairing.tensor
  dsimp only
  rw [show η_ (𝟙_ C) (𝟙_ C) = (ρ_ _).inv from rfl]
  monoidal

/-- The evaluation of a pairing tensored with the pairing of the unit object. -/
theorem evaluation_tensor_unit :
    @ExactPairing.evaluation C _ _ (X ⊗ 𝟙_ C) (𝟙_ C ⊗ Y) ExactPairing.tensor =
      ((λ_ Y).hom ⊗ₘ (ρ_ X).hom) ≫ ε_ X Y := by
  unfold ExactPairing.evaluation
  delta ExactPairing.tensor
  dsimp only
  rw [show ε_ (𝟙_ C) (𝟙_ C) = (ρ_ _).hom from rfl]
  monoidal

end Unit

/-- The coevaluation that closes a downward strand from below is a cup. -/
theorem coevaluation_down : η_ (FT.of [true]) (FT.of [true])ᘁ =
    FT.classFunctor.map (RibbonCat.cup true) := by
  refine (@coevaluation_tensor_unit FT _ _ (FT.of [true]) (FT.of [false])
    (FT.strandPairing true)).trans ?_
  have h : ((ρ_ (FT.of [true])).inv ⊗ₘ (λ_ (FT.of [false])).inv) = 𝟙 _ := id_tensorHom_id _ _
  exact ((congrArg (_ ≫ ·) h).trans (Category.comp_id _)).trans
    (FT.classFunctor_map_cup true).symm

/-- The evaluation that closes a downward strand from above is a cap. -/
theorem twistedEvaluation_down : ModifiedTrace.twistedEvaluation FT.twist (FT.of [true]) =
    FT.classFunctor.map (RibbonCat.cap' true) := by
  have he : ε_ (FT.of [true]) (FT.of [true])ᘁ = FT.classFunctor.map (RibbonCat.cap true) := by
    refine (@evaluation_tensor_unit FT _ _ (FT.of [true]) (FT.of [false])
      (FT.strandPairing true)).trans ?_
    have h : ((λ_ (FT.of [false])).hom ⊗ₘ (ρ_ (FT.of [true])).hom) = 𝟙 _ := id_tensorHom_id _ _
    exact ((congrArg (· ≫ _) h).trans (Category.id_comp _)).trans
      (FT.classFunctor_map_cap true).symm
  rw [ModifiedTrace.twistedEvaluation, he, RibbonCat.cap'_eq]
  simp only [Functor.map_comp]
  erw [FT.classFunctor_map_whiskerRight, FT.classFunctor_map_twistPt,
    FT.classFunctor_map_braiding_hom [true] [false]]
  rw [← FT.twistHom_singleton]
  rfl

/-- A composite of classes is the class of the composite. -/
theorem map_comp_eq {X Y Z : RibbonCat} {f : X ⟶ Y} {g : Y ⟶ Z}
    {a : FT.classFunctor.obj X ⟶ FT.classFunctor.obj Y}
    {b : FT.classFunctor.obj Y ⟶ FT.classFunctor.obj Z} (h : FT.classFunctor.map f = a)
    (h' : FT.classFunctor.map g = b) : a ≫ b = FT.classFunctor.map (f ≫ g) := by
  rw [FT.classFunctor.map_comp, h, h']

/-- The word `W` from the line `v` and one more downward strand to itself, with this last strand
closed by a cup below and a cap above. -/
def closeStrand (v : List Bool) (W : List (Slab sig)) : List (Slab sig) :=
  ⟨v, .cup true, []⟩ :: (W.map (Slab.addRight [false]) ++ [⟨v, .cap false, []⟩])

/-- A word from a line to itself stays one when the last strand is closed. -/
theorem isPath_closeStrand {v : List Bool} {W : List (Slab sig)}
    (h : IsPath (v ++ [true]) W (v ++ [true])) : IsPath v (closeStrand v W) v := by
  refine ⟨by simp [Slab.src, Gen.dom], ?_⟩
  have h₁ : IsPath (v ++ [true] ++ [false]) (W.map (Slab.addRight [false]))
      (v ++ [true] ++ [false]) := h.addRight [false]
  have h₂ : IsPath (S := sig) (v ++ [true] ++ [false]) [⟨v, .cap false, []⟩] v :=
    ⟨by simp [Slab.src, Gen.dom], by simp [Slab.tgt, Gen.cod, IsPath]⟩
  simpa [Slab.tgt, Gen.cod] using h₁.append h₂

/-- The partial trace over the last strand closes it by a cup and a cap. -/
theorem rightPartialTrace_ofWord {v : List Bool} {W : List (Slab sig)}
    (h : IsPath (v ++ [true]) W (v ++ [true])) :
    ModifiedTrace.rightPartialTrace FT.twist (V := FT.of v) (V' := FT.of v) (FT.of [true])
      (FT.classFunctor.map (ofWord W h)) =
      FT.classFunctor.map (ofWord (closeStrand v W) (isPath_closeStrand h)) := by
  have e : (ρ_ (ofList v)).inv ≫ ofList v ◁ RibbonCat.cup true ≫
      (α_ (ofList v) (pt true) (pt false)).inv ≫ ofWord W h ▷ pt false ≫
        (α_ (ofList v) (pt true) (pt false)).hom ≫ ofList v ◁ RibbonCat.cap' true ≫
          (ρ_ (ofList v)).hom = ofWord (closeStrand v W) (isPath_closeStrand h) := by
    have : ofWord ([⟨v ++ [], .cup true, []⟩] ++ (W.map (Slab.addRight [false]) ++
        [⟨v ++ [], .cap false, []⟩])) (by simpa [closeStrand] using isPath_closeStrand h) =
          ofWord _ (isPath_closeStrand h) :=
      RibbonCat.ofWord_congr (by simp [closeStrand]) _ _
    exact this
  rw [← e]
  unfold ModifiedTrace.rightPartialTrace
  rw [coevaluation_down, twistedEvaluation_down]
  refine map_comp_eq (FT.classFunctor_map_rightUnitor_inv _) ?_
  refine (map_comp_eq (FT.classFunctor_map_whiskerLeft _ _) ?_).symm
  refine (map_comp_eq (FT.classFunctor_map_associator_inv _ _ _) ?_).symm
  refine (map_comp_eq (FT.classFunctor_map_whiskerRight _ _) ?_).symm
  refine (map_comp_eq (FT.classFunctor_map_associator_hom _ _ _) ?_).symm
  exact (map_comp_eq (FT.classFunctor_map_whiskerLeft _ _)
    (FT.classFunctor_map_rightUnitor_hom _)).symm

/-- A word with its last `n` strands closed, one after the other. -/
def closeStrands : ℕ → List Bool → List (Slab sig) → List (Slab sig)
  | 0, _, W => W
  | n + 1, v, W => closeStrand v (closeStrands n (v ++ [true]) W)

/-- The line of `n` downward strands. -/
abbrev downWord (n : ℕ) : List Bool := tensorPow (C := FT) (FT.of [true]) n

/-- A word from a line to itself stays one when its last strands are closed. -/
theorem isPath_closeStrands : ∀ {n : ℕ} {v : List Bool} {W : List (Slab sig)},
    IsPath (v ++ downWord n) W (v ++ downWord n) → IsPath v (closeStrands n v W) v
  | 0, v, W, h => by
    have h : IsPath (v ++ []) W (v ++ []) := h
    rwa [List.append_nil] at h
  | n + 1, v, W, h => isPath_closeStrand (isPath_closeStrands (by
      rw [List.append_assoc]
      exact h))

/-- The partial trace over `n` downward strands closes them one after the other. -/
theorem rightPartialTrace_downWord : ∀ {n : ℕ} {v : List Bool} {W : List (Slab sig)}
    (h : IsPath (v ++ downWord n) W (v ++ downWord n)),
    ModifiedTrace.rightPartialTrace FT.twist (V := FT.of v) (V' := FT.of v)
      (tensorPow (FT.of [true]) n) (FT.classFunctor.map (ofWord W h)) =
      FT.classFunctor.map (ofWord (closeStrands n v W) (isPath_closeStrands h))
  | 0, v, W, h => by
    have h₀ : IsPath v W v := isPath_closeStrands h
    have e : ofWord W h = (ρ_ (ofList v)).hom ≫ ofWord W h₀ ≫ (ρ_ (ofList v)).inv := by
      have h₁ : IsPath (v ++ []) ([] ++ (W ++ [])) (v ++ []) := by simpa using h₀
      exact RibbonCat.ofWord_congr (by simp) h h₁
    rw [e]
    refine (congrArg (ModifiedTrace.rightPartialTrace FT.twist (𝟙_ FT)) ?_).trans
      (ModifiedTrace.rightPartialTrace_unit FT.isTwist_twist (FT.classFunctor.map (ofWord W h₀)))
    exact (map_comp_eq (FT.classFunctor_map_rightUnitor_hom _)
      (map_comp_eq rfl (FT.classFunctor_map_rightUnitor_inv _)).symm).symm
  | n + 1, v, W, h => by
    have h₁ : IsPath ((v ++ [true]) ++ downWord n) W ((v ++ [true]) ++ downWord n) := by
      rw [List.append_assoc]
      exact h
    have e : (α_ (ofList v) (pt true) (ofList (downWord n))).hom ≫ ofWord W h ≫
        (α_ (ofList v) (pt true) (ofList (downWord n))).inv = ofWord W h₁ := by
      have h₂ : IsPath ((v ++ [true]) ++ downWord n) ([] ++ (W ++ []))
        ((v ++ [true]) ++ downWord n) := by simpa using h₁
      exact RibbonCat.ofWord_congr (by simp) h₂ h₁
    refine (ModifiedTrace.rightPartialTrace_tensor FT.isTwist_twist (FT.of [true])
      (tensorPow (FT.of [true]) n) _).trans ?_
    refine (congrArg (ModifiedTrace.rightPartialTrace FT.twist (FT.of [true])) ?_).trans
      (rightPartialTrace_ofWord (isPath_closeStrands h₁))
    refine (congrArg (ModifiedTrace.rightPartialTrace FT.twist _) ?_).trans
      (rightPartialTrace_downWord h₁)
    rw [← e]
    exact map_comp_eq (FT.classFunctor_map_associator_hom _ _ _)
      (map_comp_eq rfl (FT.classFunctor_map_associator_inv _ _ _)).symm

/-- The slab of a letter of a braid word on `n + 1` downward strands. -/
def letterSlab (n : ℕ) (a : Fin n × Bool) : Slab sig :=
  ⟨.replicate a.1 true, .box (a.2, true, true), downWord (n + 1 - 2 - a.1)⟩

/-- The crossing of two downward strands is their braiding or its inverse. -/
theorem map_cross (b : Bool) :
    FT.classFunctor.map (RibbonCat.proj.map (RibbonCat.Diag.cross b true true)) =
      (cond b (β_ (FT.of [true]) (FT.of [true])) (β_ (FT.of [true]) (FT.of [true])).symm).hom := by
  have h : FT.classFunctor.mapIso (RibbonCat.X true true) = β_ (FT.of [true]) (FT.of [true]) := by
    rw [← RibbonCat.braiding_pt_pt]
    exact Iso.ext (FT.classFunctor_map_braiding_hom [true] [true])
  cases b
  · exact congrArg Iso.inv h
  · exact congrArg Iso.hom h

/-- A generator of the braid group, or its inverse, acts as the crossing of its letter. -/
theorem exists_map_letterSlab : ∀ {n : ℕ} (i : Fin n) (b : Bool),
    ∃ h : IsPath (downWord (n + 1)) [letterSlab n (i, b)] (downWord (n + 1)),
      FT.classFunctor.map (ofWord _ h) =
        (cond b (gen (FT.of [true]) n i) (gen (FT.of [true]) n i).symm).hom
  | 0, i, _ => i.elim0
  | n + 1, i, b => by
    induction i using Fin.cases with
    | zero =>
      have h : IsPath (downWord (n + 2)) [letterSlab (n + 1) (0, b)] (downWord (n + 2)) :=
        ⟨rfl, rfl⟩
      have h₀ : IsPath (S := sig) [true, true] [⟨[], .box (b, true, true), []⟩] [true, true] :=
        ⟨rfl, rfl⟩
      have e : FT.classFunctor.map (ofWord _ h) = (cond b (β_ (FT.of [true]) (FT.of [true]))
          (β_ (FT.of [true]) (FT.of [true])).symm).hom ▷ FT.of (downWord n) :=
        (FT.classFunctor_map_whiskerRight (ofWord _ h₀) (ofList (downWord n))).trans
          (congrArg (· ▷ FT.of (downWord n)) ((congrArg FT.classFunctor.map
            (RibbonCat.ofWord_box b true true h₀)).trans (map_cross b)))
      refine ⟨h, e.trans ?_⟩
      cases b
      · exact ((Category.comp_id (obj := FT) _).trans (Category.id_comp _)).symm
      · exact ((Category.id_comp (obj := FT) _).trans (Category.comp_id _)).symm
    | succ j =>
      obtain ⟨h, e⟩ := exists_map_letterSlab j b
      have hs : letterSlab (n + 1) (j.succ, b) = (letterSlab n (j, b)).addLeft [true] := by
        have : n - (j.1 + 1) = n - 1 - j.1 := by omega
        simp [letterSlab, Slab.addLeft, List.replicate_succ, this]
      have h₁ : IsPath (downWord (n + 2)) [letterSlab (n + 1) (j.succ, b)] (downWord (n + 2)) := by
        rw [hs]
        exact h.addLeft [true]
      refine ⟨h₁, ?_⟩
      have e₁ : ofWord _ h₁ = pt true ◁ ofWord _ h := RibbonCat.ofWord_congr (by rw [hs]; rfl) _ _
      rw [e₁]
      refine (FT.classFunctor_map_whiskerLeft _ _).trans ((congrArg (FT.of [true] ◁ ·) e).trans ?_)
      cases b <;> rfl

/-- A braid acts as the word of the crossings of its letters, the last letter at the bottom. -/
theorem exists_map_letterSlabs {n : ℕ} : ∀ w : List (Fin n × Bool),
    ∃ h : IsPath (downWord (n + 1)) (w.reverse.map (letterSlab n)) (downWord (n + 1)),
      FT.classFunctor.map (ofWord _ h) =
        (rep (FT.of [true]) (n + 1) (Braid.BraidGroup.mk (n + 1) (FreeGroup.mk w))).hom
  | [] => ⟨rfl, by
      rw [Braid.BraidGroup.mk_mk_eq_prod (n := n + 1)]
      simp
      rfl⟩
  | (i, b) :: w => by
    obtain ⟨h, e⟩ := exists_map_letterSlabs w
    obtain ⟨h', e'⟩ := exists_map_letterSlab i b
    have h₁ : IsPath (downWord (n + 1)) (((i, b) :: w).reverse.map (letterSlab n))
        (downWord (n + 1)) := by
      simpa using h.append h'
    refine ⟨h₁, ?_⟩
    have e₁ : ofWord _ h₁ = ofWord _ h ≫ ofWord _ h' :=
      RibbonCat.ofWord_congr (by simp) h₁ (h.append h')
    have hm : Braid.BraidGroup.mk (n + 1) (FreeGroup.mk ((i, b) :: w)) =
        cond b (Braid.BraidGroup.σ (n := n + 1) i) (Braid.BraidGroup.σ (n := n + 1) i)⁻¹ *
          Braid.BraidGroup.mk (n + 1) (FreeGroup.mk w) := by
      rw [Braid.BraidGroup.mk_mk_eq_prod (n := n + 1), Braid.BraidGroup.mk_mk_eq_prod (n := n + 1),
        List.map_cons, List.prod_cons]
    rw [e₁, hm, map_mul]
    refine (map_comp_eq e e').symm.trans ?_
    cases b
    · simp only [cond_false, map_inv, rep_σ]
      rfl
    · simp only [cond_true, rep_σ]
      rfl

open Canon (TangleEnd)
open Canon.SlicedTangle (Slice NoCoupon slabOfSlice cupsWord capsWord openWord openLetter downEnd
  isPath_openWord isPath_slabOfSlice)

/-- The line of downward strands in the two notations. -/
theorem downWord_eq : ∀ n : ℕ, downWord n = Canon.SlicedTangle.downs (.replicate n downEnd)
  | 0 => rfl
  | n + 1 => congrArg (true :: ·) (downWord_eq n)

/-- Strands closed one after the other are strands closed by nested arcs. -/
theorem closeStrands_eq (W : List (Slab sig)) : ∀ (n : ℕ) (l : List (TangleEnd Unit)),
    closeStrands n (Canon.SlicedTangle.downs l) W =
      ((cupsWord (.replicate n downEnd)).map (Slice.whisker · l [])).map slabOfSlice ++
        (W.map (Slab.addRight (.replicate n false)) ++
          ((capsWord (.replicate n downEnd)).map (Slice.whisker · l [])).map slabOfSlice)
  | 0, l => by
    have h : W.map (Slab.addRight []) = W :=
      (List.map_congr_left fun x _ => by simp [Slab.addRight]).trans (List.map_id W)
    simp [closeStrands, cupsWord, capsWord, h]
  | n + 1, l => by
    have ih := closeStrands_eq W n (l ++ [downEnd])
    have hl : Canon.SlicedTangle.downs (l ++ [downEnd]) = Canon.SlicedTangle.downs l ++ [true] := by
      simp [Canon.SlicedTangle.downs]
    have hw : ∀ x : Slice Unit (NoCoupon Unit),
        (slabOfSlice (x.whisker (l ++ [downEnd]) [])).addRight [false] =
          slabOfSlice ((x.whisker [downEnd] [downEnd.flip]).whisker l []) := fun x => by
      simp [slabOfSlice, Slice.whisker, Slab.addRight, Canon.SlicedTangle.downs, TangleEnd.flip]
    rw [hl] at ih
    rw [closeStrands, closeStrand, ih, List.replicate_succ, cupsWord, capsWord]
    simp only [List.map_cons, List.map_append, List.map_map, List.map_nil, List.cons_append,
      List.append_assoc, Function.comp_def, hw]
    have hc : slabOfSlice ((⟨[], .cup downEnd, []⟩ : Slice Unit (NoCoupon Unit)).whisker l []) =
        ⟨Canon.SlicedTangle.downs l, .cup true, []⟩ := by
      simp [slabOfSlice, Slice.whisker, Canon.SlicedTangle.downs,
        Canon.SlicedTangle.genOfGenerator]
    have hc' : slabOfSlice ((⟨[], .cap downEnd, []⟩ : Slice Unit (NoCoupon Unit)).whisker l []) =
        ⟨Canon.SlicedTangle.downs l, .cap false, []⟩ := by
      simp [slabOfSlice, Slice.whisker, Canon.SlicedTangle.downs,
        Canon.SlicedTangle.genOfGenerator]
    have hW : ∀ x : Slab sig, (x.addRight (.replicate n false)).addRight [false] =
        x.addRight (.replicate (n + 1) false) := fun x => by
      simp [Slab.addRight, List.replicate_succ']
    simp only [hc, hc', hW]

/-- **The closed word of a braid with its first strand cut open draws the long knot of the braid
word.** -/
theorem longKnotOfBraidWord_eq {m : ℕ} (w : List (Fin m × Bool)) :
    FT.longKnotOfBraidWord w = FT.classFunctor.map
      (ofWord ((openWord (m := m) w).map slabOfSlice)
        (isPath_slabOfSlice (isPath_openWord w))) := by
  obtain ⟨h, e⟩ := exists_map_letterSlabs w
  have hw : closeStrands m [true] (w.reverse.map (letterSlab m)) =
      (openWord (m := m) w).map slabOfSlice := by
    refine (closeStrands_eq _ m [downEnd]).trans ?_
    rw [openWord, List.map_append, List.map_append]
    refine congrArg (_ ++ ·) (congrArg (· ++ _) ?_)
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun a _ => ?_
    simp [letterSlab, openLetter, slabOfSlice, Slab.addRight, Canon.SlicedTangle.downs,
      Canon.SlicedTangle.genOfGenerator, downWord_eq]
  refine (congrArg (ModifiedTrace.rightPartialTrace FT.twist _) e.symm).trans
    ((rightPartialTrace_downWord (v := [true]) h).trans (congrArg FT.classFunctor.map
      (RibbonCat.ofWord_congr hw _ _)))

end Published2.Links.SlicedTangle
