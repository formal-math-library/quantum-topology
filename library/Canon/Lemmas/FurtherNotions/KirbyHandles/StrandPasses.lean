/-
Undotted tangles in which one strand passes a block of strands.
-/
import Canon.Lemmas.FurtherNotions.KirbyHandles.TurnedBundle
import Canon.Lemmas.Tangle.Ribbon.TwistWord

/-!
# One strand passes some others

The words of crossings in which one strand passes some others, in front of them or behind them, are
drawn by the crossings of the strand with their bundle.  The two ends of a minimum have opposite
directions, and the strands above it can be directed accordingly.

## Main results

* `FurtherNotions.KirbyHandles.Undotted.drawsClass_strandPass_true`,
  `FurtherNotions.KirbyHandles.Undotted.drawsClass_strandPass_false`: the strand goes to the right.
* `FurtherNotions.KirbyHandles.Undotted.drawsClass_blockPass_true`,
  `FurtherNotions.KirbyHandles.Undotted.drawsClass_blockPass_false`: the strand goes to the left.
* `FurtherNotions.KirbyHandles.Undotted.exists_drawsClass_cup`: directions above a minimum.
-/

open CategoryTheory MonoidalCategory Autonomous Autonomous.WordCat
open CategoryTheory.PROB (Word)
open Kirby
open TangleB (RibbonCat FT FramedHom)
open TangleB.RibbonCat (ofList ofWord strandPass isPath_strandPass blockPass isPath_blockPass)

namespace FurtherNotions.KirbyHandles.Undotted

variable {A B : Undotted} {T : A ⟶ B} {v w v' w' : List Bool}

/-- What is drawn depends on the slabs of a word only. -/
theorem DrawsClass.ofWord_congr {W W' : List (Slab RibbonCat.sig)} {h : IsPath v W w}
    {h' : IsPath v' W' w'} (hW : DrawsClass T (FT.classFunctor.map (ofWord W h))) (e : W = W')
    (hv : v = v') (hw : w = w') : DrawsClass T (FT.classFunctor.map (ofWord W' h')) := by
  subst e hv hw
  exact hW

/-- Some strands pass in front of some others, to their right. -/
theorem drawsClass_braidSlabs (l v w r : List Bool) :
    DrawsClass (bundle l.length ◁ (β_ (bundle v.length) (bundle w.length)).hom ▷ bundle r.length)
      (FT.classFunctor.map (ofWord (RibbonCat.braidSlabs l v w r)
        (RibbonCat.isPath_braidSlabs l v w r))) := by
  have h := ((DrawsClass.braiding_hom v w).whiskerRight r).whiskerLeft l
  have e : FT.of l ◁ (β_ (FT.of v) (FT.of w)).hom ▷ FT.of r =
      FT.classFunctor.map (ofList l ◁ (β_ (ofList v) (ofList w)).hom ▷ ofList r) := by
    rw [FT.classFunctor_map_whiskerLeft, FT.classFunctor_map_whiskerRight,
      FT.classFunctor_map_braiding_hom]
    rfl
  have hp : IsPath (S := RibbonCat.sig) (v ++ w) (RibbonCat.braidSlabs [] v w []) (w ++ v) :=
    RibbonCat.isPath_cast (RibbonCat.isPath_braidSlabs [] v w []) (by simp) (by simp)
  have hq : IsPath (S := RibbonCat.sig) (l ++ ((v ++ w) ++ r))
      (((RibbonCat.braidSlabs [] v w []).map (Slab.addRight r)).map (Slab.addLeft l))
        (l ++ ((w ++ v) ++ r)) := by
    rw [RibbonCat.braidSlabs_map_addRight, RibbonCat.braidSlabs_map_addLeft]
    exact RibbonCat.isPath_cast (RibbonCat.isPath_braidSlabs _ v w _) (by simp) (by simp)
  have e' : ofList l ◁ (β_ (ofList v) (ofList w)).hom ▷ ofList r = ofWord _ hq := rfl
  rw [e, e'] at h
  refine h.ofWord_congr ?_ (by simp) (by simp)
  rw [RibbonCat.braidSlabs_map_addRight, RibbonCat.braidSlabs_map_addLeft]
  simp

/-- A strand passes in front of some others, to their right. -/
theorem drawsClass_strandPass_true (s : Bool) (l w r : List Bool) :
    DrawsClass (bundle l.length ◁ (β_ (bundle 1) (bundle w.length)).hom ▷ bundle r.length)
      (FT.classFunctor.map (ofWord (strandPass true s l w r) (isPath_strandPass _ _ _ _ _))) :=
  (drawsClass_braidSlabs l [s] w r).ofWord_congr
    ((RibbonCat.braidSlabs_singleton l s w r).trans (RibbonCat.strandPass_true s l w r).symm)
      rfl rfl

/-- A strand passes behind some others, to their left. -/
theorem drawsClass_blockPass_true (s : Bool) (l w r : List Bool) :
    DrawsClass (bundle l.length ◁ (β_ (bundle w.length) (bundle 1)).hom ▷ bundle r.length)
      (FT.classFunctor.map (ofWord (blockPass true s l w r) (isPath_blockPass _ _ _ _ _))) :=
  (drawsClass_braidSlabs l w [s] r).ofWord_congr (RibbonCat.blockPass_true s l w r).symm rfl rfl

/-- A strand that passes some others comes back. -/
theorem ofWord_strandPass_append_blockPass (p s : Bool) (w r : List Bool) :
    ∀ (l : List Bool) {v v' : List Bool}
      (h : IsPath v (strandPass p s l w r ++ blockPass (!p) s l w r) v') (h' : IsPath v [] v'),
      ofWord _ h = ofWord _ h' := by
  induction w with
  | nil => exact fun _ _ _ _ _ => rfl
  | cons t w ih =>
    intro l v v' h h'
    obtain rfl : v = v' := h'
    let x : Slab RibbonCat.sig := ⟨l, Gen.box (S := RibbonCat.sig) (p, s, t), w ++ r⟩
    let x' : Slab RibbonCat.sig := ⟨l, Gen.box (S := RibbonCat.sig) (!p, t, s), w ++ r⟩
    obtain rfl : v = x.src := h.1
    have e : strandPass p s l (t :: w) r ++ blockPass (!p) s l (t :: w) r = [x] ++
        ((strandPass p s (l ++ [t]) w r ++ blockPass (!p) s (l ++ [t]) w r).map
          (Slab.addLeft [] ∘ Slab.addRight []) ++ [x']) := by
      rw [Slab.addLeft_nil, Slab.addRight_nil, Function.id_comp, List.map_id]
      simp [strandPass, blockPass, x, x']
    have hx : IsPath x.src ([x] ++ (([] : List (Slab RibbonCat.sig)).map
        (Slab.addLeft [] ∘ Slab.addRight []) ++ [x'])) x.src := ⟨rfl, rfl, rfl⟩
    refine (RibbonCat.ofWord_congr e h (e ▸ h)).trans ((RibbonCat.ofWord_eq_of_window (e ▸ h) hx
      fun _ _ h h' => ih (l ++ [t]) h h').trans ?_)
    exact RibbonCat.ofWord_eq_of_map l (w ++ r) (W' := []) (x' := [])
      (x := [⟨[], Gen.box (S := RibbonCat.sig) (p, s, t), []⟩,
        ⟨[], Gen.box (S := RibbonCat.sig) (!p, t, s), []⟩]) hx rfl
      (by simp [Slab.addLeft, Slab.addRight, x, x']) rfl
      fun _ _ h h' => RibbonCat.ofWord_cross_cross p s t h h'

/-- What undoes a drawn class is drawn by what undoes the undotted tangle. -/
theorem DrawsClass.of_iso (i : A ≅ B) {F : FT.of v ⟶ FT.of w} {G : FT.of w ⟶ FT.of v}
    (h : DrawsClass i.hom F) (hF : F ≫ G = 𝟙 _ ∨ G ≫ F = 𝟙 _) : DrawsClass i.inv G := by
  obtain rfl : bundle v.length = A := PROB.Presented.ext h.length_eq.1
  obtain rfl : bundle w.length = B := PROB.Presented.ext h.length_eq.2
  obtain ⟨T, hT⟩ := exists_drawsClass G
  have e : T = i.inv := hF.elim
    (fun hF => i.hom_comp_eq_id.1 ((h.comp hT).eq (hF.symm ▸ DrawsClass.id v)))
    fun hF => i.comp_hom_eq_id.1 ((hT.comp h).eq (hF.symm ▸ DrawsClass.id w))
  exact e ▸ hT

/-- A strand passes behind some others, to their right. -/
theorem drawsClass_strandPass_false (s : Bool) (l w r : List Bool) :
    DrawsClass (bundle l.length ◁ (β_ (bundle w.length) (bundle 1)).inv ▷ bundle r.length)
      (FT.classFunctor.map (ofWord (strandPass false s l w r) (isPath_strandPass _ _ _ _ _))) :=
  DrawsClass.of_iso (whiskerLeftIso _ (whiskerRightIso (β_ (bundle w.length) (bundle 1)) _))
    (drawsClass_blockPass_true s l w r) (Or.inr ((FT.classFunctor.map_comp _ _).symm.trans
      ((congrArg FT.classFunctor.map (ofWord_strandPass_append_blockPass false s w r l
        ((isPath_strandPass _ _ _ _ _).append (isPath_blockPass _ _ _ _ _)) rfl)).trans
          (FT.classFunctor.map_id _))))

/-- A strand passes in front of some others, to their left. -/
theorem drawsClass_blockPass_false (s : Bool) (l w r : List Bool) :
    DrawsClass (bundle l.length ◁ (β_ (bundle 1) (bundle w.length)).inv ▷ bundle r.length)
      (FT.classFunctor.map (ofWord (blockPass false s l w r) (isPath_blockPass _ _ _ _ _))) :=
  DrawsClass.of_iso (whiskerLeftIso _ (whiskerRightIso (β_ (bundle 1) (bundle w.length)) _))
    (drawsClass_strandPass_true s l w r) (Or.inl ((FT.classFunctor.map_comp _ _).symm.trans
      ((congrArg FT.classFunctor.map (ofWord_strandPass_append_blockPass true s w r l
        ((isPath_strandPass _ _ _ _ _).append (isPath_blockPass _ _ _ _ _)) rfl)).trans
          (FT.classFunctor.map_id _))))

/-- How the words of a drawn class are made up, for the outermost operation of its diagram. -/
def Split : {a b : ℕ} → KirbyDiagram a b → FT → FT → Prop
  | _, _, .comp D E, v, w => ∃ (u : FT) (F : v ⟶ u) (G : u ⟶ w),
      StatementNotions.DrawsClass D F ∧ StatementNotions.DrawsClass E G
  | _, _, .tensor D E, v, w => ∃ (v₁ v₂ w₁ w₂ : FT) (F : v₁ ⟶ w₁) (G : v₂ ⟶ w₂),
      v = v₁ ⊗ v₂ ∧ w = w₁ ⊗ w₂ ∧ StatementNotions.DrawsClass D F ∧ StatementNotions.DrawsClass E G
  | _, _, .id a, _, w => List.length w = a
  | _, _, .cup, _, w => ∃ s, w = FT.of [s, !s]
  | _, _, _, _, _ => True

/-- The words of a drawn class are made up along its diagram. -/
theorem split {a b : ℕ} {D : KirbyDiagram a b} {v w : FT} {F : v ⟶ w}
    (h : StatementNotions.DrawsClass D F) : Split D v w := by
  cases h with
  | comp h h' => exact ⟨_, _, _, h, h'⟩
  | tensor h h' => exact ⟨_, _, _, _, _, _, rfl, rfl, h, h'⟩
  | id v => exact rfl
  | cup s => exact ⟨s, rfl⟩
  | _ => trivial

/-- **A minimum gives its two ends opposite directions**, so the strands that an undotted tangle
continues can be directed accordingly. -/
theorem exists_drawsClass_cup {p m : ℕ} (T : bundle p ⊗ (bundle 1 ⊗ bundle 1) ⊗ bundle m ⟶ B) :
    ∃ (L R w : List Bool) (s : Bool) (F : FT.of (L ++ s :: (!s) :: R) ⟶ FT.of w),
      L.length = p ∧ R.length = m ∧ w.length = B.rank ∧ DrawsClass T F := by
  obtain ⟨r, rfl⟩ := PROB.Presented.homMk_surjective T
  obtain ⟨v, w, G, h⟩ := StatementNotions.exists_drawsBetween
    (((KirbyDiagram.id p).tensor (KirbyDiagram.cup.tensor (.id m))).comp (diagram r))
  obtain ⟨u, _, F, h, hF⟩ := split h
  obtain ⟨_, _, L, u', _, _, -, rfl, hL, h⟩ := split h
  obtain ⟨_, _, u₁, R, _, _, -, rfl, h, hR⟩ := split h
  obtain ⟨s, rfl⟩ := split h
  exact ⟨L, R, w, s, F, split hL, split hR, (DrawsClass.length_eq ⟨r, rfl, hF⟩).2, r, rfl, hF⟩

end FurtherNotions.KirbyHandles.Undotted
