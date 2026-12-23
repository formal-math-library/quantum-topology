/-
The full turns of a bundle of undotted strands.
-/
import Canon.Lemmas.FurtherNotions.KirbyHandles.Draws
import Canon.Lemmas.Tangle.Ribbon.CableTurns

/-!
# Turned bundles

The twist of a word, the class of its strands turned once about a vertical axis, is drawn by the
blackboard parallels of a curl, and its inverse by the parallels of the opposite curl.

## Main results

* `FurtherNotions.KirbyHandles.Undotted.drawsClass_twist`: a full turn.
* `FurtherNotions.KirbyHandles.Undotted.drawsClass_twist_inv`: a full turn in the other direction.
* `FurtherNotions.KirbyHandles.Undotted.Draws.turn`, `FurtherNotions.KirbyHandles.Undotted.Draws.turn_last`:
  some strands below a framed tangle are turned once.
-/

open CategoryTheory MonoidalCategory Autonomous Autonomous.WordCat
open TangleB (RibbonCat FT FramedHom)
open TangleB.RibbonCat (ofList twistApp twistPt)
open StatementNotions

namespace FurtherNotions.KirbyHandles.Undotted

attribute [local instance] pairing

variable {v w : List Bool}

/-- A class is drawn by the undotted tangle which forgets the directions of its strands. -/
theorem drawsClass_of_undirected {f : ofList v ⟶ ofList w} {T : bundle v.length ⟶ bundle w.length}
    (h : HEq (undirected.map f) T) : DrawsClass T (FT.classFunctor.map f) := by
  obtain ⟨T', r, rfl, hr⟩ := exists_drawsClass (FT.classFunctor.map f)
  obtain ⟨f', e, -, -, h'⟩ := exists_undirected_heq hr
  obtain rfl := FT.classFunctor_map_injective e
  rw [undot_diagram] at h'
  obtain rfl := eq_of_heq (h'.symm.trans h)
  exact ⟨r, rfl, hr⟩

/-- A full turn of one strand. -/
theorem drawsClass_twistPt (s : Bool) :
    DrawsClass (curl 1) (FT.classFunctor.map (twistPt s).hom) := by
  refine drawsClass_of_undirected (v := [s]) (w := [s])
    ((heq_of_eq (SelfDual.map_curlR_true (bundle 1) s)).trans ?_)
  rw [MonoidalCategory.whiskerRight_id, PROB.Presented.rightUnitor_eq, eqToIso.hom, eqToIso.inv]
  exact (eqToHom_comp_heq_iff _ _ _).2 ((comp_eqToHom_heq_iff _ _ _).2 HEq.rfl)

/-- The class of the turned strands of a word with one more strand. -/
theorem map_twistApp_append (v : List Bool) (s : Bool) :
    FT.classFunctor.map (twistApp (ofList (v ++ [s]))) =
      FT.of v ◁ (show FT.of [s] ⟶ FT.of [s] from FT.classFunctor.map (twistPt s).hom) ≫
        (β_ (FT.of v) (FT.of [s])).hom ≫
          FT.of [s] ◁ (show FT.of v ⟶ FT.of v from FT.classFunctor.map (twistApp (ofList v))) ≫
            (β_ (FT.of [s]) (FT.of v)).hom := by
  have e : twistApp (ofList v ⊗ RibbonCat.pt s) = ofList v ◁ (twistPt s).hom ≫
      (β_ (ofList v) (RibbonCat.pt s)).hom ≫ RibbonCat.pt s ◁ twistApp (ofList v) ≫
        (β_ (RibbonCat.pt s) (ofList v)).hom := by
    rw [RibbonCat.twistApp_tensor, RibbonCat.twistApp_pt, Pivotal.monodromy, Category.assoc,
      BraidedCategory.braiding_naturality_right, BraidedCategory.braiding_naturality_right_assoc,
      BraidedCategory.braiding_naturality_left_assoc, tensorHom_def']
  refine (congrArg FT.classFunctor.map e).trans ?_
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp]
  exact congrArg₂ (· ≫ ·) (FT.classFunctor_map_whiskerLeft _ _) (congrArg₂ (· ≫ ·)
    (FT.classFunctor_map_braiding_hom _ _) (congrArg₂ (· ≫ ·)
      (FT.classFunctor_map_whiskerLeft _ _) (FT.classFunctor_map_braiding_hom _ _)))

/-- **A full turn of the strands of a word** is drawn by the parallels of a curl. -/
theorem drawsClass_twist (v : List Bool) :
    DrawsClass (curl v.length) (FT.classFunctor.map (twistApp (ofList v))) := by
  induction v using List.reverseRecOn with
  | nil =>
    have h : curl 0 = 𝟙 _ := Curl.curl_unit
    exact h.symm ▸ (FT.classFunctor.map_id (ofList [])).symm ▸ DrawsClass.id []
  | append_singleton v s ih =>
    have h : curl (v.length + 1) = _ := curl_succ v.length
    have key := ((drawsClass_twistPt s).whiskerLeft v).comp ((DrawsClass.braiding_hom v [s]).comp
      ((ih.whiskerLeft [s]).comp (DrawsClass.braiding_hom [s] v)))
    rw [List.length_append, map_twistApp_append]
    exact h.symm ▸ key

/-- **A full turn in the other direction** is drawn by the parallels of the opposite curl. -/
theorem drawsClass_twist_inv (v : List Bool) :
    DrawsClass (curlInv v.length) (FT.classFunctor.map (RibbonCat.twistWordAut v).inv) := by
  obtain ⟨T, h⟩ := exists_drawsClass (v := v) (w := v)
    (FT.classFunctor.map (RibbonCat.twistWordAut v).inv)
  have e : T ≫ curl v.length = 𝟙 _ := by
    refine (h.comp (drawsClass_twist v)).eq ?_
    have h : FT.classFunctor.map (RibbonCat.twistWordAut v).inv ≫
        FT.classFunctor.map (RibbonCat.twistWordAut v).hom = 𝟙 _ := by
      rw [← Functor.map_comp]
      exact (congrArg FT.classFunctor.map (RibbonCat.twist.app (ofList v)).inv_hom_id).trans
        (FT.classFunctor.map_id _)
    exact h.symm ▸ DrawsClass.id v
  have e' : T = curlInv v.length := by
    rw [← Category.comp_id T, ← curl_comp_curlInv, reassoc_of% e]
  exact e' ▸ h

variable {a c a' c' : ℕ} {S : FramedTangleB a c} {S' : FramedTangleB a' c'}

/-- **A bundle of strands below a framed tangle is turned once.** -/
theorem Draws.turn {L K R w : List Bool} {f f' : FramedHom (L ++ (K ++ R)) w} (hf : f.IsClassOf S)
    (hf' : f'.IsClassOf S')
    (e : f' = FramedHom.stacking.comp (FramedHom.stacking.tensor (FramedHom.strands L)
      (FramedHom.stacking.tensor (FramedHom.stacking.real (RibbonCat.twistWordAut K).hom)
        (FramedHom.strands R))) f) {B : Undotted}
    {T : bundle L.length ⊗ bundle K.length ⊗ bundle R.length ⟶ B} (h : Draws T S) :
    Draws (bundle L.length ◁ curl K.length ▷ bundle R.length ≫ T) S' := by
  have hF := (((drawsClass_twist K).whiskerRight R).whiskerLeft L).comp
    (h.drawsClass (v := FT.of (L ++ (K ++ R))) (w := FT.of w) (F := f) hf)
  subst e
  exact hF.draws (S := S') hf'

/-- **The last strands below a framed tangle are turned once**, for any strands on their left. -/
theorem Draws.turn_last {L K w : List Bool} {f f' : FramedHom (L ++ (K ++ [])) w}
    (hf : f.IsClassOf S) (hf' : f'.IsClassOf S')
    (e : f' = FramedHom.stacking.comp (FramedHom.stacking.tensor (FramedHom.strands L)
      (FramedHom.stacking.tensor (FramedHom.stacking.real (RibbonCat.twistWordAut K).hom)
        (FramedHom.strands []))) f) {A B : Undotted} {n : ℕ} (hn : K.length = n)
    {T : A ⊗ bundle n ⟶ B} (h : Draws T S) : Draws (A ◁ curl n ≫ T) S' := by
  subst hn
  have hA : bundle L.length = A := by
    have hl := h.length_botWord
    rw [hf.1.1] at hl
    simp only [List.length_append, List.length_nil] at hl
    refine PROB.Presented.ext ?_
    change L.length = A.rank
    change _ = A.rank + K.length at hl
    omega
  subst hA
  have key : curl K.length ▷ bundle 0 = curl K.length := by
    change curl K.length ▷ 𝟙_ Undotted = _
    rw [MonoidalCategory.whiskerRight_id, PROB.Presented.rightUnitor_eq, eqToIso.hom, eqToIso.inv]
    exact (Category.id_comp _).trans (Category.comp_id _)
  exact key ▸ Draws.turn hf hf' e (T := T) h

end FurtherNotions.KirbyHandles.Undotted
