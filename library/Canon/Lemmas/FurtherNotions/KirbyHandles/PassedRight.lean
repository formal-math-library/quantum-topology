/-
A strand which passes the right foot of a 1-handle, as a class of framed tangles.
-/
import Canon.Lemmas.FurtherNotions.KirbyHandles.NormalForm
import Canon.Lemmas.FurtherNotions.KirbyHandles.StrandPasses

/-!
# A strand passes a foot on its right

A minimum on the right of the strands of a 1-handle has an end that passes the strands on the right
foot, in front of them or behind them.  Both undotted tangles draw classes of framed tangles that
differ in the word of the passing strand only.

## Main results

* `FurtherNotions.KirbyHandles.Undotted.exists_drawsClass_passRight`: the two classes.
-/

open CategoryTheory MonoidalCategory Autonomous Autonomous.WordCat
open TangleB (RibbonCat FT FramedHom)
open TangleB.RibbonCat (ofWord blockPass isPath_blockPass)

namespace FurtherNotions.KirbyHandles.Undotted

variable {A A' P B : Undotted} {n : ℕ}

/-- The lower ends of an undotted tangle may be renamed. -/
theorem drawsClass_eqToHom_comp {T : A ⟶ B} {v w : FT} {F : v ⟶ w} (e : A' = A) :
    DrawsClass (eqToHom e ≫ T) F ↔ DrawsClass T F := by
  subst e
  rw [eqToHom_refl, Category.id_comp]

/-- A minimum on the right of two bundles, one end of which passes the second bundle. -/
theorem passRight_eq (e : bundle n ⊗ bundle 1 ⟶ bundle 1 ⊗ bundle n)
    (T : P ⊗ (bundle n ⊗ (bundle 1 ⊗ bundle n) ⊗ bundle 1) ⟶ B)
    (h : (P ⊗ legs n) ⊗ (bundle 1 ⊗ bundle 1) ⊗ bundle 0 =
      (P ⊗ bundle n) ⊗ (bundle n ⊗ bundle 1) ⊗ bundle 1)
    (h' : (P ⊗ bundle n) ⊗ (bundle 1 ⊗ bundle n) ⊗ bundle 1 =
      P ⊗ (bundle n ⊗ (bundle 1 ⊗ bundle n) ⊗ bundle 1)) :
    _ ◁ ((ρ_ (legs n)).inv ≫ legs n ◁ cupOne ≫ (α_ _ _ _).hom ≫
        bundle n ◁ ((α_ _ _ _).inv ≫ e ▷ bundle 1)) ≫ T =
      (P ⊗ legs n) ◁ cupOne ▷ bundle 0 ≫
        eqToHom h ≫ (P ⊗ bundle n) ◁ e ▷ bundle 1 ≫ eqToHom h' ≫ T := by
  have e₀ : cupOne ▷ bundle 0 = eqToHom (congrArg PROB.Presented.mk (Nat.add_zero _)) ≫ cupOne ≫
      eqToHom (congrArg PROB.Presented.mk (Nat.add_zero _).symm) :=
    MonoidalCategory.whiskerRight_id cupOne
  simp only [e₀, tensor_whiskerLeft, PROB.Presented.associator_eq, PROB.Presented.rightUnitor_eq,
    eqToIso.hom, eqToIso.inv, MonoidalCategory.whiskerLeft_comp, eqToHom_trans_assoc, eqToHom_refl,
    MonoidalCategory.whiskerLeft_id, Category.assoc, Category.id_comp]
  exact congrArg _ (Category.id_comp _).symm

/-- **A strand passes the right foot of a 1-handle**: the strands above it can be directed so that
in front of the foot and behind it one class continues. -/
theorem exists_drawsClass_passRight
    (T : P ⊗ (bundle n ⊗ (bundle 1 ⊗ bundle n) ⊗ bundle 1) ⟶ B) :
    ∃ (L b b' w : List Bool) (s : Bool) (F : FT.of ((L ++ b) ++ s :: (b' ++ [!s])) ⟶ FT.of w)
      (hc : IsPath (S := RibbonCat.sig) (L ++ (b ++ b')) [⟨L ++ (b ++ b'), Gen.cup s, []⟩]
        ((L ++ b) ++ (b' ++ s :: [!s]))),
      L.length = P.rank ∧ b.length = n ∧ b'.length = n ∧ w.length = B.rank ∧
      DrawsClass (_ ◁ ((ρ_ (legs n)).inv ≫ legs n ◁ cupOne ≫ (α_ _ _ _).hom ≫
          bundle n ◁ ((α_ _ _ _).inv ≫ (β_ (bundle n) (bundle 1)).hom ▷ bundle 1)) ≫ T)
        (FT.classFunctor.map (ofWord _ hc) ≫
          FT.classFunctor.map (ofWord (blockPass true s (L ++ b) b' [!s])
            (isPath_blockPass _ _ _ _ _)) ≫ F) ∧
      DrawsClass (_ ◁ ((ρ_ (legs n)).inv ≫ legs n ◁ cupOne ≫ (α_ _ _ _).hom ≫
          bundle n ◁ ((α_ _ _ _).inv ≫ (β_ (bundle 1) (bundle n)).inv ▷ bundle 1)) ≫ T)
        (FT.classFunctor.map (ofWord _ hc) ≫
          FT.classFunctor.map (ofWord (blockPass false s (L ++ b) b' [!s])
            (isPath_blockPass _ _ _ _ _)) ≫ F) := by
  have h : (P ⊗ legs n) ⊗ (bundle 1 ⊗ bundle 1) ⊗ bundle 0 =
      (P ⊗ bundle n) ⊗ (bundle n ⊗ bundle 1) ⊗ bundle 1 := PROB.Presented.ext <| by
    change P.rank + (n + n) + (1 + 1 + 0) = P.rank + n + (n + 1 + 1)
    omega
  have h' : (P ⊗ bundle n) ⊗ (bundle 1 ⊗ bundle n) ⊗ bundle 1 =
      P ⊗ (bundle n ⊗ (bundle 1 ⊗ bundle n) ⊗ bundle 1) := PROB.Presented.ext <| by
    change P.rank + n + (1 + n + 1) = P.rank + (n + (1 + n + 1))
    omega
  obtain ⟨x, R, w, s, H, hx, hR, hw, hH⟩ := exists_drawsClass_cup (p := P.rank + (n + n)) (m := 0)
    (eqToHom h ≫ (P ⊗ bundle n) ◁ (β_ (bundle n) (bundle 1)).hom ▷ bundle 1 ≫ eqToHom h' ≫ T)
  obtain rfl : R = [] := List.length_eq_zero_iff.1 hR
  obtain ⟨L, b, b', rfl, hL, hb, hb'⟩ : ∃ L b b' : List Bool, L ++ (b ++ b') = x ∧
      L.length = P.rank ∧ b.length = n ∧ b'.length = n := by
    refine ⟨x.take P.rank, (x.drop P.rank).take n, (x.drop P.rank).drop n, ?_, ?_, ?_, ?_⟩
    · rw [List.take_append_drop, List.take_append_drop]
    all_goals
      simp only [List.length_take, List.length_drop, hx]
      omega
  have hX : P ⊗ legs n = bundle (L ++ (b ++ b')).length := PROB.Presented.ext hx.symm
  have hP : P ⊗ bundle n = bundle (L ++ b).length :=
    PROB.Presented.ext (by rw [List.length_append, hL, hb]; rfl)
  have hc : IsPath (S := RibbonCat.sig) (L ++ (b ++ b')) [⟨L ++ (b ++ b'), Gen.cup s, []⟩]
      ((L ++ b) ++ (b' ++ s :: [!s])) :=
    ⟨(List.append_nil _).symm, show L ++ (b ++ b') ++ [s, !s] = _ by simp⟩
  have hcup : DrawsClass ((P ⊗ legs n) ◁ cupOne ▷ bundle 0)
      (FT.classFunctor.map (ofWord _ hc)) := by
    rw [hX]
    exact (DrawsClass.slab ((FT.classFunctor_map_cup s).symm ▸ DrawsClass.cup s)
      (L ++ (b ++ b')) [] ⟨rfl, rfl⟩).ofWord_congr rfl (List.append_nil _) (by simp [Gen.cod])
  subst hb'
  have htrue : DrawsClass ((P ⊗ bundle b'.length) ◁ (β_ (bundle b'.length) (bundle 1)).hom ▷
      bundle 1) (FT.classFunctor.map (ofWord (blockPass true s (L ++ b) b' [!s])
        (isPath_blockPass _ _ _ _ _))) := by
    rw [hP]
    exact drawsClass_blockPass_true s (L ++ b) b' [!s]
  have hfalse : DrawsClass ((P ⊗ bundle b'.length) ◁ (β_ (bundle 1) (bundle b'.length)).inv ▷
      bundle 1) (FT.classFunctor.map (ofWord (blockPass false s (L ++ b) b' [!s])
        (isPath_blockPass _ _ _ _ _))) := by
    rw [hP]
    exact drawsClass_blockPass_false s (L ++ b) b' [!s]
  obtain ⟨F, hF⟩ : ∃ F : FT.of ((L ++ b) ++ s :: (b' ++ [!s])) ⟶ FT.of w, DrawsClass T F := by
    have hinv : DrawsClass ((P ⊗ bundle b'.length) ◁ (β_ (bundle b'.length) (bundle 1)).inv ▷
        bundle 1) (FT.of (L ++ b) ◁ (β_ (FT.of b') (FT.of [s])).inv ▷ FT.of [!s]) := by
      rw [hP]
      exact ((DrawsClass.braiding_inv b' [s]).whiskerRight [!s]).whiskerLeft (L ++ b)
    have hT := (drawsClass_eqToHom_comp h'.symm).2 ((hinv.comp_eqToHom
      (show FT.of (L ++ b ++ (b' ++ [s] ++ [!s])) = FT.of (L ++ (b ++ b') ++ [s, !s]) by simp)).comp
        ((drawsClass_eqToHom_comp h.symm).2 hH))
    rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, ← whiskerLeft_comp_assoc,
      ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at hT
    exact ⟨_, hT⟩
  refine ⟨L, b, b', w, s, F, hc, hL, hb, rfl, hw, ?_, ?_⟩
  · rw [passRight_eq _ _ h h']
    exact hcup.comp ((drawsClass_eqToHom_comp h).2
      (htrue.comp ((drawsClass_eqToHom_comp h').2 hF)))
  · rw [passRight_eq _ _ h h']
    exact hcup.comp ((drawsClass_eqToHom_comp h).2
      (hfalse.comp ((drawsClass_eqToHom_comp h').2 hF)))

end FurtherNotions.KirbyHandles.Undotted
