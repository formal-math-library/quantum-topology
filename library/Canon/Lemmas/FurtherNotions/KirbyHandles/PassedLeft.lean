/-
A strand beside a standing handle passes the strands of its left foot.
-/
import Canon.Lemmas.FurtherNotions.KirbyAssembly.Steps
import Canon.Lemmas.FurtherNotions.KirbyHandles.StrandPasses

/-!
# A strand passes the left foot of a handle

The two sides of the step that leads a strand past the left foot of a standing handle are drawn by
classes of framed tangles which differ in one word of crossings only: the strand passes in front of
the strands of the foot in the one and behind them in the other.

## Main results

* `FurtherNotions.KirbyHandles.Undotted.exists_drawsClass_passLeft`
-/

open CategoryTheory MonoidalCategory Autonomous Autonomous.WordCat
open TangleB (RibbonCat FT FramedHom)
open TangleB.RibbonCat (ofList ofWord strandPass isPath_strandPass blockPass isPath_blockPass)

namespace FurtherNotions.KirbyHandles.Undotted

variable {A A' B B' P : Undotted} {T : A ⟶ B} {u v w z : FT} {F : v ⟶ w} {n : ℕ}

/-- Equal rows of ends may be exchanged below an undotted tangle. -/
theorem DrawsClass.eqToHom_comp' (h : DrawsClass T F) (e : A' = A) :
    DrawsClass (eqToHom e ≫ T) F := by
  subst e
  rwa [eqToHom_refl, Category.id_comp]

/-- A minimum on the left of a handle, one end of which passes the left foot. -/
theorem DrawsClass.passLeft {c : bundle 1 ⊗ bundle n ⟶ bundle n ⊗ bundle 1}
    {T : P ⊗ (bundle 1 ⊗ (bundle n ⊗ bundle 1) ⊗ bundle n) ⟶ B} {G₁ : u ⟶ v} {G₂ : v ⟶ w}
    {G₃ : w ⟶ z} (h₁ : DrawsClass (P ◁ cupOne ▷ legs n) G₁)
    (h₂ : DrawsClass ((P ⊗ bundle 1) ◁ c ▷ bundle n) G₂) (h₃ : DrawsClass T G₃) :
    DrawsClass (((ρ_ _).inv ≫ _ ◁ cupOne) ▷ legs n ≫ (α_ _ _ _).hom ≫ _ ◁ ((α_ _ _ _).hom ≫
      bundle 1 ◁ ((α_ _ _ _).inv ≫ c ▷ bundle n)) ≫ T) (G₁ ≫ G₂ ≫ G₃) := by
  have e : ((ρ_ P).inv ≫ P ◁ cupOne) ▷ legs n ≫ (α_ _ _ _).hom ≫ _ ◁ ((α_ _ _ _).hom ≫
      bundle 1 ◁ ((α_ _ _ _).inv ≫ c ▷ bundle n)) ≫ T =
        ((ρ_ P).inv ▷ legs n ≫ (α_ P (𝟙_ _) (legs n)).hom) ≫ P ◁ cupOne ▷ legs n ≫
          (P ◁ (α_ (bundle 1) (bundle 1) (legs n)).hom ≫
            P ◁ bundle 1 ◁ (α_ (bundle 1) (bundle n) (bundle n)).inv ≫
              (α_ P (bundle 1) ((bundle 1 ⊗ bundle n) ⊗ bundle n)).inv) ≫
            (P ⊗ bundle 1) ◁ c ▷ bundle n ≫
              (α_ P (bundle 1) ((bundle n ⊗ bundle 1) ⊗ bundle n)).hom ≫ T := by
    monoidal
  rw [e]
  simp only [PROB.Presented.associator_eq, PROB.Presented.rightUnitor_eq, eqToIso.hom, eqToIso.inv,
    whiskerLeft_eqToHom, eqToHom_whiskerRight, eqToHom_trans]
  exact (h₁.comp ((h₂.comp (h₃.eqToHom_comp' _)).eqToHom_comp' _)).eqToHom_comp' _

/-- **A strand passes the left foot of a handle**, in front of its strands or behind them. -/
theorem exists_drawsClass_passLeft
    (T : P ⊗ (bundle 1 ⊗ (bundle n ⊗ bundle 1) ⊗ bundle n) ⟶ B) :
    ∃ (L b b' w : List Bool) (s : Bool) (F : FT.of ((L ++ [s]) ++ (b ++ (!s) :: b')) ⟶ FT.of w)
      (hc : IsPath (S := RibbonCat.sig) (L ++ (b ++ b')) [⟨L, Gen.cup s, b ++ b'⟩]
        ((L ++ [s]) ++ (!s) :: (b ++ b'))),
      L.length = P.rank ∧ b.length = n ∧ b'.length = n ∧ w.length = B.rank ∧
      DrawsClass
        (((ρ_ _).inv ≫ _ ◁ cupOne) ▷ legs n ≫ (α_ _ _ _).hom ≫ _ ◁ ((α_ _ _ _).hom ≫
          bundle 1 ◁ ((α_ _ _ _).inv ≫ (β_ (bundle 1) (bundle n)).hom ▷ bundle n)) ≫ T)
        (FT.classFunctor.map (ofWord _ hc) ≫ FT.classFunctor.map (ofWord
          (strandPass true (!s) (L ++ [s]) b b') (isPath_strandPass _ _ _ _ _)) ≫ F) ∧
      DrawsClass
        (((ρ_ _).inv ≫ _ ◁ cupOne) ▷ legs n ≫ (α_ _ _ _).hom ≫ _ ◁ ((α_ _ _ _).hom ≫
          bundle 1 ◁ ((α_ _ _ _).inv ≫ (β_ (bundle n) (bundle 1)).inv ▷ bundle n)) ≫ T)
        (FT.classFunctor.map (ofWord _ hc) ≫ FT.classFunctor.map (ofWord
          (strandPass false (!s) (L ++ [s]) b b') (isPath_strandPass _ _ _ _ _)) ≫ F) := by
  obtain ⟨T₁, hT₁⟩ : ∃ T₁, T₁ = P ◁ ((α_ (bundle 1) (bundle 1) (legs n)).hom ≫
    bundle 1 ◁ ((α_ _ _ _).inv ≫ (β_ (bundle 1) (bundle n)).hom ▷ bundle n)) ≫ T := ⟨_, rfl⟩
  obtain ⟨L, R, w, s, F, hL, hR, hw, hF⟩ := exists_drawsClass_cup (p := P.rank) (m := n + n) T₁
  obtain ⟨b, b', rfl, hb, hb'⟩ : ∃ b b', R = b ++ b' ∧ b.length = n ∧ b'.length = n :=
    ⟨R.take n, R.drop n, by simp, by simp [hR], by simp [hR]⟩
  have h₁ := drawsClass_strandPass_true (!s) (L ++ [s]) b b'
  have h₂ := drawsClass_strandPass_false (!s) (L ++ [s]) b b'
  have h₃ := drawsClass_blockPass_false (!s) (L ++ [s]) b b'
  rw [hb, hb', List.length_append, hL] at h₁ h₂ h₃
  have hc : IsPath (S := RibbonCat.sig) (L ++ (b ++ b')) [⟨L, Gen.cup s, b ++ b'⟩]
      ((L ++ [s]) ++ (!s) :: (b ++ b')) :=
    ⟨rfl, show L ++ ([s, !s] ++ (b ++ b')) = (L ++ [s]) ++ (!s) :: (b ++ b') by simp⟩
  have h₀ : DrawsClass (P ◁ cupOne ▷ legs n) (FT.classFunctor.map (ofWord _ hc)) := by
    have h := ((FT.classFunctor_map_cup s).symm ▸ DrawsClass.cup s :
      DrawsClass cupOne (FT.classFunctor.map (RibbonCat.proj.map (genHom (Gen.cup s))))).slab L
        (b ++ b') ⟨rfl, rfl⟩
    rw [List.length_append, hb, hb', hL] at h
    exact h.ofWord_congr rfl rfl (by simp [Gen.cod])
  have e : FT.of ((L ++ [s]) ++ (!s) :: (b ++ b')) = FT.of (L ++ s :: (!s) :: (b ++ b')) :=
    show (L ++ [s]) ++ (!s) :: (b ++ b') = L ++ s :: (!s) :: (b ++ b') by simp
  have hT : DrawsClass T (FT.classFunctor.map (ofWord (blockPass false (!s) (L ++ [s]) b b')
      (isPath_blockPass _ _ _ _ _)) ≫ eqToHom e ≫ F) := by
    have h : (α_ P (bundle 1) ((bundle n ⊗ bundle 1) ⊗ bundle n)).inv ≫
        (P ⊗ bundle 1) ◁ (β_ (bundle 1) (bundle n)).inv ▷ bundle n ≫
          ((α_ P (bundle 1) ((bundle 1 ⊗ bundle n) ⊗ bundle n)).hom ≫
            P ◁ bundle 1 ◁ (α_ (bundle 1) (bundle n) (bundle n)).hom ≫
              P ◁ (α_ (bundle 1) (bundle 1) (legs n)).inv) ≫ T₁ = T := by
      calc _ = P ◁ bundle 1 ◁ ((β_ (bundle 1) (bundle n)).inv ≫
            (β_ (bundle 1) (bundle n)).hom) ▷ bundle n ≫ T := by
              rw [hT₁]
              monoidal
        _ = T := by simp
    rw [← h]
    simp only [PROB.Presented.associator_eq, eqToIso.hom, eqToIso.inv, whiskerLeft_eqToHom,
      eqToHom_trans]
    exact (h₃.comp ((hF.eqToHom_comp e).eqToHom_comp' _)).eqToHom_comp' _
  exact ⟨L, b, b', w, s, _, hc, hL, hb, hb', hw, h₀.passLeft h₁ hT, h₀.passLeft h₂ hT⟩

end FurtherNotions.KirbyHandles.Undotted
