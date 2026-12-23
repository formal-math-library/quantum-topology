/-
Vertices with strands of `C_A` in the pattern `{1, 4}`.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Strands.Braiding
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Strands.OneFourOpposite
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Strands.Proofs.Slides
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Strands.Proofs.StrandVertex

/-!
# Vertices with strands in the pattern `{1, 4}`

Five vertices of lines `T` with strands of objects of `C_A` in the pattern `{1, 4}` are a linear
function of the composite of the coupons in `C_A`, the same on both sides of the pattern.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_oneFour`, `exists_oneFour_opposite`: the two signs.
* `FurtherTheorems.GeneralisedOrbifolds.strandVertex_oneFour`, `strandVertex_oneFour_opposite`: an
  identity of the coupons in `C_A` gives one of the vertices.
-/

universe w v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory
open DefectTQFT DefectTQFT.SpecialOrbifoldDatum DefectTQFT.SpecialOrbifoldDatum.CrossingObject

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : SpecialOrbifoldDatum k θ}

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory

set_option maxHeartbeats 1000000 in
/-- **Vertices with strands in the pattern `{1, 4}`**: both sides are one linear function of the
composite of their coupons. -/
theorem exists_oneFour (A F Q E Z V : D.CrossingObject) :
    ∃ Φ : ((A ⊗ F) ⊗ Q ⟶ (E ⊗ Z) ⊗ V) →ₗ[k]
        ((A.X ⊗ D.T) ⊗ ((F.X ⊗ D.T) ⊗ (Q.X ⊗ D.T)) ⟶ (E.X ⊗ D.T) ⊗ ((Z.X ⊗ D.T) ⊗ (V.X ⊗ D.T))),
      (∀ {G S W : D.CrossingObject} (t₁ : A ⊗ F ⟶ G ⊗ S) (t₂ : S ⊗ Q ⟶ W ⊗ V)
          (t₃ : G ⊗ W ⟶ E ⊗ Z),
        (α_ _ _ _).inv ≫ strandVertex 1 t₁ ▷ (Q.X ⊗ D.T) ≫ (α_ _ _ _).hom ≫
            (G.X ⊗ D.T) ◁ strandVertex 1 t₂ ≫ (α_ _ _ _).inv ≫ strandVertex 0 t₃ ▷ (V.X ⊗ D.T) ≫
              (α_ _ _ _).hom =
          Φ (t₁ ▷ Q ≫ ((α_ G S Q).hom ≫ G ◁ t₂ ≫ (α_ G W V).inv) ≫ t₃ ▷ V)) ∧
      ∀ {B : D.CrossingObject} (u₁ : F ⊗ Q ⟶ B ⊗ Z) (u₂ : A ⊗ B ⟶ E ⊗ V),
        (A.X ⊗ D.T) ◁ strandVertex 0 u₁ ≫ (α_ _ _ _).inv ≫ strandVertex 1 u₂ ▷ (Z.X ⊗ D.T) ≫
            (α_ _ _ _).hom ≫ (E.X ⊗ D.T) ◁ (β_ (Z.X ⊗ D.T) (V.X ⊗ D.T)).inv =
          Φ (((α_ A F Q).hom ≫ A ◁ u₁ ≫ (α_ A B Z).inv) ≫ u₂ ▷ Z ≫
            (α_ E V Z).hom ≫ E ◁ (β_ Z V).inv ≫ (α_ E Z V).inv) := by
  refine ⟨besideLines (𝟙 _ ⊗≫ A.X ◁ F.sigmaBar 1 ▷ (D.T ⊗ (Q.X ⊗ D.T)) ⊗≫
      (A.X ⊗ (F.X ⊗ D.T)) ◁ Q.sigmaBar 0 ▷ D.T ⊗≫ (A.X ⊗ F.X) ◁ Q.sigmaBar 1 ▷ (D.T ⊗ D.T) ⊗≫ 𝟙 _)
    (D.T ◁ D.vertexBar ≫ (α_ D.T D.T D.T).inv ≫
      D.vertex ▷ D.T ≫ (α_ D.T D.T D.T).hom ≫ D.T ◁ (β_ D.T D.T).inv)
    (𝟙 _ ⊗≫ (E.X ⊗ Z.X) ◁ V.sigma 0 ▷ (D.T ⊗ D.T) ⊗≫
      (E.X ⊗ (Z.X ⊗ D.T)) ◁ (β_ D.T V.X).inv ▷ D.T ⊗≫
      E.X ◁ Z.sigma 1 ▷ (D.T ⊗ (V.X ⊗ D.T)) ⊗≫ 𝟙 _), ?_, ?_⟩
  · intro G S W t₁ t₂ t₃
    have hstar : S.sigma 0 ▷ Q.X ⊗≫ D.T ◁ strandCoupon t₂ ⊗≫ W.sigmaBar 0 ▷ V.X =
        𝟙 _ ⊗≫ S.X ◁ Q.sigmaBar 0 ⊗≫ strandCoupon t₂ ▷ D.T ⊗≫ W.X ◁ V.sigma 0 ⊗≫ 𝟙 _ :=
      Eq.trans (by monoidal) ((strandCoupon_pass t₂ 0).trans (by monoidal))
    have h₁ : D.vertex ▷ Q.X ⊗≫ D.T ◁ Q.sigmaBar 1 ⊗≫ Q.sigmaBar 0 ▷ D.T ⊗≫
        𝟙 (Q.X ⊗ (D.T ⊗ D.T)) =
        𝟙 _ ⊗≫ D.T ◁ Q.sigmaBar 0 ⊗≫ Q.sigmaBar 1 ▷ D.T ⊗≫ Q.X ◁ D.vertex :=
      Eq.trans (by simp only [crossPair]; monoidal)
        (Q.sigmaBar_slide_snd.trans (by simp only [crossPair]; monoidal))
    have h₂ : 𝟙 (V.X ⊗ (D.T ⊗ D.T)) ⊗≫ V.sigma 0 ▷ D.T ⊗≫ D.T ◁ V.sigma 0 ⊗≫
        D.vertexBar ▷ V.X =
        V.X ◁ D.vertexBar ⊗≫ V.sigma 0 ▷ D.T ⊗≫ D.T ◁ (β_ D.T V.X).inv ⊗≫ 𝟙 _ :=
      Eq.trans (by simp only [dblCross]; monoidal)
        ((vertexBar_slide_fst V).trans (by simp only [dblCross]; monoidal))
    have e := dressed_three (f := F.sigmaBar 1) (z := Z.sigma 1) (g₁ := strandCoupon t₁)
      (g₃ := strandCoupon t₃) hstar h₁ h₂
    calc
      _ = 𝟙 _ ⊗≫ (strandVertex 1 t₁ ▷ (Q.X ⊗ D.T) ⊗≫ (G.X ⊗ D.T) ◁ strandVertex 1 t₂ ⊗≫
          strandVertex 0 t₃ ▷ (V.X ⊗ D.T)) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by
        simp only [strandVertex_one, strandVertex_zero, besideLines, LinearMap.coe_mk,
          AddHom.coe_mk]
        rw [e, tripleCoupon_outer, ← vertex_three, MonoidalCategory.tensorHom_def,
          MonoidalCategory.tensorHom_def]
        monoidal
  · intro B u₁ u₂
    have hstar : 𝟙 (D.T ⊗ (F.X ⊗ Q.X)) ⊗≫ D.T ◁ strandCoupon u₁ ⊗≫ B.sigmaBar 1 ▷ Z.X =
        𝟙 _ ⊗≫ F.sigmaBar 1 ▷ Q.X ⊗≫ F.X ◁ Q.sigmaBar 1 ⊗≫ strandCoupon u₁ ▷ D.T ⊗≫
          B.X ◁ Z.sigma 1 ⊗≫ 𝟙 _ :=
      Eq.trans (by monoidal) ((strandCoupon_pass_back u₁ 1).trans (by monoidal))
    have h₃ : 𝟙 (Z.X ⊗ (D.T ⊗ D.T)) ⊗≫ Z.sigma 1 ▷ D.T ⊗≫ D.T ◁ Z.sigma 1 ⊗≫ D.vertex ▷ Z.X =
        Z.X ◁ D.vertex ⊗≫ Z.sigma 1 ▷ D.T ⊗≫ D.T ◁ (β_ Z.X D.T).hom ⊗≫ 𝟙 _ :=
      Eq.trans (by simp only [dblCross]; monoidal)
        (Z.sigma_dblCross_third.trans (by simp only [dblCross]; monoidal))
    have hc : strandCoupon (β_ Z V).inv ▷ D.T ⊗≫ Z.X ◁ V.sigma 0 ⊗≫ Z.sigma 1 ▷ V.X ⊗≫
        𝟙 (D.T ⊗ (Z.X ⊗ V.X)) =
        𝟙 _ ⊗≫ V.X ◁ Z.sigma 1 ⊗≫ V.sigma 0 ▷ Z.X ⊗≫ D.T ◁ (β_ Z.X V.X).inv :=
      Eq.trans (by simp only [crossPair]; monoidal)
        ((strandCoupon_braiding_inv Z V).trans (by simp only [crossPair]; monoidal))
    have e := dressed_two (g₂ := strandCoupon u₂) (t₀ := D.vertexBar) (q₀ := Q.sigmaBar 0)
      hstar h₃ hc
    calc
      _ = 𝟙 _ ⊗≫ ((A.X ⊗ D.T) ◁ strandVertex 0 u₁ ⊗≫ strandVertex 1 u₂ ▷ (Z.X ⊗ D.T) ⊗≫
          (E.X ⊗ D.T) ◁ (β_ (Z.X ⊗ D.T) (V.X ⊗ D.T)).inv) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by
        simp only [strandVertex_one, strandVertex_zero, besideLines, LinearMap.coe_mk,
          AddHom.coe_mk]
        rw [e, tripleCoupon_inner, MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def]
        monoidal

set_option maxHeartbeats 1000000 in
/-- **Vertices with strands in the pattern `{1, 4}`** with the signs changed. -/
theorem exists_oneFour_opposite (E Z V A F Q : D.CrossingObject) :
    ∃ Φ : ((E ⊗ Z) ⊗ V ⟶ (A ⊗ F) ⊗ Q) →ₗ[k]
        ((E.X ⊗ D.T) ⊗ ((Z.X ⊗ D.T) ⊗ (V.X ⊗ D.T)) ⟶ (A.X ⊗ D.T) ⊗ ((F.X ⊗ D.T) ⊗ (Q.X ⊗ D.T))),
      (∀ {G W S : D.CrossingObject} (t₁ : E ⊗ Z ⟶ G ⊗ W) (t₂ : W ⊗ V ⟶ S ⊗ Q)
          (t₃ : G ⊗ S ⟶ A ⊗ F),
        (α_ _ _ _).inv ≫ strandVertex 1 t₁ ▷ (V.X ⊗ D.T) ≫ (α_ _ _ _).hom ≫
            (G.X ⊗ D.T) ◁ strandVertex 0 t₂ ≫ (α_ _ _ _).inv ≫ strandVertex 0 t₃ ▷ (Q.X ⊗ D.T) ≫
              (α_ _ _ _).hom =
          Φ (t₁ ▷ V ≫ ((α_ G W V).hom ≫ G ◁ t₂ ≫ (α_ G S Q).inv) ≫ t₃ ▷ Q)) ∧
      ∀ {B : D.CrossingObject} (u₁ : E ⊗ V ⟶ A ⊗ B) (u₂ : B ⊗ Z ⟶ F ⊗ Q),
        (E.X ⊗ D.T) ◁ (β_ (Z.X ⊗ D.T) (V.X ⊗ D.T)).hom ≫ (α_ _ _ _).inv ≫
            strandVertex 0 u₁ ▷ (Z.X ⊗ D.T) ≫ (α_ _ _ _).hom ≫ (A.X ⊗ D.T) ◁ strandVertex 1 u₂ =
          Φ (((α_ E Z V).hom ≫ E ◁ (β_ Z V).hom ≫ (α_ E V Z).inv) ≫ u₁ ▷ Z ≫
            (α_ A B Z).hom ≫ A ◁ u₂ ≫ (α_ A F Q).inv) := by
  refine ⟨besideLines (𝟙 _ ⊗≫ E.X ◁ Z.sigmaBar 1 ▷ (D.T ⊗ (V.X ⊗ D.T)) ⊗≫
      (E.X ⊗ (Z.X ⊗ D.T)) ◁ (β_ D.T V.X).hom ▷ D.T ⊗≫
      (E.X ⊗ Z.X) ◁ V.sigmaBar 0 ▷ (D.T ⊗ D.T) ⊗≫ 𝟙 _)
    (D.T ◁ (β_ D.T D.T).hom ≫ (α_ D.T D.T D.T).inv ≫
      D.vertexBar ▷ D.T ≫ (α_ D.T D.T D.T).hom ≫ D.T ◁ D.vertex)
    (𝟙 _ ⊗≫ (A.X ⊗ F.X) ◁ Q.sigma 1 ▷ (D.T ⊗ D.T) ⊗≫
      (A.X ⊗ (F.X ⊗ D.T)) ◁ Q.sigma 0 ▷ D.T ⊗≫
      A.X ◁ F.sigma 1 ▷ (D.T ⊗ (Q.X ⊗ D.T)) ⊗≫ 𝟙 _), ?_, ?_⟩
  · intro G W S t₁ t₂ t₃
    have hstar : W.sigma 0 ▷ V.X ⊗≫ D.T ◁ strandCoupon t₂ ⊗≫ S.sigmaBar 0 ▷ Q.X =
        𝟙 _ ⊗≫ W.X ◁ V.sigmaBar 0 ⊗≫ strandCoupon t₂ ▷ D.T ⊗≫ S.X ◁ Q.sigma 0 ⊗≫ 𝟙 _ :=
      Eq.trans (by monoidal) ((strandCoupon_pass t₂ 0).trans (by monoidal))
    have h₁ : 𝟙 (Q.X ⊗ (D.T ⊗ D.T)) ⊗≫ Q.sigma 0 ▷ D.T ⊗≫ D.T ◁ Q.sigma 1 ⊗≫
        D.vertexBar ▷ Q.X =
        Q.X ◁ D.vertexBar ⊗≫ Q.sigma 1 ▷ D.T ⊗≫ D.T ◁ Q.sigma 0 ⊗≫ 𝟙 _ :=
      Eq.trans (by simp only [dblCross]; monoidal)
        ((vertexBar_slide_snd Q).trans (by simp only [dblCross]; monoidal))
    have h₂ : D.vertex ▷ V.X ⊗≫ D.T ◁ V.sigmaBar 0 ⊗≫ V.sigmaBar 0 ▷ D.T ⊗≫
        𝟙 (V.X ⊗ (D.T ⊗ D.T)) =
        𝟙 _ ⊗≫ D.T ◁ (β_ D.T V.X).hom ⊗≫ V.sigmaBar 0 ▷ D.T ⊗≫ V.X ◁ D.vertex :=
      Eq.trans (by simp only [crossPair]; monoidal)
        (V.sigmaBar_slide_fst.trans (by simp only [crossPair]; monoidal))
    have e := dressed_three_opposite (z := Z.sigmaBar 1) (f := F.sigma 1) (g₁ := strandCoupon t₁)
      (g₃ := strandCoupon t₃) hstar h₁ h₂
    calc
      _ = 𝟙 _ ⊗≫ (strandVertex 1 t₁ ▷ (V.X ⊗ D.T) ⊗≫ (G.X ⊗ D.T) ◁ strandVertex 0 t₂ ⊗≫
          strandVertex 0 t₃ ▷ (Q.X ⊗ D.T)) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by
        simp only [strandVertex_one, strandVertex_zero, besideLines, LinearMap.coe_mk,
          AddHom.coe_mk]
        rw [e, tripleCoupon_outer, ← vertex_three_opposite, MonoidalCategory.tensorHom_def,
          MonoidalCategory.tensorHom_def]
        monoidal
  · intro B u₁ u₂
    have hstar : B.sigma 1 ▷ Z.X ⊗≫ D.T ◁ strandCoupon u₂ ⊗≫ 𝟙 (D.T ⊗ (F.X ⊗ Q.X)) =
        𝟙 _ ⊗≫ B.X ◁ Z.sigmaBar 1 ⊗≫ strandCoupon u₂ ▷ D.T ⊗≫ F.X ◁ Q.sigma 1 ⊗≫
          F.sigma 1 ▷ Q.X ⊗≫ 𝟙 _ :=
      Eq.trans (by monoidal)
        ((strandCoupon_pass_sigma u₂ 1).trans (by simp only [pairSigma, crossPair]; monoidal))
    have h₃ : D.vertexBar ▷ Z.X ⊗≫ D.T ◁ Z.sigmaBar 1 ⊗≫ Z.sigmaBar 1 ▷ D.T ⊗≫
        𝟙 (Z.X ⊗ (D.T ⊗ D.T)) =
        𝟙 _ ⊗≫ D.T ◁ (β_ Z.X D.T).inv ⊗≫ Z.sigmaBar 1 ▷ D.T ⊗≫ Z.X ◁ D.vertexBar :=
      Eq.trans (by simp only [crossPair]; monoidal)
        ((vertexBar_slideBar_third Z).trans (by simp only [crossPair]; monoidal))
    have hc : 𝟙 (D.T ⊗ (Z.X ⊗ V.X)) ⊗≫ Z.sigmaBar 1 ▷ V.X ⊗≫ Z.X ◁ V.sigmaBar 0 ⊗≫
        strandCoupon (β_ Z V).hom ▷ D.T =
        D.T ◁ (β_ Z.X V.X).hom ⊗≫ V.sigmaBar 0 ▷ Z.X ⊗≫ V.X ◁ Z.sigmaBar 1 ⊗≫ 𝟙 _ :=
      Eq.trans (by simp only [crossPairBar]; monoidal)
        ((braiding_strandCoupon Z V).trans (by simp only [crossPairBar]; monoidal))
    have e := dressed_two_opposite (g₁ := strandCoupon u₁) (t₁ := D.vertex) (q₀ := Q.sigma 0)
      hstar h₃ hc
    calc
      _ = 𝟙 _ ⊗≫ ((E.X ⊗ D.T) ◁ (β_ (Z.X ⊗ D.T) (V.X ⊗ D.T)).hom ⊗≫
          strandVertex 0 u₁ ▷ (Z.X ⊗ D.T) ⊗≫ (A.X ⊗ D.T) ◁ strandVertex 1 u₂) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by
        simp only [strandVertex_one, strandVertex_zero, besideLines, LinearMap.coe_mk,
          AddHom.coe_mk]
        rw [e, tripleCoupon_inner, MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def]
        monoidal

variable {A B E F G Q S V W Z : D.CrossingObject} {δ : k}

/-- **The pattern `{1, 4}` passes from `C_A` to `C`**: an identity of coupons of `C_A` holds for the
vertices with these coupons. -/
theorem strandVertex_oneFour {t₁ : A ⊗ F ⟶ G ⊗ S} {t₂ : S ⊗ Q ⟶ W ⊗ V} {t₃ : G ⊗ W ⟶ E ⊗ Z}
    {u₁ : F ⊗ Q ⟶ B ⊗ Z} {u₂ : A ⊗ B ⟶ E ⊗ V}
    (h : (α_ A F Q).inv ≫ t₁ ▷ Q ≫ (α_ _ _ _).hom ≫ G ◁ t₂ ≫ (α_ _ _ _).inv ≫ t₃ ▷ V ≫
        (α_ _ _ _).hom =
      δ • (A ◁ u₁ ≫ (α_ _ _ _).inv ≫ u₂ ▷ Z ≫ (α_ _ _ _).hom ≫ E ◁ (β_ Z V).inv)) :
    (α_ _ _ _).inv ≫ strandVertex 1 t₁ ▷ (Q.X ⊗ D.T) ≫ (α_ _ _ _).hom ≫
        (G.X ⊗ D.T) ◁ strandVertex 1 t₂ ≫ (α_ _ _ _).inv ≫ strandVertex 0 t₃ ▷ (V.X ⊗ D.T) ≫
          (α_ _ _ _).hom =
      δ • ((A.X ⊗ D.T) ◁ strandVertex 0 u₁ ≫ (α_ _ _ _).inv ≫ strandVertex 1 u₂ ▷ (Z.X ⊗ D.T) ≫
        (α_ _ _ _).hom ≫ (E.X ⊗ D.T) ◁ (β_ (Z.X ⊗ D.T) (V.X ⊗ D.T)).inv) := by
  obtain ⟨Φ, h₃, h₂⟩ := exists_oneFour A F Q E Z V
  have h' := congrArg (fun z => (α_ A F Q).hom ≫ z ≫ (α_ E Z V).inv) h
  rw [h₃, h₂, ← map_smul]
  refine congrArg Φ ?_
  simpa using h'

/-- **The pattern `{1, 4}` passes from `C_A` to `C`**, with the signs changed. -/
theorem strandVertex_oneFour_opposite {t₁ : E ⊗ Z ⟶ G ⊗ W} {t₂ : W ⊗ V ⟶ S ⊗ Q}
    {t₃ : G ⊗ S ⟶ A ⊗ F} {u₁ : E ⊗ V ⟶ A ⊗ B} {u₂ : B ⊗ Z ⟶ F ⊗ Q}
    (h : (α_ E Z V).inv ≫ t₁ ▷ V ≫ (α_ _ _ _).hom ≫ G ◁ t₂ ≫ (α_ _ _ _).inv ≫ t₃ ▷ Q ≫
        (α_ _ _ _).hom =
      δ • (E ◁ (β_ Z V).hom ≫ (α_ _ _ _).inv ≫ u₁ ▷ Z ≫ (α_ _ _ _).hom ≫ A ◁ u₂)) :
    (α_ _ _ _).inv ≫ strandVertex 1 t₁ ▷ (V.X ⊗ D.T) ≫ (α_ _ _ _).hom ≫
        (G.X ⊗ D.T) ◁ strandVertex 0 t₂ ≫ (α_ _ _ _).inv ≫ strandVertex 0 t₃ ▷ (Q.X ⊗ D.T) ≫
          (α_ _ _ _).hom =
      δ • ((E.X ⊗ D.T) ◁ (β_ (Z.X ⊗ D.T) (V.X ⊗ D.T)).hom ≫ (α_ _ _ _).inv ≫
        strandVertex 0 u₁ ▷ (Z.X ⊗ D.T) ≫ (α_ _ _ _).hom ≫ (A.X ⊗ D.T) ◁ strandVertex 1 u₂) := by
  obtain ⟨Φ, h₃, h₂⟩ := exists_oneFour_opposite E Z V A F Q
  have h' := congrArg (fun z => (α_ E Z V).hom ≫ z ≫ (α_ A F Q).inv) h
  rw [h₃, h₂, ← map_smul]
  refine congrArg Φ ?_
  simpa using h'

end FurtherTheorems.GeneralisedOrbifolds

end
