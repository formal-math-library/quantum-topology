/-
Morphisms of `C_A` on the legs of labels with strands.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Average.Enclose
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Strands.Proofs.Label

/-!
# Legs of labels with strands

The label of a point, in which lines `T` with strands of an object of `C_A` meet, absorbs the
contractions between the strands and their lines, and morphisms of `C_A` on the strands move into
its coupon.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.below_strandLabel`, `strandLabel_below`: the contractions.
* `FurtherTheorems.GeneralisedOrbifolds.tensorHom_strandLabel`, `strandLabel_tensorHom`: morphisms on
  the strands.
-/

universe w v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory
open DefectTQFT DefectTQFT.SpecialOrbifoldDatum DefectTQFT.SpecialOrbifoldDatum.CrossingObject
open FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : SpecialOrbifoldDatum k θ} {X Y X' Y' U V : D.CrossingObject}

attribute [local instance] CrossingObject.monoidalCategory

variable (i : Fin 2) (f : X ⊗ Y ⟶ X' ⊗ Y')

/-! ### Contractions -/

/-- The first leg below absorbs the contraction of its strand and its line. -/
theorem below_whiskerRight_dressed (v : D.T ⊗ D.T ⟶ D.T ⊗ D.T) (s : Y'.X ⊗ D.T ⟶ D.T ⊗ Y'.X) :
    X.below ▷ (Y.X ⊗ D.T) ≫ dressed (Y.sigmaBar i) (strandCoupon f) v s =
      dressed (Y.sigmaBar i) (strandCoupon f) v s := by
  have h := contraction_natural (f := 𝟙 X.X) (r := X.bimodule.actRight)
    (r' := X.bimodule.actRight) (by simp) (Y.isCrossingBar_sigmaBar i).left.symm
  rw [contraction_actFirstLeft, contraction_actFirstLeft, id_tensorHom] at h
  simp only [dressed]
  calc
    _ = 𝟙 _ ⊗≫ (((α_ X.X D.T Y.X).inv ≫ X.below ▷ Y.X ≫ (α_ X.X D.T Y.X).hom) ≫
          X.X ◁ Y.sigmaBar i) ▷ D.T ⊗≫ (strandCoupon f ⊗ₘ v) ⊗≫ X'.X ◁ s ▷ D.T ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ X.X ◁ Y.sigmaBar i ▷ D.T ⊗≫
          ((contraction X.bimodule.actRight Y.bimodule.actLeft) ▷ (D.T ⊗ D.T) ≫
            (strandCoupon f ⊗ₘ v)) ⊗≫ X'.X ◁ s ▷ D.T ⊗≫ 𝟙 _ := by rw [← h]; monoidal
    _ = _ := by
      rw [MonoidalCategory.tensorHom_def, ← comp_whiskerRight_assoc, contraction_strandCoupon]

omit [IsIdempotentComplete C] in
/-- The second leg below absorbs the contraction of its strand and its line. -/
theorem below_whiskerLeft_dressed (g : X.X ⊗ Y.X ⟶ X'.X ⊗ Y'.X) (s : Y'.X ⊗ D.T ⟶ D.T ⊗ Y'.X) :
    (X.X ⊗ D.T) ◁ Y.below ≫ dressed (Y.sigmaBar i) g (vertexAt D i) s =
      dressed (Y.sigmaBar i) g (vertexAt D i) s := by
  have h := contraction_natural (f := Y.sigmaBar i) (g := 𝟙 D.T) (l := D.bimodule.actLeft)
    (l' := D.bimodule.actLeft) (Y.isCrossingBar_sigmaBar i).right.symm (by simp)
  rw [contraction_actSecondRight, contraction_actSecondRight, tensorHom_id] at h
  simp only [dressed]
  calc
    _ = 𝟙 _ ⊗≫ X.X ◁ (((α_ D.T Y.X D.T).hom ≫ D.T ◁ Y.below ≫ (α_ D.T Y.X D.T).inv) ≫
          Y.sigmaBar i ▷ D.T) ⊗≫ (g ⊗ₘ vertexAt D i) ⊗≫ X'.X ◁ s ▷ D.T ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ X.X ◁ Y.sigmaBar i ▷ D.T ⊗≫
          ((X.X ⊗ Y.X) ◁ contraction (D.actAt i) D.bimodule.actLeft ≫ (g ⊗ₘ vertexAt D i)) ⊗≫
            X'.X ◁ s ▷ D.T ⊗≫ 𝟙 _ := by rw [← h]; monoidal
    _ = _ := by
      rw [MonoidalCategory.tensorHom_def', ← MonoidalCategory.whiskerLeft_comp_assoc,
        contraction_vertexAt]

/-- The first leg above absorbs the contraction of its strand and its line. -/
theorem dressed_below_whiskerRight (b : D.T ⊗ Y.X ⟶ Y.X ⊗ D.T) (v : D.T ⊗ D.T ⟶ D.T ⊗ D.T) :
    dressed b (strandCoupon f) v (Y'.sigma i) ≫ X'.below ▷ (Y'.X ⊗ D.T) =
      dressed b (strandCoupon f) v (Y'.sigma i) := by
  have h := contraction_natural (f := 𝟙 X'.X) (r := X'.bimodule.actRight)
    (r' := X'.bimodule.actRight) (by simp) (Y'.isCrossing_sigma i).left.symm
  rw [contraction_actFirstLeft, contraction_actFirstLeft, id_tensorHom] at h
  simp only [dressed]
  calc
    _ = 𝟙 _ ⊗≫ X.X ◁ b ▷ D.T ⊗≫ (strandCoupon f ⊗ₘ v) ⊗≫ (X'.X ◁ Y'.sigma i ≫
          (α_ X'.X D.T Y'.X).inv ≫ X'.below ▷ Y'.X ≫ (α_ X'.X D.T Y'.X).hom) ▷ D.T ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ X.X ◁ b ▷ D.T ⊗≫ ((strandCoupon f ⊗ₘ v) ≫
          (contraction X'.bimodule.actRight Y'.bimodule.actLeft) ▷ (D.T ⊗ D.T)) ⊗≫
            X'.X ◁ Y'.sigma i ▷ D.T ⊗≫ 𝟙 _ := by rw [h]; monoidal
    _ = _ := by
      rw [MonoidalCategory.tensorHom_def', Category.assoc, ← comp_whiskerRight,
        strandCoupon_contraction]

omit [IsIdempotentComplete C] in
/-- The second leg above absorbs the contraction of its strand and its line. -/
theorem dressed_below_whiskerLeft (b : D.T ⊗ Y.X ⟶ Y.X ⊗ D.T) (g : X.X ⊗ Y.X ⟶ X'.X ⊗ Y'.X) :
    dressed b g (vertexAt D i) (Y'.sigma i.rev) ≫ (X'.X ⊗ D.T) ◁ Y'.below =
      dressed b g (vertexAt D i) (Y'.sigma i.rev) := by
  have e := vertexAt_contraction D i.rev
  rw [Fin.rev_rev] at e
  have h := contraction_natural (f := Y'.sigma i.rev) (g := 𝟙 D.T) (l := D.bimodule.actLeft)
    (l' := D.bimodule.actLeft) (Y'.isCrossing_sigma i.rev).right.symm (by simp)
  rw [contraction_actSecondRight, contraction_actSecondRight, tensorHom_id] at h
  simp only [dressed]
  calc
    _ = 𝟙 _ ⊗≫ X.X ◁ b ▷ D.T ⊗≫ (g ⊗ₘ vertexAt D i) ⊗≫ X'.X ◁ (Y'.sigma i.rev ▷ D.T ≫
          (α_ D.T Y'.X D.T).hom ≫ D.T ◁ Y'.below ≫ (α_ D.T Y'.X D.T).inv) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ X.X ◁ b ▷ D.T ⊗≫ ((g ⊗ₘ vertexAt D i) ≫
          (X'.X ⊗ Y'.X) ◁ contraction (D.actAt i.rev) D.bimodule.actLeft) ⊗≫
            X'.X ◁ Y'.sigma i.rev ▷ D.T ⊗≫ 𝟙 _ := by rw [h]; monoidal
    _ = _ := by
      rw [MonoidalCategory.tensorHom_def, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
        e]

/-! ### Morphisms on the legs -/

/-- A morphism before a coupon, on the first strand. -/
theorem whiskerRight_strandCoupon (t : U ⟶ X) :
    t.1 ▷ Y.X ≫ strandCoupon f = strandCoupon (t ▷ Y ≫ f) := by
  simp only [strandCoupon, comp_fst, Category.assoc]
  exact (pairProj_whiskerRight_assoc t Y _).symm

/-- A morphism before a coupon, on the second strand. -/
theorem whiskerLeft_strandCoupon (t : U ⟶ Y) :
    X.X ◁ t.1 ≫ strandCoupon f = strandCoupon (X ◁ t ≫ f) := by
  simp only [strandCoupon, comp_fst, Category.assoc]
  exact (pairProj_whiskerLeft_assoc X t _).symm

/-- A morphism after a coupon, on the first strand. -/
theorem strandCoupon_whiskerRight (t : X' ⟶ U) :
    strandCoupon f ≫ t.1 ▷ Y'.X = strandCoupon (f ≫ t ▷ Y') := by
  have h := contraction_natural (g := 𝟙 Y'.X) (l := Y'.bimodule.actLeft)
    (l' := Y'.bimodule.actLeft) t.2.2.1 (by simp)
  rw [tensorHom_id] at h
  calc
    _ = strandCoupon f ≫ t.1 ▷ Y'.X ≫ pairProj U Y' ≫ pairIncl U Y' := by
      rw [pairProj_incl, h, strandCoupon_contraction_assoc]
    _ = _ := by
      simp only [strandCoupon, comp_fst, Category.assoc]
      erw [← pairProj_whiskerRight_assoc t Y', pairIncl_proj_assoc]

/-- A morphism after a coupon, on the second strand. -/
theorem strandCoupon_whiskerLeft (t : Y' ⟶ U) :
    strandCoupon f ≫ X'.X ◁ t.1 = strandCoupon (f ≫ X' ◁ t) := by
  have h := contraction_natural (f := 𝟙 X'.X) (r := X'.bimodule.actRight)
    (r' := X'.bimodule.actRight) (by simp) t.2.1
  rw [id_tensorHom] at h
  calc
    _ = strandCoupon f ≫ X'.X ◁ t.1 ≫ pairProj X' U ≫ pairIncl X' U := by
      rw [pairProj_incl, h, strandCoupon_contraction_assoc]
    _ = _ := by
      simp only [strandCoupon, comp_fst, Category.assoc]
      erw [← pairProj_whiskerLeft_assoc X' t, pairIncl_proj_assoc]

/-- A morphism on the first leg below moves into the coupon. -/
theorem whiskerRight_dressed (t : U ⟶ X) (b : D.T ⊗ Y.X ⟶ Y.X ⊗ D.T)
    (v : D.T ⊗ D.T ⟶ D.T ⊗ D.T) (s : Y'.X ⊗ D.T ⟶ D.T ⊗ Y'.X) :
    (t.1 ▷ D.T) ▷ (Y.X ⊗ D.T) ≫ dressed b (strandCoupon f) v s =
      dressed b (strandCoupon (t ▷ Y ≫ f)) v s := by
  simp only [dressed]
  calc
    _ = 𝟙 _ ⊗≫ (t.1 ▷ (D.T ⊗ Y.X) ≫ X.X ◁ b) ▷ D.T ⊗≫ (strandCoupon f ⊗ₘ v) ⊗≫
        X'.X ◁ s ▷ D.T ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ U.X ◁ b ▷ D.T ⊗≫ ((t.1 ▷ Y.X) ▷ (D.T ⊗ D.T) ≫ (strandCoupon f ⊗ₘ v)) ⊗≫
        X'.X ◁ s ▷ D.T ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [MonoidalCategory.tensorHom_def, ← comp_whiskerRight_assoc, whiskerRight_strandCoupon,
        MonoidalCategory.tensorHom_def]

/-- A morphism on the second leg below moves into the coupon. -/
theorem whiskerLeft_dressed (t : U ⟶ Y) (v : D.T ⊗ D.T ⟶ D.T ⊗ D.T)
    (s : Y'.X ⊗ D.T ⟶ D.T ⊗ Y'.X) :
    (X.X ⊗ D.T) ◁ t.1 ▷ D.T ≫ dressed (Y.sigmaBar i) (strandCoupon f) v s =
      dressed (U.sigmaBar i) (strandCoupon (X ◁ t ≫ f)) v s := by
  simp only [dressed]
  calc
    _ = 𝟙 _ ⊗≫ X.X ◁ (D.T ◁ t.1 ≫ Y.sigmaBar i) ▷ D.T ⊗≫ (strandCoupon f ⊗ₘ v) ⊗≫
        X'.X ◁ s ▷ D.T ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ X.X ◁ U.sigmaBar i ▷ D.T ⊗≫ ((X.X ◁ t.1) ▷ (D.T ⊗ D.T) ≫
        (strandCoupon f ⊗ₘ v)) ⊗≫ X'.X ◁ s ▷ D.T ⊗≫ 𝟙 _ := by
      rw [← sigmaBar_naturality]; monoidal
    _ = _ := by
      rw [MonoidalCategory.tensorHom_def, ← comp_whiskerRight_assoc, whiskerLeft_strandCoupon,
        MonoidalCategory.tensorHom_def]

/-- A morphism on the first leg above moves into the coupon. -/
theorem dressed_whiskerRight (t : X' ⟶ U) (b : D.T ⊗ Y.X ⟶ Y.X ⊗ D.T)
    (v : D.T ⊗ D.T ⟶ D.T ⊗ D.T) (s : Y'.X ⊗ D.T ⟶ D.T ⊗ Y'.X) :
    dressed b (strandCoupon f) v s ≫ (t.1 ▷ D.T) ▷ (Y'.X ⊗ D.T) =
      dressed b (strandCoupon (f ≫ t ▷ Y')) v s := by
  simp only [dressed]
  calc
    _ = 𝟙 _ ⊗≫ X.X ◁ b ▷ D.T ⊗≫ (strandCoupon f ⊗ₘ v) ⊗≫
        (X'.X ◁ s ≫ t.1 ▷ (D.T ⊗ Y'.X)) ▷ D.T ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ X.X ◁ b ▷ D.T ⊗≫ ((strandCoupon f ⊗ₘ v) ≫ (t.1 ▷ Y'.X) ▷ (D.T ⊗ D.T)) ⊗≫
        U.X ◁ s ▷ D.T ⊗≫ 𝟙 _ := by rw [whisker_exchange]; monoidal
    _ = _ := by
      rw [MonoidalCategory.tensorHom_def', Category.assoc, ← comp_whiskerRight,
        strandCoupon_whiskerRight, MonoidalCategory.tensorHom_def']

/-- A morphism on the second leg above moves into the coupon. -/
theorem dressed_whiskerLeft (t : Y' ⟶ U) (b : D.T ⊗ Y.X ⟶ Y.X ⊗ D.T)
    (v : D.T ⊗ D.T ⟶ D.T ⊗ D.T) :
    dressed b (strandCoupon f) v (Y'.sigma i) ≫ (X'.X ⊗ D.T) ◁ t.1 ▷ D.T =
      dressed b (strandCoupon (f ≫ X' ◁ t)) v (U.sigma i) := by
  simp only [dressed]
  calc
    _ = 𝟙 _ ⊗≫ X.X ◁ b ▷ D.T ⊗≫ (strandCoupon f ⊗ₘ v) ⊗≫
        X'.X ◁ (Y'.sigma i ≫ D.T ◁ t.1) ▷ D.T ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ X.X ◁ b ▷ D.T ⊗≫ ((strandCoupon f ⊗ₘ v) ≫ (X'.X ◁ t.1) ▷ (D.T ⊗ D.T)) ⊗≫
        X'.X ◁ U.sigma i ▷ D.T ⊗≫ 𝟙 _ := by rw [← sigma_naturality]; monoidal
    _ = _ := by
      rw [MonoidalCategory.tensorHom_def', Category.assoc, ← comp_whiskerRight,
        strandCoupon_whiskerLeft, MonoidalCategory.tensorHom_def']

/-! ### Labels -/

/-- The label of a point with strands has its weights on the first legs. -/
theorem strandLabel_eq_first :
    strandLabel i f = (X.X ◁ (D.sheetWeight i).inv) ▷ (Y.X ⊗ D.T) ≫
      dressed (Y.sigmaBar i) (strandCoupon f) (vertexAt D i) (Y'.sigma i.rev) ≫
        (X'.X ◁ (D.sheetWeight i.rev).inv) ▷ (Y'.X ⊗ D.T) :=
  dressed_tau i _

/-- The weights of the label of a point with strands move to the left of the second strands. -/
theorem strandLabel_eq_second :
    strandLabel i f = (X.X ⊗ D.T) ◁ Y.leftWeight.inv ▷ D.T ≫
      dressed (Y.sigmaBar i) (strandCoupon f) (vertexAt D i) (Y'.sigma i.rev) ≫
        (X'.X ⊗ D.T) ◁ Y'.leftWeight.inv ▷ D.T := by
  rw [strandLabel_eq_first, dressed_sheetWeight, ← Category.assoc, sheetWeight_dressed,
    Category.assoc]

/-- **The legs below a label with strands absorb the contractions** of their strands and lines. -/
theorem below_strandLabel : (X.below ⊗ₘ Y.below) ≫ strandLabel i f = strandLabel i f := by
  have h : (X.X ⊗ D.T) ◁ Y.below ≫ strandLabel i f = strandLabel i f := by
    rw [strandLabel_eq_first, ← Category.assoc, whisker_exchange, Category.assoc,
      ← Category.assoc _ (dressed _ _ _ _), below_whiskerLeft_dressed]
  rw [MonoidalCategory.tensorHom_def, Category.assoc, h, strandLabel_eq_second, ← Category.assoc,
    ← whisker_exchange, Category.assoc, ← Category.assoc _ (dressed _ _ _ _),
    below_whiskerRight_dressed]

/-- **The legs above a label with strands absorb the contractions** of their strands and lines. -/
theorem strandLabel_below : strandLabel i f ≫ (X'.below ⊗ₘ Y'.below) = strandLabel i f := by
  have h : strandLabel i f ≫ (X'.X ⊗ D.T) ◁ Y'.below = strandLabel i f := by
    rw [strandLabel_eq_first, Category.assoc, Category.assoc, ← whisker_exchange,
      ← Category.assoc (dressed _ _ _ _), dressed_below_whiskerLeft]
  rw [tensorHom_def', ← Category.assoc, h, strandLabel_eq_second, Category.assoc, Category.assoc,
    whisker_exchange, ← Category.assoc (dressed _ _ _ _), dressed_below_whiskerRight]

/-- **Morphisms on the legs below a label with strands move into its coupon.** -/
theorem tensorHom_strandLabel (t : U ⟶ X) (t' : V ⟶ Y) :
    (t.1 ▷ D.T ⊗ₘ t'.1 ▷ D.T) ≫ strandLabel i f = strandLabel i ((t ⊗ₘ t') ≫ f) := by
  have h : (X.X ⊗ D.T) ◁ t'.1 ▷ D.T ≫ strandLabel i f = strandLabel i (X ◁ t' ≫ f) := by
    rw [strandLabel_eq_first, ← Category.assoc, whisker_exchange, Category.assoc,
      ← Category.assoc _ (dressed _ _ _ _), whiskerLeft_dressed, strandLabel_eq_first]
  rw [MonoidalCategory.tensorHom_def, Category.assoc, h, strandLabel_eq_second, ← Category.assoc,
    ← whisker_exchange, Category.assoc, ← Category.assoc _ (dressed _ _ _ _),
    whiskerRight_dressed, ← strandLabel_eq_second, MonoidalCategory.tensorHom_def, Category.assoc]

/-- **Morphisms on the legs above a label with strands move into its coupon.** -/
theorem strandLabel_tensorHom (t : X' ⟶ U) (t' : Y' ⟶ V) :
    strandLabel i f ≫ (t.1 ▷ D.T ⊗ₘ t'.1 ▷ D.T) = strandLabel i (f ≫ (t ⊗ₘ t')) := by
  have h : strandLabel i f ≫ (X'.X ⊗ D.T) ◁ t'.1 ▷ D.T = strandLabel i (f ≫ X' ◁ t') := by
    rw [strandLabel_eq_first, Category.assoc, Category.assoc, ← whisker_exchange,
      ← Category.assoc (dressed _ _ _ _), dressed_whiskerLeft, strandLabel_eq_first]
  rw [tensorHom_def', ← Category.assoc, h, strandLabel_eq_second, Category.assoc, Category.assoc,
    whisker_exchange, ← Category.assoc (dressed _ _ _ _), dressed_whiskerRight,
    ← strandLabel_eq_second, tensorHom_def', Category.assoc]

end FurtherTheorems.GeneralisedOrbifolds

end
