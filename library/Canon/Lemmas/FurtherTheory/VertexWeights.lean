/-
Weights of discs on the lines at a point of the dual foam.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Laws

/-!
# Weights of discs at a point of the dual foam

Maps of bimodules `A ⟶ A`, such as the powers of `ψ`, act on `T` through its three regions. At a
vertex `α` or `ᾱ` every region lies at two of the four lines, and such a map may act on either.

## Main definitions

* `FurtherTheory.Orbifold.weightedLine`: the line with a map acting through each region.

## Main results

* `FurtherTheory.Orbifold.weightedLine_alpha`, `alpha_weightedLine`: moving the maps around `α`.
* `FurtherTheory.Orbifold.weightedLine_alphaBar`, `alphaBar_weightedLine`: moving them around `ᾱ`.
-/

open CategoryTheory MonoidalCategory MonObj DefectTQFT

noncomputable section

universe w v u

namespace FurtherTheory.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- The two sheets commute for every element that acts on the first of them. -/
theorem actAt_one_actRightBy_zero (f g : D.A ⟶ D.A) :
    actRightBy (D.actAt 1) f ≫ actRightBy (D.actAt 0) g =
      actRightBy (D.actAt 0) g ≫ actRightBy (D.actAt 1) f := by
  refine actRightBy_naturality ?_ f
  simp only [actRightBy]
  generalize η[D.A] ≫ g = e
  have h : D.actAt 0 ▷ D.A ≫ D.actAt 1 = (α_ D.T D.A D.A).hom ≫ D.T ◁ (β_ D.A D.A).inv ≫
      (α_ D.T D.A D.A).inv ≫ D.actAt 1 ▷ D.A ≫ D.actAt 0 := by
    rw [D.actSnd_actFst]; simp
  simp only [comp_whiskerRight, Category.assoc]
  rw [h, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
  calc
    _ = 𝟙 (D.T ⊗ D.A) ⊗≫ D.T ◁ (e ▷ D.A ≫ (β_ D.A D.A).inv) ⊗≫
        D.actAt 1 ▷ D.A ≫ D.actAt 0 := by monoidal
    _ = _ := by
      rw [BraidedCategory.braiding_inv_naturality_left, braiding_inv_tensorUnit_right]; monoidal

/-- The line dual to a triangle `a < b < c` on which `f`, `g`, `h` act through the discs dual to
`ac`, `ab` and `bc`. -/
def weightedLine (f g h : D.A ⟶ D.A) : D.T ⟶ D.T :=
  actLeftBy D.bimodule.actLeft f ≫ actRightBy D.actFst g ≫ actRightBy D.actSnd h

variable {f g h f' g' h' : D.A ⟶ D.A}

/-- The actions at one line compose region by region. -/
theorem weightedLine_comp (hf : IsCentralEnd f') (hg : IsCentralEnd g') (hh : IsCentralEnd h') :
    weightedLine D f g h ≫ weightedLine D f' g' h' =
      weightedLine D (f ≫ f') (g ≫ g') (h ≫ h') := by
  have h0 (i : Fin 2) (a b : D.A ⟶ D.A) : actRightBy (D.actAt i) a ≫
      actLeftBy D.bimodule.actLeft b =
        actLeftBy D.bimodule.actLeft b ≫ actRightBy (D.actAt i) a :=
    actRightBy_naturality (actLeftBy_actRight (D.actLeft_actAt i) _) _
  change (_ ≫ actRightBy (D.actAt 0) _ ≫ actRightBy (D.actAt 1) _) ≫
    _ ≫ actRightBy (D.actAt 0) _ ≫ actRightBy (D.actAt 1) _ =
    _ ≫ actRightBy (D.actAt 0) _ ≫ actRightBy (D.actAt 1) _
  simp only [Category.assoc]
  rw [reassoc_of% h0 1, reassoc_of% h0 0, ← Category.assoc (actLeftBy _ _) (actLeftBy _ _),
    actLeftBy_comp D.bimodule.mul_actLeft _ hf.mul_right,
    reassoc_of% actAt_one_actRightBy_zero D, actRightBy_comp (D.actAt_mul 1) _ hh.mul_left,
    ← Category.assoc (actRightBy _ g) (actRightBy _ g'),
    actRightBy_comp (D.actAt_mul 0) _ hg.mul_left]

/-- The identity of `A` is a map of bimodules. -/
theorem isCentralEnd_id : IsCentralEnd (𝟙 D.A) := ⟨by simp, by simp⟩

/-- One region alone. -/
theorem weightedLine_single (f : D.A ⟶ D.A) :
    weightedLine D f (𝟙 _) (𝟙 _) = actLeftBy D.bimodule.actLeft f ∧
      weightedLine D (𝟙 _) f (𝟙 _) = actRightBy D.actFst f ∧
      weightedLine D (𝟙 _) (𝟙 _) f = actRightBy D.actSnd f := by
  have hF : actRightBy D.actFst (𝟙 D.A) = 𝟙 D.T := actRightBy_id (D.actAt_one 0)
  have hS : actRightBy D.actSnd (𝟙 D.A) = 𝟙 D.T := actRightBy_id (D.actAt_one 1)
  refine ⟨?_, ?_, ?_⟩ <;> simp [weightedLine, hF, hS, actLeftBy_id D.bimodule.one_actLeft]

/-- An element moves across a map that absorbs a contraction. -/
theorem actAt_comp_of_contraction (i : Fin 2) {φ : D.T ⊗ D.T ⟶ D.T ⊗ D.T}
    (hφ : contraction (D.actAt i) D.bimodule.actLeft ≫ φ = φ) (f : D.A ⟶ D.A) :
    actRightBy (D.actAt i) f ▷ D.T ≫ φ = D.T ◁ actLeftBy D.bimodule.actLeft f ≫ φ := by
  rw [← hφ, ← Category.assoc, ← Category.assoc,
    (contraction_isBalanced (D.actAt_mul i) D.bimodule.mul_actLeft).actRightBy_eq]

/-- An element moves across a map after which a contraction is absorbed. -/
theorem comp_actAt_of_contraction (i : Fin 2) {φ : D.T ⊗ D.T ⟶ D.T ⊗ D.T}
    (hφ : φ ≫ contraction (D.actAt i) D.bimodule.actLeft = φ) (hf : IsCentralEnd f) :
    φ ≫ actRightBy (D.actAt i) f ▷ D.T = φ ≫ D.T ◁ actLeftBy D.bimodule.actLeft f := by
  rw [← hφ, Category.assoc, Category.assoc, contraction_actRightBy (D.actAt_mul i)
    D.bimodule.mul_actLeft hf]

variable (hf : IsCentralEnd f) (hg : IsCentralEnd g) (hh : IsCentralEnd h)
  (hf' : IsCentralEnd f') (hg' : IsCentralEnd g') (hh' : IsCentralEnd h')

include hf hg hh hg' hh' in
/-- **Below `α`** all elements may be moved up but those of the region between the lines. -/
theorem weightedLine_alpha :
    (weightedLine D f g h ⊗ₘ weightedLine D f' g' h') ≫ D.alpha =
      (𝟙 D.T ⊗ₘ weightedLine D (f' ≫ h) (𝟙 _) (𝟙 _)) ≫ D.alpha ≫
        (weightedLine D f (𝟙 _) h' ⊗ₘ weightedLine D (𝟙 _) g g') := by
  have h1 := isCentralEnd_id D
  have a1 : weightedLine D f (𝟙 _) (𝟙 _) ▷ D.T ≫ D.alpha =
      D.alpha ≫ weightedLine D f (𝟙 _) (𝟙 _) ▷ D.T := by
    have e := actLeftBy_naturality D.alpha_left.symm f
    rwa [actLeftBy_actFirstLeft, ← (weightedLine_single D f).1] at e
  have a2 : weightedLine D (𝟙 _) g (𝟙 _) ▷ D.T ≫ D.alpha =
      D.alpha ≫ D.T ◁ weightedLine D (𝟙 _) g (𝟙 _) := by
    have e := actRightBy_naturality D.alpha_right_first.symm g
    rw [actRightBy_actFirstRight, actRightBy_actSecondRight] at e
    rwa [(weightedLine_single D g).2.1]
  have a3 : D.T ◁ weightedLine D (𝟙 _) g' (𝟙 _) ≫ D.alpha =
      D.alpha ≫ D.T ◁ weightedLine D (𝟙 _) (𝟙 _) g' := by
    have e := actRightBy_naturality D.alpha_right_second.symm g'
    rw [actRightBy_actSecondRight, actRightBy_actSecondRight] at e
    rwa [(weightedLine_single D g').2.1, (weightedLine_single D g').2.2]
  have a4 : D.T ◁ weightedLine D (𝟙 _) (𝟙 _) h' ≫ D.alpha =
      D.alpha ≫ weightedLine D (𝟙 _) (𝟙 _) h' ▷ D.T := by
    have e := actRightBy_naturality D.alpha_right_third.symm h'
    rw [actRightBy_actSecondRight, actRightBy_actFirstRight] at e
    rwa [(weightedLine_single D h').2.2]
  have a5 : weightedLine D (𝟙 _) (𝟙 _) h ▷ D.T ≫ D.alpha =
      D.T ◁ weightedLine D h (𝟙 _) (𝟙 _) ≫ D.alpha := by
    rw [(weightedLine_single D h).2.2, (weightedLine_single D h).1]
    exact actAt_comp_of_contraction D 1 D.contraction_alpha h
  have e1 : weightedLine D f g h = weightedLine D (𝟙 _) (𝟙 _) h ≫
      weightedLine D f (𝟙 _) (𝟙 _) ≫ weightedLine D (𝟙 _) g (𝟙 _) := by
    rw [weightedLine_comp D h1 hg h1, weightedLine_comp D (hf.comp h1) (h1.comp hg) (h1.comp h1)]
    simp
  have e2 : weightedLine D f' g' h' = weightedLine D f' (𝟙 _) (𝟙 _) ≫
      weightedLine D (𝟙 _) g' (𝟙 _) ≫ weightedLine D (𝟙 _) (𝟙 _) h' := by
    rw [weightedLine_comp D h1 h1 hh', weightedLine_comp D (h1.comp h1) (hg'.comp h1)
      (h1.comp hh')]
    simp
  have e3 : weightedLine D f (𝟙 _) (𝟙 _) ▷ D.T ≫ D.T ◁ weightedLine D (𝟙 _) g (𝟙 _) ≫
      D.T ◁ weightedLine D (𝟙 _) (𝟙 _) g' ≫ weightedLine D (𝟙 _) (𝟙 _) h' ▷ D.T =
        weightedLine D f (𝟙 _) h' ⊗ₘ weightedLine D (𝟙 _) g g' := by
    rw [whisker_exchange, whisker_exchange_assoc, ← comp_whiskerRight_assoc,
      ← MonoidalCategory.whiskerLeft_comp, weightedLine_comp D h1 h1 hh',
      weightedLine_comp D h1 h1 hg', MonoidalCategory.tensorHom_def]
    simp
  have e5 : weightedLine D (f' ≫ h) (𝟙 _) (𝟙 _) =
      weightedLine D f' (𝟙 _) (𝟙 _) ≫ weightedLine D h (𝟙 _) (𝟙 _) := by
    rw [weightedLine_comp D hh h1 h1]
    simp
  rw [e1, e2, e5, ← e3]
  simp only [MonoidalCategory.tensorHom_def, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, id_whiskerRight, Category.id_comp]
  rw [a4, reassoc_of% a3, ← whisker_exchange_assoc, reassoc_of% a2, ← whisker_exchange_assoc,
    reassoc_of% a1, ← whisker_exchange_assoc, reassoc_of% a5]

include hf hg hh hf' hg' hh' in
/-- Above `α` an element of the region between the lines may act on the second one. -/
theorem alpha_weightedLine :
    D.alpha ≫ (weightedLine D f g h ⊗ₘ weightedLine D f' g' h') =
      D.alpha ≫ (weightedLine D f (𝟙 _) h ⊗ₘ weightedLine D (g ≫ f') g' h') := by
  have a6 : D.alpha ≫ weightedLine D (𝟙 _) g (𝟙 _) ▷ D.T =
      D.alpha ≫ D.T ◁ weightedLine D g (𝟙 _) (𝟙 _) := by
    rw [(weightedLine_single D g).1, (weightedLine_single D g).2.1]
    exact comp_actAt_of_contraction D 0 D.alpha_contraction hg
  have e1 : weightedLine D f g h =
      weightedLine D (𝟙 _) g (𝟙 _) ≫ weightedLine D f (𝟙 _) h := by
    rw [weightedLine_comp D hf (isCentralEnd_id D) hh]
    simp
  have e2 : weightedLine D (g ≫ f') g' h' =
      weightedLine D g (𝟙 _) (𝟙 _) ≫ weightedLine D f' g' h' := by
    rw [weightedLine_comp D hf' hg' hh']
    simp
  rw [e1, e2]
  simp only [MonoidalCategory.tensorHom_def', comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]
  rw [← reassoc_of% a6, whisker_exchange_assoc]

include hf hg hh hg' hh' in
/-- **Below `ᾱ`** all elements may be moved up but those of the region between the lines. -/
theorem weightedLine_alphaBar :
    (weightedLine D f g h ⊗ₘ weightedLine D f' g' h') ≫ D.alphaBar =
      (𝟙 D.T ⊗ₘ weightedLine D (f' ≫ g) (𝟙 _) (𝟙 _)) ≫ D.alphaBar ≫
        (weightedLine D f g' (𝟙 _) ⊗ₘ weightedLine D (𝟙 _) h' h) := by
  have h1 := isCentralEnd_id D
  have a1 : weightedLine D f (𝟙 _) (𝟙 _) ▷ D.T ≫ D.alphaBar =
      D.alphaBar ≫ weightedLine D f (𝟙 _) (𝟙 _) ▷ D.T := by
    have e := actLeftBy_naturality D.alphaBar_left.symm f
    rwa [actLeftBy_actFirstLeft, ← (weightedLine_single D f).1] at e
  have a2 : D.T ◁ weightedLine D (𝟙 _) g' (𝟙 _) ≫ D.alphaBar =
      D.alphaBar ≫ weightedLine D (𝟙 _) g' (𝟙 _) ▷ D.T := by
    have e := actRightBy_naturality D.alphaBar_right_first.symm g'
    rw [actRightBy_actFirstRight, actRightBy_actSecondRight] at e
    rwa [(weightedLine_single D g').2.1]
  have a3 : D.T ◁ weightedLine D (𝟙 _) (𝟙 _) h' ≫ D.alphaBar =
      D.alphaBar ≫ D.T ◁ weightedLine D (𝟙 _) h' (𝟙 _) := by
    have e := actRightBy_naturality D.alphaBar_right_second.symm h'
    rw [actRightBy_actSecondRight, actRightBy_actSecondRight] at e
    rwa [(weightedLine_single D h').2.1, (weightedLine_single D h').2.2]
  have a4 : weightedLine D (𝟙 _) (𝟙 _) h ▷ D.T ≫ D.alphaBar =
      D.alphaBar ≫ D.T ◁ weightedLine D (𝟙 _) (𝟙 _) h := by
    have e := actRightBy_naturality D.alphaBar_right_third.symm h
    rw [actRightBy_actSecondRight, actRightBy_actFirstRight] at e
    rwa [(weightedLine_single D h).2.2]
  have a5 : weightedLine D (𝟙 _) g (𝟙 _) ▷ D.T ≫ D.alphaBar =
      D.T ◁ weightedLine D g (𝟙 _) (𝟙 _) ≫ D.alphaBar := by
    rw [(weightedLine_single D g).2.1, (weightedLine_single D g).1]
    exact actAt_comp_of_contraction D 0 D.contraction_alphaBar g
  have e1 : weightedLine D f g h = weightedLine D (𝟙 _) g (𝟙 _) ≫
      weightedLine D f (𝟙 _) (𝟙 _) ≫ weightedLine D (𝟙 _) (𝟙 _) h := by
    rw [weightedLine_comp D h1 h1 hh, weightedLine_comp D (hf.comp h1) (h1.comp h1) (h1.comp hh)]
    simp
  have e2 : weightedLine D f' g' h' = weightedLine D f' (𝟙 _) (𝟙 _) ≫
      weightedLine D (𝟙 _) g' (𝟙 _) ≫ weightedLine D (𝟙 _) (𝟙 _) h' := by
    rw [weightedLine_comp D h1 h1 hh', weightedLine_comp D (h1.comp h1) (hg'.comp h1)
      (h1.comp hh')]
    simp
  have e3 : weightedLine D f (𝟙 _) (𝟙 _) ▷ D.T ≫ D.T ◁ weightedLine D (𝟙 _) (𝟙 _) h ≫
      weightedLine D (𝟙 _) g' (𝟙 _) ▷ D.T ≫ D.T ◁ weightedLine D (𝟙 _) h' (𝟙 _) =
        weightedLine D f g' (𝟙 _) ⊗ₘ weightedLine D (𝟙 _) h' h := by
    rw [whisker_exchange_assoc, ← comp_whiskerRight_assoc, ← MonoidalCategory.whiskerLeft_comp,
      weightedLine_comp D h1 hg' h1, weightedLine_comp D h1 hh' h1, MonoidalCategory.tensorHom_def]
    simp
  have e5 : weightedLine D (f' ≫ g) (𝟙 _) (𝟙 _) =
      weightedLine D f' (𝟙 _) (𝟙 _) ≫ weightedLine D g (𝟙 _) (𝟙 _) := by
    rw [weightedLine_comp D hg h1 h1]
    simp
  rw [e1, e2, e5, ← e3]
  simp only [MonoidalCategory.tensorHom_def, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, id_whiskerRight, Category.id_comp]
  rw [a3, reassoc_of% a2, ← whisker_exchange_assoc, reassoc_of% a4, ← whisker_exchange_assoc,
    reassoc_of% a1, ← whisker_exchange_assoc, reassoc_of% a5]

include hf hg hh hf' hg' hh' in
/-- Above `ᾱ` an element of the region between the lines may act on the second one. -/
theorem alphaBar_weightedLine :
    D.alphaBar ≫ (weightedLine D f g h ⊗ₘ weightedLine D f' g' h') =
      D.alphaBar ≫ (weightedLine D f g (𝟙 _) ⊗ₘ weightedLine D (h ≫ f') g' h') := by
  have a6 : D.alphaBar ≫ weightedLine D (𝟙 _) (𝟙 _) h ▷ D.T =
      D.alphaBar ≫ D.T ◁ weightedLine D h (𝟙 _) (𝟙 _) := by
    rw [(weightedLine_single D h).1, (weightedLine_single D h).2.2]
    exact comp_actAt_of_contraction D 1 D.alphaBar_contraction hh
  have e1 : weightedLine D f g h =
      weightedLine D (𝟙 _) (𝟙 _) h ≫ weightedLine D f g (𝟙 _) := by
    rw [weightedLine_comp D hf hg (isCentralEnd_id D)]
    simp
  have e2 : weightedLine D (h ≫ f') g' h' =
      weightedLine D h (𝟙 _) (𝟙 _) ≫ weightedLine D f' g' h' := by
    rw [weightedLine_comp D hf' hg' hh']
    simp
  rw [e1, e2]
  simp only [MonoidalCategory.tensorHom_def', comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]
  rw [← reassoc_of% a6, whisker_exchange_assoc]

end FurtherTheory.Orbifold
