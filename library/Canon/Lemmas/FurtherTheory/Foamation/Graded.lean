/-
The 2-functor of the foams of diagrams is a foamation.
-/
import Canon.Lemmas.FurtherTheory.Foamation.StrictShift
import Canon.Lemmas.FoamCategories.Foamation.FunctorImages

/-!
# The 2-functor of the foams of diagrams is a foamation

The shift of a formal sum translates its summands, and the image of a sum keeps shifts, so the
image of a translate is the translate of the image. All the isomorphisms of the shifts are
identifications of equal sums, so these equalities are coherent and compatible with composition.

* `FurtherTheory.Foamation.isGradedTwoFunctor_toPseudofunctor`: the 2-functor of the foams of
  diagrams is a graded 2-functor.
* `FoamCat.RespectsRelations.isFoamation`: it is a foamation.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody FoamCat

noncomputable section

namespace FurtherTheory.Foamation

attribute [local instance] Shifted.formalSumsHomShift

/-! ### The images of translates -/

attribute [local instance] glPresentedGrading

variable {k : Type u} [CommRing k] {n m : ℕ} {a b c : CategorifiedGl k m}

/-- An identification of two sums with the same indices is represented by ones. -/
theorem foamRep_eqToHom {x y : NFoam k n} {ι : Type} [Fintype ι] {X Y : ι → Shifted.Hom x.as y.as}
    (h : X = Y) (H : (Mat_.mk ι X : x ⟶ y) = Mat_.mk ι Y) :
    FoamRep (eqToHom H) (oneMat (A := FoamCell k) id) := by
  subst h
  exact foamRep_id _

/-- The image of a translate is the translate of the image. -/
theorem sumFoam_shift (t : ℤ) (M : a ⟶ b) : sumFoam n (M⟦t⟧) = (sumFoam n M)⟦t⟧ := rfl

/-- Translating a matrix keeps its representatives. -/
theorem foamRep_shift {x y : NFoam k n} {M N : x ⟶ y} {A : M ⟶ N}
    {ρ : M.ι → N.ι → FoamCell k} (t : ℤ) (h : FoamRep A ρ) :
    FoamRep (M := M⟦t⟧) (N := N⟦t⟧) ((shiftFunctor (x ⟶ y) t).map A) ρ :=
  fun i j => ⟨(h i j).1, (shift_map_val A t i j).trans (h i j).2⟩

variable (hR : RespectsRelations k n m)
include hR

/-- Translating a matrix translates its image. -/
theorem sumMap₂_shift (t : ℤ) {M N : a ⟶ b} (φ : M ⟶ N) :
    hR.sumMap₂ ((shiftFunctor (a ⟶ b) t).map φ) = (hR.sumMap₂ φ)⟦t⟧' := by
  obtain ⟨ρ, hρ⟩ := exists_rep φ
  have h₁ := hR.foamRep_sumMap₂ (φ := (shiftFunctor (a ⟶ b) t).map φ) (M := M⟦t⟧) (N := N⟦t⟧)
    (ρ := ρ) fun i j =>
    ⟨(hρ i j).1, (shift_map_val φ t i j).trans (hρ i j).2⟩
  exact h₁.ext' (foamRep_shift t (hR.foamRep_sumMap₂ hρ)) fun _ _ => rfl

/-- The commutations are compatible with composition when the left factor is shifted. -/
theorem sumFoamComp_shift_left {a b d : CategorifiedGl k m} (F : a ⟶ b) (G : b ⟶ d) (t : ℤ) :
    hR.toPseudofunctor.map₂ (eqToHom (shift_comp F G t)) ≫
        𝟙 (sumFoam n ((F ≫ G)⟦t⟧)) ≫ ((sumFoamComp (n := n) F G).hom)⟦t⟧' =
      (sumFoamComp (n := n) (F⟦t⟧) G).hom ≫ 𝟙 (sumFoam n (F⟦t⟧)) ▷ sumFoam n G ≫
        eqToHom (shift_comp (sumFoam n F) (sumFoam n G) t) := by
  classical
  have h₀ : FoamRep (hR.toPseudofunctor.map₂ (eqToHom (shift_comp F G t)))
      (oneMat (A := FoamCell k) id) := by
    have e : hR.toPseudofunctor.map₂ (eqToHom (shift_comp F G t)) =
        eqToHom (congrArg (sumFoam n) (shift_comp F G t)) :=
      eqToHom_map (hR.toPseudofunctor.mapFunctor a d) _
    rw [e]
    exact foamRep_eqToHom (X := (sumFoam n (F⟦t⟧ ≫ G)).X)
      (Y := (sumFoam n ((F ≫ G)⟦t⟧)).X)
      (funext fun p => Prod.ext rfl (add_right_comm (F.X p.1.1).2 t (G.X p.1.2).2)) _
  have h₁ : FoamRep ((shiftFunctor _ t).map (sumFoamComp (n := n) F G).hom)
      (oneMat (A := FoamCell k) (compIndex F G)) :=
    foamRep_shift t (foamRep_sumFoamComp_hom F G)
  have h₂ : FoamRep (eqToHom (shift_comp (sumFoam n F) (sumFoam n G) t))
      (oneMat (A := FoamCell k) id) :=
    foamRep_eqToHom (X := ((sumFoam n F)⟦t⟧ ≫ sumFoam n G).X)
      (Y := (sumFoam n F ≫ sumFoam n G)⟦t⟧.X) (funext fun p =>
        Prod.ext rfl (add_right_comm ((sumFoam n F).X p.1).2 t ((sumFoam n G).X p.2).2)) _
  have hl := h₀.comp ((foamRep_id (sumFoam n ((F ≫ G)⟦t⟧))).comp h₁)
  have hr := (foamRep_sumFoamComp_hom (n := n) (F⟦t⟧) G).comp
    (((foamRep_id (sumFoam n (F⟦t⟧))).matCompMap (allLead_sumFoam _)
      (foamRep_id (sumFoam n G))).comp h₂)
  refine hl.ext' hr fun p q => ?_
  simp only [sum_oneMat_mul, map_oneMat, oneMat_mul_oneMat]
  refine Eq.trans (sum_oneMat_mul (A := FoamCell k) _ _ _) ?_
  refine Eq.trans (sum_oneMat_mul (A := FoamCell k) _ _ _) ?_
  refine Eq.trans ?_ (sum_oneMat_mul (A := FoamCell k) _ _ _).symm
  exact oneMat_congr ⟨fun h => h, fun h => h⟩

/-- The commutations are compatible with composition when the right factor is shifted. -/
theorem sumFoamComp_shift_right {a b d : CategorifiedGl k m} (F : a ⟶ b) (G : b ⟶ d) (t : ℤ) :
    hR.toPseudofunctor.map₂ (eqToHom (comp_shift F G t)) ≫
        𝟙 (sumFoam n ((F ≫ G)⟦t⟧)) ≫ ((sumFoamComp (n := n) F G).hom)⟦t⟧' =
      (sumFoamComp (n := n) F (G⟦t⟧)).hom ≫ sumFoam n F ◁ 𝟙 (sumFoam n (G⟦t⟧)) ≫
        eqToHom (comp_shift (sumFoam n F) (sumFoam n G) t) := by
  classical
  have h₀ : FoamRep (hR.toPseudofunctor.map₂ (eqToHom (comp_shift F G t)))
      (oneMat (A := FoamCell k) id) := by
    have e : hR.toPseudofunctor.map₂ (eqToHom (comp_shift F G t)) =
        eqToHom (congrArg (sumFoam n) (comp_shift F G t)) :=
      eqToHom_map (hR.toPseudofunctor.mapFunctor a d) _
    rw [e]
    exact foamRep_eqToHom (X := (sumFoam n (F ≫ G⟦t⟧)).X)
      (Y := (sumFoam n ((F ≫ G)⟦t⟧)).X)
      (funext fun p => Prod.ext rfl (add_assoc (F.X p.1.1).2 (G.X p.1.2).2 t).symm) _
  have h₁ : FoamRep ((shiftFunctor _ t).map (sumFoamComp (n := n) F G).hom)
      (oneMat (A := FoamCell k) (compIndex F G)) :=
    foamRep_shift t (foamRep_sumFoamComp_hom F G)
  have h₂ : FoamRep (eqToHom (comp_shift (sumFoam n F) (sumFoam n G) t))
      (oneMat (A := FoamCell k) id) :=
    foamRep_eqToHom (X := (sumFoam n F ≫ (sumFoam n G)⟦t⟧).X)
      (Y := (sumFoam n F ≫ sumFoam n G)⟦t⟧.X) (funext fun p =>
        Prod.ext rfl (add_assoc ((sumFoam n F).X p.1).2 ((sumFoam n G).X p.2).2 t).symm) _
  have hl := h₀.comp ((foamRep_id (sumFoam n ((F ≫ G)⟦t⟧))).comp h₁)
  have hr := (foamRep_sumFoamComp_hom (n := n) F (G⟦t⟧)).comp
    (((foamRep_id (sumFoam n F)).matCompMap (allLead_sumFoam _)
      (foamRep_id (sumFoam n (G⟦t⟧)))).comp h₂)
  refine hl.ext' hr fun p q => ?_
  simp only [sum_oneMat_mul, map_oneMat, oneMat_mul_oneMat]
  refine Eq.trans (sum_oneMat_mul (A := FoamCell k) _ _ _) ?_
  refine Eq.trans (sum_oneMat_mul (A := FoamCell k) _ _ _) ?_
  refine Eq.trans ?_ (sum_oneMat_mul (A := FoamCell k) _ _ _).symm
  exact oneMat_congr ⟨fun h => h, fun h => h⟩

/-- The 2-functor of the foams of diagrams is a graded 2-functor. -/
theorem isGradedTwoFunctor_toPseudofunctor : IsGradedTwoFunctor hR.toPseudofunctor where
  map₂_linear r η θ ψ e p q := hR.map₂_linear r η θ ψ e p q
  additive := hR.additive
  commShift := by
    refine ⟨fun a b => commShiftOfEq _ (isStrictShift_formalSums a b)
      (isStrictShift_formalSums _ _) (fun t M => sumFoam_shift t M) (fun t {M N} φ => ?_), ?_, ?_⟩
    · show hR.sumMap₂ ((shiftFunctor (a ⟶ b) t).map φ) ≫ 𝟙 _ = 𝟙 _ ≫ (hR.sumMap₂ φ)⟦t⟧'
      rw [Category.comp_id, Category.id_comp, sumMap₂_shift]
    · exact fun a b d F G t => sumFoamComp_shift_left hR F G t
    · exact fun a b d F G t => sumFoamComp_shift_right hR F G t

/-- **The 2-functor of the foams of diagrams is a foamation.** -/
theorem _root_.FoamCat.RespectsRelations.isFoamation : IsFoamation n hR.toPseudofunctor where
  isGradedTwoFunctor := isGradedTwoFunctor_toPseudofunctor hR
  obj_weight _ := rfl
  images := ⟨fun w lam mu hw t => ladderIso n w lam mu hw t, hR.respectsUnit,
    hR.respectsComposition, fun g mu hd hc s t =>
      (conj_generator_iff (fun r η θ ψ e p q => hR.map₂_linear r η θ ψ e p q) g _ _).2
        (hR.map₂_generator g mu hd hc s t)⟩

end FurtherTheory.Foamation
