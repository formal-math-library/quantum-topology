/-
The moves of an orbifold datum on tensor products over its algebra.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.DualActions
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Split
import Canon.Lemmas.ModifiedTrace.TwistedDuality
import Canon.Lemmas.TensorCat.RibbonSpherical
import Canon.TensorCat.FRS.MoritaEquivalence

/-!
# The moves of an orbifold datum on tensor products over its algebra

For a Δ-separable Frobenius algebra `A` the contraction of two actions is the idempotent of
`M ⊗_A N`.  So maps `M ⊗ N ⟶ M' ⊗ N'` and back whose composites are the two contractions are
inverse isomorphisms of the tensor products over `A`.  The bubbles of a datum are closed lines, so
the unit of `A` turns them into traces.

* `FurtherNotions.OrbifoldMoves.exists_isTensorOver`: `M ⊗_A N` as the image of the contraction.
* `FurtherNotions.OrbifoldMoves.exists_iso`: that isomorphism.
* `FurtherNotions.OrbifoldMoves.comp_actLeft`, `comp_actRight`: it is linear if the maps are.
* `FurtherNotions.OrbifoldMoves.ribbonTrace_fst_snd`, `ribbonTrace_left`: the bubbles as traces.
-/

universe w v u

namespace FurtherNotions.OrbifoldMoves

open CategoryTheory MonoidalCategory MonObj ComonObj DefectTQFT Limits

section TensorOver

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A M N X M' N' X' : C} [FrobeniusObj A]
  {P : BimoduleStructure A A M} {Q : BimoduleStructure A A N} {R : BimoduleStructure A A X}
  {p : M ⊗ N ⟶ X} {P' : BimoduleStructure A A M'} {Q' : BimoduleStructure A A N'}
  {R' : BimoduleStructure A A X'} {p' : M' ⊗ N' ⟶ X'}

/-- Where idempotents split, the image of the contraction is the tensor product over `A`. -/
theorem exists_isTensorOver [IsIdempotentComplete C] (hA : Δ[A] ≫ μ[A] = 𝟙 A)
    (P : BimoduleStructure A A M) (Q : BimoduleStructure A A N) :
    ∃ (X : C) (R : BimoduleStructure A A X) (p : M ⊗ N ⟶ X) (s : X ⟶ M ⊗ N),
      P.IsTensorOver Q R p ∧ s ≫ p = 𝟙 X ∧ p ≫ s = contraction P.actRight Q.actLeft := by
  refine ⟨_, tensorOverBimodule P Q hA, tensorOverProj P Q hA, tensorOverIncl P Q hA, ⟨?_, ?_, ?_,
    ?_⟩, tensorOverIncl_proj P Q hA, tensorOverProj_incl P Q hA⟩
  · rw [Category.assoc]
    exact tensorOverProj_isBalanced P Q hA
  · exact ⟨Cofork.IsColimit.mk _ (fun s ↦ tensorOverIncl P Q hA ≫ s.π)
      (fun s ↦ tensorOverProj_incl_comp P Q hA (s.condition.trans (Category.assoc _ _ _)))
      fun s m hm ↦ by rw [← hm]; exact (tensorOverIncl_proj_assoc P Q hA m).symm⟩
  · exact (tensorOverProj_left P Q hA).trans (Category.assoc _ _ _)
  · exact (tensorOverProj_right P Q hA).trans (Category.assoc _ _ _)

/-- The contraction splits the map to the tensor product over `A`. -/
theorem exists_section (hp : P.IsTensorOver Q R p) (hA : Δ[A] ≫ μ[A] = 𝟙 A) :
    ∃ s : X ⟶ M ⊗ N, p ≫ s = contraction P.actRight Q.actLeft ∧ s ≫ p = 𝟙 X := by
  obtain ⟨hc⟩ := hp.isCoequalizer
  have hb := contraction_balanced P.actRight_mul Q.mul_actLeft
  refine ⟨Cofork.IsColimit.desc hc _ (hb.trans (Category.assoc _ _ _).symm),
    Cofork.IsColimit.π_desc' hc _ _, Cofork.IsColimit.hom_ext hc ?_⟩
  rw [← Category.assoc]
  refine (congrArg (· ≫ p) (Cofork.IsColimit.π_desc' hc _ _)).trans ?_
  exact (contraction_comp hA P.actRight_one P.actRight_mul
    (hp.condition.trans (Category.assoc _ _ _))).trans (Category.comp_id _).symm

/-- Maps that are inverse up to weights and contractions are inverse on the tensor products over
`A`. -/
theorem exists_iso (hp : P.IsTensorOver Q R p) (hp' : P'.IsTensorOver Q' R' p')
    (hA : Δ[A] ≫ μ[A] = 𝟙 A) {F : M ⊗ N ⟶ M' ⊗ N'} {G : M' ⊗ N' ⟶ M ⊗ N} (V : M ⊗ N ≅ M ⊗ N)
    (W : M' ⊗ N' ≅ M' ⊗ N')
    (hV : V.hom ≫ contraction P.actRight Q.actLeft = contraction P.actRight Q.actLeft ≫ V.hom)
    (h : F ≫ W.hom ≫ G = V.inv ≫ contraction P.actRight Q.actLeft)
    (h' : G ≫ V.hom ≫ F = W.inv ≫ contraction P'.actRight Q'.actLeft) :
    ∃ e : X ≅ X', p ≫ e.hom = F ≫ p' := by
  obtain ⟨s, hs, hs1⟩ := exists_section hp hA
  obtain ⟨s', hs', hs1'⟩ := exists_section hp' hA
  have k : F ≫ W.hom ≫ G ≫ V.hom = p ≫ s := by
    rw [reassoc_of% h, ← hV, Iso.inv_hom_id_assoc, hs]
  have k' : W.hom ≫ G ≫ V.hom ≫ F = p' ≫ s' := by rw [h', Iso.hom_inv_id_assoc, hs']
  refine ⟨⟨s ≫ F ≫ p', s' ≫ W.hom ≫ G ≫ V.hom ≫ p, ?_, ?_⟩, ?_⟩
  · simp only [Category.assoc]
    rw [← reassoc_of% k', reassoc_of% k, reassoc_of% k]
    simp only [hs1, Category.comp_id]
  · simp only [Category.assoc]
    rw [← reassoc_of% k, reassoc_of% k', reassoc_of% k']
    simp only [hs1', Category.comp_id]
  · change p ≫ s ≫ F ≫ p' = _
    rw [← reassoc_of% k, reassoc_of% k', hs1', Category.comp_id]

/-- A map of left modules is one on the tensor products over `A`. -/
theorem comp_actLeft (hp : P.IsTensorOver Q R p) (hp' : P'.IsTensorOver Q' R' p')
    (hA : Δ[A] ≫ μ[A] = 𝟙 A) {F : M ⊗ N ⟶ M' ⊗ N'}
    (hF : actFirstLeft P.actLeft N ≫ F = A ◁ F ≫ actFirstLeft P'.actLeft N') {e : X ⟶ X'}
    (he : p ≫ e = F ≫ p') : A ◁ e ≫ R'.actLeft = R.actLeft ≫ e := by
  obtain ⟨s, -, hs⟩ := exists_section hp hA
  have : Epi (A ◁ p) := (SplitEpi.mk (A ◁ s) (by
    rw [← MonoidalCategory.whiskerLeft_comp, hs, MonoidalCategory.whiskerLeft_id])).epi
  have hl := hp.left_compat
  have hl' := hp'.left_compat
  simp only [actFirstLeft, Category.assoc] at hF
  rw [← cancel_epi (A ◁ p), ← MonoidalCategory.whiskerLeft_comp_assoc, he,
    MonoidalCategory.whiskerLeft_comp_assoc, hl', ← reassoc_of% hF, reassoc_of% hl, he]

/-- A map of right modules is one on the tensor products over `A`. -/
theorem comp_actRight (hp : P.IsTensorOver Q R p) (hp' : P'.IsTensorOver Q' R' p')
    (hA : Δ[A] ≫ μ[A] = 𝟙 A) {F : M ⊗ N ⟶ M' ⊗ N'}
    (hF : actSecondRight Q.actRight M ≫ F = F ▷ A ≫ actSecondRight Q'.actRight M') {e : X ⟶ X'}
    (he : p ≫ e = F ≫ p') : e ▷ A ≫ R'.actRight = R.actRight ≫ e := by
  obtain ⟨s, -, hs⟩ := exists_section hp hA
  have : Epi (p ▷ A) := (SplitEpi.mk (s ▷ A) (by rw [← comp_whiskerRight, hs, id_whiskerRight])).epi
  have hr := hp.right_compat
  have hr' := hp'.right_compat
  simp only [actSecondRight, Category.assoc] at hF
  rw [← cancel_epi (p ▷ A), ← comp_whiskerRight_assoc, he, comp_whiskerRight_assoc, hr',
    ← reassoc_of% hF, reassoc_of% hr, he]

end TensorOver

section Units

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A T S : C} [MonObj A]

/-- The unit of the algebra drops out of a left action inside a closed line. -/
theorem one_comp_actLeft {l : A ⊗ T ⟶ T} (hl : η[A] ▷ T ≫ l = (λ_ T).hom) (c : 𝟙_ C ⟶ T ⊗ S)
    (e : T ⊗ S ⟶ 𝟙_ C) :
    η[A] ≫ (ρ_ A).inv ≫ A ◁ c ≫ (α_ A T S).inv ≫ l ▷ S ≫ e = c ≫ e := by
  calc
    _ = 𝟙 _ ⊗≫ (η[A] ▷ 𝟙_ C ≫ A ◁ c) ⊗≫ l ▷ S ⊗≫ e := by monoidal
    _ = 𝟙 _ ⊗≫ c ⊗≫ (η[A] ▷ T ≫ l) ▷ S ⊗≫ e := by rw [← whisker_exchange]; monoidal
    _ = _ := by rw [hl]; monoidal

/-- The unit of the algebra drops out of a right action inside a closed line. -/
theorem one_comp_actRight {r : T ⊗ A ⟶ T} (hr : T ◁ η[A] ≫ r = (ρ_ T).hom) (c : 𝟙_ C ⟶ S ⊗ T)
    (f : T ⟶ T) (e : S ⊗ T ⟶ 𝟙_ C) :
    η[A] ≫ (λ_ A).inv ≫ c ▷ A ≫ (α_ S T A).hom ≫ S ◁ (f ▷ A ≫ r) ≫ e = c ≫ S ◁ f ≫ e := by
  calc
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ η[A] ≫ c ▷ A) ⊗≫ S ◁ (f ▷ A ≫ r) ⊗≫ e := by monoidal
    _ = 𝟙 _ ⊗≫ c ⊗≫ S ◁ (T ◁ η[A] ≫ f ▷ A) ⊗≫ S ◁ r ⊗≫ e := by rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ c ⊗≫ S ◁ f ⊗≫ S ◁ (T ◁ η[A] ≫ r) ⊗≫ e := by rw [whisker_exchange]; monoidal
    _ = _ := by rw [hr]; monoidal

end Units

section Traces

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {X : C}

/-- The trace as a closed line whose leg on the left carries the map. -/
theorem ribbonTrace_eq_evaluationTwisted (f : X ⟶ X) :
    TensorCat.ribbonTrace θ f = η_ X (Xᘁ : C) ≫ f ▷ (Xᘁ : C) ≫ evaluationTwisted θ X := by
  rw [TensorCat.ribbonTrace_eq_braiding_comp_evaluation, evaluationTwisted, comp_whiskerRight]
  simp

/-- The trace as a closed line whose leg on the right carries the map. -/
theorem ribbonTrace_eq_coevaluationTwisted (hθ : TensorCat.IsRibbon θ) (f : X ⟶ X) :
    TensorCat.ribbonTrace θ f =
      TensorCat.coevaluationTwisted θ X ≫ (Xᘁ : C) ◁ f ≫ ε_ X (Xᘁ : C) := by
  refine (TensorCat.IsRibbon.leftTrace_eq_ribbonTrace hθ X (Xᘁ : C) f).symm.trans ?_
  exact congrArg (· ≫ (Xᘁ : C) ◁ f ≫ ε_ X (Xᘁ : C))
    (ModifiedTrace.coevaluation_comp_braiding_comp_twist hθ X).symm

end Traces

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C] {k : Type w} [Field k]
  [Linear k C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- The value of a closed line whose two sheets on the right are free. -/
theorem ribbonTrace_fst_snd : TensorCat.ribbonTrace θ ((D.sheetWeight 1).hom ≫
    (D.sheetWeight 1).hom ≫ (D.sheetWeight 0).hom ≫ (D.sheetWeight 0).hom) =
      ((D.phi ^ (-2 : ℤ) : kˣ) : k) • (η[D.A] ≫ D.psi.hom ≫ D.psi.hom ≫ ε[D.A]) := by
  have h := congrArg (η[D.A] ≫ ·) D.bubble_fst_snd
  simp only [Linear.comp_smul] at h
  rw [ribbonTrace_eq_evaluationTwisted, ← h]
  exact (Category.assoc _ _ _).symm.trans (one_comp_actLeft D.bimodule.one_actLeft _ _).symm

/-- The value of a closed line whose free sheets are that on the left and one on the right. -/
theorem ribbonTrace_left (i : Fin 2) : TensorCat.ribbonTrace θ ((D.sheetWeight i).hom ≫
    (D.sheetWeight i).hom ≫ D.leftWeight.hom ≫ D.leftWeight.hom) =
      ((D.phi ^ (-2 : ℤ) : kˣ) : k) • (η[D.A] ≫ D.psi.hom ≫ D.psi.hom ≫ ε[D.A]) := by
  rw [ribbonTrace_eq_coevaluationTwisted D.isRibbon]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · have h := congrArg (η[D.A] ≫ ·) D.bubble_zero_fst
    simp only [Linear.comp_smul] at h
    rw [← h]
    exact (one_comp_actRight (D.actAt_one 1) _ _ _).symm
  · have h := congrArg (η[D.A] ≫ ·) D.bubble_zero_snd
    simp only [Linear.comp_smul] at h
    rw [← h]
    exact (one_comp_actRight (D.actAt_one 0) _ _ _).symm

end FurtherNotions.OrbifoldMoves
