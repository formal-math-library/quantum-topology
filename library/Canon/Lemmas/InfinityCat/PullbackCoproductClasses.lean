import Canon.Lemmas.InfinityCat.LeftFibrationWeakPushout
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# Coproducts from fibre products of corepresented left fibrations

A strongly initial vertex of a fibre product of two left fibrations with strongly initial
vertices gives, in the homotopy category of the base, a coproduct of the images of those
vertices.

## Main results

* `InfinityCat.existsUnique_of_isStronglyInitial_pullback`: the universal property.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet

noncomputable section

namespace InfinityCat

variable {B X₁ X₂ : SSet.{u}} {r₁ : X₁ ⟶ B} {r₂ : X₂ ⟶ B}

/-- A vertex of a fibre product lies over one vertex of the base. -/
theorem snd_app_pullback (w : (pullback r₁ r₂ : SSet.{u}) _⦋0⦌) :
    r₂.app _ ((pullback.snd r₁ r₂).app _ w) = r₁.app _ ((pullback.fst r₁ r₂).app _ w) :=
  (congrArg (fun φ : pullback r₁ r₂ ⟶ B => φ.app _ w) pullback.condition).symm

/-- Simplices of a fibre product with the same projections are equal. -/
theorem pullback_app_ext {n : ℕ} {w w' : (pullback r₁ r₂ : SSet.{u}) _⦋n⦌}
    (h₁ : (pullback.fst r₁ r₂).app _ w = (pullback.fst r₁ r₂).app _ w')
    (h₂ : (pullback.snd r₁ r₂).app _ w = (pullback.snd r₁ r₂).app _ w') : w = w' :=
  SSet.yonedaEquiv.symm.injective (pullback.hom_ext
    (((SSet.yonedaEquiv_symm_comp _ _).trans (congrArg _ h₁)).trans
      (SSet.yonedaEquiv_symm_comp _ _).symm)
    (((SSet.yonedaEquiv_symm_comp _ _).trans (congrArg _ h₂)).trans
      (SSet.yonedaEquiv_symm_comp _ _).symm))

/-- Simplices of two maps over one simplex pair to one of the fibre product. -/
theorem exists_pullback_app {n : ℕ} (x₁ : X₁ _⦋n⦌) (x₂ : X₂ _⦋n⦌)
    (h : r₁.app _ x₁ = r₂.app _ x₂) :
    ∃ w : (pullback r₁ r₂ : SSet.{u}) _⦋n⦌,
      (pullback.fst r₁ r₂).app _ w = x₁ ∧ (pullback.snd r₁ r₂).app _ w = x₂ := by
  refine ⟨SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm x₁) (SSet.yonedaEquiv.symm x₂)
    ((SSet.yonedaEquiv_symm_comp _ _).trans ((congrArg _ h).trans
      (SSet.yonedaEquiv_symm_comp _ _).symm))), ?_, ?_⟩
  · rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  · rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]

/-- Equal composites give equal composites with the equalities of objects moved. -/
theorem comp_eqToHom_of_comp_eq {D : Type*} [Category D] {a b c c' : D} {R : a ⟶ b} {M : b ⟶ c}
    {M' : b ⟶ c'} {h : c' = c} (e : R ≫ M = R ≫ M' ≫ eqToHom h) (H : c = c') :
    R ≫ M ≫ eqToHom H = R ≫ M' := by
  subst H
  simpa using e

/-- Equal composites give equal composites of the arrows with conjugate factors. -/
theorem comp_eqToHom_of_conj_eq {D : Type*} [Category D] {a b b' c c' d d' : D} {R : a ⟶ b}
    {e : b = b'} {M : b' ⟶ c} {M' : b' ⟶ c'} {N : b ⟶ d} {N' : b ⟶ d'} {p : d = c} {p' : d' = c'}
    {h : c' = c} (hN : N ≫ eqToHom p = eqToHom e ≫ M) (hN' : N' ≫ eqToHom p' = eqToHom e ≫ M')
    (he : (R ≫ eqToHom e) ≫ M = (R ≫ eqToHom e) ≫ M' ≫ eqToHom h) (H : d = d') :
    R ≫ N ≫ eqToHom H = R ≫ N' := by
  subst e p p' h
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hN hN' he ⊢
  subst hN hN'
  exact he

/-- **The coproduct of two corepresenting vertices.** -/
theorem existsUnique_of_isStronglyInitial_pullback [Quasicategory B] [Quasicategory X₁]
    [Quasicategory X₂] (hr₁ : leftFibrations r₁) (hr₂ : leftFibrations r₂) {ι₁ : X₁ _⦋0⦌}
    {ι₂ : X₂ _⦋0⦌} (h₁ : IsStronglyInitial ι₁) (h₂ : IsStronglyInitial ι₂)
    {w : (pullback r₁ r₂ : SSet.{u}) _⦋0⦌} (hw : IsStronglyInitial w)
    (k₁ : hoObj ι₁ ⟶ hoObj ((pullback.fst r₁ r₂).app _ w))
    (k₂ : hoObj ι₂ ⟶ hoObj ((pullback.snd r₁ r₂).app _ w)) (z : B _⦋0⦌)
    (p₁ : hoObj (r₁.app _ ι₁) ⟶ hoObj z) (p₂ : hoObj (r₂.app _ ι₂) ⟶ hoObj z) :
    ∃! t : hoObj (r₁.app _ ((pullback.fst r₁ r₂).app _ w)) ⟶ hoObj z,
      imageClass r₁ k₁ ≫ t = p₁ ∧
        (imageClass r₂ k₂ ≫ eqToHom (congrArg hoObj (snd_app_pullback w))) ≫ t = p₂ := by
  let π : pullback r₁ r₂ ⟶ B := pullback.fst r₁ r₂ ≫ r₁
  have hπ : leftFibrations π := MorphismProperty.comp_mem leftHornInclusions.{u}.rlp _ _
    (MorphismProperty.pullback_fst (P := leftHornInclusions.{u}.rlp) r₁ r₂ hr₂) hr₁
  have := hπ.innerFibration
  have : Quasicategory (pullback r₁ r₂) := quasicategory_of_innerFibration π
  obtain ⟨t, ht⟩ := exists_weakCoproduct hr₁ hr₂ pullback.condition
    (fun x₁ x₂ hx => exists_pullback_app x₁ x₂ hx) h₁ h₂ hw k₁ k₂ (snd_app_pullback w) z p₁ p₂
  refine ⟨t, ht, fun t' ht' => ?_⟩
  obtain ⟨τ, rfl, m, rfl⟩ := exists_hom_lift hπ w t
  obtain ⟨τ', hτ', m', rfl⟩ := exists_hom_lift hπ w t'
  simp only [eqToHom_refl, Category.comp_id] at ht
  have hcond : pullback.snd r₁ r₂ ≫ r₂ = π := pullback.condition.symm
  -- the two lifts have the same projections up to edges over an identity
  obtain ⟨j₁, hj₁, -⟩ := exists_edge_over hr₁ (y := (pullback.fst r₁ r₂).app _ τ)
    (y' := (pullback.fst r₁ r₂).app _ τ') hτ'.symm
    (k₁ ≫ imageClass (pullback.fst r₁ r₂) m) (k₁ ≫ imageClass (pullback.fst r₁ r₂) m') (by
      rw [imageClass_comp, imageClass_comp, Category.assoc, imageClass_imageClass,
        imageClass_imageClass]
      exact comp_eqToHom_of_comp_eq (ht.1.trans ht'.1.symm) _)
  obtain ⟨j₂, hj₂, -⟩ := exists_edge_over hr₂ (y := (pullback.snd r₁ r₂).app _ τ)
    (y' := (pullback.snd r₁ r₂).app _ τ')
    ((snd_app_pullback τ).trans (hτ'.symm.trans (snd_app_pullback τ').symm))
    (k₂ ≫ imageClass (pullback.snd r₁ r₂) m) (k₂ ≫ imageClass (pullback.snd r₁ r₂) m') (by
      rw [imageClass_comp, imageClass_comp, Category.assoc, imageClass_imageClass,
        imageClass_imageClass]
      exact comp_eqToHom_of_conj_eq (imageClass_congr hcond m) (imageClass_congr hcond m')
        (ht.2.trans ht'.2.symm) _)
  obtain ⟨e, he₁, he₂⟩ := exists_pullback_app (r₁ := r₁) (r₂ := r₂) j₁.edge j₂.edge
    (hj₁.trans ((congrArg (B.σ 0) (snd_app_pullback τ).symm).trans hj₂.symm))
  let j : Edge τ τ' := Edge.mk e
    (pullback_app_ext
      ((δ_naturality_apply _ 1 e).trans ((congrArg (X₁.δ 1) he₁).trans j₁.src_eq))
      ((δ_naturality_apply _ 1 e).trans ((congrArg (X₂.δ 1) he₂).trans j₂.src_eq)))
    (pullback_app_ext
      ((δ_naturality_apply _ 0 e).trans ((congrArg (X₁.δ 0) he₁).trans j₁.tgt_eq))
      ((δ_naturality_apply _ 0 e).trans ((congrArg (X₂.δ 0) he₂).trans j₂.tgt_eq)))
  have hj : imageClass π (edgeClass j) = eqToHom (congrArg hoObj hτ'.symm) :=
    imageClass_of_edge_over hτ'.symm j ((congrArg (r₁.app _) he₁).trans hj₁)
  exact (congrArg (· ≫ eqToHom (congrArg hoObj hτ')) ((congrArg (imageClass π)
    (hw.hom_eq m' (m ≫ edgeClass j))).trans ((imageClass_comp π m _).trans
      (congrArg (imageClass π m ≫ ·) hj)))).trans ((Category.assoc _ _ _).trans
        (congrArg (imageClass π m ≫ ·) (eqToHom_trans _ _)))

end InfinityCat

end
