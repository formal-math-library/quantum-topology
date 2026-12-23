/-
The charged objects are all the simple objects over the datum of the group of order two.
-/
import Canon.Lemmas.FurtherTheory.Orbifold.Modular
import Canon.Lemmas.FurtherTheory.Orbifold.ToricTwist
import Canon.Lemmas.FurtherTheory.Orbifold.TraceFormula
import Canon.Lemmas.TensorCat.GaussSumPositive
import Canon.Lemmas.FieldTheoryResults.Spherical.Dualizable.SemisimpleObjects

/-!
# The simple objects of the toric code

The dimension of the category `C_A` of the datum of `ℤ/2` is `4`, and each of the four charged
objects has dimension `1`, so there is no other simple object.

## Main results

* `FurtherTheory.isSimple_twoDatum`: the datum is simple.
* `FurtherTheory.ribbonScalarDim_chargedObject`: the dimension of a charged object.
* `FurtherTheory.simple_iff_exists_iso_chargedObject`: the simple objects are the charged objects.
-/

noncomputable section

namespace FurtherTheory

open CategoryTheory MonoidalCategory MonObj ComonObj DefectTQFT DefectTQFT.RelationModel
  DefectTQFT.SpecialOrbifoldDatum DefectTQFT.SpecialOrbifoldDatum.CrossingObject SLnSkein TensorCat

attribute [local instance] RelationModel.braided RelationModel.rightRigid

/-- The object without flux and charge is the unit object. -/
theorem nonempty_chargedObject_iso_unitObject :
    Nonempty (chargedObject 0 0 ≅ twoDatum.unitObject) :=
  ⟨isoMk (chargedUnit 0 0) (𝟙 twoAlg) (Category.id_comp _) (Category.id_comp _)⟩

/-- The datum of `ℤ/2` is simple. -/
theorem isSimple_twoDatum : twoDatum.IsSimple := by
  obtain ⟨e⟩ := nonempty_chargedObject_iso_unitObject
  rw [Orbifold.isSimple_iff_finrank_unitObject, ← (Linear.homCongr ℂ e e).finrank_eq,
    finrank_hom_chargedObject, if_pos ⟨rfl, rfl⟩]

/-- Charged objects are isomorphic when they have the same flux and charge. -/
theorem nonempty_iso_chargedObject_iff {c s c' s' : Fin 2} :
    Nonempty (chargedObject c s ≅ chargedObject c' s') ↔ c = c' ∧ s = s' := by
  refine ⟨fun ⟨e⟩ => ?_, fun ⟨h, h'⟩ => h ▸ h' ▸ ⟨Iso.refl _⟩⟩
  have h := finrank_hom_chargedObject c s c' s'
  rw [(Linear.homCongr ℂ (Iso.refl _) e.symm).finrank_eq, finrank_hom_chargedObject,
    if_pos ⟨rfl, rfl⟩] at h
  by_contra hn
  rw [if_neg hn] at h
  exact one_ne_zero h

/-- The charged objects are simple. -/
theorem simple_chargedObject (c s : Fin 2) : Simple (chargedObject c s) := by
  have h := CrossingObject.isFiniteAbelian twoDatum
  have := h.toIsLocallyFinite
  have := CrossingObject.isSemisimple twoDatum
  have := IsLocallyFinite.hasFiniteBiproducts ℂ twoDatum.CrossingObject
  exact FieldTheoryResults.Spherical.simple_of_finrank_end_eq_one (k := ℂ)
    ((finrank_hom_chargedObject _ _ _ _).trans (if_pos ⟨rfl, rfl⟩))

section Canonical

variable [MonoidalCategory twoDatum.CrossingObject] [BraidedCategory twoDatum.CrossingObject]
  [RightRigidCategory twoDatum.CrossingObject]
  {θ' : 𝟭 twoDatum.CrossingObject ≅ 𝟭 twoDatum.CrossingObject}
  {L : (forget twoDatum).LaxMonoidal}

/-- The charged objects have dimension `1`. -/
theorem ribbonScalarDim_chargedObject (hL : twoDatum.IsCanonicalStructure θ' L) (c s : Fin 2) :
    ribbonScalarDim ℂ θ' (chargedObject c s) = 1 := by
  let B := (chargedObject c s).bimodule
  have h := Orbifold.endScalar_ribbonTrace_eq_div hL isSimple_twoDatum (𝟙 (chargedObject c s))
  have hl : actLeftBy B.actLeft (𝟙 twoAlg) = 𝟙 _ := actLeftBy_id B.one_actLeft
  have hr : actRightBy B.actRight (𝟙 twoAlg) = 𝟙 _ := actRightBy_id B.actRight_one
  have hω : (𝟙 (chargedObject c s) : chargedObject c s ⟶ _).1 ≫
      (actLeftBy B.actLeft twoDatum.psi.hom ≫ actRightBy B.actRight twoDatum.psi.hom) ≫
        actLeftBy B.actLeft twoDatum.psi.hom ≫ actRightBy B.actRight twoDatum.psi.hom =
      𝟙 twoAlg := by
    change 𝟙 _ ≫ (actLeftBy B.actLeft (𝟙 twoAlg) ≫ actRightBy B.actRight (𝟙 twoAlg)) ≫
      actLeftBy B.actLeft (𝟙 twoAlg) ≫ actRightBy B.actRight (𝟙 twoAlg) = _
    rw [hl, hr, Category.comp_id, Category.comp_id, Category.comp_id]
    rfl
  exact h.trans ((congrArg₂ (· / ·) ((congrArg (fun f : twoAlg ⟶ twoAlg =>
    endScalar ℂ (ribbonTrace (Iso.refl (𝟭 HMat)) f)) hω).trans endScalar_id_two)
      endScalar_psi_two).trans (div_self two_ne_zero))

end Canonical

/-- Every simple object is a charged object. -/
theorem exists_iso_chargedObject (X : twoDatum.CrossingObject) [Simple X] :
    ∃ c s, Nonempty (X ≅ chargedObject c s) := by
  classical
  obtain ⟨_, _, _, θ', L, hL, hm, hd⟩ := Orbifold.exists_isCanonicalStructure_isModular
    isModular_hMat isSimple_twoDatum (r := 1) (by rw [premodularDim_hMat, one_pow])
  have := hm.1.1
  have : Finite (SimpleClass twoDatum.CrossingObject) := SimpleClass.finite_of_isFiniteAbelian ℂ _
  have := Fintype.ofFinite (SimpleClass twoDatum.CrossingObject)
  choose r hr using hm.1.exists_real_map_ribbonScalarDim (RingHom.id ℂ)
  have hs : ∀ p : Fin 2 × Fin 2, Simple (chargedObject p.1 p.2) := fun p =>
    simple_chargedObject p.1 p.2
  let S (p : Fin 2 × Fin 2) : SimpleClass twoDatum.CrossingObject :=
    SimpleClass.mk (chargedObject p.1 p.2)
  have hS : Function.Injective S := fun p q h =>
    Prod.ext_iff.2 (nonempty_iso_chargedObject_iff.1 ((SimpleClass.mk_eq_mk_iff _ _).1 h))
  have h₁ : ∀ p, r (S p) = 1 := fun p => by
    obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso (chargedObject p.1 p.2)
    have := hr (S p)
    rw [RingHom.id_apply, ribbonScalarDim_eq_of_iso ℂ θ' e,
      ribbonScalarDim_chargedObject hL] at this
    exact_mod_cast this.symm
  have h₄ : ∑ a, r a ^ 2 = 4 := by
    rw [hm.1.premodularDim_eq_sum] at hd
    have h₂ : twoDatum.sqrtDim 1 = 2 := by
      rw [SpecialOrbifoldDatum.sqrtDim, phi_two_pow_four]
      erw [endScalar_psi_two]
      norm_num
    rw [h₂] at hd
    simp only [RingHom.id_apply] at hr
    simp only [hr] at hd
    have : ((∑ a, r a ^ 2 : ℝ) : ℂ) = ((4 : ℝ) : ℂ) := by
      push_cast
      rw [← hd]
      norm_num
    exact_mod_cast this
  by_contra hX
  have ha : SimpleClass.mk X ∉ Finset.univ.image S := fun h => by
    obtain ⟨p, -, hp⟩ := Finset.mem_image.1 h
    exact hX ⟨p.1, p.2, (SimpleClass.mk_eq_mk_iff _ _).1 hp.symm⟩
  have h₅ := Finset.sum_le_univ_sum_of_nonneg (s := insert (SimpleClass.mk X) (Finset.univ.image S))
    fun a => sq_nonneg (r a)
  rw [Finset.sum_insert ha, Finset.sum_image fun _ _ _ _ h => hS h, h₄] at h₅
  simp only [h₁, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, _root_.mul_one] at h₅
  have h₆ : r (SimpleClass.mk X) = 0 := by
    push_cast at h₅
    nlinarith [sq_nonneg (r (SimpleClass.mk X))]
  have h₇ := hr (SimpleClass.mk X)
  rw [h₆] at h₇
  exact ribbonScalarDim_ne_zero ℂ θ' _ (h₇.trans Complex.ofReal_zero)

/-- **The charged objects are the simple objects** over the datum of `ℤ/2`. -/
theorem simple_iff_exists_iso_chargedObject (X : twoDatum.CrossingObject) :
    Simple X ↔ ∃ c s, Nonempty (X ≅ chargedObject c s) :=
  ⟨fun _ => exists_iso_chargedObject X, fun ⟨c, s, ⟨e⟩⟩ =>
    have := simple_chargedObject c s
    Simple.of_iso e⟩

end FurtherTheory

end
