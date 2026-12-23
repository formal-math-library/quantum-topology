import Canon.Bridge.Proofs.InfinityCat.IndCompletion.OrthTransfer
import Canon.Bridge.Proofs.InfinityCat.Presheaves.RestrictedYoneda
import Canon.Bridge.Proofs.InfinityCat.Sifted.SliceSifted
import Canon.Lemmas.FurtherTheory.LeftKanExtension.EquivalentVertices
import Canon.Lemmas.InfinityCat.EquivalenceOverBaseChange
import Canon.Lemmas.InfinityCat.FamilyTensor.Pairs
import Canon.Lemmas.InfinityCat.IsofibrationEquivalence
import Canon.Lemmas.LanglandsTheory.Tori.EquivalentPullbacks

/-!
# Slices along a fully faithful functor

Let `f : C ⟶ D` be a fully faithful functor of quasicategories.  The slice of `C` over an object `z`
is the base change along `f` of the slice of `D` over `f z`.  So the slices over equivalent objects
have equivalent base changes along naturally equivalent functors.

## Main results

* `InfinityCat.IsFullyFaithful.exists_isEquivalenceOver_slice`
* `InfinityCat.IsFullyFaithful.exists_isEquivalenceOver_pullback_slice`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- The projection of the slice over an object is an isofibration. -/
theorem isIsofibration_altSliceOver_forget {C : SSet.{u}} [Quasicategory C] (z : C _⦋0⦌) :
    IsIsofibration (altSliceOver.forget (SSet.yonedaEquiv.symm z : Δ[0] ⟶ C)) := by
  have := SSet.JoyalHorn.quasicategory_op (S := C)
  exact (isIsofibration_of_isCoCartesianFibration
    (LiftsHomotopiesFromOne.altSliceOver_forget z).leftFibrations_op.isCoCartesianFibration).of_op

variable {C D : SSet.{u}} [Quasicategory C] [Quasicategory D] {f : C ⟶ D}

/-- **Slices along a fully faithful functor** are base changes of those of the target. -/
theorem IsFullyFaithful.exists_isEquivalenceOver_slice (hf : IsFullyFaithful f) (z : C _⦋0⦌) :
    ∃ m, IsEquivalenceOver (altSliceOver.forget (SSet.yonedaEquiv.symm z : Δ[0] ⟶ C))
      (pullback.snd (altSliceOver.forget (SSet.yonedaEquiv.symm (f.app _ z) : Δ[0] ⟶ D)) f) m := by
  obtain ⟨m, g, hm, hg, ⟨Φ, hΦ₀, hΦ₁, hΦ⟩, Ψ, hΨ₀, hΨ₁, hΨ⟩ := hf.exists_inverse_slice z
  have sq := IsPullback.of_hasPullback
    (altSliceOver.forget (SSet.yonedaEquiv.symm (f.app _ z) : Δ[0] ⟶ D)) f
  have i := isIsofibration_altSliceOver_forget z
  have i' := (isIsofibration_altSliceOver_forget (f.app _ z)).of_isPullback sq
  have := i.1
  have := i'.1
  have h₁ := (isRightFibration_altSliceOver_forget z).areNaturallyEquivalent_of_over Φ hΦ₀ hΦ₁
    (by rw [hΦ, Category.assoc, hg, hm])
  have h₂ := ((isRightFibration_altSliceOver_forget (f.app _ z)).of_isPullback
    sq).areNaturallyEquivalent_of_over Ψ hΨ₀ hΨ₁ (by rw [hΨ, Category.assoc, hm, hg])
  exact ⟨m, IsEquivalence.isEquivalenceOver_of_isIsofibration i i'
    ⟨inferInstance, inferInstance, g, h₁.symm, h₂⟩ hm⟩

open FurtherTheory.LeftKanExtension in
omit [Quasicategory D] in
/-- The slices over equivalent objects are equivalent over the quasicategory. -/
theorem exists_isEquivalenceOver_slice_of_isInvertibleEdge {x y : C _⦋0⦌} {e : Edge x y}
    (he : IsInvertibleEdge e) :
    ∃ ψ, IsEquivalenceOver (altSliceOver.forget (SSet.yonedaEquiv.symm x : Δ[0] ⟶ C))
      (altSliceOver.forget (SSet.yonedaEquiv.symm y : Δ[0] ⟶ C)) ψ := by
  obtain ⟨I⟩ := he.nonempty_invStruct
  obtain ⟨ψ, hψ⟩ := exists_isAlongEdge e
  obtain ⟨ψ', hψ'⟩ := exists_isAlongEdge I.inv
  obtain ⟨H, h₀, h₁, hH⟩ := hψ.exists_homotopy I.homInvId hψ'
  obtain ⟨H', h₀', h₁', hH'⟩ := hψ'.exists_homotopy I.invHomId hψ
  have ix := isIsofibration_altSliceOver_forget x
  have iy := isIsofibration_altSliceOver_forget y
  have := ix.1
  have := iy.1
  have e₁ := (isRightFibration_altSliceOver_forget x).areNaturallyEquivalent_of_over H h₀ h₁
    (by rw [hH, Category.assoc, hψ'.comp_forget, hψ.comp_forget])
  have e₂ := (isRightFibration_altSliceOver_forget y).areNaturallyEquivalent_of_over H' h₀' h₁'
    (by rw [hH', Category.assoc, hψ.comp_forget, hψ'.comp_forget])
  exact ⟨ψ, IsEquivalence.isEquivalenceOver_of_isIsofibration ix iy
    ⟨inferInstance, inferInstance, ψ', e₁.symm, e₂⟩ hψ.comp_forget⟩

/-- **Base changes of slices along a fully faithful functor.**  Let the functor `f` take `z` to an
object equivalent to `z'`, and the functor `τ` to one naturally equivalent to `τ'`.  Then the base
changes of the slice over `z` along `τ` and of the slice over `z'` along `τ'` are equivalent. -/
theorem IsFullyFaithful.exists_isEquivalenceOver_pullback_slice (hf : IsFullyFaithful f)
    {K : SSet.{u}} [Quasicategory K] {τ : K ⟶ C} {τ' : K ⟶ D}
    (hτ : AreNaturallyEquivalent (τ ≫ f) τ') {z : C _⦋0⦌} {z' : D _⦋0⦌} {e : Edge (f.app _ z) z'}
    (he : IsInvertibleEdge e) :
    ∃ χ, IsEquivalenceOver
      (pullback.snd (altSliceOver.forget (SSet.yonedaEquiv.symm z : Δ[0] ⟶ C)) τ)
      (pullback.snd (altSliceOver.forget (SSet.yonedaEquiv.symm z' : Δ[0] ⟶ D)) τ') χ := by
  let π := altSliceOver.forget (SSet.yonedaEquiv.symm z : Δ[0] ⟶ C)
  let π₁ := altSliceOver.forget (SSet.yonedaEquiv.symm (f.app _ z) : Δ[0] ⟶ D)
  let π' := altSliceOver.forget (SSet.yonedaEquiv.symm z' : Δ[0] ⟶ D)
  have i := isIsofibration_altSliceOver_forget z
  have i₁ := isIsofibration_altSliceOver_forget (f.app _ z)
  have i' := isIsofibration_altSliceOver_forget z'
  obtain ⟨m, hm⟩ := hf.exists_isEquivalenceOver_slice z
  obtain ⟨ψ, hψ⟩ := exists_isEquivalenceOver_slice_of_isInvertibleEdge he
  obtain ⟨v, v₀, v₁, hv⟩ := hτ
  obtain ⟨χ, hχ, -⟩ := LanglandsTheory.exists_isEquivalenceOver_pullback i' v v₀ v₁ hv
  have sq := IsPullback.of_hasPullback π τ
  have sq₁ := IsPullback.of_hasPullback (pullback.snd π₁ f) τ
  have sq₂ := sq₁.paste_horiz (IsPullback.of_hasPullback π₁ f)
  have sq₃ := IsPullback.of_hasPullback π' (τ ≫ f)
  have := i.2.2.1
  have := i₁.2.2.1
  have := i'.2.2.1
  have := (i₁.of_isPullback (IsPullback.of_hasPullback π₁ f)).2.2.1
  have := (i'.of_isPullback sq₃).1
  have j' := i'.of_isPullback (IsPullback.of_hasPullback π' τ')
  have := j'.1
  obtain ⟨a, ha, hae⟩ : ∃ a, a ≫ pullback.snd (pullback.snd π₁ f) τ = pullback.snd π τ ∧
      IsEquivalence a :=
    ⟨sq₁.lift (pullback.fst π τ ≫ m) (pullback.snd π τ)
      (by rw [Category.assoc, hm.1]; exact sq.w), sq₁.lift_snd _ _ _,
      hm.isEquivalence_baseChange sq sq₁ (sq₁.lift_fst _ _ _) (sq₁.lift_snd _ _ _)⟩
  obtain ⟨b, hb, hbe⟩ : ∃ b, b ≫ pullback.snd π' (τ ≫ f) = pullback.snd (pullback.snd π₁ f) τ ∧
      IsEquivalence b :=
    ⟨sq₃.lift ((pullback.fst (pullback.snd π₁ f) τ ≫ pullback.fst π₁ f) ≫ ψ)
      (pullback.snd (pullback.snd π₁ f) τ) (by rw [Category.assoc, hψ.1]; exact sq₂.w),
      sq₃.lift_snd _ _ _,
      hψ.isEquivalence_baseChange sq₂ sq₃ (sq₃.lift_fst _ _ _) (sq₃.lift_snd _ _ _)⟩
  exact ⟨a ≫ b ≫ χ, (hae.comp (hbe.comp hχ.isEquivalence)).isEquivalenceOver_of_isIsofibration
    (i.of_isPullback sq) j' (by rw [Category.assoc, Category.assoc, hχ.1, hb, ha])⟩

end InfinityCat
