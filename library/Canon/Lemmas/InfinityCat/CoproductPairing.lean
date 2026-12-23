import Canon.InfinityCat.UnitTransformation
import Canon.Lemmas.DerivedGeometry.AffineMorphism.Calculus
import Canon.Lemmas.InfinityCat.AdjointCriteria
import Canon.Lemmas.InfinityCat.AdjunctionComposition
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement

/-!
# Coproducts as initial objects under a pair

Vertices `x` and `y` of a quasicategory `P` have a coproduct, a strongly initial object under
`(x, y)` along the diagonal, when the objects under `y` along `P_{x/} ⟶ P` have a strongly
initial one.

## Main results

* `InfinityCat.exists_isStronglyInitial_underObjects_diagonal`: the coproduct from the slice.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

variable {P S T : SSet.{u}}

/-- A pair of strongly initial vertices is strongly initial in the product. -/
theorem isStronglyInitial_pair {s : S _⦋0⦌} {t : T _⦋0⦌} (hs : IsStronglyInitial s)
    (ht : IsStronglyInitial t) : IsStronglyInitial (X := S ⊗ T) (s, t) := by
  intro n σ hσ
  obtain ⟨a, ha⟩ := hs n (σ ≫ fst S T) (congrArg Prod.fst hσ)
  obtain ⟨b, hb⟩ := ht n (σ ≫ snd S T) (congrArg Prod.snd hσ)
  exact ⟨lift a b, by rw [comp_lift, ha, hb, ← comp_lift, lift_fst_snd, Category.comp_id]⟩

/-- A product of two left fibrations is a left fibration. -/
theorem leftFibrations_tensorHom {E K E' K' : SSet.{u}} {p : E ⟶ K} {q : E' ⟶ K'}
    (hp : SSet.leftFibrations p) (hq : SSet.leftFibrations q) :
    SSet.leftFibrations (p ⊗ₘ q) := by
  intro A B i hi
  have := hp i hi
  have := hq i hi
  refine ⟨fun {f g} sq => ?_⟩
  have h₁ : CommSq (f ≫ fst _ _) i p (g ≫ fst _ _) := ⟨by
    rw [← reassoc_of% sq.w, Category.assoc, tensorHom_fst]⟩
  have h₂ : CommSq (f ≫ snd _ _) i q (g ≫ snd _ _) := ⟨by
    rw [← reassoc_of% sq.w, Category.assoc, tensorHom_snd]⟩
  exact CommSq.HasLift.mk' ⟨lift h₁.lift h₂.lift,
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp),
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)⟩

/-- **A coproduct is an initial object under a pair along the diagonal.** -/
theorem exists_isStronglyInitial_underObjects_diagonal [Quasicategory P] (x y : P _⦋0⦌)
    (h : ∃ c : (underObjects (altSlice.forget (SSet.const x : Δ[0] ⟶ P)) y) _⦋0⦌,
      IsStronglyInitial c) :
    ∃ c : (underObjects (lift (𝟙 P) (𝟙 P)) ((x, y) : (P ⊗ P : SSet.{u}) _⦋0⦌)) _⦋0⦌,
      IsStronglyInitial c := by
  have : Quasicategory (P ⊗ P) := quasicategory_tensorObj P P
  let f := altSlice.forget (SSet.const x : Δ[0] ⟶ P)
  let g := altSlice.forget (SSet.const y : Δ[0] ⟶ P)
  obtain ⟨s, hs, hsx⟩ := DerivedGeometry.exists_slice_vertex x
  obtain ⟨t, ht, hty⟩ := DerivedGeometry.exists_slice_vertex y
  have h' : ∃ v : (pullback g f : SSet.{u}) _⦋0⦌, IsStronglyInitial v :=
    (DerivedGeometry.exists_isStronglyInitial_pullback_iff
      (altSlice.leftFibrations_forget _) ht f).2 (hty.symm ▸ h)
  let e : pullback g f ≅ pullback (f ⊗ₘ g) (lift (𝟙 P) (𝟙 P)) :=
    { hom := pullback.lift (lift (pullback.snd g f) (pullback.fst g f)) (pullback.fst g f ≫ g) (by
        rw [lift_map, comp_lift, Category.comp_id, pullback.condition])
      inv := pullback.lift (pullback.fst _ _ ≫ snd _ _) (pullback.fst _ _ ≫ fst _ _) (by
        have w := pullback.condition (f := f ⊗ₘ g) (g := lift (𝟙 P) (𝟙 P))
        have w₁ := congrArg (· ≫ fst P P) w
        have w₂ := congrArg (· ≫ snd P P) w
        simp only [Category.assoc, tensorHom_fst, tensorHom_snd, lift_fst, lift_snd,
          Category.comp_id] at w₁ w₂
        rw [Category.assoc, Category.assoc, w₁, w₂])
      hom_inv_id := pullback.hom_ext
        (by rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, lift_snd,
          Category.id_comp])
        (by rw [Category.assoc, pullback.lift_snd, pullback.lift_fst_assoc, lift_fst,
          Category.id_comp])
      inv_hom_id := by
        have w := congrArg (· ≫ snd P P)
          (pullback.condition (f := f ⊗ₘ g) (g := lift (𝟙 P) (𝟙 P)))
        simp only [Category.assoc, tensorHom_snd, lift_snd, Category.comp_id] at w
        refine pullback.hom_ext ?_ ?_
        · rw [Category.assoc, pullback.lift_fst, comp_lift, pullback.lift_snd, pullback.lift_fst,
            ← comp_lift, lift_fst_snd, Category.comp_id, Category.id_comp]
        · rw [Category.assoc, pullback.lift_snd, pullback.lift_fst_assoc, Category.id_comp,
            Category.assoc, w] }
  have hπ : SSet.leftFibrations (f ⊗ₘ g) :=
    leftFibrations_tensorHom (altSlice.leftFibrations_forget _) (altSlice.leftFibrations_forget _)
  have key := (DerivedGeometry.exists_isStronglyInitial_pullback_iff hπ
    (isStronglyInitial_pair hs ht) (lift (𝟙 P) (𝟙 P))).1
    ((exists_isStronglyInitial_iff_of_iso e).1 h')
  have hst : (f ⊗ₘ g).app _ ((s, t) : (altSlice (SSet.const x : Δ[0] ⟶ P) ⊗
      altSlice (SSet.const y : Δ[0] ⟶ P) : SSet.{u}) _⦋0⦌) = (x, y) := Prod.ext hsx hty
  exact hst ▸ key

end InfinityCat

end
