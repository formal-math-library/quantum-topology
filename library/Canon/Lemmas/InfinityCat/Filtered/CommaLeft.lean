import Canon.Lemmas.InfinityCat.AltSliceLeftFibration
import Canon.Lemmas.InfinityCat.CommaCylinder

/-!
# The comma object under a vertex is a left fibration

For a vertex `x` of a quasicategory `B` and a map `q : F ⟶ B` the comma object of `x` and `q` is
the base change of the slice under `x`, so its projection is a left fibration.

## Main results

* `SSet.leftFibrations_comma_const_toProd`: the projection is a left fibration.
* `SSet.leftFibrations_comma_const_snd`: so is the projection to `F`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open InfinityCat

namespace SSet

variable {B F : SSet.{u}} [Quasicategory B]

/-- The comma object of a vertex of a quasicategory and a map is a left fibration over the
product. -/
theorem leftFibrations_comma_const_toProd (x : B _⦋0⦌) (q : F ⟶ B) :
    leftFibrations (comma.toProd (const (X := (Δ[0] : SSet.{u})) x) q) := by
  intro A A' j hj
  refine ⟨fun {a b} sq ↦ ⟨⟨?_⟩⟩⟩
  refine Classical.choice ?_
  let p : (Δ[0] : SSet.{u}) ⟶ B := const x
  let σ : ∀ W : SSet.{u}, W ⟶ (Δ[0] : SSet.{u}) ⊗ W :=
    fun W ↦ lift (stdSimplex.isTerminalObj₀.from W) (𝟙 W)
  have hσ : ∀ W : SSet.{u}, σ W ≫ snd _ _ = 𝟙 W := fun W ↦ lift_snd _ _
  have hσ' : ∀ W : SSet.{u}, snd (Δ[0] : SSet.{u}) W ≫ σ W = 𝟙 _ := fun W ↦
    CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp [σ])
  -- the problem in the slice under `x`
  let G : ((Δ[0] : SSet.{u}) ⊗ A) ⊗ Δ[1] ⟶ B := snd _ _ ▷ _ ≫ commaCylinder a
  have hG₀ : ι₀ ≫ G = fst _ A ≫ p := by
    rw [ι₀_comp_assoc, ι₀_commaCylinder, comp_const, comp_const, comp_const, comp_const]
    exact (comp_const _ x).symm
  have hG₁ : ι₁ ≫ G = snd _ A ≫ (j ≫ b ≫ snd _ _ ≫ q) := by
    rw [ι₁_comp_assoc, ι₁_commaCylinder, ← Category.assoc a, sq.w, Category.assoc]
  have : HasLiftingProperty j (altSlice.forget p) := altSlice.leftFibrations_forget p _ hj
  have sq' : CommSq (altSlice.lift G _ hG₀ hG₁) j (altSlice.forget p) (b ≫ snd _ _ ≫ q) :=
    ⟨altSlice.lift_forget' _ _ _ _⟩
  obtain ⟨G', v', hG'₀, hG'₁, hl⟩ := altSlice.exists_lift_eq sq'.lift
  have hv : v' = b ≫ snd _ _ ≫ q := by
    rw [← altSlice.lift_forget' G' v' hG'₀ hG'₁, hl, sq'.fac_right]
  subst hv
  have hj' := sq'.fac_left
  rw [← hl, altSlice.comp_lift] at hj'
  have hGG := (altSlice.eq_of_lift_eq hj').1
  obtain ⟨f, hf, hfe⟩ := exists_commaCylinder_eq (p := p) (q := q) b (σ A' ▷ _ ≫ G')
    (by rw [ι₀_comp_assoc, hG'₀, comp_const, comp_const, comp_const, comp_const])
    (by rw [ι₁_comp_assoc, hG'₁, reassoc_of% (hσ A')])
  refine ⟨⟨f, comma_hom_ext ?_ (by rw [Category.assoc, hfe, sq.w]), hfe⟩⟩
  rw [commaCylinder_comp, hf, ← comp_whiskerRight_assoc,
    show j ≫ σ A' = σ A ≫ (Δ[0] : SSet.{u}) ◁ j from
      CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp [σ]),
    comp_whiskerRight_assoc, hGG, ← comp_whiskerRight_assoc, hσ,
    MonoidalCategory.id_whiskerRight, Category.id_comp]

/-- The comma object of a vertex of a quasicategory and a map is a left fibration over the source
of the map. -/
theorem leftFibrations_comma_const_snd (x : B _⦋0⦌) (q : F ⟶ B) :
    leftFibrations (comma.toProd (const (X := (Δ[0] : SSet.{u})) x) q ≫ snd Δ[0] F) := by
  have : IsIso (snd (Δ[0] : SSet.{u}) F) :=
    ⟨lift (stdSimplex.isTerminalObj₀.from F) (𝟙 F),
      CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp),
      lift_snd _ _⟩
  exact (leftHornInclusions.{u}.rlp).comp_mem _ _ (leftFibrations_comma_const_toProd x q)
    (MorphismProperty.of_isIso _ _)

end SSet
