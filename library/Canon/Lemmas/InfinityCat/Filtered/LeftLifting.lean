import Canon.Lemmas.InfinityCat.LeftAnodyne

/-!
# Extension of lifts along left horns

The pushout-product of a monomorphism with a left horn inclusion is left anodyne, so a left
fibration extends a lift given on `A ⊗ Δ[m + 1] ∪ B ⊗ Λ[m + 1, 0]`.

## Main results

* `SSet.leftFibrations.exists_lift_pushoutProduct`: extension along a pushout-product.
* `SSet.leftFibrations.exists_lift_unionProd`: the case of a left horn.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Limits

namespace SSet

variable {X T : SSet.{u}}

/-- A left fibration extends a lift given on `A ⊗ D ∪ B ⊗ C`, for maps `i : A ⟶ B` and
`j : C ⟶ D` whose pushout-product is left anodyne. -/
theorem leftFibrations.exists_lift_pushoutProduct {q : X ⟶ T} (hq : leftFibrations q)
    {A B C D : SSet.{u}} (i : A ⟶ B) (j : C ⟶ D)
    (hij : leftAnodyne (Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i j).ι)
    (H : B ⊗ D ⟶ T) (u : A ⊗ D ⟶ X) (v : B ⊗ C ⟶ X)
    (hu : u ≫ q = (i ▷ _) ≫ H) (hv : v ≫ q = (B ◁ j) ≫ H)
    (huv : (i ▷ _) ≫ v = (A ◁ j) ≫ u) :
    ∃ L : B ⊗ D ⟶ X, L ≫ q = H ∧ (i ▷ _) ≫ L = u ∧ (B ◁ j) ≫ L = v := by
  let sq := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i j
  have hl : HasLiftingProperty sq.ι q := hij q hq
  have hinl : sq.inl ≫ sq.ι = B ◁ j := sq.inl_ι
  have hinr : sq.inr ≫ sq.ι = i ▷ D := sq.inr_ι
  let top : sq.pt ⟶ X := sq.isPushout.desc v u huv
  have htl : sq.inl ≫ top = v := sq.isPushout.inl_desc _ _ _
  have htr : sq.inr ≫ top = u := sq.isPushout.inr_desc _ _ _
  have sqc : CommSq top sq.ι q H := ⟨by
    apply sq.hom_ext
    · rw [reassoc_of% htl, reassoc_of% hinl, hv]
    · rw [reassoc_of% htr, reassoc_of% hinr, hu]⟩
  exact ⟨sqc.lift, sqc.fac_right, by rw [← hinr, Category.assoc, sqc.fac_left, htr],
    by rw [← hinl, Category.assoc, sqc.fac_left, htl]⟩

/-- A left fibration extends a lift given on `A ⊗ Δ[m + 1] ∪ B ⊗ Λ[m + 1, 0]`, for a
monomorphism `i : A ⟶ B`. -/
theorem leftFibrations.exists_lift_unionProd {q : X ⟶ T} (hq : leftFibrations q) {A B : SSet.{u}}
    (i : A ⟶ B) [Mono i] (m : ℕ) (H : B ⊗ Δ[m + 1] ⟶ T) (u : A ⊗ Δ[m + 1] ⟶ X)
    (v : B ⊗ (Λ[m + 1, (0 : Fin (m + 2))] : SSet.{u}) ⟶ X)
    (hu : u ≫ q = (i ▷ _) ≫ H) (hv : v ≫ q = (B ◁ Λ[m + 1, (0 : Fin (m + 2))].ι) ≫ H)
    (huv : (i ▷ _) ≫ v = (A ◁ Λ[m + 1, (0 : Fin (m + 2))].ι) ≫ u) :
    ∃ L : B ⊗ Δ[m + 1] ⟶ X, L ≫ q = H ∧ (i ▷ _) ≫ L = u ∧
      (B ◁ Λ[m + 1, (0 : Fin (m + 2))].ι) ≫ L = v :=
  hq.exists_lift_pushoutProduct i _ (leftAnodyne_pushoutObjObjι _
    (leftHornInclusions_le_leftAnodyne _ (leftHornInclusions.intro (0 : Fin (m + 2)) Fin.last_pos)))
    H u v hu hv huv

end SSet
