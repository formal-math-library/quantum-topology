import Canon.Lemmas.InfinityCat.CoCartesianSectionsUniversal
import Canon.Lemmas.InfinityCat.LeftFibrationInvertible
import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Lemmas.InfinityCat.MarkedDescent.LeftFibrationSections
import Canon.Lemmas.InfinityCat.SectionConservative

/-!
# Locality of left fibrations and invertible transformations of the base

A left fibration over a quasicategory is local along both ends of an invertible homotopy.  So
locality along a map does not change when the map to the base moves along one.  Locality is
descent of the coCartesian sections of the left fibration.

## Main results

* `SSet.isLocalAlong_ι₁_of_isInvertibleTransformation`
* `SSet.isLocalAlong_iff_of_isInvertibleTransformation`
* `SSet.descends_iff_isLocalAlong`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open InfinityCat

noncomputable section

namespace SSet

variable {B C K : SSet.{u}} {W : Over B}

/-- Coordinates of a cylinder times `Z`, the interval first. -/
def intervalFirst (K Z : SSet.{u}) : Δ[1] ⊗ (K ⊗ Z) ⟶ (K ⊗ Δ[1]) ⊗ Z :=
  lift (lift (snd _ _ ≫ fst _ _) (fst _ _)) (snd _ _ ≫ snd _ _)

/-- Coordinates of a cylinder times `Z`, the interval inside. -/
def intervalInside (K Z : SSet.{u}) : (K ⊗ Δ[1]) ⊗ Z ⟶ Δ[1] ⊗ (K ⊗ Z) :=
  lift (fst _ _ ≫ snd _ _) (lift (fst _ _ ≫ fst _ _) (snd _ _))

variable [Quasicategory B]

/-- **A left fibration is local along the end of an invertible homotopy.** -/
theorem isLocalAlong_ι₁_of_isInvertibleTransformation (hW : leftFibrations W.hom)
    (H : K ⊗ Δ[1] ⟶ B) (hH : IsInvertibleTransformation H) {w : K ⟶ B} (hw : ι₁ ≫ H = w) :
    IsLocalAlong (Over.homMk ι₁ hw : Over.mk w ⟶ Over.mk H) W := by
  subst hw
  refine isLocalAlong_of_restricts hW (LeftLocalization.restricts_of_boundary fun n =>
    LeftLocalization.hasLiftingProperty_restr _ _ _ fun u v hu hv huv => ?_)
  change (K ⊗ Δ[1]) ⊗ (∂Δ[n] : SSet.{u}) ⟶ W.left at u
  change K ⊗ Δ[n] ⟶ W.left at v
  let A : (K ⊗ Δ[n] : SSet.{u}).Subcomplex :=
    (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).preimage (snd K Δ[n])
  let a : (A : SSet.{u}) ⟶ K ⊗ (∂Δ[n] : SSet.{u}) :=
    lift (A.ι ≫ fst _ _) (Subcomplex.fromPreimage _ _)
  let j : K ⊗ (∂Δ[n] : SSet.{u}) ⟶ (A : SSet.{u}) :=
    Subcomplex.lift (K ◁ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι)
      (by rintro m _ ⟨z, rfl⟩; exact z.2.2)
  have ha : a ≫ (K ◁ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι) = A.ι := by
    ext m z <;> rfl
  have hja : j ≫ a = 𝟙 _ := by ext m z <;> rfl
  obtain ⟨l, hlA, hl₁, hlH⟩ := leftFibrations.exists_homotopy_lift_one hW A
    (intervalFirst K Δ[n] ≫ fst _ _ ≫ H) ((Δ[1] ◁ a) ≫ intervalFirst _ _ ≫ u) v
    (by
      rw [Category.assoc, Category.assoc, hu]
      ext m z
      rfl)
    (by
      have e : ∀ {Z : SSet.{u}},
          lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ intervalFirst K Z =
            (ι₁ : K ⟶ K ⊗ Δ[1]) ▷ Z := fun {Z} => by ext m z <;> rfl
      have h₁ := congrArg (a ≫ ·) huv
      change a ≫ (ι₁ : K ⟶ K ⊗ Δ[1]) ▷ _ ≫ u = a ≫ (K ◁ _) ≫ v at h₁
      rw [← Category.assoc a (K ◁ _), ha] at h₁
      refine Eq.trans ?_ h₁
      rw [← e, ← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc a]
      refine congrArg (· ≫ u) (congrArg (· ≫ intervalFirst _ _) ?_)
      ext m z <;> rfl)
    (by
      rw [hv]
      ext m z
      rfl)
    (fun b => by
      have e : lift (𝟙 Δ[1]) (const b) ≫ intervalFirst K Δ[n] ≫ fst _ _ ≫ H =
          lift (const b.1) (𝟙 Δ[1]) ≫ H := by
        ext m z
        rfl
      exact e ▸ (InfinityCat.isInvertibleEdge_iff_edge _).1 (hH b.1))
  refine ⟨intervalInside _ _ ≫ l, ?_, ?_, ?_⟩
  · rw [Category.assoc, hlH]
    ext m z
    rfl
  · have h₀ := congrArg ((intervalInside K (∂Δ[n] : SSet.{u}) ≫ (Δ[1] ◁ j)) ≫ ·) hlA
    refine Eq.trans ?_ (h₀.trans ?_)
    · rw [← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ l) ?_
      ext m z <;> rfl
    · rw [Category.assoc, ← Category.assoc (Δ[1] ◁ j), ← MonoidalCategory.whiskerLeft_comp, hja,
        MonoidalCategory.whiskerLeft_id, Category.id_comp, ← Category.assoc]
      refine (congrArg (· ≫ u) ?_).trans (Category.id_comp u)
      ext m z <;> rfl
  · refine Eq.trans ?_ hl₁
    rw [← Category.assoc]
    refine congrArg (· ≫ l) ?_
    ext m z <;> rfl

/-- **Locality is invariant under invertible homotopies of the maps to the base.** -/
theorem isLocalAlong_iff_of_isInvertibleTransformation (hW : leftFibrations W.hom)
    (r : C ⟶ K) (H : K ⊗ Δ[1] ⟶ B) (hH : IsInvertibleTransformation H) :
    IsLocalAlong (Over.homMk r rfl : Over.mk (r ≫ ι₀ ≫ H) ⟶ Over.mk (ι₀ ≫ H)) W ↔
      IsLocalAlong (Over.homMk r rfl : Over.mk (r ≫ ι₁ ≫ H) ⟶ Over.mk (ι₁ ≫ H)) W := by
  have hH' : IsInvertibleTransformation ((r ▷ Δ[1]) ≫ H) := fun c => by
    have e : lift (const c) (𝟙 Δ[1]) ≫ (r ▷ Δ[1]) ≫ H = lift (const (r.app _ c)) (𝟙 Δ[1]) ≫ H := by
      rw [lift_whiskerRight_assoc, const_comp]
    exact e.symm ▸ hH (r.app _ c)
  let g : Over.mk ((r ▷ Δ[1]) ≫ H) ⟶ Over.mk H := Over.homMk (r ▷ Δ[1]) rfl
  let a₀ : Over.mk (r ≫ ι₀ ≫ H) ⟶ Over.mk ((r ▷ Δ[1]) ≫ H) :=
    Over.homMk ι₀ (ι₀_comp_assoc _ _)
  let a₁ : Over.mk (r ≫ ι₁ ≫ H) ⟶ Over.mk ((r ▷ Δ[1]) ≫ H) :=
    Over.homMk ι₁ (ι₁_comp_assoc _ _)
  let b₀ : Over.mk (ι₀ ≫ H) ⟶ Over.mk H := Over.homMk ι₀ rfl
  let b₁ : Over.mk (ι₁ ≫ H) ⟶ Over.mk H := Over.homMk ι₁ rfl
  have hb₀ : IsLocalAlong b₀ W := isLocalAlong_of_leftAnodyne b₀ (leftAnodyne_ι₀ K) hW
  have ha₀ : IsLocalAlong a₀ W := isLocalAlong_of_leftAnodyne a₀ (leftAnodyne_ι₀ C) hW
  have hb₁ : IsLocalAlong b₁ W := isLocalAlong_ι₁_of_isInvertibleTransformation hW H hH rfl
  have ha₁ : IsLocalAlong a₁ W := isLocalAlong_ι₁_of_isInvertibleTransformation hW _ hH' _
  have s₀ : a₀ ≫ g = (Over.homMk r rfl : Over.mk (r ≫ ι₀ ≫ H) ⟶ Over.mk (ι₀ ≫ H)) ≫ b₀ := by
    ext1
    exact ι₀_comp _
  have s₁ : a₁ ≫ g = (Over.homMk r rfl : Over.mk (r ≫ ι₁ ≫ H) ⟶ Over.mk (ι₁ ≫ H)) ≫ b₁ := by
    ext1
    exact ι₁_comp _
  constructor
  · intro h
    have h' : IsLocalAlong (a₀ ≫ g) W := by rw [s₀]; exact h.comp hb₀
    have h'' := ha₁.comp (IsLocalAlong.of_comp_left ha₀ h')
    rw [s₁] at h''
    exact IsLocalAlong.of_comp_right hb₁ h''
  · intro h
    have h' : IsLocalAlong (a₁ ≫ g) W := by rw [s₁]; exact h.comp hb₁
    have h'' := ha₀.comp (IsLocalAlong.of_comp_left ha₁ h')
    rw [s₀] at h''
    exact IsLocalAlong.of_comp_right hb₀ h''


omit [Quasicategory B] in
/-- **Locality is descent of the sections of a left fibration.** -/
theorem descends_iff_isLocalAlong (hW : leftFibrations W.hom) (r : C ⟶ K) (v : K ⟶ B) :
    MarkedPair.Descends W.hom v r ↔
      IsLocalAlong (Over.homMk r rfl : Over.mk (r ≫ v) ⟶ Over.mk v) W := by
  have : KanComplex (mapOver (Over.mk v).hom W.hom) := hW.kanComplex_mapOver v
  have : KanComplex (mapOver (Over.mk (r ≫ v)).hom W.hom) := hW.kanComplex_mapOver (r ≫ v)
  rw [MarkedPair.descends_iff_isWeakEquivalence_precomp hW, isLocalAlong_iff_isEquivalence_precomp,
    isEquivalence_iff_isWeakEquivalence]
  rfl

end SSet
