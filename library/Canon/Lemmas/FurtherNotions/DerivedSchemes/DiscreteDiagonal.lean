import Canon.Lemmas.DerivedGeometry.AffineMorphism.Diagonal
import Canon.Lemmas.InfinityCat.DiscreteTargetEquivalence
import Canon.Lemmas.InfinityCat.UniqueLiftsLeftFibration
import Canon.Lemmas.InfinityCat.UpwardClosed

/-!
# Affine diagonals of discrete left fibrations

The diagonal of a left fibration with discrete fibres is the inclusion of the pairs of equal
points.  So it is affine exactly when any two maps from an affine over the base agree on an affine
part.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.2, 3.1.

## Main results

* `InfinityCat.IsDiscreteLeftFibration.hasAffineDiagonal_iff`
* `InfinityCat.IsDiscreteLeftFibration.isStronglyInitial_section`
-/

universe u

open CategoryTheory Simplicial Opposite Limits SSet DerivedGeometry

noncomputable section

namespace InfinityCat.IsDiscreteLeftFibration

variable {X S : SSet.{u}} {p : X ⟶ S} (hp : IsDiscreteLeftFibration p)
include hp

/-- The image of a section of a discrete left fibration over a base with an initial vertex has
an initial vertex. -/
theorem isStronglyInitial_section {s : S ⟶ X} (hs : s ≫ p = 𝟙 S) {o : S _⦋0⦌}
    (ho : IsStronglyInitial o) {P : Set (X _⦋0⦌)} (hP : ∀ x, x ∈ P ↔ s.app _ (p.app _ x) = x)
    (hsP : s.app _ o ∈ P) :
    IsStronglyInitial (X := (InfinityCat.fullSubcomplex X P : SSet.{u}))
      ⟨s.app _ o, (vertex_mem_fullSubcomplex_iff _).2 hsP⟩ := by
  intro n σ hσ
  let ι := (InfinityCat.fullSubcomplex X P).ι
  have hps : ∀ a : S _⦋0⦌, p.app _ (s.app _ a) = a := fun a ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app hs (op ⦋0⦌)) a
  obtain ⟨τ, hτ⟩ := ho n (σ ≫ ι ≫ p) ((congrArg (fun z ↦ p.app _ z.1) hσ).trans (hps o))
  refine ⟨Subcomplex.lift (τ ≫ s) (range_le_fullSubcomplex _ fun y ↦ (hP _).2 ?_), ?_⟩
  · exact congrArg (s.app _) (hps (τ.app _ y))
  · rw [← cancel_mono ι, Category.assoc, Subcomplex.lift_ι, reassoc_of% hτ]
    refine hp.hom_ext ?_ fun v ↦ ?_
    · simp only [Category.assoc, hs, Category.comp_id]
    · exact (hP _).1 ((vertex_mem_fullSubcomplex_iff _).1 (σ.app _ v).2)

/-- The pullback of the diagonal of a discrete left fibration along a pair of maps is the part on
which the two agree. -/
theorem isPullback_agreement {T : SSet.{u}} (a b : T ⟶ X) (h : a ≫ p = b ≫ p) :
    IsPullback (InfinityCat.fullSubcomplex T {x | a.app _ x = b.app _ x}).ι
      ((InfinityCat.fullSubcomplex T {x | a.app _ x = b.app _ x}).ι ≫ a)
      (pullback.lift a b h) (pullback.diagonal p) := by
  let A := InfinityCat.fullSubcomplex T {x | a.app _ x = b.app _ x}
  have hab : A.ι ≫ a = A.ι ≫ b := hp.hom_ext (by rw [Category.assoc, h, Category.assoc])
    fun v ↦ (vertex_mem_fullSubcomplex_iff (P := {x | a.app _ x = b.app _ x}) _).1 v.2
  refine IsPullback.of_forall_isPullback_app fun d ↦ (Types.isPullback_iff _ _ _ _).2
    ⟨?_, fun x y hxy ↦ Subtype.ext hxy.1, fun x y hxy ↦ ?_⟩
  · refine congrArg (fun φ ↦ φ.app d) (?_ : A.ι ≫ pullback.lift a b h =
      (A.ι ≫ a) ≫ pullback.diagonal p)
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, Category.assoc, pullback.lift_fst,
        pullback.diagonal_fst, Category.comp_id]
    · rw [Category.assoc, Category.assoc, Category.assoc, pullback.lift_snd,
        pullback.diagonal_snd, Category.comp_id, hab]
  · have h₁ : a.app d x = y := by
      have := congrArg ((pullback.fst p p).app d) hxy
      rwa [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, pullback.lift_fst,
        pullback.diagonal_fst] at this
    have h₂ : b.app d x = y := by
      have := congrArg ((pullback.snd p p).app d) hxy
      rwa [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, pullback.lift_snd,
        pullback.diagonal_snd] at this
    refine ⟨⟨x, fun w ↦ ?_⟩, rfl, h₁⟩
    show a.app _ (T.map w.op x) = b.app _ (T.map w.op x)
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply, h₁, h₂]

/-- **Affine diagonals of discrete left fibrations**: the diagonal is affine exactly when any two
maps from an affine over the base agree on an affine part. -/
theorem hasAffineDiagonal_iff [Quasicategory S] : HasAffineDiagonal p ↔
    ∀ (T : SSet.{u}) (a b : T ⟶ X), a ≫ p = b ≫ p → SSet.leftFibrations (a ≫ p) →
      (∃ t : T _⦋0⦌, IsStronglyInitial t) →
      ∃ v : (InfinityCat.fullSubcomplex T {x | a.app _ x = b.app _ x} : SSet.{u}) _⦋0⦌,
        IsStronglyInitial v := by
  have hq : SSet.leftFibrations p := hp.leftFibrations
  have := quasicategory_of_leftFibrations hq
  have hpp := leftFibrations_diagonalObj hq
  have := quasicategory_of_leftFibrations hpp
  rw [DerivedGeometry.hasAffineDiagonal_iff hq]
  refine ⟨fun hd T a b h hl ⟨t, ht⟩ ↦ ?_, fun H ↦ ?_⟩
  · have hτ : SSet.leftFibrations (pullback.lift a b h) :=
      (hp.pullback_fst p).leftFibrations_of_comp (pullback.lift_fst _ _ _)
        (hp.leftFibrations_of_comp rfl hl)
    exact (exists_isStronglyInitial_iff_of_iso
      (hp.isPullback_agreement a b h).isoPullback).2 (hd.exists_isStronglyInitial_pullback hτ ht)
  · refine isAffineMorphism_iff_forall_underObjects.2 fun y ↦ ?_
    obtain ⟨s, hs, hsy⟩ := exists_slice_vertex y
    let τ := altSlice.forget (SSet.const y : Δ[0] ⟶ pullback p p)
    have hτ : SSet.leftFibrations τ := altSlice.leftFibrations_forget _
    rw [← hsy, ← exists_isStronglyInitial_pullback_iff hτ hs]
    have h : (τ ≫ pullback.fst p p) ≫ p = (τ ≫ pullback.snd p p) ≫ p := by
      rw [Category.assoc, Category.assoc, pullback.condition]
    have hl : pullback.lift _ _ h = τ :=
      pullback.hom_ext (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
    have key := hp.isPullback_agreement _ _ h
    rw [hl] at key
    exact (exists_isStronglyInitial_iff_of_iso key.isoPullback).1
      (H _ _ _ h (by
        rw [Category.assoc]
        exact MorphismProperty.comp_mem leftHornInclusions.{u}.rlp _ _ hτ hpp) ⟨s, hs⟩)

end InfinityCat.IsDiscreteLeftFibration

end
