/-
Open boundaries and the resolution of the circle over the roof.
-/
import Canon.Lemmas.CategoryTheory.Twisted.Lifting
import Canon.Lemmas.CategoryTheory.Twisted.Objects
import Canon.Lemmas.CategoryTheory.Twisted.SelfUnits
import Canon.Lemmas.ChainFactorization.CircleResolution.Unions
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.CirclePowers
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Proofs.Roof

/-!
# Open boundaries and the resolution of the circle over the roof

The boundaries without their circles are objects of the category `Roof` over cells and chains on
moduli spaces, and the resolution of the circle by open boundaries comes from a twisted complex over
this category.

## Main definitions

* `FurtherNotions.OpenClosedModuli.roofOpen`: a boundary without its circles.

## Main results

* `FurtherNotions.OpenClosedModuli.exists_map_closedResolution`
-/

universe w v₁ v₂ u₁ u₂ u

noncomputable section

open CategoryTheory ChainDGCategory ChainFactorization ChainFactorization.DerivedExtension
  CircleResolution DGSymmetricMonoidalCategory StatementNotions.OpenModuli

namespace CategoryTheory.DGSymmetricMonoidalCategory

variable {R : Type w} [CommRing R] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear R A]
  [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A] {C : Type u₂} [Category.{v₂} C]
  [Preadditive C] [Linear R C] [ChainDGCategory R C] [DGSymmetricMonoidalCategory R C]

/-- An isomorphism of an object with its square is natural after a functor that takes the object to
a unit. -/
theorem IsSelfUnit.map_natural (F : DGSymmetricMonoidalFunctor R A C) [∀ x y, IsIso (F.μ x y)]
    {a : A} (h : IsSelfUnit (R := R) (F.obj a)) {φ : tensorObj a a ≅ a}
    (hφ : closedDegZero A φ.hom) (f : a ⟶ a) :
    F.map (tensorHom f (𝟙 a) ≫ φ.hom) = F.map (φ.hom ≫ f) ∧
      F.map (tensorHom (𝟙 a) f ≫ φ.hom) = F.map (φ.hom ≫ f) := by
  have h₁ := h.natural (ClosedIso.map_square F hφ) (F.map f)
  simp only [Iso.trans_hom, asIso_hom, Functor.mapIso_hom] at h₁
  constructor
  · rw [← cancel_epi (F.μ a a), F.map_comp, F.map_comp, ← reassoc_of% F.μ_natural, F.map_id]
    exact h₁.1.trans (Category.assoc _ _ _)
  · rw [← cancel_epi (F.μ a a), F.map_comp, F.map_comp, ← reassoc_of% F.μ_natural, F.map_id]
    exact h₁.2.trans (Category.assoc _ _ _)

end CategoryTheory.DGSymmetricMonoidalCategory

namespace FurtherNotions.OpenClosedModuli

variable (K : Type u) [Field K] [CharZero K] (d : ℤ) (L : Type u)

/-- The boundary without its circles, as an object of the roof. -/
abbrev roofOpen (α : OpenClosedBoundary L) : Roof K d L := roofObj K d ⟨withCircles α 0, rfl⟩

theorem closedIso_roofOpen (α β : OpenClosedBoundary L) :
    ClosedIso (tensorObj (roofOpen K d L α) (roofOpen K d L β)) (roofOpen K d L (α.union β)) :=
  ⟨pullbackObjUnion _ _ _ _, pullbackObjUnion_mem _ _ _ _⟩

theorem isSelfUnit_roofOpen :
    IsSelfUnit (R := K) (roofOpen K d L (OpenBoundary.empty L).1) := by
  let X := roofOpen K d L (OpenBoundary.empty L).1
  have h : (OpenBoundary.empty L).1.union (OpenBoundary.empty L).1 = (OpenBoundary.empty L).1 :=
    congrArg OpenClosed.boundary (StrictUnitalDGSymmetricMonoidalCategory.unit_tensor (R := K)
      (OpenClosed.empty K d L))
  have hX : ClosedIso (tensorObj X X) X := by
    have := closedIso_roofOpen K d L (OpenBoundary.empty L).1 (OpenBoundary.empty L).1
    rwa [h] at this
  obtain ⟨φ, hφ⟩ := hX
  let F := DGPullback.sndFunctor (toFlags K d L) (forgetStructures K d L)
  have h₁ : IsSelfUnit (R := K) ((roofCells K d L).obj X) := isSelfUnit_unit
  have h₂ : IsSelfUnit (R := K) (F.obj X) := isSelfUnit_unit
  exact ⟨φ, hφ, fun f =>
    ⟨DGPullback.hom_ext ((bijective_map_openInclusion K d L _ _).1 (h₁.map_natural _ hφ f).1)
      (h₂.map_natural _ hφ f).1,
    DGPullback.hom_ext ((bijective_map_openInclusion K d L _ _).1 (h₁.map_natural _ hφ f).2)
      (h₂.map_natural _ hφ f).2⟩⟩

/-- The resolution of the circle comes from the roof. -/
theorem exists_map_closedResolution : ∃ X : TwistedComplexes.{u} K (Roof K d L),
    (∃ r, Twisted.HasRank X r) ∧
      ClosedIso ((TwistedComplexes.map (roofCells K d L)).obj X) (closedResolution K d L) := by
  obtain ⟨X, hX, e, he⟩ := Twisted.exists_iso_image (F := Shifted.map (roofCells K d L).toFunctor)
    (fun X Y => AnnulusFreeness.isHomologyIso_smul (signUnit K Y.shift)
      (isQuasiFullyFaithful_roofCells K d L X.obj Y.obj)) hasRank_closedResolution fun i =>
        ⟨⟨roofObj K d ⟨_, hasOpenSummands_closedResolution i⟩, _⟩, rfl⟩
  exact ⟨X, hX, e, he⟩

end FurtherNotions.OpenClosedModuli
