import Canon.AlgebraicGeometry.CharacterVariety.Basic
import Canon.ChainFactorization.ClassicalCharacterVariety
import Canon.Other.Proofs.Lemmas.CharacterVariety.RepresentationAlgebra

/-!
# Conjugation of the representations of a surface group

For a group `Γ` and an affine group with the ring of functions `H`, the functions on the
homomorphisms of `Γ` into the affine group are the algebra `Canon.HomAlgebra ℂ H Γ` of the proofs.
For the group of a closed surface this is the official ring `RepRing H g`.  A point `p` of the
affine group over an algebra `R` sends a function `a` to the function `ρ ↦ a (p⁻¹ ρ p)` in the
proofs, which is `Canon.HomAlgebra.conjMap p a`.  The official coaction `conjAction H g` sends it to
the function `(ρ, h) ↦ a (h ρ h⁻¹)`, and its value at `h = p⁻¹` is the function of the proofs.

## Main results

* `Published3.Links.SurfaceReps.ringEquiv`: the two algebras are isomorphic.
* `Published3.Links.SurfaceReps.conjMap_ringEquiv`: the two coactions agree.
-/

noncomputable section

namespace Published3.Links.SurfaceReps

open AffineGroup ChainFactorization.ClassicalCharacterVariety TensorProduct

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] {g : ℕ}

/-- Maps out of the official ring of representations are equal when they agree on the tautological
representation. -/
theorem repRing_algHom_ext {A : Type*} [CommRing A] [Algebra ℂ A] {φ ψ : RepRing H g →ₐ[ℂ] A}
    (h : ∀ i, Points.map φ (repPoint H g i) = Points.map ψ (repPoint H g i)) : φ = ψ :=
  Ideal.Quotient.algHom_ext _ (PiTensorProduct.algHom_ext fun i => AlgHom.ext fun x =>
    congrArg (fun p : Points ℂ H A => p.hom x) (h i))

/-- A homomorphism of the surface group sends the standard generators to a tuple whose product of
commutators is trivial. -/
theorem commutatorProduct_hom {G : Type*} [Group G] (ρ : SurfaceGroup g →* G) :
    commutatorProduct (fun i : Loops g => ρ (PresentedGroup.of i)) = 1 := by
  rw [← map_commutatorProduct ρ PresentedGroup.of, ← map_one ρ]
  exact congrArg ρ ((map_commutatorProduct (PresentedGroup.mk {SurfaceGroup.relator g})
    FreeGroup.of).symm.trans (PresentedGroup.one_of_mem rfl))

/-- The points of the affine group are those of the proofs. -/
def pointsEquiv (H : Type) [CommRing H] [HopfAlgebra ℂ H] (R : CommAlgCat.{0} ℂ) :
    Points ℂ H R ≃* (Canon.affineGroupPoints ℂ H).obj R where
  toFun p := p
  invFun p := p
  map_mul' _ _ := rfl

variable (H g) in
/-- The universal homomorphism of the surface group for the proofs. -/
def universal : SurfaceGroup g →* Points ℂ H (Canon.HomAlgebra ℂ H (SurfaceGroup g)) :=
  (pointsEquiv H (Canon.HomAlgebra.alg ℂ H (SurfaceGroup g))).symm.toMonoidHom.comp
    Canon.HomAlgebra.universal

variable (H g) in
/-- The tautological representation over the official ring as a homomorphism. -/
def tautological : SurfaceGroup g →* Points ℂ H (RepRing H g) :=
  PresentedGroup.toGroup (f := repPoint H g) (by
    rintro _ rfl
    refine (map_commutatorProduct (FreeGroup.lift (repPoint H g)) FreeGroup.of).trans ?_
    simp only [FreeGroup.lift_apply_of]
    exact commutatorProduct_repPoint)

theorem tautological_of (i : Loops g) :
    tautological H g (PresentedGroup.of i) = repPoint H g i :=
  PresentedGroup.toGroup.of _

/-- The official map out of the ring of representations for the universal homomorphism. -/
def toHomAlgebra : RepRing H g →ₐ[ℂ] Canon.HomAlgebra ℂ H (SurfaceGroup g) :=
  repLift (fun i => universal H g (PresentedGroup.of i)) (commutatorProduct_hom _)

theorem map_toHomAlgebra_repPoint (i : Loops g) :
    Points.map toHomAlgebra (repPoint H g i) = universal H g (PresentedGroup.of i) :=
  map_framedLift_universalPoint (fun i => universal H g (PresentedGroup.of i)) i

theorem map_toHomAlgebra_tautological (γ : SurfaceGroup g) :
    Points.map toHomAlgebra (tautological H g γ) = universal H g γ := by
  refine DFunLike.congr_fun (f := (Points.map toHomAlgebra).comp (tautological H g))
    (PresentedGroup.ext fun i => ?_) γ
  rw [MonoidHom.comp_apply, tautological_of, map_toHomAlgebra_repPoint]

/-- The map of the proofs out of their algebra for the tautological representation. -/
def ofHomAlgebra : Canon.HomAlgebra ℂ H (SurfaceGroup g) →ₐ[ℂ] RepRing H g :=
  Canon.HomAlgebra.lift (R := CommAlgCat.of ℂ (RepRing H g))
    ((pointsEquiv H _).toMonoidHom.comp (tautological H g))

theorem map_ofHomAlgebra_universal (γ : SurfaceGroup g) :
    Points.map ofHomAlgebra (universal H g γ) = tautological H g γ :=
  Canon.HomAlgebra.map_lift_universal (R := CommAlgCat.of ℂ (RepRing H g))
    ((pointsEquiv H _).toMonoidHom.comp (tautological H g)) γ

variable (H g) in
/-- **The functions on the representations of a surface group.**  The algebra of the proofs is the
official one. -/
def ringEquiv : RepRing H g ≃ₐ[ℂ] Canon.HomAlgebra ℂ H (SurfaceGroup g) :=
  AlgEquiv.ofAlgHom toHomAlgebra ofHomAlgebra
    (Canon.HomAlgebra.algHom_ext fun γ x => congrArg (fun p : Points ℂ H _ => p.hom x)
      ((congrArg (Points.map toHomAlgebra) (map_ofHomAlgebra_universal γ)).trans
        (map_toHomAlgebra_tautological (H := H) γ)))
    (repRing_algHom_ext fun i => by
      rw [Points.map_comp, map_toHomAlgebra_repPoint, map_ofHomAlgebra_universal, tautological_of,
        Points.map_id])

/-- **Conjugation.**  The coaction of the proofs at a point `p` is the value at `p⁻¹` of the
official coaction. -/
theorem conjMap_ringEquiv {R : CommAlgCat.{0} ℂ} (p : Points ℂ H R) (f : RepRing H g) :
    Canon.HomAlgebra.conjMap (pointsEquiv H R p) (ringEquiv H g f) =
      Algebra.TensorProduct.map p⁻¹.hom (ringEquiv H g).toAlgHom
        (Algebra.TensorProduct.comm ℂ _ _ (conjAction H g f)) := by
  let T : RepRing H g ⊗[ℂ] H →ₐ[ℂ] R ⊗[ℂ] Canon.HomAlgebra ℂ H (SurfaceGroup g) :=
    (Algebra.TensorProduct.map p⁻¹.hom (ringEquiv H g).toAlgHom).comp
      (Algebra.TensorProduct.comm ℂ _ _).toAlgHom
  let C : Canon.HomAlgebra ℂ H (SurfaceGroup g) →ₐ[ℂ]
      R ⊗[ℂ] Canon.HomAlgebra ℂ H (SurfaceGroup g) :=
    Canon.HomAlgebra.conjMap (pointsEquiv H R p)
  have h₁ (γ : SurfaceGroup g) : Points.map C (universal H g γ) =
      (Points.map Algebra.TensorProduct.includeLeft p)⁻¹ *
        Points.map Algebra.TensorProduct.includeRight (universal H g γ) *
          Points.map Algebra.TensorProduct.includeLeft p :=
    (Canon.HomAlgebra.map_lift_universal _ γ).trans
      (Canon.HomAlgebra.conjugate_apply (pointsEquiv H R p) γ)
  have h₂ : Points.map T (conjugator H g) = (Points.map Algebra.TensorProduct.includeLeft p)⁻¹ := by
    rw [← map_inv]
    refine Points.ext fun x => ?_
    simp [T, conjugator]
  have h₃ (i : Loops g) :
      Points.map T (Points.map Algebra.TensorProduct.includeLeft (repPoint H g i)) =
        Points.map Algebra.TensorProduct.includeRight (universal H g (PresentedGroup.of i)) := by
    rw [← map_toHomAlgebra_repPoint]
    refine Points.ext fun x => ?_
    simp [T, ringEquiv]
  refine DFunLike.congr_fun (f := C.comp (ringEquiv H g).toAlgHom) (g := T.comp (conjAction H g))
    (repRing_algHom_ext fun i => ?_) f
  have h₄ : Points.map (conjAction H g) (repPoint H g i) = conjugatePoint H g i :=
    map_framedLift_universalPoint (conjugatePoint H g) i
  rw [Points.map_comp, Points.map_comp, h₄, conjugatePoint, MulAut.conj_apply, map_mul, map_mul,
    map_inv, h₂, h₃, inv_inv, ← h₁, ← map_toHomAlgebra_repPoint]
  rfl

end Published3.Links.SurfaceReps
