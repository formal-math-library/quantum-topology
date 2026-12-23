/-
The complex points of an affine scheme are the homomorphisms from its functions to ℂ.
-/
import Canon.Lemmas.AlgebraicGeometry.HolomorphicExtension.NaturalTopology
import Canon.Lemmas.FurtherTheory.AnalyticPoints

/-!
# The points of affine schemes

The points of an affine open have the topology of pointwise convergence of the functions on it.  So
the complex points of the spectrum of an algebra `A` are the homomorphisms from `A` to `ℂ`, with the
topology of pointwise convergence.

## Main definitions

* `FurtherTheory.AnalyticPoints.openHomeomorph`: the complex points of an affine open.
* `FurtherTheory.AnalyticPoints.specHomeomorph A`: the complex points of the spectrum of `A`.
-/

universe u

open CategoryTheory AlgebraicGeometry StatementNotions.SchemePoints
open Topology (IsInducing)

noncomputable section

namespace FurtherTheory.AnalyticPoints

/-- The points of an affine open have the topology of pointwise convergence of the functions. -/
theorem isInducing_evalHom {K : Type u} [Field K] [TopologicalSpace K] [IsTopologicalDivisionRing K]
    [T1Space K] {X : Over (Spec (CommRingCat.of K))} {U : X.left.Opens} (hU : IsAffineOpen U) :
    IsInducing fun (p : pointsIn U) (f : Γ(X.left, U)) => evalHom p.1 p.2 f := by
  let π : MvPolynomial Γ(X.left, U) K →+* Γ(X.left, U) := MvPolynomial.eval₂Hom (constHom U) id
  have hπ (f : Γ(X.left, U)) : π (MvPolynomial.X f) = f := MvPolynomial.eval₂Hom_X' _ _ _
  have h := IsInducing.subtypeVal.comp (chart hU (fun f => ⟨_, hπ f⟩)
    (RingHom.ext fun c => MvPolynomial.eval₂Hom_C (constHom U) id c)).isInducing
  convert h using 3 with p f
  exact (congrArg (evalHom p.1 p.2) (hπ f)).symm

attribute [local instance] Algebra.pointTopology

variable {X : Over (Spec (CommRingCat.of ℂ))} {U : X.left.Opens}

/-- The complex points of an affine open are the homomorphisms of its functions to `ℂ`, with the
topology of pointwise convergence. -/
def openHomeomorph [Algebra ℂ Γ(X.left, U)] (hU : IsAffineOpen U)
    (hA : algebraMap ℂ Γ(X.left, U) = constHom U) : pointsIn U ≃ₜ (Γ(X.left, U) →ₐ[ℂ] ℂ) :=
  have h (χ : Γ(X.left, U) →ₐ[ℂ] ℂ) : (χ : Γ(X.left, U) →+* ℂ).comp (constHom U) = RingHom.id ℂ :=
    hA ▸ χ.comp_algebraMap
  Equiv.toHomeomorphOfIsInducing
    { toFun p := ⟨evalHom p.1 p.2, fun c => by
        rw [hA]
        exact DFunLike.congr_fun (evalHom_comp_constHom p.1 p.2) c⟩
      invFun χ := ⟨pointOfHom hU χ (h χ), pointOfHom_mem hU χ (h χ)⟩
      left_inv p := Subtype.ext (toHom_injective (eq_specMap_evalHom hU p.1 p.2))
      right_inv χ := AlgHom.coe_ringHom_injective
        (evalHom_pointOfHom hU χ (h χ) (pointOfHom_mem hU χ (h χ))) }
    (IsInducing.of_comp_iff (g := fun (χ : Γ(X.left, U) →ₐ[ℂ] ℂ) f => χ f) ⟨rfl⟩ |>.1
      (isInducing_evalHom hU))

variable (A : Type) [CommRing A] [Algebra ℂ A]

/-- The value of a function on the spectrum of `A` at a complex point. -/
theorem evalHom_spec (p : analyticPoints (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))))
    (f : Γ(Spec (CommRingCat.of A), ⊤)) : evalHom p (le_preimage_top_of p) f =
      (Spec.preimage p.1).hom ((Scheme.ΓSpecIso (CommRingCat.of A)).hom f) := by
  have e := congrArg (fun ψ => ψ.hom f) (Scheme.ΓSpecIso_naturality (Spec.preimage p.1))
  rw [Spec.map_preimage] at e
  exact (congrArg (fun ψ => (ψ ≫ (Scheme.ΓSpecIso (.of ℂ)).hom).hom f)
    (Scheme.Hom.appLE_eq_app (toHom p))).trans e

/-- The complex points of the spectrum of an algebra are its homomorphisms to `ℂ`, with the topology
of pointwise convergence. -/
def specHomeomorph : analyticPoints (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))) ≃ₜ
    (A →ₐ[ℂ] ℂ) :=
  Equiv.toHomeomorphOfIsInducing
    { toFun p := ⟨(Spec.preimage p.1).hom, fun c => by
        have h : Spec.map (CommRingCat.ofHom (algebraMap ℂ A) ≫ Spec.preimage (toHom p)) =
            Spec.map (𝟙 (CommRingCat.of ℂ)) := by
          rw [Spec.map_comp, Spec.map_preimage, Spec.map_id]
          exact toHom_comp p
        exact congrArg (fun ψ => ψ.hom c) (Spec.map_injective h)⟩
      invFun χ := ⟨Spec.map (CommRingCat.ofHom χ), by
        show Spec.map _ ≫ Spec.map _ = Spec.map _
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, χ.comp_algebraMap]⟩
      left_inv p := toHom_injective (Spec.map_preimage _)
      right_inv χ := AlgHom.coe_ringHom_injective
        (congrArg CommRingCat.Hom.hom (Spec.preimage_map (CommRingCat.ofHom (χ : A →+* ℂ)))) }
    (by
      let ε := (Scheme.ΓSpecIso (CommRingCat.of A)).commRingCatIsoToRingEquiv.toEquiv
      have h := (isInducing_evalHom (X := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ A))))
        (isAffineOpen_top (Spec (CommRingCat.of A)))).comp
          ((Homeomorph.setCongr pointsIn_top).trans (Homeomorph.Set.univ _)).symm.isInducing
      refine IsInducing.of_comp_iff (g := fun (χ : A →ₐ[ℂ] ℂ) a => χ a) ⟨rfl⟩ |>.1 <|
        IsInducing.of_comp_iff (Homeomorph.piCongrLeft (Y := fun _ => ℂ) ε).symm.isInducing |>.1 ?_
      refine Eq.subst (motive := IsInducing) ?_ h
      exact funext fun p => funext fun f => evalHom_spec A p f)

end FurtherTheory.AnalyticPoints
