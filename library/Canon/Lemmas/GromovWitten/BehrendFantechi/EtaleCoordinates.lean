/-
Étale coordinates at the smooth points of the fibres of a family of stable maps.
-/
import Canon.Lemmas.AlgebraicGeometry.EtaleDiagonal
import Canon.Lemmas.GromovWitten.BehrendFantechi.AlgebraicFamily
import Canon.Lemmas.GromovWitten.PointSurface.LineSections

/-!
# Étale coordinates of a family of stable maps

Near a point of a fibre that is no node the total space of a family of stable maps has a regular
function by which it is étale over the affine line over the base.

## Main results

* `GromovWitten.IsFibreCoordinate.exists_etale`: a coordinate of a fibre is étale over the line.
* `GromovWitten.FixedMaps.StableMap.IsPointMap.exists_etale_coordinate`: the function.
-/

open CategoryTheory AlgebraicGeometry Topology FurtherTheory.AnalyticPoints
open RiemannSurface (branches)
open Scheme.Modules (baseToSections baseToSections_res)
open StatementNotions.GromovWitten (IsStableFamily)
open StatementNotions.SchemePoints

noncomputable section

namespace GromovWitten

attribute [local instance] Algebra.pointTopology RingHom.ker_isPrime

variable {A : Type} [CommRing A] [Algebra ℂ A]

/-- A coordinate of a fibre of a flat family is étale over the line near the point. -/
theorem IsFibreCoordinate.exists_etale {R : Type} [CommRing R] [Algebra A R] [Algebra ℂ R]
    [IsScalarTower ℂ A R] [Module.Flat A R] [Algebra.FinitePresentation A R] {x : R →ₐ[ℂ] ℂ} {s : R}
    (h : IsFibreCoordinate A x s) : ∃ u : R, x u ≠ 0 ∧ ∀ (S : Type) [CommRing S] [Algebra R S]
      [IsLocalization.Away u S], (Polynomial.eval₂RingHom ((algebraMap R S).comp (algebraMap A R))
        (algebraMap R S s)).Etale := by
  let _ := (Polynomial.aeval s : Polynomial A →ₐ[A] R).toAlgebra
  have : IsScalarTower A (Polynomial A) R :=
    .of_algebraMap_eq fun a => (Polynomial.aeval_C s a).symm
  have := h.isEtaleAt (Polynomial.aeval_X s)
  have : Algebra.FinitePresentation (Polynomial A) R :=
    .of_restrict_scalars_finitePresentation A (Polynomial A) R
  obtain ⟨u, hu, hS⟩ := Algebra.exists_etale_of_isEtaleAt (R := Polynomial A) (RingHom.ker x)
  refine ⟨u, hu, fun S _ _ _ => ?_⟩
  let _ : Algebra (Polynomial A) S :=
    ((algebraMap R S).comp (algebraMap (Polynomial A) R)).toAlgebra
  have : IsScalarTower (Polynomial A) R S := .of_algebraMap_eq fun _ => rfl
  have hS' : Algebra.Etale (Polynomial A) S := .of_equiv
    ((IsLocalization.algEquiv (.powers u) (Localization.Away u) S).restrictScalars (Polynomial A))
  have e : algebraMap (Polynomial A) S =
      Polynomial.eval₂RingHom ((algebraMap R S).comp (algebraMap A R)) (algebraMap R S s) :=
    Polynomial.ringHom_ext
      (fun a => (congrArg (algebraMap R S) (Polynomial.aeval_C s a)).trans (by simp))
      ((congrArg (algebraMap R S) (Polynomial.aeval_X s)).trans (by simp))
  exact e ▸ RingHom.etale_algebraMap.2 hS'

namespace FixedMaps.StableMap

variable {C : Scheme.{0}} {π : C ⟶ Spec (CommRingCat.of A)} {f : C ⟶ (projectiveLine ℂ).left}
  {g d : ℕ}

/-- **Étale coordinates.**  At a point of the domain of the map of a fibre that is no branch of a
node the total space has a function that is étale over the affine line over the base, in an affine
part on which the frame of the tautological line bundle is defined. -/
theorem IsPointMap.exists_etale_coordinate (h : IsStableFamily π f g d) (hd : 0 < d)
    {p : A →ₐ[ℂ] ℂ} {F : StableMap g 0 d} {q : F.curve.carrier → _}
    (hq : IsPointMap (lineHom (fibreMap π f p)) F q) {y : F.curve.carrier}
    (hy : y ∉ branches F.curve.node) {b : Bool} (hb : F.toFun y ≠ framePole b) :
    ∃ (V : C.Opens) (T : Γ(C, V)), IsAffineOpen V ∧ V ≤ f ⁻¹ᵁ standardChart ℂ (cond b 1 0) ∧
      map (fibreInclusion (isPullback_fibre h p)) (q y) ∈ pointsIn (X := totalSpace π) V ∧
        (Polynomial.eval₂RingHom (baseToSections π V).hom T).Etale := by
  have hW := map_mem_pointsIn.1 (map_lineProjection h hq y ▸ lineSphere_mem_pointsIn_iff.2 hb)
  obtain ⟨U, hU, hyU, hUW⟩ := exists_isAffineOpen_mem_and_subset (X := C) (mem_pointsIn_iff.1 hW)
  replace hyU : map (fibreInclusion (isPullback_fibre h p)) (q y) ∈
    pointsIn (X := totalSpace π) U := mem_pointsIn_iff.2 hyU
  let _ : Algebra A Γ(C, U) := (baseToSections π U).hom.toAlgebra
  let ι : Algebra ℂ Γ(C, U) := (constHom (X := totalSpace π) U).toAlgebra
  have : IsScalarTower ℂ A Γ(C, U) := .of_algebraMap_eq' (constHom_eq_comp π U)
  have hk : hU.fromSpec ≫ π = Spec.map (CommRingCat.ofHom (algebraMap A Γ(C, U))) :=
    hU.fromSpec_comp_eq
  obtain ⟨_, _⟩ := flat_and_finitePresentation h hU.fromSpec hk
  let e : pointsIn (X := totalSpace π) U ≃ₜ (Γ(C, U) →ₐ[ℂ] ℂ) :=
    @openHomeomorph (totalSpace π) U ι hU rfl
  have he (x : pointsIn (X := totalSpace π) U) (f : Γ(C, U)) : e x f = evalHom x.1 x.2 f := rfl
  obtain ⟨s, hs⟩ := hq.exists_isFibreCoordinate h hd hU.fromSpec hk (isOpen_pointsIn _) e
    (fun x => AlgHom.ext fun a => (he x _).trans (evalHom_appLE π x.2 a))
    subset_rfl (fun s => ⟨s, fun x => (he x s).trans
      (StatementNotions.evalOrZero_of_mem (X := totalSpace π) s x.2).symm⟩)
    (mt (F.curve.mem_branchSet_iff_exists_pair.trans mem_branches_iff.symm).1 hy) hyU
  obtain ⟨u, hu, hS⟩ := hs.exists_etale
  rw [he ⟨_, hyU⟩ u] at hu
  have hV := (mem_pointsIn_basicOpen (X := totalSpace π) hU u _ hyU).2 hu
  refine ⟨C.basicOpen u, C.presheaf.map (homOfLE (C.basicOpen_le u)).op s, hU.basicOpen u,
    (C.basicOpen_le u).trans hUW, hV, ?_⟩
  have := hU.isLocalization_basicOpen u
  have h1 := hS Γ(C, C.basicOpen u)
  have h2 : (algebraMap Γ(C, U) Γ(C, C.basicOpen u)).comp (algebraMap A Γ(C, U)) =
      (baseToSections π (C.basicOpen u)).hom := RingHom.ext fun a =>
    baseToSections_res π (C.basicOpen_le u) a
  rw [h2] at h1
  exact h1

end FixedMaps.StableMap

end GromovWitten
