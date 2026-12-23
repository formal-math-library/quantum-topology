import Canon.ClassicalLanglands.SquareRootDet
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BorelInduction
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunInducedClass
import Canon.Lemmas.ClassicalLanglands.SquareRoot.FibreClass
import Canon.Lemmas.FurtherNotions.NormalisedDeterminant

/-!
# The determinant bundle on the fibres over `Bun_T`

For a reductive group with a Borel subgroup `B` and maximal torus `T` the determinant bundle `det_G`
becomes on `Bun_B` the inverse image of its restriction to `Bun_T`. So it is constant on the fibre
`Bun_{N,F}` of `Bun_B → Bun_T` at a torus bundle `F`, with the value of the restriction at `F`.

## Main statements

* `FurtherNotions.nonempty_detAdjoint_bunInduced_iso`, `FurtherNotions.nonempty_detAdjoint_fibre_iso`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra AlgebraicGeometry.StackModule
open AlgebraicGeometry.DetCohomology (exists_isNaturalMultiplicativity)

namespace FurtherNotions

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (hH : IsReductive k H)
  (P : BorelTorus k H X) (C : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve C.hom]
  {L : C.left.Modules} (hL : L.IsVectorBundle)

include hH in
/-- On `Bun_B` the determinant bundle and its restriction to `Bun_T` have the same class. -/
theorem groupHom_class_detAdjoint :
    BorelTorus.groupHom P C (Bun.isLineBundle_normalisedDet (adjointComodule k H) hL).class =
      BorelTorus.torusHom P C (Bun.isLineBundle_normalisedDet
        ((adjointComodule k H).restrict P.torus.toCoalgHom) hL).class := by
  obtain ⟨μ, hμ⟩ := exists_isNaturalMultiplicativity C.hom
  rw [NormalisedDet.class_eq_repClass hL, NormalisedDet.class_eq_repClass hL]
  exact P.eq_map_restrict (BorelTorus.torusHom P C)
    (fun V => BorelTorus.groupHom P C (Bun.repClass C hL V))
    (fun W => BorelTorus.borelHom P C (Bun.repClass C hL W)) (Bun.repClass C hL)
    (fun S hS => (congrArg _ (Bun.repClass_eq_mul hL hμ S hS)).trans (map_mul _ _ _))
    (Bun.repClass_eq_mul hL hμ) (BorelTorus.groupClass_eq_borelClass P C hL)
    (fun W hW => BorelTorus.borelClass_eq_torusHom P C hL (P.injective_torusRadical hH) W hW)
    (adjointComodule k H)

include hH in
/-- On `Bun_B` the determinant bundle is the inverse image of its restriction to `Bun_T`. -/
theorem nonempty_detAdjoint_bunInduced_iso :
    Nonempty ((Bun.detAdjoint H C).pullback
        (BorelTorus.BunInduced.toBunGroupOverTorus (P := P)) ≅
      (P.detRestriction C).pullback BorelTorus.BunInduced.toBunTorus) :=
  mk_eq_mk_iff.1 (Units.ext_iff.1 (groupHom_class_detAdjoint hH P C
    (Scheme.Modules.isInvertible_unit C.left).isVectorBundle))

/-- The value of a module on `Bun_G` at a bundle on the curve is quasi-coherent on the point. -/
instance isQuasicoherent_obj_ofTorsor {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    (M : StackModule (Bun.toBase (C := C) (G := G))) (F : SchemeTorsor G C) :
    SheafOfModules.IsQuasicoherent (R := (Spec (CommRingCat.of k)).ringCatSheaf)
      (M.obj (Bun.ofTorsor F)) :=
  M.isQuasicoherent _

include hH in
/-- On the fibre of `Bun_B → Bun_T` at `F` the determinant bundle is constant, with fibre the value
at `F` of its restriction to `Bun_T`. -/
theorem nonempty_detAdjoint_fibre_iso (F : SchemeTorsor P.torusGroup C) :
    Nonempty ((Bun.detAdjoint H C).pullback (BorelTorus.BunFibreInduced.toBunGroup P F) ≅
      StackModule.const _ ((P.detRestriction C).obj (Bun.ofTorsor F))) := by
  have hO := (Scheme.Modules.isInvertible_unit C.left).isVectorBundle
  let lG := Bun.isLineBundle_normalisedDet (adjointComodule k H) (C := C) hO
  let lT := Bun.isLineBundle_normalisedDet ((adjointComodule k H).restrict P.torus.toCoalgHom)
    (C := C) hO
  let M := (P.detRestriction C).obj (Bun.ofTorsor F)
  have hM : Scheme.Modules.IsLocallyFreeOfRank 1 M := lT.isLocallyFree _
  let π₁ : BorelTorus.BunFibreInduced P F ⥤ BorelTorus.BunInduced P C :=
    Limits.CategoricalPullback.π₁ _ _
  refine (StackModule.nonempty_pullback_iso_congr _
    (BorelTorus.BunFibreInduced.toBunGroupOverTorus_eq P F).symm (StackModule.const · M)).2 ?_
  exact nonempty_pullback_of_class_eq lG π₁ BorelTorus.BunInduced.toBunGroupOverTorus
    (isLineBundle_const _ hM) ((congrArg _ (groupHom_class_detAdjoint hH P C hO)).trans
      (BorelTorus.pullback_class_fibre_eq_constClass hH F lT hM (Iso.refl _)))

end FurtherNotions
