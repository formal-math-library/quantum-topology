/-
The obstruction spaces of stable maps of Riemann surfaces and of curves.
-/
import Canon.Lemmas.GromovWitten.PointSurface.AffineCover
import Canon.Lemmas.GromovWitten.PointSurface.LineCohomology
import Canon.Lemmas.GromovWitten.PointSurface.StableMaps
import Canon.Lemmas.GromovWitten.VirtualClass.Obstruction

/-!
# The obstruction spaces of stable maps

Stable maps of nodal Riemann surfaces to the sphere are those of complex curves to the projective
line.  For such a map `φ` from a curve `X` the fibre of the obstruction bundle is
`H¹(X, φ^* O(-1))`: by residues its elements are linear functionals on the differentials with values
in `φ^* O(1)`.

## Main results

* `GromovWitten.FixedMaps.StableMap.IsPointMap.exists_obstructionEquiv`
-/

open CategoryTheory AlgebraicGeometry Set StableMappingClass.Moduli FurtherNotions.StableMap
open StatementNotions
open StatementNotions.SchemePoints (pointsIn)
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps.StableMap

variable {g d : ℕ} {X : Over (Spec (CommRingCat.of ℂ))} {φ : X ⟶ projectiveLine ℂ}
  {f : StableMap g 0 d} {q : f.curve.carrier → analyticPoints X}

/-- **The obstruction spaces of the stable maps of nodal Riemann surfaces are those of curves**: for
the map `f` of the complex points of a morphism `φ` from `X` to the projective line the space is
`H¹(X, φ^* O(-1))`.  Two affine open sets `U` and `V` cover the curve, such that the class of a
section over `U ⊓ V` has as its values the sums of the residues out of `V`. -/
theorem IsPointMap.exists_obstructionEquiv [IsProper X.hom] (hX : ∀ x, HasAxesChart X.hom x)
    (h : IsPointMap φ f q) [HasDerivedCategory.{1} X.left.Modules]
    [HasDerivedCategory.{1} (ModuleCat.{0} ℂ)] :
    haveI : X.left.IsSeparated := Scheme.Modules.isSeparated_of_spec X.hom
    haveI := isQuasicoherent_pullbackTautologicalLine φ.left
    letI := Scheme.Modules.sectionsModuleOver X.hom (pullbackTautologicalLine φ.left)
    ∃ (U V : X.left.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hUV : U ⊔ V = ⊤)
      (E : Scheme.Modules.cohomologyModule X.hom (pullbackTautologicalLine φ.left) 1 ≃ₗ[ℂ]
        f.Obstruction),
      ∀ (s : Γ(pullbackTautologicalLine φ.left, U ⊓ V)) (θ : lineForms f.curve.node f.toFun 1),
        E (Scheme.Modules.cohomologyOneEquivTwoCech X.hom (pullbackTautologicalLine φ.left) hU hV
          hUV (Submodule.Quotient.mk s)) θ =
            ∑ᶠ x ∈ {x | q x ∉ pointsIn V},
              residueAt (lineProduct f.toFun (sectionValues q s) θ.1) x := by
  have : X.left.IsSeparated := Scheme.Modules.isSeparated_of_spec X.hom
  have := isQuasicoherent_pullbackTautologicalLine φ.left
  obtain ⟨U, V, hU, hV, hUV, hb⟩ := h.isPointSurface.exists_isAffineOpen_cover hX
  have hfin := h.isPointSurface.finite_notMem_pointsIn hX hU (sup_comm U V ▸ hUV)
  obtain ⟨E, hE⟩ := h.isPointSurface.exists_cohomologyEquiv hX h.map_apply f.mdifferentiable hU hV
    hUV (T := hfin.toFinset) (fun x => hfin.mem_toFinset) (disjoint_left.2 fun x hx hxT =>
      hfin.mem_toFinset.1 hxT (hb x (f.curve.mem_branchSet_iff_exists_pair.2
        (mem_branches_iff.1 hx))))
  exact ⟨U, V, hU, hV, hUV, E, fun s θ => (hE s θ).trans
    (finsum_mem_eq_finite_toFinset_sum _ hfin).symm⟩

end GromovWitten.FixedMaps.StableMap
