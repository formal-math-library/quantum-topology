/-
The obstruction spaces of stable maps as the cohomology of curves, for isomorphisms of curves.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.ResiduePullback
import Canon.Lemmas.GromovWitten.PointSurface.CohomologyResidues
import Canon.Lemmas.GromovWitten.PointSurface.LinePullback
import Canon.Lemmas.GromovWitten.PointSurface.StableMaps
import Canon.Lemmas.GromovWitten.VirtualClass.Obstruction

/-!
# The obstruction spaces of stable maps and isomorphisms of curves

Let `φ` be a morphism from a complex curve `X` to the projective line whose map of complex points is
a stable map `f` of a nodal Riemann surface.  By residues the fibre of the obstruction bundle at `f`
is `H¹(X, φ^* O(-1))`, in one way.  An isomorphism of curves over the projective line acts on the
cohomology as it does on the fibres.

## Main definitions

* `GromovWitten.FixedMaps.StableMap.IsPointMap.obstructionEquiv`: the identification.

## Main results

* `GromovWitten.FixedMaps.StableMap.IsPointMap.existsUnique_obstructionEquiv`
* `GromovWitten.FixedMaps.StableMap.IsPointMap.obstructionEquiv_lineCohomologyMap`
-/

open CategoryTheory AlgebraicGeometry Function Set StableMappingClass.Moduli FurtherNotions.StableMap
open AlgebraicGeometry.Scheme.ValuedPoints (evalOrZero)
open FurtherTheory (AnalyticPoints.map)
open FurtherTheory.AnalyticPoints (map_mem_pointsIn)
open GromovWitten.IsPointSurface (HasResidues)
open RiemannSurface (Biholomorph branches)
open StatementNotions StatementNotions.SchemePoints
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps.StableMap

variable {g d : ℕ} {X X' : Over (Spec (CommRingCat.of ℂ))} {φ : X ⟶ projectiveLine ℂ}
  {φ' : X' ⟶ projectiveLine ℂ} {f f' : StableMap g 0 d} {q : f.curve.carrier → analyticPoints X}
  {q' : f'.curve.carrier → analyticPoints X'} [IsProper X.hom] [IsProper X'.hom]
  [HasDerivedCategory.{1} X.left.Modules] [HasDerivedCategory.{1} X'.left.Modules]
  [HasDerivedCategory.{1} (ModuleCat.{0} ℂ)] (hX : ∀ x, HasAxesChart X.hom x)
  (hX' : ∀ x, HasAxesChart X'.hom x)

include hX in
/-- **The obstruction spaces of the stable maps of nodal Riemann surfaces are those of curves**: for
the map `f` of the complex points of a morphism `φ` from `X` to the projective line there is one
identification with `H¹(X, φ^* O(-1))` by the sums of the residues. -/
theorem IsPointMap.existsUnique_obstructionEquiv (h : IsPointMap φ f q) :
    ∃! E : Scheme.Modules.cohomologyModule X.hom (pullbackTautologicalLine φ.left) 1 ≃ₗ[ℂ]
        f.Obstruction, ∀ U V, (∀ x ∈ branches f.curve.node, q x ∈ pointsIn V) →
          HasResidues q E U V :=
  IsPointSurface.existsUnique_cohomologyEquiv hX h.isPointSurface h.map_apply f.mdifferentiable

/-- The identification of `H¹(X, φ^* O(-1))` with the fibre of the obstruction bundle, by the sums
of the residues. -/
def IsPointMap.obstructionEquiv (h : IsPointMap φ f q) :
    Scheme.Modules.cohomologyModule X.hom (pullbackTautologicalLine φ.left) 1 ≃ₗ[ℂ] f.Obstruction :=
  (h.existsUnique_obstructionEquiv hX).choose

/-- The values of the Čech classes. -/
theorem IsPointMap.hasResidues_obstructionEquiv (h : IsPointMap φ f q) {V : X.left.Opens}
    (hV : ∀ x ∈ branches f.curve.node, q x ∈ pointsIn V) (U : X.left.Opens) :
    HasResidues q (h.obstructionEquiv hX) U V :=
  (h.existsUnique_obstructionEquiv hX).choose_spec.1 U V hV

/-- **The identification is natural** in isomorphisms of curves over the projective line. -/
theorem IsPointMap.obstructionEquiv_lineCohomologyMap (h : IsPointMap φ f q)
    (h' : IsPointMap φ' f' q') (e : X ≅ X') (he : e.hom ≫ φ' = φ)
    {b : Biholomorph f.curve.carrier f'.curve.carrier} (hb : IsIso f f' b)
    (hq : ∀ x, q' (b.toEquiv x) = AnalyticPoints.map e.hom (q x))
    (v : Scheme.Modules.cohomologyModule X'.hom (pullbackTautologicalLine φ'.left) 1)
    (θ : lineForms f'.curve.node f'.toFun 1) :
    h.obstructionEquiv hX (lineCohomologyMap e.hom he v) (hb.pullForms 1 θ) =
      h'.obstructionEquiv hX' v θ := by
  have : X.left.IsSeparated := Scheme.Modules.isSeparated_of_spec X.hom
  have : X'.left.IsSeparated := Scheme.Modules.isSeparated_of_spec X'.hom
  have := isQuasicoherent_pullbackTautologicalLine φ.left
  have := isQuasicoherent_pullbackTautologicalLine φ'.left
  let _ := Scheme.Modules.sectionsModuleOver X.hom (pullbackTautologicalLine φ.left)
  let _ := Scheme.Modules.sectionsModuleOver X'.hom (pullbackTautologicalLine φ'.left)
  obtain ⟨U, V, hU, hV, hUV, hn⟩ := h'.isPointSurface.exists_isAffineOpen_cover hX'
  have hn' : ∀ x ∈ branches f'.curve.node, q' x ∈ pointsIn V := by
    rintro _ (⟨k, rfl⟩ | ⟨k, rfl⟩)
    exacts [hn _ ⟨(k, false), rfl⟩, hn _ ⟨(k, true), rfl⟩]
  obtain ⟨v, rfl⟩ := (Scheme.Modules.cohomologyOneEquivTwoCech X'.hom _ hU hV hUV).surjective v
  obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  have hUV' : e.hom.left ⁻¹ᵁ U ⊔ e.hom.left ⁻¹ᵁ V = ⊤ := by
    rw [← e.hom.left.preimage_sup, hUV, e.hom.left.preimage_top]
  have : CategoryTheory.IsIso e.hom.left :=
    inferInstanceAs (CategoryTheory.IsIso ((Over.forget _).map e.hom))
  have hU' := hU.preimage e.hom.left
  have hV' := hV.preimage e.hom.left
  have hqV (x) : q x ∈ pointsIn (e.hom.left ⁻¹ᵁ V) ↔ q' (b.toEquiv x) ∈ pointsIn V := by
    rw [hq, map_mem_pointsIn]
  have hfin : {y | q' y ∉ pointsIn (U ⊓ V)}.Finite :=
    ((h'.isPointSurface.finite_notMem_pointsIn hX' hV hUV).union
      (h'.isPointSurface.finite_notMem_pointsIn hX' hU ((sup_comm _ _).trans hUV))).subset
        fun x hx => or_iff_not_and_not.2 fun h' =>
          hx ((pointsIn_inf _ _).ge (h'.imp not_not.1 not_not.1))
  have hs := h'.isPointSurface.sectionValues_mem h'.map_apply hX' hfin (fun _ hy => not_not.1 hy) s
  rw [lineCohomologyMap_cohomologyOneEquivTwoCech e.hom he hU hV hUV hU' hV' hUV']
  refine (h.hasResidues_obstructionEquiv hX (fun x hx => (hqV x).2 (hn' _ (hb.mem_branches_iff.2
    hx))) _ hU' hV' hUV' _ _).trans (Eq.trans ?_
      (h'.hasResidues_obstructionEquiv hX' hn' U hU hV hUV s θ).symm)
  have h1 : sectionValues (φ := φ) (U := e.hom.left ⁻¹ᵁ (U ⊓ V)) q
      ((tautologicalPullbackHom (congrArg CommaMorphism.left he)).app (U ⊓ V) s) =
        fun β x => sectionValues q' s β (b.toEquiv x) := by
    rw [sectionValues_tautologicalPullbackHom]
    exact funext fun β => funext fun x => congrArg (evalOrZero (frameCoefficient s β)) (hq x).symm
  have h2 : BijOn b.toEquiv {x | q x ∉ pointsIn (e.hom.left ⁻¹ᵁ V)} {y | q' y ∉ pointsIn V} :=
    b.toEquiv.bijOn fun x => not_congr (hqV x).symm
  refine finsum_mem_eq_of_bijOn b.toEquiv h2 fun x hx => ?_
  have h3 := hb.residueAt_lineProduct hs θ (x := x) fun hx' => hx ((hqV x).2 (hn' _
    (hb.mem_branches_iff.2 hx')))
  rw [← h1] at h3
  exact h3

end GromovWitten.FixedMaps.StableMap
