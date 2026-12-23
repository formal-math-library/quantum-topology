/-
The residues of differentials with values in a line bundle under isomorphisms of stable maps.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.FormNaturality
import Canon.Lemmas.GromovWitten.FixedMaps.PolarSections

/-!
# The residues under isomorphisms of stable maps

Let `f` be a stable map to the sphere.  A meromorphic section of `f^* O(l)` times a differential
with values in `f^* O(-l)` has residues, which isomorphisms of stable maps preserve.

## Main results

* `GromovWitten.FixedMaps.StableMap.IsIso.residueAt_lineProduct`
-/

open Filter Function Set Topology Canon.Models.RiemannSphereOnePoint
open StableMappingClass.Moduli RiemannSurface
open scoped Manifold

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

variable {g n d : ℕ} {f f' : StableMap g n d} {H : Biholomorph f.curve.carrier f'.curve.carrier}

/-- **The residues of a differential with values in a line bundle, times a section, under an
isomorphism** of stable maps. -/
theorem StableMap.IsIso.residueAt_lineProduct (hH : f.IsIso f' H) {l : ℤ}
    {S : Set f'.curve.carrier} {v : Bool → f'.curve.carrier → ℂ}
    (hv : v ∈ polarSections f'.curve.node f'.toFun l S)
    (θ : lineForms f'.curve.node f'.toFun (-l)) {x : f.curve.carrier}
    (hx : x ∉ branches f.curve.node) :
    residueAt (lineProduct f.toFun (fun b y => v b (H.toEquiv y)) (hH.pullForms (-l) θ).1) x =
      residueAt (lineProduct f'.toFun v θ.1) (H.toEquiv x) := by
  let e : atlas ℂ f.curve.carrier := chartMem x
  let e' : atlas ℂ f'.curve.carrier := chartMem (H.toEquiv x)
  have hxe : e.1.symm (e.1 x) = x := e.1.left_inv (mem_chart_source ℂ x)
  have hz : e.1 x ∈ e.1.target := mem_chart_target ℂ x
  have hJ : ∀ w ∈ e.1.target, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (H.toEquiv ∘ e.1.symm) w := fun w hw =>
    (H.mdifferentiable_toFun _).comp w (mdifferentiableAt_atlas_symm e.2 hw)
  have he' : (H.toEquiv ∘ e.1.symm) (e.1 x) ∈ e'.1.source := by
    rw [comp_apply, hxe]
    exact mem_chart_source ℂ _
  have h1 := analyticAt_chart_comp (eventually_of_mem (e.1.open_target.mem_nhds hz) hJ) he'
  have h2 := deriv_chart_comp_ne_zero e.1.open_target hz hJ
    (fun w hw w' hw' h => e.1.symm.injOn hw hw' (H.toEquiv.injective h)) he'
  have h3 := meromorphicAt_lineProduct f'.mdifferentiable.continuous hv θ.2
    (mt hH.mem_branches_iff.1 hx)
  refine Eq.trans (TopologicalRecursion.residue_congr ?_)
    (TopologicalRecursion.residue_comp_mul_deriv h1 (congrArg (e'.1 ∘ H.toEquiv) hxe) h2 h3)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (e.1.open_target.mem_nhds hz),
    mem_nhdsWithin_of_mem_nhds ((hJ _ hz).continuousAt.eventually (e'.1.open_source.mem_nhds he'))]
    with w hw hw'
  have h4 : e'.1.symm ((e'.1 ∘ H.toEquiv ∘ e.1.symm) w) = H.toEquiv (e.1.symm w) :=
    e'.1.left_inv hw'
  have h5 : frameAt f'.toFun (H.toEquiv (e.1.symm w)) = frameAt f.toFun (e.1.symm w) := by
    rw [frameAt, frameAt, hH.2.2]
  set β := frameAt f.toFun (e.1.symm w)
  have h6 : pullForm H.toEquiv (θ.1 β) e w =
      θ.1 β e' ((e'.1 ∘ H.toEquiv ∘ e.1.symm) w) * deriv (e'.1 ∘ H.toEquiv ∘ e.1.symm) w := by
    rw [pullForm_apply, indicator_of_mem hw, tensorAlong_eq
      (isTensorAt_of_mem_formsOn (θ.2.1 _) _) (hJ w hw) hw', zpow_one]
    rfl
  change v β (H.toEquiv (e.1.symm w)) * pullForm H.toEquiv (θ.1 β) e w =
    v (frameAt f'.toFun (e'.1.symm _)) (e'.1.symm _) * θ.1 (frameAt f'.toFun (e'.1.symm _)) e' _ * _
  rw [h6, h4, h5, mul_assoc]

end GromovWitten.FixedMaps
