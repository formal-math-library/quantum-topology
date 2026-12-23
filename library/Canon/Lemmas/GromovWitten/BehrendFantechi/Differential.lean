/-
The differential of the fixed maps is a natural homomorphism.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.ExactBundles
import Canon.Lemmas.GromovWitten.FixedMaps.FixedSections
import Canon.Lemmas.GromovWitten.FixedMaps.TorusRepresentations

/-!
# The differential of the fixed maps

The differential of a stable map `f` from a curve `C` to the sphere sends the infinitesimal
automorphisms of `C` to sections of the pull back of the tangent bundle.  It respects the torus and
the isomorphisms of fixed maps, and it is continuous in `f`.

## Main results

* `GromovWitten.FixedMaps.isHom_mapDifferential`
-/

open Filter Function Set Topology RiemannSurface Canon.Models.RiemannSphereOnePoint
  StableMappingClass.Moduli GromovWitten.TorusKnotBrane
open StableMappingClass.Recon (curveDeriv)
open scoped Manifold OnePoint

noncomputable section

namespace GromovWitten.FixedMaps

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface
  StableMap.nonempty_carrier

variable {g d h n a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}

/-- **The differential of the fixed maps** is a natural homomorphism. -/
theorem isHom_mapDifferential (t : ℂ) :
    (NaturalRepresentation.automorphisms Γ m t).IsHom (.sections Γ m t t 2) fun A =>
      mapDifferential A.map.mdifferentiable (branches_subset_specialSet A.map.curve) where
  action A v := (sectionAction_mapDifferential A.map.mdifferentiable (A.isTorusField t)
    (branches_subset_specialSet A.map.curve) (A.isRotation t).mem v).symm
  map {A A'} I v := by
    refine Subtype.ext (funext₂ fun b y => ?_)
    have h1 : A.map.toFun (I.symm.domain.toEquiv y) = A'.map.toFun y := I.symm.isIso.2.2 y
    by_cases hy : A'.map.toFun y = framePole b
    · exact (indicator_of_notMem (not_not.2 hy) _).trans
        (indicator_of_notMem (not_not.2 (h1.trans hy)) _).symm
    · refine (indicator_of_mem (s := {y | A'.map.toFun y ≠ framePole b}) hy _).trans (Eq.trans ?_
        (indicator_of_mem (s := {y | A.map.toFun y ≠ framePole b}) (h1.trans_ne hy) _).symm)
      have h2 := fieldDerivative_tensorMap I.symm.domain.mdifferentiable_toFun
        I.symm.isOpenEmbedding v.2.1
          (mdifferentiableAt_tangentCoordinate A.map.mdifferentiable (h1.trans_ne hy))
      refine Eq.trans ?_ h2
      exact congrArg (fieldDerivative _ · y) (funext fun x => congrArg (tangentCoordinate b)
        (I.symm.isIso.2.2 x).symm)
  tendsTo {A D h} H v v₀ hv b y := by
    have h0 (A : AssembledMap Γ m) (v : vectorFieldsVanishing A.map.curve.specialSet) {w}
        (hw : ¬ IsPoint Γ m w) (x) : (mapDifferential A.map.mdifferentiable
          (branches_subset_specialSet A.map.curve) v).1 b (A.curve w x) = 0 := by
      refine indicator_apply_eq_zero.2 fun _ => mul_eq_zero_of_left
        (A.isAssembly.apply_eq_zero_of_mem_range v.2 hw _ ?_) _
      rw [(chartAt ℂ _).left_inv (mem_chart_source ℂ _)]
      exact mem_range_self x
    obtain ⟨⟨w, x⟩ | ⟨i, z⟩, rfl⟩ := A.isAssembly.bijective.2 y
    · refine (tendsto_const_nhds.congr fun k => ?_).trans_eq
        (congrArg 𝓝 (h0 A v₀ w.2 x).symm)
      exact ((congrArg _ (A.extend_curve (D k) _ w.2 x)).trans (h0 (D k) (v k) w.2 _)).symm
    · have h1 (A : AssembledMap Γ m) (v : vectorFieldsVanishing A.map.curve.specialSet) :
          (mapDifferential A.map.mdifferentiable (branches_subset_specialSet A.map.curve) v).1 b
            (A.cover i z) = (curveDeriv (A.cover i) z 1)⁻¹ * fieldValue (A.cover i z) v.1 *
              {x : OnePoint ℂ | x ≠ framePole b}.indicator (fun _ => deriv (tangentCoordinate b ∘
                OnePoint.map (· ^ (Γ.degree i : ℕ)) ∘ (chartAt ℂ z).symm) (chartAt ℂ z z))
                  (OnePoint.map (· ^ (Γ.degree i : ℕ)) z) := by
        obtain ⟨hj, ho, hf⟩ := A.isAssembly.cover i
        by_cases hz : OnePoint.map (· ^ (Γ.degree i : ℕ)) z = framePole b
        · rw [indicator_of_notMem (not_not.2 hz), mul_zero]
          exact indicator_of_notMem (not_not.2 ((hf z).trans hz)) _
        · rw [indicator_of_mem (s := {x | x ≠ framePole b}) hz,
            (A.isRotation t).inv_curveDeriv_mul v.2.1]
          refine (indicator_of_mem (s := {y | A.map.toFun y ≠ framePole b}) ((hf z).trans_ne hz)
            _).trans ((fieldDerivative_tensorMap hj ho v.2.1 (mdifferentiableAt_tangentCoordinate
              A.map.mdifferentiable ((hf z).trans_ne hz))).symm.trans ?_)
          rw [show (tangentCoordinate b ∘ A.map.toFun) ∘ A.cover i =
            tangentCoordinate b ∘ OnePoint.map (· ^ (Γ.degree i : ℕ)) from
              funext fun z => congrArg (tangentCoordinate b) (hf z)]
          rfl
      refine ((((hv i z).mul_const _).congr fun k => ?_)).trans_eq (congrArg 𝓝 (h1 A v₀).symm)
      exact ((congrArg _ (A.extend_cover (D k) _ i z)).trans (h1 (D k) (v k))).symm

end GromovWitten.FixedMaps
