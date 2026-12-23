/-
The arithmetic genus of a curve with at most nodes.
-/
import Canon.Lemmas.ClassicalLanglands.Coherent.EulerCharacteristic
import Canon.Lemmas.GromovWitten.Hodge.Dimension
import Canon.Lemmas.GromovWitten.PointSurface.AffineCover
import Canon.Lemmas.GromovWitten.PointSurface.LineCohomology
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.Dimension

/-!
# The arithmetic genus

The pull-back of `O(-1)` along a constant map to the projective line is trivial.  So the first
cohomology of the structure sheaf of a curve is dual to the regular differentials, whose dimension
is known from the surface of the complex points.

## Main results

* `GromovWitten.IsPointSurface.genus_eq`: the arithmetic genus of a connected curve is the sum of
  the genera of the components and of the number of independent cycles of nodes.
-/

open CategoryTheory AlgebraicGeometry Set StableMappingClass.Moduli FurtherNotions.StableMap
open FurtherTheory (AnalyticPoints.map)
open AlgebraicGeometry.Scheme.Modules
open GromovWitten.FixedMaps
open RiemannSurface
open StatementNotions.SchemePoints
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

/-- Both frames of a line bundle are defined over the number one. -/
theorem one_ne_framePole (b : Bool) : ((1 : ℂ) : OnePoint ℂ) ≠ framePole b := by
  cases b
  · exact OnePoint.coe_ne_infty 1
  · exact fun h => one_ne_zero (OnePoint.coe_injective h)

/-- The differentials with values in the trivial line bundle. -/
theorem finrank_lineForms_one {Y κ : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [RiemannSurface Y] {node : κ → Y × Y} {l : ℤ} :
    Module.finrank ℂ (lineForms node (fun _ => ((1 : ℂ) : OnePoint ℂ)) l) =
      Module.finrank ℂ (regularOneForms node) := by
  have hpre (b : Bool) : (fun _ : Y => ((1 : ℂ) : OnePoint ℂ)) ⁻¹' {framePole b} = ∅ :=
    eq_empty_of_forall_notMem fun y h => one_ne_framePole b h
  have hθ {θ : Bool → atlas ℂ Y → ℂ → ℂ}
      (h : θ ∈ lineForms node (fun _ => ((1 : ℂ) : OnePoint ℂ)) l) : θ false = θ true := by
    funext e z
    by_cases hz : z ∈ e.1.target
    · simpa using h.2.1 e z hz 1 one_ne_zero rfl
    · rw [(h.1 false e e).2.1 fun h' => hz h'.1, (h.1 true e e).2.1 fun h' => hz h'.1]
  let e : regularOneForms node ≃ₗ[ℂ] lineForms node (fun _ => ((1 : ℂ) : OnePoint ℂ)) l :=
    { toFun := fun ω => ⟨fun _ => ω.1, fun b e e' => by
          rw [hpre, union_empty]
          exact ω.2.1 e e', fun e z _ c _ hc => by
            rw [← OnePoint.coe_injective hc, one_zpow, one_mul], fun _ k _ => ω.2.2 k⟩
      invFun := fun θ => ⟨θ.1 true, fun e e' => by
          have := θ.2.1 true e e'
          rwa [hpre, union_empty] at this, fun k => θ.2.2.2 true k (one_ne_framePole true)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun θ => Subtype.ext (funext fun b => by
        cases b <;> [exact (hθ θ.2).symm; rfl]) }
  exact e.finrank_eq.symm

variable {n : ℕ} {N : NodalCurve n} {X : Over (Spec (CommRingCat.of ℂ))}
  {q : N.carrier → analyticPoints X}

/-- **The arithmetic genus** of a connected curve with at most nodes. -/
theorem IsPointSurface.genus_eq [IsProper X.hom] [HasDerivedCategory.{1} X.left.Modules]
    [HasDerivedCategory.{1} (ModuleCat.{0} ℂ)] (hX : ∀ x, HasAxesChart X.hom x)
    (h : IsPointSurface N q) (hc : ConnectedSpace N.Glued) :
    (∑ᶠ K : ConnectedComponents N.carrier,
      Surface.genus {x // ConnectedComponents.mk x = K}) + N.nodes + 1 =
    Module.finrank ℂ (Scheme.Modules.cohomologyModule X.hom
      (SheafOfModules.unit X.left.ringCatSheaf) 1) + Nat.card (ConnectedComponents N.carrier) := by
  obtain ⟨φ, hφ⟩ := h.exists_lineMap hX (f := fun _ => ((1 : ℂ) : OnePoint ℂ))
    mdifferentiable_const fun _ => rfl
  have : X.left.IsSeparated := Scheme.Modules.isSeparated_of_spec X.hom
  have := isQuasicoherent_pullbackTautologicalLine φ.left
  obtain ⟨U, V, hU, hV, hUV, hb⟩ := h.exists_isAffineOpen_cover hX
  have hfin := h.finite_notMem_pointsIn hX hU (sup_comm U V ▸ hUV)
  obtain ⟨E, -⟩ := h.exists_cohomologyEquiv hX (fun x => toHom_injective (hφ x).symm)
    mdifferentiable_const hU hV hUV (T := hfin.toFinset) (fun x => hfin.mem_toFinset)
    (disjoint_left.2 fun x hx hxT => hfin.mem_toFinset.1 hxT
      (hb x (by rwa [branches_eq_range] at hx)))
  have htop : φ.left ⁻¹ᵁ standardChart ℂ 0 = ⊤ :=
    top_unique (FurtherNotions.le_of_pointsIn_subset fun p _ => by
      obtain ⟨x, rfl⟩ := h.surjective p
      exact (mem_pointsIn_preimage_iff (hφ x)).2
        (lineSphere_mem_pointsIn_iff (b := false) |>.2 (one_ne_framePole false)))
  have : IsIso (coordinateForm φ.left 0) := Hom.isIso_iff_isIso_app.2 fun T =>
    (ConcreteCategory.isIso_iff_bijective _).2
      (bijective_coordinateForm_app φ.left (le_top.trans htop.ge))
  rw [← (cohomologyModuleIso X.hom (asIso (coordinateForm φ.left 0)) 1).toLinearEquiv.finrank_eq,
    E.finrank_eq, Subspace.dual_finrank_eq, finrank_lineForms_one,
    finrank_regularOneForms_add N.injective_branch, Fintype.card_fin,
    finrank_holomorphicOneForms_eq_finsum_genus]

end GromovWitten
