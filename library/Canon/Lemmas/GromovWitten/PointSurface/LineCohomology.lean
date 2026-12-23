/-
The cohomology of the tautological line over a curve and the residues.
-/
import Canon.Lemmas.GopakumarVafa.TautologicalCohomology
import Canon.Lemmas.GromovWitten.FixedMaps.SerreDuality
import Canon.Lemmas.GromovWitten.PointSurface.AffineComponent
import Canon.Lemmas.GromovWitten.PointSurface.LineSections

/-!
# The cohomology of the tautological line and the residues

Let `φ` be a morphism from a proper curve `X` with at most nodes to the projective line.  The space
`H¹(X, φ^* O(-1))` is dual to that of the regular differentials with values in `φ^* O(1)` on the
surface of the complex points.  For two affine open sets `U` and `V` that cover the curve, the class
of a section over `U ⊓ V` has the sum of the residues out of `V` as its value at a differential.

## Main results

* `GromovWitten.IsPointSurface.exists_cohomologyEquiv`
-/

open CategoryTheory AlgebraicGeometry Function Set StableMappingClass.Moduli FurtherNotions.StableMap
open FurtherTheory (AnalyticPoints.map)
open GromovWitten.FixedMaps
open StatementNotions StatementNotions.SchemePoints
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold Topology

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

/-- The sums of the residues do not depend on the values of a section at finitely many points. -/
theorem FixedMaps.residuePairing_congr {Y κ : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [RiemannSurface Y] {node : κ → Y × Y} {φ : Y → OnePoint ℂ} {l : ℤ} [Finite κ] {T : Finset Y}
    (hφ : Continuous φ) (hT : Disjoint (RiemannSurface.branches node) T) {R R' A : Set Y}
    {v : polarSections node φ l R} {w : polarSections node φ l R'} (hA : A.Finite)
    (h : ∀ b, ∀ y ∉ A, v.1 b y = w.1 b y) :
    residuePairing node φ l hφ hT R v = residuePairing node φ l hφ hT R' w :=
  LinearMap.ext fun θ => Finset.sum_congr rfl fun x _ => TopologicalRecursion.residue_congr (by
    have h1 : ∀ᶠ y in 𝓝[≠] x, y ∉ A := Filter.mem_of_superset
      (nhdsNE_of_nhdsNE_sdiff_finite Filter.univ_mem hA) fun _ hy => hy.2
    filter_upwards [(tendsto_chartAt_symm_punctured x).eventually h1] with z hz
    exact congrArg (· * _) (h _ _ hz))

variable {n : ℕ} {N : NodalCurve n} {X : Over (Spec (CommRingCat.of ℂ))}
  {q : N.carrier → analyticPoints X} {φ : X ⟶ projectiveLine ℂ} {f : N.carrier → OnePoint ℂ}
  {U V : X.left.Opens}

/-- Points of a scheme that is covered by two open sets. -/
theorem mem_pointsIn_or_of_sup_eq_top (hUV : U ⊔ V = ⊤) (p : analyticPoints X) :
    p ∈ pointsIn U ∨ p ∈ pointsIn V :=
  (show basePoint p ∈ U ⊔ V from hUV ▸ trivial).imp mem_pointsIn_iff.2 mem_pointsIn_iff.2

namespace IsPointSurface

/-- Two affine open sets that cover the curve contain almost all points. -/
theorem finite_notMem_pointsIn [IsProper X.hom] (hX : ∀ x, HasAxesChart X.hom x)
    (h : IsPointSurface N q) (hV : IsAffineOpen V) (hUV : U ⊔ V = ⊤) :
    {x | q x ∉ pointsIn U}.Finite := by
  have hfin (x : N.carrier) : {y ∈ connectedComponent x | q y ∉ pointsIn U}.Finite := by
    obtain ⟨y, hy, hyV⟩ := h.exists_notMem_pointsIn hV x
    rw [_root_.connectedComponent_eq hy]
    refine (h.isOpen_preimage_and_finite hX U).2 y ?_
    exact (mem_pointsIn_or_of_sup_eq_top hUV _).resolve_right hyV
  have := finite_connectedComponents N.carrier
  exact (finite_iUnion fun K : ConnectedComponents N.carrier => hfin (Quotient.out K)).subset
    fun y hy => mem_iUnion.2 ⟨(y : ConnectedComponents N.carrier), ConnectedComponents.coe_eq_coe'.1
      (Quotient.out_eq (y : ConnectedComponents N.carrier)).symm, hy⟩

variable [IsProper X.hom] (hX : ∀ x, HasAxesChart X.hom x) (h : IsPointSurface N q)
  (hf : ∀ x, AnalyticPoints.map φ (q x) = lineSphere (f x)) (hfd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
  [X.left.IsSeparated] [(pullbackTautologicalLine φ.left).IsQuasicoherent]
  [HasDerivedCategory.{1} X.left.Modules] [HasDerivedCategory.{1} (ModuleCat.{0} ℂ)]

include hX h hf hfd in
/-- **The cohomology `H¹(X, φ^* O(-1))` is dual to the regular differentials** with values in
`φ^* O(1)`. -/
theorem exists_cohomologyEquiv (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hUV : U ⊔ V = ⊤)
    {T : Finset N.carrier} (hT : ∀ x, x ∈ T ↔ q x ∉ pointsIn V)
    (hTn : Disjoint (RiemannSurface.branches N.node) T) :
    letI := Scheme.Modules.sectionsModuleOver X.hom (pullbackTautologicalLine φ.left)
    ∃ E : Scheme.Modules.cohomologyModule X.hom (pullbackTautologicalLine φ.left) 1 ≃ₗ[ℂ]
        Module.Dual ℂ (lineForms N.node f 1),
      ∀ (s : Γ(pullbackTautologicalLine φ.left, U ⊓ V)) (θ : lineForms N.node f 1),
        E (Scheme.Modules.cohomologyOneEquivTwoCech X.hom (pullbackTautologicalLine φ.left) hU hV
          hUV (Submodule.Quotient.mk s)) θ =
            ∑ x ∈ T, residueAt (lineProduct f (sectionValues q s) θ.1) x := by
  classical
  let _ := Scheme.Modules.sectionsModuleOver X.hom (pullbackTautologicalLine φ.left)
  have := isReduced_of_hasAxesChart hX
  have hn (k) : f (N.node k).1 = f (N.node k).2 := lineSphere.injective (by
    rw [← hf, ← hf, h.apply_eq_iff.2 (Or.inr ⟨k, rfl⟩)])
  have hN := N.injective_branch
  have hfin := h.finite_notMem_pointsIn hX hV hUV
  let S : Finset N.carrier := hfin.toFinset
  have hS (x) : x ∈ S ↔ q x ∉ pointsIn U := hfin.mem_toFinset
  have hST : Disjoint S T := Finset.disjoint_left.2 fun x hx hx' =>
    (mem_pointsIn_or_of_sup_eq_top hUV (q x)).elim ((hS x).1 hx) ((hT x).1 hx')
  have hmem (x) : x ∉ (S ∪ T : Set N.carrier) ↔ q x ∈ pointsIn (U ⊓ V) := by
    rw [pointsIn_inf, mem_union, not_or, Finset.mem_coe, Finset.mem_coe, hS, hT, not_not, not_not]
    rfl
  have hfinST : (S ∪ T : Set N.carrier).Finite := S.finite_toSet.union T.finite_toSet
  let values : Γ(pullbackTautologicalLine φ.left, U ⊓ V) →ₗ[ℂ]
      polarSections N.node f (-1) (S ∪ T : Set N.carrier) :=
    (sectionValuesHom q φ (U ⊓ V)).codRestrict _ fun s =>
      h.sectionValues_mem hf hX hfinST (fun x hx => (hmem x).1 hx) s
  let D₀ := residuePairing N.node f (-1) hfd.continuous hTn (S ∪ T) ∘ₗ values
  have hres {W : X.left.Opens} (hW : U ⊓ V ≤ W) {R : Set N.carrier} (hR : R.Finite)
      (hRW : ∀ x ∉ R, q x ∈ pointsIn W) (hRST : R ⊆ S ∪ T)
      (hle : polarSections N.node f (-1) R ≤ polarSections N.node f (-1) S ⊔
        polarSections N.node f (-1) T) (s : Γ(pullbackTautologicalLine φ.left, W)) :
      D₀ ((pullbackTautologicalLine φ.left).res hW s) = 0 := by
    have h1 := h.sectionValues_mem hf hX hR hRW s
    refine (residuePairing_congr (w := ⟨_, polarSections_mono hRST h1⟩) hfd.continuous hTn hfinST
      fun b x hx => sectionValues_res hf hW s ((hmem x).1 hx)).trans (LinearMap.mem_ker.1 ?_)
    rw [ker_residuePairing hfd hn hN hTn hST]
    exact hle h1
  have hker : LinearMap.ker D₀ = LinearMap.range (Scheme.Modules.twoCechDiff X.hom
      (pullbackTautologicalLine φ.left) U V) := by
    refine le_antisymm (fun s hs => ?_) ?_
    · have h1 : values s ∈ LinearMap.ker (residuePairing N.node f (-1) hfd.continuous hTn _) := hs
      rw [ker_residuePairing hfd hn hN hTn hST] at h1
      obtain ⟨v, hv, w, hw, hvw⟩ := Submodule.mem_sup.1 (Submodule.mem_comap.1 h1)
      obtain ⟨a, ha⟩ := h.exists_sectionValues_eq hf hX hfd (U := U)
        (fun x hx hxS => (hS x).1 hxS hx) hv
      obtain ⟨c, hc⟩ := h.exists_sectionValues_eq hf hX hfd (U := V)
        (fun x hx hxT => (hT x).1 hxT hx) (neg_mem hw)
      refine ⟨(a, c), h.eq_of_sectionValues_eq fun b x hx => ?_⟩
      have h2 := congrFun (congrFun (map_sub (sectionValuesHom q φ (U ⊓ V))
        ((pullbackTautologicalLine φ.left).res inf_le_left a)
        ((pullbackTautologicalLine φ.left).res inf_le_right c)) b) x
      refine h2.trans ((congrArg₂ (· - ·) (sectionValues_res hf inf_le_left a hx)
        (sectionValues_res hf inf_le_right c hx)).trans ?_)
      rw [pointsIn_inf] at hx
      rw [ha b x hx.1, hc b x hx.2]
      exact (sub_neg_eq_add _ _).trans (congrFun (congrFun hvw b) x)
    · rintro _ ⟨⟨a, c⟩, rfl⟩
      rw [LinearMap.mem_ker, Scheme.Modules.twoCechDiff_apply, map_sub,
        hres inf_le_left S.finite_toSet (fun x hx => not_not.1 fun h' => hx ((hS x).2 h'))
          subset_union_left le_sup_left,
        hres inf_le_right T.finite_toSet (fun x hx => not_not.1 fun h' => hx ((hT x).2 h'))
          subset_union_right le_sup_right, sub_zero]
  have hsurj : Surjective D₀ := fun p => by
    obtain ⟨v, rfl⟩ := residuePairing_surjective hfd hn hN hTn hST
      (fun y => (h.exists_notMem_pointsIn hU y).imp fun x hx => ⟨(hS x).2 hx.2, hx.1⟩)
      (fun y => (h.exists_notMem_pointsIn hV y).imp fun x hx => ⟨(hT x).2 hx.2, hx.1⟩) p
    obtain ⟨s, hs⟩ := h.exists_sectionValues_eq hf hX hfd (U := U ⊓ V)
      (fun x hx => (hmem x).2 hx) v.2
    exact ⟨s, residuePairing_congr hfd.continuous hTn hfinST fun b x hx => hs b x ((hmem x).1 hx)⟩
  let D : Γ(pullbackTautologicalLine φ.left, U ⊓ V) →ₗ[ℂ] Module.Dual ℂ (lineForms N.node f 1) := D₀
  exact ⟨(Scheme.Modules.cohomologyOneEquivTwoCech X.hom (pullbackTautologicalLine φ.left) hU hV
    hUV).symm.trans ((Submodule.quotEquivOfEq _ _ hker.symm).trans
      (D.quotKerEquivOfSurjective hsurj)), fun s θ => by
    rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    rfl⟩

end IsPointSurface

end GromovWitten
