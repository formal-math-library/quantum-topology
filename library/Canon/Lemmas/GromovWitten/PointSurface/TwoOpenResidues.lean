/-
The classes of sections over the intersection of any two open sets of a curve and their residues.
-/
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.CurveChart
import Canon.Lemmas.ClassicalLanglands.BunG.Cohomology.TwoOpenClass
import Canon.Lemmas.GromovWitten.PointSurface.ObstructionUnique

/-!
# Residues of the classes of sections for any two open sets

Let `φ` be a morphism from a proper curve `X` with at most nodes to the projective line, and let two
open sets `U` and `V` cover the curve, with the nodes and almost all points in `V`.  They need not
be affine.  The class in `H¹(X, φ^* O(-1))` of a section over `U ⊓ V` has at a regular differential
with values in `φ^* O(1)` the sum of the residues off `V` as its value.

## Main results

* `GromovWitten.IsPointSurface.exists_isAffineOpen_le`: affine open sets inside open sets.
* `GromovWitten.IsPointSurface.apply_twoOpenClass`
* `GromovWitten.FixedMaps.StableMap.IsPointMap.obstructionEquiv_twoOpenClass`: the classes in the
  fibres of the obstruction bundle.
-/

universe u

open CategoryTheory AlgebraicGeometry Function Set StableMappingClass.Moduli FurtherNotions.StableMap
open TopologicalSpace (Opens)
open FurtherTheory (AnalyticPoints.map)
open GromovWitten.FixedMaps
open RiemannSurface (branches)
open StatementNotions StatementNotions.SchemePoints
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold Topology

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

/-- A section over one of two disjoint open sets extends by zero to the other one. -/
theorem AlgebraicGeometry.Scheme.Modules.exists_res_eq_of_disjoint {Y : Scheme.{u}} (M : Y.Modules)
    {U V : Y.Opens} (h : U ⊓ V = ⊥) (s : Γ(M, U)) :
    ∃ t : Γ(M, U ⊔ V), M.res le_sup_left t = s := by
  let t : ∀ b : Bool, Γ(M, if b then U else V)
    | true => s
    | false => 0
  have hs {W : Y.Opens} (hW : W ≤ ⊥) : Subsingleton Γ(M, W) :=
    ⟨fun a b => (eq_zero_of_le_bot hW a).trans (eq_zero_of_le_bot hW b).symm⟩
  obtain ⟨s, hs, -⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨_, M.isSheaf⟩
    (fun b : Bool => if b then U else V) (U ⊔ V)
    (fun b => homOfLE (by cases b; exacts [le_sup_right, le_sup_left]))
    (sup_le (le_iSup_of_le true le_rfl) (le_iSup_of_le false le_rfl)) t (by
      rintro (_ | _) (_ | _)
      · rfl
      · exact (hs ((inf_comm V U).trans h).le).elim _ _
      · exact (hs h.le).elim _ _
      · rfl)
  exact ⟨s, hs true⟩

namespace GromovWitten.IsPointSurface

variable {n : ℕ} {N : NodalCurve n} {X : Over (Spec (CommRingCat.of ℂ))}
  {q : N.carrier → analyticPoints X} {φ : X ⟶ projectiveLine ℂ} {f : N.carrier → OnePoint ℂ}
  {U V : X.left.Opens} [IsProper X.hom] (hX : ∀ x, HasAxesChart X.hom x) (h : IsPointSurface N q)

include hX h

/-- Finitely many points of an open set with finite complement lie in a smaller affine open set with
finite complement. -/
theorem exists_isAffineOpen_le (hU : {x | q x ∉ pointsIn U}.Finite) {T : Set N.carrier}
    (hT : T.Finite) (hTU : ∀ x ∈ T, q x ∈ pointsIn U) :
    ∃ W ≤ U, IsAffineOpen W ∧ (∀ x ∈ T, q x ∈ pointsIn W) ∧ {x | q x ∉ pointsIn W}.Finite := by
  have := finite_connectedComponents N.carrier
  have hr (K : ConnectedComponents N.carrier) :
      ∃ x : N.carrier, (x : ConnectedComponents N.carrier) = K ∧ q x ∈ pointsIn U := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
    obtain ⟨y, hy, hyU⟩ := exists_mem_connectedComponent_notMem hU x
    exact ⟨y, ConnectedComponents.coe_eq_coe'.2 hy, not_not.1 hyU⟩
  choose r hr hrU using hr
  have hTr : (T ∪ range r).Finite := hT.union (finite_range r)
  obtain ⟨W, hW, hWT⟩ := h.exists_isAffineOpen_of_finite hX hTr
  have : IsAffine W := hW
  have := hTr.to_subtype
  obtain ⟨g, hgU, hg⟩ := BeilinsonDrinfeldGrassmannian.exists_basicOpen_le_of_finite (W.ι ⁻¹ᵁ U)
    (fun x : ↥(T ∪ range r) => (⟨basePoint (q x), mem_pointsIn_iff.1 (hWT x x.2)⟩ : W)) (by
      rintro ⟨x, hx | ⟨K, rfl⟩⟩
      exacts [mem_pointsIn_iff.1 (hTU x hx), mem_pointsIn_iff.1 (hrU K)])
  have hmem (x) (hx : x ∈ T ∪ range r) : q x ∈ pointsIn (W.ι ''ᵁ W.toScheme.basicOpen g) :=
    mem_pointsIn_iff.2 ⟨_, hg ⟨x, hx⟩, rfl⟩
  refine ⟨W.ι ''ᵁ W.toScheme.basicOpen g, ?_,
    ((isAffineOpen_top W).basicOpen g).image_of_isOpenImmersion W.ι, fun x hx => hmem x (.inl hx),
    (finite_iUnion fun K => (h.isOpen_preimage_and_finite hX _).2 (r K)
      (hmem _ (.inr ⟨K, rfl⟩))).subset fun x hx => mem_iUnion.2
        ⟨x, ConnectedComponents.coe_eq_coe'.1 (hr x).symm, hx⟩⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hgU hx

variable (hf : ∀ x, AnalyticPoints.map φ (q x) = lineSphere (f x))
  (hfd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) [HasDerivedCategory.{1} X.left.Modules]
  [HasDerivedCategory.{1} (ModuleCat.{0} ℂ)]
  {E : Scheme.Modules.cohomologyModule X.hom (pullbackTautologicalLine φ.left) 1 ≃ₗ[ℂ]
    Module.Dual ℂ (lineForms N.node f 1)}
  (hE : ∀ U V, (∀ x ∈ branches N.node, q x ∈ pointsIn V) → HasResidues q E U V)

include hf hfd hE

/-- **The classes of the sections for any two open sets** have the sums of the residues as their
values. -/
theorem apply_twoOpenClass (hUV : U ⊔ V = ⊤) (hn : ∀ x ∈ branches N.node, q x ∈ pointsIn V)
    (hV : {x | q x ∉ pointsIn V}.Finite) (s : Γ(pullbackTautologicalLine φ.left, U ⊓ V))
    (θ : lineForms N.node f 1) :
    E (Scheme.Modules.twoOpenClass X.hom (pullbackTautologicalLine φ.left) hUV s) θ =
      ∑ᶠ x ∈ {x | q x ∉ pointsIn V}, residueAt (lineProduct f (sectionValues q s) θ.1) x := by
  have : X.left.IsSeparated := Scheme.Modules.isSeparated_of_spec X.hom
  have := isQuasicoherent_pullbackTautologicalLine φ.left
  let _ := Scheme.Modules.sectionsModuleOver X.hom (pullbackTautologicalLine φ.left)
  wlog hU : {x | q x ∉ pointsIn U}.Finite generalizing U with H
  · -- the section is extended by zero to the components that `U` does not meet
    have := noetherianSpace_of_isProper X.hom
    let W : X.left.Opens := ⟨(closure (U : Set X.left))ᶜ, isClosed_closure.isOpen_compl⟩
    have hUW : U ⊓ W = ⊥ :=
      Opens.ext (eq_empty_of_forall_notMem fun x hx => hx.2 (subset_closure hx.1))
    have hfin : {x | q x ∉ pointsIn (U ⊔ W)}.Finite := by
      refine Set.Finite.preimage' (s := {p | p ∉ pointsIn (U ⊔ W)}) ?_ fun p _ => h.finite_fibre p
      refine ((finite_closure_diff (topologicalKrullDim_le_of_hasAxesChart hX)
        U.2).preimage injective_basePoint.injOn).subset fun p hp => ?_
      rw [mem_ofPred_eq, mem_pointsIn_iff] at hp
      exact ⟨not_not.1 fun h => hp (.inr h), fun h => hp (.inl h)⟩
    obtain ⟨t, ht⟩ := Scheme.Modules.exists_res_eq_of_disjoint (pullbackTautologicalLine φ.left)
      (U := U ⊓ V) (V := W ⊓ V) (by rw [inf_inf_inf_comm, hUW, bot_inf_eq]) s
    let t' := (pullbackTautologicalLine φ.left).res (inf_sup_right U W V).le t
    have ht' : (pullbackTautologicalLine φ.left).res (inf_le_inf le_sup_left le_rfl) t' = s := by
      rw [Scheme.Modules.res_res, ht]
    have hcov : (U ⊔ W) ⊔ V = ⊤ := top_unique (hUV.ge.trans (sup_le_sup_right le_sup_left V))
    have key := H hcov t' hfin
    rw [← Scheme.Modules.twoOpenClass_res X.hom hcov hUV le_sup_left le_rfl, ht'] at key
    refine key.trans (finsum_mem_congr rfl fun x hx => TopologicalRecursion.residue_congr ?_)
    have h1 : ∀ᶠ y in 𝓝[≠] x, q y ∈ pointsIn (U ⊓ V) := by
      filter_upwards [nhdsWithin_le_nhds ((h.isOpen_preimage_and_finite hX U).1.mem_nhds
        ((mem_pointsIn_or_of_sup_eq_top hUV _).resolve_right hx)),
        nhdsNE_of_nhdsNE_sdiff_finite Filter.univ_mem hV] with y hyU hyV
      exact (pointsIn_inf _ _).ge ⟨hyU, not_not.1 hyV.2⟩
    filter_upwards [(tendsto_chartAt_symm_punctured x).eventually h1] with z hz
    rw [← ht']
    exact congrArg (· * _) (sectionValues_res hf _ t' hz).symm
  obtain ⟨U', hU', hUa, hTU, hU'f⟩ := h.exists_isAffineOpen_le hX hU hV fun x hx =>
    (mem_pointsIn_or_of_sup_eq_top hUV _).resolve_right hx
  obtain ⟨V', hV', hVa, hTV, -⟩ := h.exists_isAffineOpen_le hX hV
    (hU'f.union ((finite_range _).union (finite_range _))) (by
      rintro x (hx | hx)
      exacts [not_not.1 fun h' => hx (hTU x h'), hn x hx])
  have hn' (x) (hx : x ∈ branches N.node) := hTV x (.inr hx)
  have hcov : U' ⊔ V' = ⊤ := by
    refine top_unique (FurtherNotions.le_of_pointsIn_subset fun p _ => ?_)
    obtain ⟨x, rfl⟩ := h.surjective p
    by_cases hx : q x ∈ pointsIn U'
    exacts [pointsIn_mono le_sup_left hx, pointsIn_mono le_sup_right (hTV x (.inl hx))]
  rw [← Scheme.Modules.twoOpenClass_res X.hom hUV hcov hU' hV',
    Scheme.Modules.twoOpenClass_eq_cohomologyOneEquivTwoCech X.hom _ hUa hVa hcov]
  exact (hE U' V' hn' hUa hVa hcov _ θ).trans
    (h.finsum_residueAt_res hX hf hfd hUa hVa hcov hU' hV' hn' s θ)

end GromovWitten.IsPointSurface

/-- **The classes in the fibres of the obstruction bundle** of the sections for any two open sets:
the values are the sums of the residues. -/
theorem GromovWitten.FixedMaps.StableMap.IsPointMap.obstructionEquiv_twoOpenClass {g d : ℕ}
    {X : Over (Spec (CommRingCat.of ℂ))} {φ : X ⟶ projectiveLine ℂ} {f : StableMap g 0 d}
    {q : f.curve.carrier → analyticPoints X} [IsProper X.hom]
    [HasDerivedCategory.{1} X.left.Modules] [HasDerivedCategory.{1} (ModuleCat.{0} ℂ)]
    (hX : ∀ x, HasAxesChart X.hom x) (h : IsPointMap φ f q) {U V : X.left.Opens}
    (hUV : U ⊔ V = ⊤) (hn : ∀ x ∈ branches f.curve.node, q x ∈ pointsIn V)
    (hV : {x | q x ∉ pointsIn V}.Finite) (s : Γ(pullbackTautologicalLine φ.left, U ⊓ V))
    (θ : lineForms f.curve.node f.toFun 1) :
    h.obstructionEquiv hX
        (Scheme.Modules.twoOpenClass X.hom (pullbackTautologicalLine φ.left) hUV s) θ =
      ∑ᶠ x ∈ {x | q x ∉ pointsIn V}, residueAt (lineProduct f.toFun (sectionValues q s) θ.1) x :=
  h.isPointSurface.apply_twoOpenClass hX h.map_apply f.mdifferentiable
    (fun U _ hV => h.hasResidues_obstructionEquiv hX hV U) hUV hn hV s θ
