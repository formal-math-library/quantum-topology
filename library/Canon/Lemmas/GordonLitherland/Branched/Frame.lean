/-
The data of a branched double cover of a push-in and the cone classes.
-/
import Canon.Lemmas.Duality.ConvexChart
import Canon.Lemmas.GordonLitherland.Branched.OddDirection
import Canon.Lemmas.SingularHomology.ChainHom

/-!
# The cone classes of a branched double cover

For a double cover of the ball branched along a pushed-in surface, a cycle of the surface bounds
in the cut ball with the pushed surface, which is star-shaped.  The difference of the two lifts
of such a chain is a cycle of the cover whose class depends only on that of the cycle.

## Main definitions

* `Knot.GordonLitherland.BranchFrame F C f π`: the retraction, the sheets and the odd direction
  of a branched cover.
* `Knot.GordonLitherland.BranchFrame.sheetMap`: the sheets as continuous maps.
* `Knot.GordonLitherland.BranchFrame.IsConeClass`: the class of the two cones over a cycle.
* `Knot.GordonLitherland.BranchFrame.sheetSet`: the open sheets.
* `Knot.GordonLitherland.BranchFrame.tube`, `Knot.GordonLitherland.BranchFrame.core`: the open
  radial tube over the surface above a level and the rest of the ball.

## Main results

* `Knot.GordonLitherland.exists_branchFrame`.
* `Knot.GordonLitherland.BranchFrame.exists_boundary_eq`: cycles of the cone domain bound.
* `Knot.GordonLitherland.BranchFrame.IsConeClass.eq_of_homologous`: the class is well defined.
-/

open scoped Manifold ContDiff Topology InnerProductSpace
open Set Metric AlgebraicTopology

noncomputable section

namespace Knot.GordonLitherland

/-- The cut ball with the pushed surface, the common domain of the two sheets. -/
def coneDomain (F : Set E3) (f : E3 → ℝ) : Set E4 := cutBall F f ∪ branchSet F f

/-- A point of the surface pushed to its depth lies in the cone domain. -/
theorem push_mem_coneDomain {F : Set E3} {f : E3 → ℝ} {x : E3} (hx : x ∈ F) :
    (1 - f x) • (stereoInv x : E4) ∈ coneDomain F f :=
  Or.inr (mem_image_of_mem (fun x => (1 - f x) • (stereoInv x : E4)) hx)

/-- The data of a double cover `π` of the ball branched along the surface `F` with edge `C` pushed
to the depth `f`: the retraction, the two sheets and the odd direction. -/
structure BranchFrame {M : Type} [TopologicalSpace M] (F C : Set E3) (f : E3 → ℝ) (π : M → E4)
    where
  /-- The radius of the retraction. -/
  δ : ℝ
  /-- The nearest-point retraction. -/
  p : E3 → E3
  /-- The sheets. -/
  s : Fin 2 → E4 → M
  /-- The odd direction. -/
  e : M → E3
  /-- The surface is compact. -/
  isCompact : IsCompact F
  /-- It is not empty. -/
  nonempty : F.Nonempty
  /-- Off the edge it is a surface. -/
  isSurfaceAt : ∀ q ∈ F \ C, IsSurfaceAt F q
  /-- At the edge it is a surface with edge. -/
  isSurfaceWithEdgeAt : ∀ q ∈ C, IsSurfaceWithEdgeAt F C q
  /-- The function is a depth. -/
  depth : IsDepth F C f
  /-- The projection is a branched cover. -/
  cover : IsBranchedCover (branchSet F f) π
  /-- The retraction is the nearest-point retraction. -/
  retraction : IsNearestRetraction F δ p
  /-- The sheets are the sheets. -/
  sheets : IsSheets F f π s
  /-- The direction is the odd direction. -/
  odd : IsOddDirection F f δ p π s e

/-- A branched double cover of the ball along a push-in has these data. -/
theorem exists_branchFrame {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] {n : ℕ}
    {L : Link (𝓡 3) E3 n} {F : Set E3} (hF : L.IsSpanningSurface F) (hne : F.Nonempty)
    {f : E3 → ℝ} {π : M → E4}
    (h : IsDepth F L.carrier f) (hπ : IsBranchedCover (branchSet F f) π) :
    Nonempty (BranchFrame F L.carrier f π) := by
  obtain ⟨δ, p, hr⟩ := exists_isNearestRetraction hF.1 hne hF.2.2.1 hF.2.2.2
  obtain ⟨s, hs⟩ := exists_isSheets h hF.1 hπ
  obtain ⟨e, he⟩ := exists_isOddDirection hs h hF.1 hπ hr hF.2.2.1 hF.2.2.2
  exact ⟨⟨δ, p, s, e, hF.1, hne, hF.2.2.1, hF.2.2.2, h, hπ, hr, hs, he⟩⟩

namespace BranchFrame

variable {M : Type} [TopologicalSpace M] {F C : Set E3} {f : E3 → ℝ} {π : M → E4}
  (D : BranchFrame F C f π)

/-- The sheet `i` as a continuous map of the cone domain. -/
def sheetMap (i : Fin 2) : C(coneDomain F f, M) :=
  ⟨(coneDomain F f).domRestrict (D.s i), (D.sheets.continuousOn i).domRestrict⟩

/-- The push of the surface to its depth. -/
def pushMap : C(F, coneDomain F f) :=
  ⟨fun x => ⟨_, push_mem_coneDomain x.2⟩, (((continuous_const.sub D.depth.continuous).comp
    continuous_subtype_val).smul (continuous_subtype_val.comp
      (continuous_stereoInv.comp continuous_subtype_val))).subtype_mk _⟩

include D in
/-- The cone domain is contractible. -/
theorem contractibleSpace_coneDomain : ContractibleSpace (coneDomain F f) :=
  (starConvex_cutBall_union_branchSet D.depth).contractibleSpace
    ⟨0, Or.inl D.depth.zero_mem_cutBall⟩

include D in
/-- Cycles of positive degree of the cone domain bound. -/
theorem exists_boundary_eq {k : ℕ} {z : singularChain (coneDomain F f) (k + 1)}
    (hz : singularChainBoundary _ (k + 1) z = 0) :
    ∃ w : singularChain (coneDomain F f) (k + 2), singularChainBoundary _ (k + 2) w = z := by
  have := D.contractibleSpace_coneDomain
  exact exists_boundary_eq_of_subsingleton_homology k
    (subsingleton_singularHomology_of_contractibleSpace (ModuleCat.of ℤ (ULift.{0} ℤ))
      (n := k + 1) (by omega) _) hz

/-- The difference of the two lifts of a chain of the cone domain. -/
def lift (c : singularChain (coneDomain F f) 2) : singularChain M 2 :=
  singularChainPush 2 (D.sheetMap 0) c - singularChainPush 2 (D.sheetMap 1) c

/-- The two lifts of the push of the surface agree. -/
theorem sheetMap_comp_pushMap : (D.sheetMap 0).comp D.pushMap = (D.sheetMap 1).comp D.pushMap :=
  ContinuousMap.ext fun x => D.sheets.eq_of_mem _
    (mem_image_of_mem (fun x => (1 - f x) • (stereoInv x : E4)) x.2) 0 1

/-- The lift of a chain bounded by a chain of the pushed surface is a cycle. -/
theorem boundary_lift {a : singularChain F 1} {c : singularChain (coneDomain F f) 2}
    (hc : singularChainBoundary _ 2 c = singularChainPush 1 D.pushMap a) :
    singularChainBoundary M 2 (D.lift c) = 0 := by
  rw [lift, map_sub, singularChainBoundary_singularChainPush,
    singularChainBoundary_singularChainPush, hc, ← singularChainPush_comp,
    ← singularChainPush_comp, D.sheetMap_comp_pushMap, sub_self]

/-- The class `x` is that of the two cones over the cycle `a` of the surface. -/
def IsConeClass (a : singularChain F 1)
    (x : (singularChainComplexB ℤ M).homology 2) : Prop :=
  ∃ c, singularChainBoundary (coneDomain F f) 2 c = singularChainPush 1 D.pushMap a ∧
    x = cycleClass ℤ (singularChainComplexB ℤ M) 2
      ((singularChainLinearEquivFinsupp ℤ M 2).symm (D.lift c))

/-- Every cycle of the surface has a cone class. -/
theorem exists_isConeClass {a : singularChain F 1} (ha : singularChainBoundary F 1 a = 0) :
    ∃ x, D.IsConeClass a x := by
  obtain ⟨c, hc⟩ := D.exists_boundary_eq (k := 0) (z := singularChainPush 1 D.pushMap a)
    (by rw [singularChainBoundary_singularChainPush, ha, map_zero])
  exact ⟨_, c, hc, rfl⟩

/-- **Homologous cycles have one cone class.** -/
theorem IsConeClass.eq_of_homologous {a a' : singularChain F 1}
    {x x' : (singularChainComplexB ℤ M).homology 2} (h : D.IsConeClass a x)
    (h' : D.IsConeClass a' x') {w : singularChain F 2}
    (hw : singularChainBoundary F 2 w = a - a') : x = x' := by
  obtain ⟨c, hc, rfl⟩ := h
  obtain ⟨c', hc', rfl⟩ := h'
  obtain ⟨u, hu⟩ := D.exists_boundary_eq (k := 1)
    (z := c - c' - singularChainPush 2 D.pushMap w)
    (by rw [map_sub, map_sub, hc, hc', singularChainBoundary_singularChainPush, hw, map_sub,
      sub_self])
  refine (cycleClass_symm_eq_iff _ _ (D.boundary_lift hc) (D.boundary_lift hc')).2
    ⟨singularChainPush 3 (D.sheetMap 0) u - singularChainPush 3 (D.sheetMap 1) u, ?_⟩
  rw [map_sub, singularChainBoundary_singularChainPush, singularChainBoundary_singularChainPush,
    hu, lift, lift]
  simp only [map_sub, ← singularChainPush_comp, D.sheetMap_comp_pushMap]
  abel

/-- The cone class is additive. -/
theorem IsConeClass.add {a a' : singularChain F 1}
    {x x' : (singularChainComplexB ℤ M).homology 2} (h : D.IsConeClass a x)
    (h' : D.IsConeClass a' x') : D.IsConeClass (a + a') (x + x') := by
  obtain ⟨c, hc, rfl⟩ := h
  obtain ⟨c', hc', rfl⟩ := h'
  refine ⟨c + c', by rw [map_add, map_add, hc, hc'], ?_⟩
  rw [← cycleClass_add ℤ 2 _ _ (isCycle_singularChainLinearEquivFinsupp_symm _ (D.boundary_lift hc))
    (isCycle_singularChainLinearEquivFinsupp_symm _ (D.boundary_lift hc')), ← map_add]
  congr 2
  simp only [lift, map_add]
  abel

/-- The open sheet `i` over the cut ball. -/
def sheetSet (i : Fin 2) : Set M := {q | π q ∈ cutBall F f ∧ q = D.s i (π q)}

/-- The open sheets are open. -/
theorem isOpen_sheetSet [T2Space M] (i : Fin 2) : IsOpen (D.sheetSet i) :=
  D.sheets.isOpen_sheet D.depth D.isCompact D.cover i

/-- The radial tube over the surface above the level `c`: its lower bound rises to the sphere at
the rim of the neighbourhood of the surface. -/
def tube (c : ℝ) : Set E4 :=
  {y | 0 < ‖y‖ ∧ y 3 ≠ ‖y‖ ∧ radialPoint y ∈ thickening D.δ F ∧
    c + (1 - c) * (dist (radialPoint y) (D.p (radialPoint y)) / D.δ) < ‖y‖}

/-- The ball without the tube. -/
def core (c : ℝ) : Set E4 := closedBall 0 1 \ D.tube c

/-- A level below the pushed surface exists. -/
theorem exists_level (D : BranchFrame F C f π) : ∃ c ∈ Ioo (0 : ℝ) 1, ∀ x ∈ F, c < 1 - f x := by
  obtain ⟨a, ha, hxa⟩ := D.isCompact.exists_forall_le' (f := fun x => 1 - f x)
    (continuous_const.sub D.depth.continuous).continuousOn (a := 0)
    fun x hx => sub_pos.2 (D.depth.mem_Ico hx).2
  refine ⟨min a 1 / 2, ⟨by positivity, by linarith [min_le_right a 1]⟩, fun x hx => ?_⟩
  linarith [hxa x hx, min_le_left a 1, lt_min ha zero_lt_one]

/-- The tube is open. -/
theorem isOpen_tube (c : ℝ) : IsOpen (D.tube c) := by
  obtain ⟨hO, hrc⟩ := continuousOn_radialPoint
  set U : Set E4 := {y | 0 < ‖y‖ ∧ y 3 ≠ ‖y‖} ∩ radialPoint ⁻¹' thickening D.δ F
  have hU : IsOpen U := hrc.isOpen_inter_preimage hO isOpen_thickening
  have hr : ContinuousOn radialPoint U := hrc.mono inter_subset_left
  have hc : ContinuousOn (fun y =>
      ‖y‖ - (c + (1 - c) * (dist (radialPoint y) (D.p (radialPoint y)) / D.δ))) U :=
    continuous_norm.continuousOn.sub (continuousOn_const.add (continuousOn_const.mul
      ((continuous_dist.comp_continuousOn (hr.prodMk
        (D.retraction.continuousOn.comp hr fun y hy => hy.2))).div_const _)))
  convert hc.isOpen_inter_preimage hU (isOpen_Ioi (a := 0)) using 1
  ext y
  simp only [tube, U, mem_inter_iff, mem_preimage, mem_Ioi, sub_pos, mem_ofPred_eq]
  tauto

/-- The core is compact. -/
theorem isCompact_core (c : ℝ) : IsCompact (D.core c) :=
  (isCompact_closedBall _ _).diff (D.isOpen_tube c)

/-- The points of the ray over a point of the surface above the level lie in the tube. -/
theorem smul_mem_tube {c : ℝ} (hc : 0 ≤ c) {x : E3} (hx : x ∈ F) {ρ : ℝ} (hρ : c < ρ) :
    ρ • (stereoInv x : E4) ∈ D.tube c := by
  have h0 : 0 < ρ := hc.trans_lt hρ
  refine ⟨by rwa [norm_smul_stereoInv h0.le], apply_three_smul_stereoInv_ne h0 x, ?_, ?_⟩ <;>
    rw [radialPoint_smul h0]
  · exact self_subset_thickening D.retraction.pos F hx
  · rw [D.retraction.apply_self hx, dist_self, norm_smul_stereoInv h0.le]
    simpa using hρ

/-- The cut, with the pushed surface, lies in a tube of level below the depth. -/
theorem cutSet_subset_tube {c : ℝ} (hc : 0 ≤ c) (hcF : ∀ x ∈ F, c < 1 - f x) :
    cutSet F f ⊆ D.tube c := fun y hy => by
  obtain ⟨x, hx, h1, -, he⟩ := D.depth.mem_cutSet_iff.1 hy
  rw [he]
  exact D.smul_mem_tube hc hx ((hcF x hx).trans_le h1)

end BranchFrame

end Knot.GordonLitherland
