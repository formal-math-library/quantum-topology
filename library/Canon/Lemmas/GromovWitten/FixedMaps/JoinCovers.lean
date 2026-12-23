/-
Covers of curves with discs, and cohomology classes that do not depend on them.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.DiscSequence
import Canon.Lemmas.GromovWitten.FixedMaps.MarkPairing

/-!
# Obstructions without a choice of a cover

The obstructions of a map with discs form the cohomology group `H¹(Σ)`, which is computed by a cover
of the curve `Σ`.  A finer cover gives an isomorphic group, by restriction.  So the families of
classes for all covers that agree under restriction form a group that belongs to `Σ` alone.

## Main definitions

* `GromovWitten.FixedMaps.JoinObstructions.restrict`: the restriction to a finer cover.
* `GromovWitten.FixedMaps.joinClasses`: the group `H¹(Σ)`.

## Main results

* `GromovWitten.FixedMaps.JoinObstructions.bijective_restrict`
* `GromovWitten.FixedMaps.joinClasses.ext`: a class is given by one cover.
-/

open Filter Function Module RiemannSurface Set Topology
open StableMappingClass.Moduli TopologicalRecursion
open Canon.Models.RiemannSphereOnePoint GromovWitten.TorusKnotBrane
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

variable {g h n d : ℕ} {F : StableMap g (h + n) d}

/-- Covers are ordered by refinement: the greater one has smaller open sets. -/
instance : Preorder (NodeCover F) :=
  .lift fun C => (C.fst, C.snd)

namespace NodeCover

open Classical in
/-- The **common refinement** of two covers. -/
def sup (C C' : NodeCover F) (h1 : Disjoint C.fst C'.snd) (h2 : Disjoint C'.fst C.snd) :
    NodeCover F where
  fst := C.fst ∪ C'.fst
  snd := C.snd ∪ C'.snd
  disjoint := Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_right.2 ⟨C.disjoint, h1⟩,
    Finset.disjoint_union_right.2 ⟨h2, C'.disjoint⟩⟩
  disjoint_fst := by
    rw [Finset.coe_union]
    exact C.disjoint_fst.union_right C'.disjoint_fst
  disjoint_snd := by
    rw [Finset.coe_union]
    exact C.disjoint_snd.union_right C'.disjoint_snd
  mark_mem j := Finset.mem_union_left _ (C.mark_mem j)
  exists_mem_fst y := (C.exists_mem_fst y).imp fun _ h => ⟨Finset.mem_union_left _ h.1, h.2⟩
  exists_mem_snd y := (C.exists_mem_snd y).imp fun _ h => ⟨Finset.mem_union_left _ h.1, h.2⟩

theorem le_sup_left (C C' : NodeCover F) (h1 : Disjoint C.fst C'.snd) (h2 : Disjoint C'.fst C.snd) :
    C ≤ C.sup C' h1 h2 := by
  classical exact ⟨Finset.subset_union_left, Finset.subset_union_left⟩

theorem le_sup_right (C C' : NodeCover F) (h1 : Disjoint C.fst C'.snd)
    (h2 : Disjoint C'.fst C.snd) : C' ≤ C.sup C' h1 h2 := by
  classical exact ⟨Finset.subset_union_right, Finset.subset_union_right⟩

/-- Two covers have common refinements with a third one. -/
theorem exists_disjoint (C C' : NodeCover F) : ∃ D : NodeCover F,
    (Disjoint C.fst D.snd ∧ Disjoint D.fst C.snd) ∧ Disjoint C'.fst D.snd ∧
      Disjoint D.fst C'.snd := by
  classical
  have hB : (branches F.curve.node).Finite := (finite_range _).union (finite_range _)
  set M : Finset F.curve.carrier := Finset.univ.image fun j : Fin h => F.curve.mark (j.castAdd n)
  have hM (D : NodeCover F) : M ⊆ D.snd := Finset.image_subset_iff.2 fun j _ => D.mark_mem j
  obtain ⟨T, hT, hT'⟩ := exists_finset_components (hB.union (C.fst ∪ C'.fst).finite_toSet)
  obtain ⟨S, hS, hS'⟩ := exists_finset_components
    (hB.union (M ∪ T ∪ (C.snd ∪ C'.snd)).finite_toSet)
  rw [disjoint_union_left, Finset.disjoint_coe] at hS hT
  obtain ⟨hS, hS1⟩ := hS
  obtain ⟨hT, hT1⟩ := hT
  rw [Finset.disjoint_union_left, Finset.disjoint_union_left (s := C.snd)] at hS1
  rw [Finset.disjoint_union_left] at hT1
  refine ⟨{
    fst := S
    snd := M ∪ T
    disjoint := hS1.1.symm
    disjoint_fst := hS
    disjoint_snd := by
      rw [Finset.coe_union]
      exact (C.disjoint_snd.mono_right (Finset.coe_subset.2 (hM C))).union_right hT
    mark_mem := fun j => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    exists_mem_fst := hS'
    exists_mem_snd := fun y => (hT' y).imp fun _ h => ⟨Finset.mem_union_right _ h.1, h.2⟩ },
    ⟨?_, hS1.2.1.symm⟩, ?_, hS1.2.2.symm⟩
  · exact Finset.disjoint_union_right.2 ⟨C.disjoint.mono_right (hM C), hT1.1⟩
  · exact Finset.disjoint_union_right.2 ⟨C'.disjoint.mono_right (hM C'), hT1.2⟩

end NodeCover

variable {C C' : NodeCover F}

/-- The restriction of sections to a finer cover. -/
def restrictOverlap (hC : C ≤ C') : OverlapSections C →ₗ[ℝ] OverlapSections C' where
  toFun p := (fun i => ⟨(p.1 i).1, polarSections_mono (union_subset_union
    (Finset.coe_subset.2 hC.1) (Finset.coe_subset.2 hC.2)) (p.1 i).2⟩, p.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (P Q : ℕ) (ε : ℝ) (μ : Fin h → ℕ)

theorem innerSections_le_comap (hC : C ≤ C') :
    innerSections C ≤ (innerSections C').comap (restrictOverlap hC) :=
  fun _ hp => ⟨fun i => polarSections_mono (Finset.coe_subset.2 hC.1) (hp.1 i), hp.2⟩

theorem outerSections_le_comap (hC : C ≤ C') :
    outerSections C P Q ε μ ≤ (outerSections C' P Q ε μ).comap (restrictOverlap hC) :=
  fun _ hp => ⟨fun i => polarSections_mono (Finset.coe_subset.2 hC.2) (hp.1 i), hp.2⟩

/-- The **restriction** of classes to a finer cover. -/
def JoinObstructions.restrict (hC : C ≤ C') :
    JoinObstructions C P Q ε μ →ₗ[ℝ] JoinObstructions C' P Q ε μ :=
  Submodule.mapQ _ _ (restrictOverlap hC) (sup_le
    ((innerSections_le_comap hC).trans (Submodule.comap_mono le_sup_left))
    ((outerSections_le_comap P Q ε μ hC).trans (Submodule.comap_mono le_sup_right)))

variable {P Q ε μ}

theorem JoinObstructions.restrict_nodeObstruction (hC : C ≤ C') (w : Fin h → Fin 3 → ℂ) :
    restrict P Q ε μ hC (nodeObstruction C P Q ε μ w) = nodeObstruction C' P Q ε μ w :=
  rfl

/-- **The sum of the residues** does not change if the cover becomes finer. -/
theorem sum_residueAt_finer (hC : C ≤ C') {S : Set F.curve.carrier} (hS : S ⊆ C.snd) {l : ℤ}
    {v : Bool → F.curve.carrier → ℂ}
    (hv : v ∈ polarSections F.curve.node F.toFun l (C.fst ∪ C.snd : Set F.curve.carrier))
    {θ : Bool → atlas ℂ F.curve.carrier → ℂ → ℂ} (hθ : θ ∈ markForms F.curve.node F.toFun (-l) S) :
    ∑ x ∈ C'.snd, residueAt (lineProduct F.toFun v θ) x =
      ∑ x ∈ C.snd, residueAt (lineProduct F.toFun v θ) x := by
  refine (Finset.sum_subset hC.2 fun x hx hxC => ?_).symm
  have hxx : (chartMem x).1.symm (chartAt ℂ x x) = x :=
    (chartAt ℂ x).left_inv (mem_chart_source ℂ x)
  refine residue_eq_zero_of_analyticAt (analyticAt_markProduct F.mdifferentiable.continuous
    (C.snd.finite_toSet.subset hS) hv.2.1 hθ (e := chartMem x) (mem_chart_target ℂ x) ?_ ?_)
  · rw [hxx]
    exact not_or.2 ⟨disjoint_right.1 C'.disjoint_snd hx, fun h => hxC (hS h)⟩
  · rw [hxx]
    filter_upwards [(C.fst.finite_toSet.union C.snd.finite_toSet).isClosed.isOpen_compl.mem_nhds
      (not_or.2 ⟨fun h => Finset.disjoint_left.1 C'.disjoint (hC.1 h) hx, hxC⟩)]
      with y hy b hb using ((hv.1 b y).1 hb).2 hy

theorem JoinObstructions.restrictObstruction_restrict (hC : C ≤ C')
    (x : JoinObstructions C P Q ε μ) :
    restrictObstruction C' P Q ε μ (restrict P Q ε μ hC x) = restrictObstruction C P Q ε μ x := by
  obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  refine Prod.ext (funext fun i => LinearMap.ext fun θ => ?_) rfl
  have h := sum_residueAt_finer hC (empty_subset _) (p.1 i).2 (Subtype.prop
    (toMarkForms F.curve.node _ F.mdifferentiable.continuous F.toFun_node finite_empty θ))
  simp only [residueAt_toMarkForms] at h
  exact h

/-- **A finer cover gives an isomorphic group.** -/
theorem JoinObstructions.bijective_restrict (hC : C ≤ C') :
    Bijective (restrict P Q ε μ hC) := by
  obtain ⟨-, -, -, h1, -⟩ := exact_deformations C P Q ε μ
  obtain ⟨-, -, h2, h3, h4⟩ := exact_deformations C' P Q ε μ
  obtain ⟨-, -, h5, -, h6⟩ := exact_deformations C P Q ε μ
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
  · obtain ⟨w, rfl⟩ := (h1 x).1 (by rw [← restrictObstruction_restrict hC, hx, map_zero])
    exact (h5 w).2 ((h2 w).1 hx)
  · obtain ⟨x, hx⟩ := h6 (restrictObstruction C' P Q ε μ y)
    obtain ⟨w, hw⟩ := (h3 (y - restrict P Q ε μ hC x)).1 (by
      rw [map_sub, restrictObstruction_restrict, hx, sub_self])
    exact ⟨x + nodeObstruction C P Q ε μ w, by
      rw [map_add, restrict_nodeObstruction, hw, add_sub_cancel]⟩

variable (F P Q ε μ)

/-- The **cohomology group `H¹(Σ)`** of a curve with discs: the families of classes for all covers
that agree under restriction to finer covers. -/
def joinClasses : Submodule ℝ (∀ C : NodeCover F, JoinObstructions C P Q ε μ) where
  carrier := {x | ∀ C C' (hC : C ≤ C'), JoinObstructions.restrict P Q ε μ hC (x C) = x C'}
  zero_mem' _ _ _ := map_zero _
  add_mem' hx hy C C' hC := (map_add _ _ _).trans (congrArg₂ _ (hx C C' hC) (hy C C' hC))
  smul_mem' c _ hx C C' hC := (map_smul _ c _).trans (congrArg _ (hx C C' hC))

variable {F P Q ε μ}

/-- A class is given by one cover. -/
theorem joinClasses.ext {x y : joinClasses F P Q ε μ} (C : NodeCover F) (h : x.1 C = y.1 C) :
    x = y := by
  refine Subtype.ext (funext fun C' => ?_)
  obtain ⟨D, ⟨h1, h2⟩, h3, h4⟩ := C.exists_disjoint C'
  have h5 {C C' : NodeCover F} (hC : C ≤ C') : x.1 C = y.1 C ↔ x.1 C' = y.1 C' := by
    rw [← x.2 C C' hC, ← y.2 C C' hC, (JoinObstructions.bijective_restrict hC).1.eq_iff]
  exact (h5 (C'.le_sup_left D h3 h4)).2 ((h5 (C'.le_sup_right D h3 h4)).1
    ((h5 (C.le_sup_right D h1 h2)).2 ((h5 (C.le_sup_left D h1 h2)).1 h)))

end GromovWitten.FixedMaps
