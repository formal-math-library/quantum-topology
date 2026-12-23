/-
Piecewise linear compatibility of smooth complexes in the proofs is the official one.
-/
import Canon.Bridge.Proofs.PL.Basic
import Canon.Published2.SmoothComplex.Compatible
import Canon.Topology.ThreeManifold.Moise.Proofs.Boundary.Domain.Stage

/-!
# Piecewise linearly compatible smooth complexes

Two smooth complexes in a 3-manifold are compatible over a set `Z` in the sense of the proofs,
`Canon.CutComplex.IsPLChangeOn`, when the changes between them are piecewise affine over `Z`.  When
`Z` lies in both complexes this is the official notion
`Published2.SmoothComplex.IsPLCompatibleOn`.  The official notion does not depend on the points of
`Z` outside of one of the complexes, where the change has no meaning.

## Main results

* `Published2.Links.SmoothComplex.isPLCompatibleOn_iff`: for every set.
* `Published2.Links.SmoothComplex.isPLChangeOn_iff`: for a set that lies in both complexes.
-/

open Function Geometry Set Topology

namespace Published2.Links.SmoothComplex

open Published2.SmoothComplex

/-- A selection among affine maps, read along a continuous map. -/
private theorem isAffineSelectionAt_comp {P Q V W : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W] {ι : Q → V} {k : Q → W} {e : P → Q}
    (he : Continuous e) {p : P} (h : PL.IsAffineSelectionAt ι k (e p)) :
    PL.IsAffineSelectionAt (ι ∘ e) (k ∘ e) p :=
  h.comp (PL.isAffineSelectionAt_of_eventually_eq_affine (AffineMap.id ℝ V)
    (.of_forall fun _ => rfl)) he.continuousAt

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [T2Space X]
  {D : Set X}

/-- The change from one complex to the other is piecewise affine over the part of `Z` in both if and
only if, on the pairs of points with the same image in `Z`, the second point is locally given by
finitely many affine maps of the first. -/
private theorem isPiecewiseAffineOn_iff (S T : Canon.CutComplex D) (Z : Set X) :
    Canon.IsPiecewiseAffineOn (invFunOn T.map T.complex.space ∘ S.map)
      (S.complex.space ∩ S.map ⁻¹' (Z ∩ (S.image ∩ T.image))) ↔
    ∀ p : {p : S.complex.space × T.complex.space // S.map p.1 = T.map p.2 ∧ S.map p.1 ∈ Z},
      PL.IsAffineSelectionAt (fun q => q.1.1.1) (fun q => q.1.2.1) p := by
  have hT : ∀ y ∈ T.complex.space, invFunOn T.map T.complex.space (T.map y) = y :=
    fun y hy => T.isSmooth.injOn.leftInvOn_invFunOn hy
  have hc : ContinuousOn (invFunOn T.map T.complex.space ∘ S.map)
      (S.complex.space ∩ S.map ⁻¹' (Z ∩ (S.image ∩ T.image))) :=
    (Canon.continuousOn_invFunOn T.isSmooth.isCompact_space T.isSmooth.continuousOn
      T.isSmooth.injOn).comp (S.isSmooth.continuousOn.mono inter_subset_left) fun x hx => hx.2.2.2
  rw [PL.isPiecewiseAffineOn_iff_forall_isAffineSelectionAt, and_iff_right hc]
  constructor
  · intro h p
    have he : Continuous fun q : {p : S.complex.space × T.complex.space //
        S.map p.1 = T.map p.2 ∧ S.map p.1 ∈ Z} =>
        (⟨q.1.1, q.1.1.2, q.2.2, mem_image_of_mem _ q.1.1.2, q.2.1 ▸ mem_image_of_mem _ q.1.2.2⟩ :
          ↥(S.complex.space ∩ S.map ⁻¹' (Z ∩ (S.image ∩ T.image)))) := by fun_prop
    refine (isAffineSelectionAt_comp he (h _)).congr_of_eventuallyEq (.of_forall fun q => ?_)
    exact ((congrArg _ q.2.1).trans (hT _ q.1.2.2)).symm
  · intro h x
    have hm : ∀ x ∈ S.complex.space ∩ S.map ⁻¹' (Z ∩ (S.image ∩ T.image)),
        invFunOn T.map T.complex.space (S.map x) ∈ T.complex.space ∧
          T.map (invFunOn T.map T.complex.space (S.map x)) = S.map x := fun x hx =>
      ⟨invFunOn_mem hx.2.2.2, invFunOn_eq hx.2.2.2⟩
    have he : Continuous fun x : ↥(S.complex.space ∩ S.map ⁻¹' (Z ∩ (S.image ∩ T.image))) =>
        (⟨(⟨x, x.2.1⟩, ⟨_, (hm x x.2).1⟩), (hm x x.2).2.symm, x.2.2.1⟩ :
          {p : S.complex.space × T.complex.space // S.map p.1 = T.map p.2 ∧ S.map p.1 ∈ Z}) :=
      ((continuous_subtype_val.subtype_mk _).prodMk
        ((continuousOn_iff_continuous_domRestrict.1 hc).subtype_mk _)).subtype_mk _
    exact isAffineSelectionAt_comp he (h _)

/-- **Compatibility over any set.**  Two smooth complexes are officially compatible over `Z` if and
only if the changes between them are piecewise affine over the part of `Z` in both. -/
theorem isPLCompatibleOn_iff (S T : Canon.CutComplex D) (Z : Set X) :
    IsPLCompatibleOn S.complex S.map T.complex T.map Z ↔
      S.IsPLChangeOn T (Z ∩ (S.image ∩ T.image)) := by
  have h := isPiecewiseAffineOn_iff T S Z
  rw [inter_comm T.image] at h
  rw [Canon.CutComplex.IsPLChangeOn, isPiecewiseAffineOn_iff, h, IsPLCompatibleOn, forall_and]
  refine and_congr_right fun _ => ⟨fun h p => ?_, fun h p => ?_⟩
  · exact isAffineSelectionAt_comp (P := {p : T.complex.space × S.complex.space //
      T.map p.1 = S.map p.2 ∧ T.map p.1 ∈ Z}) (e := fun q => ⟨q.1.swap, q.2.1.symm,
        q.2.1 ▸ q.2.2⟩) ((continuous_swap.comp continuous_subtype_val).subtype_mk _) (h _)
  · exact isAffineSelectionAt_comp (P := {p : S.complex.space × T.complex.space //
      S.map p.1 = T.map p.2 ∧ S.map p.1 ∈ Z}) (e := fun q => ⟨q.1.swap, q.2.1.symm,
        q.2.1 ▸ q.2.2⟩) ((continuous_swap.comp continuous_subtype_val).subtype_mk _) (h _)

/-- **Compatibility over a set in both complexes** is the official one. -/
theorem isPLChangeOn_iff (S T : Canon.CutComplex D) {Z : Set X} (hS : Z ⊆ S.image)
    (hT : Z ⊆ T.image) :
    S.IsPLChangeOn T Z ↔ IsPLCompatibleOn S.complex S.map T.complex T.map Z := by
  rw [isPLCompatibleOn_iff, inter_eq_left.2 (subset_inter hS hT)]

end Published2.Links.SmoothComplex
