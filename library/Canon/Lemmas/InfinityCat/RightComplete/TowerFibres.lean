import Canon.Lemmas.InfinityCat.Limits.LimitTransformation
import Canon.Lemmas.InfinityCat.RightComplete.TowerCoreflector
import Canon.Lemmas.InfinityCat.Stable.ExactLift

/-!
# Fibres of truncation towers

The coreflection of the fibre of a map of truncation towers is a truncation tower: the coreflectors
of the degrees preserve pullbacks, so they invert the maps of the fibre when they invert those of
the towers.

## Main results

* `InfinityCat.app_mem_truncationTowers_of_isPullbackSquare`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- A transformation of pullback squares is invertible at the first corner if it is at the
others. -/
theorem isInvertibleEdge_component_of_squares {D : SSet.{u}} [Quasicategory D]
    (H : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ D)
    (h₀ : IsPullbackSquare ((unitSquareTriangle 0 1).map (ι₀ ≫ H))
      ((unitSquareTriangle 1 0).map (ι₀ ≫ H)))
    (h₁ : IsPullbackSquare ((unitSquareTriangle 0 1).map (ι₁ ≫ H))
      ((unitSquareTriangle 1 0).map (ι₁ ≫ H)))
    (hH : ∀ a b : Fin 2, (a, b) ≠ (0, 0) → IsInvertibleEdge (Edge.mk' (SSet.yonedaEquiv
      (lift (SSet.const (unitSquareVertex a b)) (𝟙 Δ[1]) ≫ H)))) :
    IsInvertibleEdge (Edge.mk' (SSet.yonedaEquiv
      (lift (SSet.const (unitSquareVertex 0 0)) (𝟙 Δ[1]) ≫ H))) := by
  refine IsFinalCone.isInvertibleEdge_component H (h := cospanCollapse)
    ((Category.comp_id _).symm.trans ((Category.assoc _ _ _).trans
      (ι₀_cospanCollapse_comp (𝟙 ((Δ[1] : SSet.{u}) ⊗ Δ[1])))))
    ((isPullbackSquare_iff_isFinalCone (z := ι₀ ≫ H)).1 h₀)
    ((isPullbackSquare_iff_isFinalCone (z := ι₁ ≫ H)).1 h₁) fun k => ?_
  obtain ⟨a, b, hab, hk⟩ := cospanCollapse_vertex_ne k
  rw [hk]
  exact hH a b hab

variable {C K D : SSet.{u}}

/-- Let a map carry the values of a square of diagrams to pullback squares.  It inverts the value at
an edge of the first corner if it inverts those of the others. -/
theorem isInvertibleEdge_corner_of_evalAt [Quasicategory D] (R : C ⟶ D)
    (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom K).obj C)
    (hz : ∀ v, IsPullbackSquare ((unitSquareTriangle 0 1).map ((z ≫ SSet.evalAt C v) ≫ R))
      ((unitSquareTriangle 1 0).map ((z ≫ SSet.evalAt C v) ≫ R))) {k l : K _⦋0⦌} (e : Edge k l)
    (he : ∀ a b : Fin 2, (a, b) ≠ (0, 0) →
      IsInvertibleEdge ((e.map (homOfVertex (z.app _ (unitSquareVertex a b)))).map R)) :
    IsInvertibleEdge ((e.map (homOfVertex (z.app _ (unitSquareVertex 0 0)))).map R) := by
  let g := SSet.yonedaEquiv.symm e.edge
  let H : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ D :=
    lift (snd _ _ ≫ g) (fst _ _) ≫ MonoidalClosed.uncurry z ≫ R
  have hcomp : ∀ a b : Fin 2, SSet.yonedaEquiv (lift (SSet.const (unitSquareVertex a b)) (𝟙 Δ[1]) ≫
      H) = ((e.map (homOfVertex (z.app _ (unitSquareVertex a b)))).map R).edge := fun a b => by
    have hq : lift (SSet.const (unitSquareVertex a b)) (𝟙 Δ[1]) ≫ H =
        g ≫ homOfVertex (z.app _ (unitSquareVertex a b)) ≫ R := by
      rw [← InfinityFoundations.homVertexEquiv_symm_eq_homOfVertex,
        homVertexEquiv_symm_app_eq_lift_comp_uncurry]
      simp only [H, ← Category.assoc, comp_lift, lift_snd, lift_fst, Category.id_comp, comp_const,
        Category.comp_id]
    rw [hq, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  have h₀ : ι₀ ≫ H = (z ≫ SSet.evalAt C k) ≫ R := by
    rw [comp_evalAt, ← e.src_eq, ← yonedaEquiv_symm_app_vertex_zero]
    simp only [H, ← Category.assoc, comp_lift, ι₀_snd, ι₀_fst, const_comp, g]
  have h₁ : ι₁ ≫ H = (z ≫ SSet.evalAt C l) ≫ R := by
    rw [comp_evalAt, ← e.tgt_eq, ← yonedaEquiv_symm_app_vertex_one]
    simp only [H, ← Category.assoc, comp_lift, ι₁_snd, ι₁_fst, const_comp, g]
  exact isInvertibleEdge_of_edge_eq (f := Edge.mk' _) (hcomp 0 0)
    (isInvertibleEdge_component_of_squares H (h₀ ▸ hz k) (h₁ ▸ hz l) fun a b hab =>
      isInvertibleEdge_of_edge_eq (hcomp a b).symm (he a b hab))

variable {P Q : Set (C _⦋0⦌)}

/-- **The coreflection of the fibre of a map of truncation towers is a truncation tower.** -/
theorem app_mem_truncationTowers_of_isPullbackSquare (h : IsTStructure C P Q)
    {T : (ihom (nerve (ULift.{u} ℤ))).obj C ⟶ (fullSubcomplex _ (connectiveTowers P) : SSet.{u})}
    (hT : IsCoreflector T) (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom (nerve (ULift.{u} ℤ))).obj C)
    (hz₀ : IsZeroVertex _ (z.app _ (unitSquareVertex 0 1)))
    (hz : IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z))
    (h₁ : z.app _ (unitSquareVertex 1 0) ∈ truncationTowers P Q)
    (h₂ : z.app _ (unitSquareVertex 1 1) ∈ truncationTowers P Q) :
    (T.app _ (z.app _ (unitSquareVertex 0 0))).1 ∈ truncationTowers P Q := by
  have hC := h.isStableCategory
  have := hC.quasicategory
  choose R hR using exists_isCoreflector_connectiveFrom h
  rw [hT.app_mem_truncationTowers_iff h hR]
  intro k l e
  have hzero := isZeroVertex_evalAt_app hC hz₀
  have : Quasicategory (fullSubcomplex C (connectiveFrom C P (-(nerveEquiv k).down)) : SSet.{u}) :=
    quasicategory_fullSubcomplex _
  refine isInvertibleEdge_corner_of_evalAt _ z (fun v => (hR _).isPullbackSquare_comp _
    ((isPullbackSquare_iff_evalAt hC z hzero).1 hz v)) e fun a b hab => ?_
  fin_cases a <;> fin_cases b
  · exact absurd rfl hab
  · have hv := fun v => (evalAt_app_eq_homOfVertex_app (z.app _ (unitSquareVertex 0 1)) v) ▸ hzero v
    exact (IsStronglyInitial.isInvertibleEdge (isStronglyInitial_of_isHomInitial (hv k).1)
      (isStronglyInitial_of_isHomInitial (hv l).1) _).map _
  · exact ((mem_truncationTowers_iff_isInvertibleEdge hR h).1 h₁).2 e
  · exact ((mem_truncationTowers_iff_isInvertibleEdge hR h).1 h₂).2 e

end InfinityCat
