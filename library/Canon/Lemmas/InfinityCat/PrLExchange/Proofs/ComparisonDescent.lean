import Canon.Lemmas.InfinityCat.CoCartesianSectionsUniversal
import Canon.Lemmas.InfinityCat.LeftAnodyneDescent
import Canon.Lemmas.InfinityCat.LocalObjects.Cone
import Canon.Lemmas.InfinityCat.MarkedDescent.Homotopy
import Canon.Lemmas.InfinityCat.Monadicity.GoodVertices
import Canon.Lemmas.InfinityCat.PrLDuality.OppositeArrows

/-!
# Descent along a transformation of cones

Let two diagrams on a cone agree on its base, and let sections over both descend to the base.  Then
sections over a transformation between them that is constant on the base descend to its end, and
sections over its component at the cone point to the end of this edge.

## Main results

* `InfinityCat.leftAnodyne_op_conePoint`
* `InfinityCat.MarkedPair.descends_component`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

/-- The cone point is left anodyne in the opposite of the cone. -/
theorem leftAnodyne_op_conePoint (K : SSet.{u}) : leftAnodyne (opFunctor.map (conePoint K)) := by
  have sq := ((IsPushout.of_hasPushout (ι₁ : K ⟶ K ⊗ Δ[1])
    (stdSimplex.isTerminalObj₀.from K)).map opEquivalence.functor).flip
  refine MorphismProperty.of_isPushout (P := leftAnodyne) sq ?_
  let e : K.op ⊗ Δ[1] ≅ (K ⊗ Δ[1]).op :=
    ⟨opCylinder K, opCylinderInv K, opCylinder_opCylinderInv K, opCylinderInv_opCylinder K⟩
  have i : Arrow.mk (ι₀ : K.op ⟶ K.op ⊗ Δ[1]) ≅ Arrow.mk (opFunctor.map (ι₁ : K ⟶ K ⊗ Δ[1])) :=
    Arrow.isoMk (Iso.refl _) e ((Category.id_comp _).trans (ι₀_opCylinder K).symm)
  exact (leftAnodyne.arrow_mk_iso_iff i).1 (leftAnodyne_ι₀ K.op)

namespace MarkedPair

variable {K L S X : SSet.{u}} {q : X ⟶ S} [Quasicategory S] (hq : IsCoCartesianFibration q)
include hq

/-- Sections over a cylinder descend to its start. -/
theorem descends_ι₀ (v : K ⊗ Δ[1] ⟶ S) : Descends q v ι₀ :=
  have : Mono (ι₀ : K ⟶ K ⊗ Δ[1]) := mono_of_mono_fac (ι₀_fst K)
  descends_of_leftAnodyne hq (leftAnodyne_ι₀ K) v

/-- Sections over a transformation that is constant on the base descend to its end. -/
theorem descends_ι₁_of_base {r : K ⟶ L} {G : L ⊗ Δ[1] ⟶ S} {p : K ⟶ S}
    (hG : r ▷ Δ[1] ≫ G = fst _ _ ≫ p) (h₀ : Descends q (ι₀ ≫ G) r)
    (h₁ : Descends q (ι₁ ≫ G) r) : Descends q G ι₁ := by
  have hfst : Descends q p (fst K Δ[1]) :=
    (descends_ι₀ hq (fst K Δ[1] ≫ p)).of_comp_right
      (by rw [ι₀_fst]; exact descends_id hq.1 p)
  have hK : Descends q (r ▷ Δ[1] ≫ G) ι₁ := by
    rw [hG]
    exact hfst.of_comp_left (by rw [ι₁_fst]; exact descends_id hq.1 p)
  have hr : Descends q G (r ▷ Δ[1]) :=
    (descends_ι₀ hq (r ▷ Δ[1] ≫ G)).of_comp_right (by
      rw [ι₀_comp]
      exact (descends_ι₀ hq G).comp h₀)
  exact h₁.of_comp_right (by rw [← ι₁_comp]; exact hr.comp hK)

/-- Sections over the component of such a transformation at a left anodyne point descend to both of
its ends. -/
theorem descends_component {r : K ⟶ L} {G : L ⊗ Δ[1] ⟶ S} {p : K ⟶ S}
    (hG : r ▷ Δ[1] ≫ G = fst _ _ ≫ p) (h₀ : Descends q (ι₀ ≫ G) r)
    (h₁ : Descends q (ι₁ ≫ G) r) {t : L _⦋0⦌}
    (ht : leftAnodyne (SSet.const t : Δ[0] ⟶ L)) (i : Fin 2) :
    Descends q (lift (SSet.const t) (𝟙 Δ[1]) ≫ G)
      (SSet.const (stdSimplex.obj₀Equiv.symm i) : Δ[0] ⟶ Δ[1]) := by
  have : Mono (SSet.const t : Δ[0] ⟶ L) := ⟨fun _ _ _ => stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have : Mono (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ (Δ[1] : SSet.{u})) :=
    ⟨fun _ _ _ => stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have hj : ∀ i : Fin 2, (SSet.const (stdSimplex.obj₀Equiv.symm i) : Δ[0] ⟶ Δ[1]) ≫
      lift (SSet.const t) (𝟙 Δ[1]) = SSet.const t ≫ lift (𝟙 L) (SSet.const
        (stdSimplex.obj₀Equiv.symm i)) := fun i => by
    rw [comp_lift, comp_lift, comp_const, comp_const, Category.comp_id, Category.comp_id]
  have hv (v : L ⟶ S) : Descends q v (SSet.const t : Δ[0] ⟶ L) := descends_of_leftAnodyne hq ht v
  have hz := descends_of_leftAnodyne hq (leftAnodyne_vertexZero.{u} 1)
    (lift (SSet.const t) (𝟙 Δ[1]) ≫ G)
  have hl : Descends q G (lift (SSet.const t) (𝟙 Δ[1])) := hz.of_comp_right (by
    rw [hj]
    exact (descends_ι₀ hq G).comp (hv _))
  fin_cases i
  · exact hz
  · refine hl.of_comp_left ?_
    have := (descends_ι₁_of_base hq hG h₀ h₁).comp (hv _)
    exact (hj 1).symm ▸ this

end MarkedPair

end InfinityCat

end
