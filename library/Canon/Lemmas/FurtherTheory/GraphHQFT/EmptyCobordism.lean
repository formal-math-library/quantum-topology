/-
The empty cobordism.
-/
import Canon.Lemmas.DefectTQFT.HQFT.SphereCobordism

/-!
# The empty cobordism

## Main results

* `FurtherTheory.GraphHQFT.exists_isEmpty_xCobordism`: there is a cobordism without points.
* `FurtherTheory.GraphHQFT.nonempty_xHomeomorph`: X-manifolds without points are X-homeomorphic.
* `FurtherTheory.GraphHQFT.exists_disjointUnion_of_isEmpty`: the union with such a cobordism.
-/

open Set DefectTQFT HQFT
open scoped Manifold ContDiff

universe v'

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-- X-manifolds without points are X-homeomorphic. -/
theorem nonempty_xHomeomorph (M N : XManifold.{0} X x 2) [hM : IsEmpty M.M] [hN : IsEmpty N.M] :
    Nonempty (M.XHomeomorph N) :=
  ⟨{ toDiffeomorph :=
      { toEquiv := .equivOfIsEmpty _ _
        contMDiff_toFun := fun m => hM.elim m
        contMDiff_invFun := fun m => hN.elim m }
     isPreserving := fun m => hM.elim m
     image_basepoints := ext fun m => hN.elim m
     charMap_comp := fun m => hM.elim m }⟩

/-- Every cobordism is its disjoint union with one without points. -/
theorem exists_disjointUnion_of_isEmpty (W E : XCobordism.{0} X x 2) [hE : IsEmpty E.W] :
    ∃ D : W.DisjointUnion E W, D.i = id := by
  have h : ∀ (M N : XManifold.{0} X x 2) (hN : IsEmpty N.M), ∃ D : M.DisjointUnion N M, D.i = id :=
    fun M N hN =>
      ⟨{ i := id
         j := fun m => hN.elim m
         isLocalDiffeomorph_i := (Diffeomorph.refl (𝓡 2) M.M ∞).isLocalDiffeomorph
         isLocalDiffeomorph_j := fun m => hN.elim m
         injective_i := Function.injective_id
         injective_j := fun m => hN.elim m
         isPreserving_i := M.orientation.isPreserving_id
         isPreserving_j := fun m => hN.elim m
         isCompl_range := by
           rw [range_id, range_eq_empty]
           exact isCompl_top_bot
         basepoints := by simp [eq_empty_of_isEmpty N.basepoints]
         charMap_i := fun _ => rfl
         charMap_j := fun m => hN.elim m }, rfl⟩
  obtain ⟨D₀, h₀⟩ := h W.xBase₀ E.xBase₀ ⟨fun m => hE.elim (E.incl₀ m)⟩
  obtain ⟨D₁, h₁⟩ := h W.xBase₁ E.xBase₁ ⟨fun m => hE.elim (E.incl₁ m)⟩
  exact ⟨{ i := id
           j := fun w => hE.elim w
           isLocalDiffeomorph_i := (Diffeomorph.refl (𝓡∂ (2 + 1)) W.W ∞).isLocalDiffeomorph
           isLocalDiffeomorph_j := fun w => hE.elim w
           injective_i := Function.injective_id
           injective_j := fun w => hE.elim w
           isPreserving_i := W.orientation.isPreserving_id
           isPreserving_j := fun w => hE.elim w
           isCompl_range := by
             rw [range_id, range_eq_empty]
             exact isCompl_top_bot
           charMap_i := fun _ => rfl
           charMap_j := fun w => hE.elim w
           base₀ := D₀
           base₁ := D₁
           incl₀_i := fun m => congrArg W.incl₀ (congrFun h₀ m).symm
           incl₀_j := fun m => hE.elim (E.incl₀ m)
           incl₁_i := fun m => congrArg W.incl₁ (congrFun h₁ m).symm
           incl₁_j := fun m => hE.elim (E.incl₁ m) }, rfl⟩

variable (x)

/-- There is a cobordism without points. -/
theorem exists_isEmpty_xCobordism : ∃ E : XCobordism.{0} X x 2, IsEmpty E.W := by
  let : ChartedSpace (EuclideanHalfSpace (2 + 1)) Empty := ChartedSpace.empty _ _
  have h : Topology.IsClosedEmbedding (fun e => isEmptyElim e : SphereCobordism.emptySurface.M →
      Empty) :=
    ⟨⟨⟨Subsingleton.elim _ _⟩, fun e => isEmptyElim e⟩, by simp [range_eq_empty]⟩
  exact ⟨{ W := Empty
           isManifold := .empty _
           orientation := ⟨fun e => e.elim, fun e => e.elim⟩
           base₀ := SphereCobordism.emptySurface
           base₁ := SphereCobordism.emptySurface
           incl₀ := fun e => isEmptyElim e
           incl₁ := fun e => isEmptyElim e
           isClosedEmbedding₀ := h
           isClosedEmbedding₁ := h
           contMDiff₀ := fun e => isEmptyElim e
           contMDiff₁ := fun e => isEmptyElim e
           disjoint_range := by simp
           range_union := ext fun e => e.elim
           orientation₀ := fun e => isEmptyElim e
           orientation₁ := fun e => isEmptyElim e
           charMap := .const _ x
           charMap_basepoint₀ := fun e => isEmptyElim (α := SphereCobordism.emptySurface.M) e
           charMap_basepoint₁ := fun e => isEmptyElim (α := SphereCobordism.emptySurface.M) e },
    (inferInstance : IsEmpty Empty)⟩

end FurtherTheory.GraphHQFT

end
