/-
The maps of the continuation edges at vertices of genus zero.
-/
import Canon.FloerAnalysis.Naturality.System
import Canon.Lemmas.FloerTheory.Naturality.ContinuationGenusZero
import Canon.Lemmas.FloerAnalysis.Naturality.CountedMaps

/-!
# Edge maps in genus zero

A diagram of genus zero has one path, so a continuation edge at such a vertex is a loop, and every
family of strips counts the constant strip alone: the edge has the identity as its one map.

## Main results

* `FloerTheory.NaturalitySystem.path_eq_of_genus_eq_zero`: the loop.
* `FloerTheory.NaturalitySystem.isMap_continuation_iff_of_genus_eq_zero`: its map.
-/

open scoped Manifold ContDiff Polynomial
open Set HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.NaturalitySystem

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}

/-- In genus zero there is one path. -/
theorem path_eq_of_genus_eq_zero {D : AnalyticDiagram X.orientation} (h0 : D.genus = 0)
    (J J' : D.StructurePath) : J = J' := by
  have hd : D.genus + 1 - 1 = 0 := by omega
  have : Subsingleton (Fin (D.genus + 1 - 1) → ℂ) :=
    ⟨fun a b => funext fun k => (Fin.cast hd k).elim0⟩
  exact funext fun r => funext fun x => ContinuousLinearMap.ext fun v =>
    Subsingleton.elim (α := Fin (D.genus + 1 - 1) → ℂ) _ _

/-- **The continuation edge of a vertex of genus zero has the identity and no other map.** -/
theorem isMap_continuation_iff_of_genus_eq_zero (n : FloerVertex X f s)
    (h0 : n.diagram.genus = 0) (m : n.floerGroup →ₗ[(ZMod 2)[X]] n.floerGroup) :
    (ElementaryMove.continuation n n.path n.mem_generic).IsMap m ↔ m = LinearMap.id := by
  classical
  have hd : n.diagram.genus + 1 - 1 = 0 := by omega
  have hsub : Subsingleton n.diagram.SymProduct := ⟨fun x y => by
    obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
    obtain ⟨q, rfl⟩ := SymmetricProductSpace.mk_surjective y
    exact congrArg _ (funext fun k => (Fin.cast hd k).elim0)⟩
  have hchain : ∀ K, continuationChainMap n.diagram f s K = LinearMap.id := fun K => by
    refine Finsupp.lhom_ext fun q r => Finsupp.ext fun q' => ?_
    obtain ⟨x, i⟩ := q
    obtain ⟨y, k⟩ := q'
    have hfin : FlavourLevels.IsSummable (fun (x y : ↥(n.diagram.spinGenerators s)) =>
        continuationCount (range ∘ n.diagram.lower) (range ∘ n.diagram.upper) n.diagram.basepoint K
          x.1.1 y.1.1) f.levels :=
      FlavourLevels.isSummable_of_finite (fun a b => (Set.finite_singleton (0 : ℤ)).subset
        fun j hj => not_not.1 fun hne : j ≠ 0 => hj <| by
          simp only [ContinuationEdge.continuationCount_of_eq_zero hd, if_neg hne]) _
    rw [continuationChainMap_eq_levelMap,
      FlavourLevels.levelMap_single_apply hfin, ContinuationEdge.continuationCount_of_eq_zero hd,
      LinearMap.id_apply, Finsupp.single_apply]
    have hxy : x = y := Subtype.ext (Subtype.ext (hsub.elim _ _))
    simp only [Prod.ext_iff, sub_eq_zero, hxy, true_and, Subtype.ext_iff]
    split_ifs <;> simp
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨T, K, -, -, hi⟩ := h
    rw [hchain] at hi
    exact hi.unique InducesOnHomology.id
  · rintro rfl
    obtain ⟨m, ⟨T, K, hK, hreg, hi⟩, -⟩ :=
      ContinuationEdge.exists_bijective_isContinuationMap_of_genus_eq_zero n.diagram (f := f)
        (s := s) h0 (J' := n.path) n.mem_generic.1
    exact ⟨T, K, hK, hreg, by rw [hchain]; exact InducesOnHomology.id⟩

end FloerTheory.NaturalitySystem

end
