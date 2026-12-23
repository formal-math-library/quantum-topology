/-
Closed manifolds are bordisms between empty bordisms.
-/
import Canon.Lemmas.Bordism.TwoClosed
import Canon.Manifold.Orientation.ModelChange
import Canon.Published3.Bordism.ClosedTwoBordism

/-!
# Closed manifolds are bordisms between empty bordisms

A closed manifold of dimension `m + 2` with charts in `ℝ^(m + 2)` gets charts in the model
`[0, ∞) × ([0, ∞) × ℝ^m)` of the bordisms with corners by exponentials of two coordinates.

## Main result

* `Published3.exists_isClosedTwoBordism`: every closed oriented manifold is a 2-morphism between
  empty bordisms.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Published3

open BordismB

/-- A splitting of `ℝ^(m + 2)` as `ℝ × ℝ^(m + 1)`. -/
def cornerSplit (m : ℕ) : EuclideanSpace ℝ (Fin (m + 2)) ≃L[ℝ]
    EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin (m + 1)) :=
  ContinuousLinearEquiv.ofFinrankEq (by simp; omega)

/-- The chart of the model `[0, ∞) × ([0, ∞) × ℝ^m)` by `ℝ^(m + 2)` with the exponentials of two
coordinates. -/
def cornerChart (m : ℕ) : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m + 2)))
    (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (m + 1))) :=
  (cornerSplit m).toHomeomorph.toOpenPartialHomeomorph ≫ₕ
    ((EuclideanHalfSpace.expChart 1).prod (EuclideanHalfSpace.expChart (m + 1)))

/-- The chart is defined everywhere. -/
theorem mem_source_cornerChart (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 2))) :
    x ∈ (cornerChart m).source :=
  ⟨mem_univ _, mem_univ _, mem_univ _⟩

/-- The chart is smooth. -/
theorem contMDiffOn_cornerChart (m : ℕ) : ContMDiffOn (𝓡 (m + 2)) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞
    (cornerChart m) (cornerChart m).source := by
  have h1 : ContMDiff (𝓡 (m + 2)) (𝓡 1) ∞ fun x => (cornerSplit m x).1 :=
    (contDiff_fst.comp (cornerSplit m).contDiff).contMDiff
  have h2 : ContMDiff (𝓡 (m + 2)) (𝓡 (m + 1)) ∞ fun x => (cornerSplit m x).2 :=
    (contDiff_snd.comp (cornerSplit m).contDiff).contMDiff
  have h3 := ((Manifold.contMDiffOn_expChart 1 ∞).comp (s := (cornerChart m).source) h1.contMDiffOn
    fun _ _ => mem_univ _).prodMk
      ((Manifold.contMDiffOn_expChart (m + 1) ∞).comp h2.contMDiffOn fun _ _ => mem_univ _)
  rw [chartedSpaceSelf_prod] at h3
  exact h3

/-- The inverse of the chart is smooth. -/
theorem contMDiffOn_cornerChart_symm (m : ℕ) :
    ContMDiffOn ((𝓡∂ 1).prod (𝓡∂ (m + 1))) (𝓡 (m + 2)) ∞ (cornerChart m).symm
      (cornerChart m).target := by
  let s : Set (EuclideanHalfSpace 1 × EuclideanHalfSpace (m + 1)) := (cornerChart m).target
  have h : ∀ p ∈ s, p.1 ∈ (EuclideanHalfSpace.expChart 1).target ∧
      p.2 ∈ (EuclideanHalfSpace.expChart (m + 1)).target := fun p hp => hp.1
  have h1 := ((Manifold.contMDiffOn_expChart_symm 1 ∞).comp (s := s)
    contMDiffOn_fst fun p hp => (h p hp).1).prodMk_space
      ((Manifold.contMDiffOn_expChart_symm (m + 1) ∞).comp contMDiffOn_snd fun p hp => (h p hp).2)
  rw [chartedSpaceSelf_prod] at h1
  exact (cornerSplit m).symm.contDiff.contMDiff.comp_contMDiffOn h1

/-- Every closed oriented manifold of dimension `m + 2` is a 2-morphism between given bordisms
without points. -/
theorem exists_isClosedTwoBordism {m : ℕ} {M N : ClosedOrientedManifold m} (S T : BordismB M N)
    [IsEmpty S.carrier] [IsEmpty T.carrier] {X : Type} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin (m + 2))) X] [IsManifold (𝓡 (m + 2)) ∞ X]
    (o : Manifold.Orientation (𝓡 (m + 2)) X) : ∃ W : TwoBordism S T, IsClosedTwoBordism W o := by
  have hM : IsEmpty M.carrier := ⟨fun x => isEmptyElim (S.inCollar (Manifold.halfLineMk 0, x))⟩
  have hN : IsEmpty N.carrier := ⟨fun y => isEmptyElim (S.outCollar (Manifold.halfLineMk 0, y))⟩
  let Y := Manifold.ModelChange (cornerChart m) X fun _ => mem_source_cornerChart m _
  have hY : IsManifold ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ Y :=
    Manifold.ModelChange.isManifold _ _ (contMDiffOn_cornerChart m)
      (contMDiffOn_cornerChart_symm m) X _
  let D : X ≃ₘ^∞⟮𝓡 (m + 2), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ Y :=
    Manifold.ModelChange.diffeomorph _ _ (contMDiffOn_cornerChart m)
      (contMDiffOn_cornerChart_symm m) X _
  have hb : BoundarylessManifold ((𝓡∂ 1).prod (𝓡∂ (m + 1))) Y :=
    ⟨fun y => ((D.isLocalDiffeomorph _).isInteriorPoint_iff (by simp)).1
      (BoundarylessManifold.isInteriorPoint (x := D.symm y))⟩
  refine ⟨TwoBordism.ofClosed S T Y (Manifold.ModelChange.orientation
    ((contMDiffOn_cornerChart m).of_le (by simp))
    ((contMDiffOn_cornerChart_symm m).of_le (by simp)) o), inferInstance, inferInstance, D.symm, ?_⟩
  exact Manifold.ModelChange.preserves_equiv_symm _ _ o

end Published3
