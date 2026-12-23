import Canon.Other.Proofs.Skein.SkeinCategory
import Canon.RibbonGraph.Surface.Boundary

/-!
# The objects of the skein category of a surface

The proofs take as objects of the skein category of a surface the finite families of framed,
coloured and directed points at distinct places. The official objects are the finite sets of such
points. Up to numbering they are the same.

## Main definitions and results

* `Published2.Links.SkeinCategory.pointSet`: the set of points of a family.
* `Published2.Links.SkeinCategory.pointSet_surjective`,
  `Published2.Links.SkeinCategory.pointSet_eq_iff`: every finite set arises, from one family up to
  numbering.
-/

open Set TopologicalSpace
open scoped Manifold

namespace Published2.Links.SkeinCategory

open Canon (SkeinObject)
open RibbonGraphB (SurfaceBoundary)

variable {V E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S]

/-- The set of points of a family of framed, coloured and directed points of a surface. -/
def pointSet (X : SkeinObject V I S) : SurfaceBoundary I (⊤ : Opens S) V where
  pts := range fun i => (X.point i, X.colour i, X.upward i)
  finite := finite_range _
  mem_surface _ _ := mem_univ _
  framing_ne_zero := by
    rintro _ ⟨i, rfl⟩
    exact X.framing_ne_zero i
  position_injective := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    rw [X.injective_proj h]

/-- **Objects agree.** Every finite set of framed, coloured and directed points of a surface is the
set of points of a family. -/
theorem pointSet_surjective :
    Function.Surjective (pointSet : SkeinObject V I S → SurfaceBoundary I (⊤ : Opens S) V) := by
  intro A
  have := A.finite.to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin A.pts
  let X : SkeinObject V I S :=
    { size := n
      point := fun i => (e.symm i).1.1
      colour := fun i => (e.symm i).1.2.1
      upward := fun i => (e.symm i).1.2.2
      framing_ne_zero := fun i => A.framing_ne_zero _ (e.symm i).2
      injective_proj := fun i j h => e.symm.injective
        (Subtype.ext (A.position_injective _ (e.symm i).2 _ (e.symm j).2 h)) }
  refine ⟨X, ?_⟩
  rw [pointSet, SurfaceBoundary.mk.injEq]
  exact (e.symm.surjective.range_comp Subtype.val).trans Subtype.range_coe

/-- Two families of framed, coloured and directed points have the same set of points exactly when
they differ by their numbering. -/
theorem pointSet_eq_iff {X Y : SkeinObject V I S} : pointSet X = pointSet Y ↔
    ∃ e : Fin X.size ≃ Fin Y.size, ∀ i,
      Y.point (e i) = X.point i ∧ Y.colour (e i) = X.colour i ∧ Y.upward (e i) = X.upward i := by
  have hinj (Z : SkeinObject V I S) :
      Function.Injective fun i => (Z.point i, Z.colour i, Z.upward i) :=
    fun i j h => Z.injective_proj (congrArg (fun a => a.1.proj) h)
  rw [pointSet, pointSet, SurfaceBoundary.mk.injEq]
  constructor
  · intro h
    refine ⟨(Equiv.ofInjective _ (hinj X)).trans
      ((Equiv.setCongr h).trans (Equiv.ofInjective _ (hinj Y)).symm), fun i => ?_⟩
    have h' := Equiv.apply_ofInjective_symm (hinj Y)
      (Equiv.setCongr h (Equiv.ofInjective _ (hinj X) i))
    exact ⟨congrArg Prod.fst h', congrArg (fun a => a.2.1) h', congrArg (fun a => a.2.2) h'⟩
  · rintro ⟨e, he⟩
    rw [← e.surjective.range_comp]
    exact congrArg range (funext fun i => by
      rw [Function.comp_apply, (he i).1, (he i).2.1, (he i).2.2])

end Published2.Links.SkeinCategory
