/-
The two presentations of the surface group.
-/
import Canon.Lemmas.FurtherProofs.ThetaMetric.Basic

/-!
# The presentations of the surface group

## Main results

* `ThetaMetric.exists_pairGenerator_equiv`: the group with generators in pairs is the surface group.
-/

open FlatConnection Goldman
open scoped commutatorElement

namespace ThetaMetric

/-- **The group of the surface word is the surface group.** -/
theorem exists_pairGenerator_equiv (g : ℕ) :
    ∃ e : PresentedGroup {FreeGroup.mk (surfaceWord g)} ≃* SurfaceGroup g,
      ∀ x, e (PresentedGroup.of x) = pairGenerator g x := by
  let a : Fin g → PresentedGroup {FreeGroup.mk (surfaceWord g)} := fun i => PresentedGroup.of (i, 0)
  let b : Fin g → PresentedGroup {FreeGroup.mk (surfaceWord g)} := fun i => PresentedGroup.of (i, 1)
  have hab : commutatorPrefix a b g = 1 := by
    have h1 := map_commutatorPrefix (PresentedGroup.mk {FreeGroup.mk (surfaceWord g)})
      FurtherTheory.Faithful.handleA FurtherTheory.Faithful.handleB g
    rw [← FurtherTheory.Faithful.mk_handleWord le_rfl, FurtherTheory.Faithful.handleWord_self,
      PresentedGroup.one_of_mem (Set.mem_singleton _)] at h1
    exact h1.symm
  let F : PresentedGroup {FreeGroup.mk (surfaceWord g)} →* SurfaceGroup g :=
    PresentedGroup.toGroup (f := pairGenerator g) fun r hr => by
      rw [Set.mem_singleton_iff.1 hr, lift_pairGenerator_surfaceWord]
  let G : SurfaceGroup g →* PresentedGroup {FreeGroup.mk (surfaceWord g)} :=
    PresentedGroup.toGroup (f := Sum.elim a b) fun r hr => by
      rw [Set.mem_singleton_iff.1 hr, ← hab, commutatorPrefix_self, SurfaceGroup.relator,
        map_list_prod, List.map_ofFn]
      simp [Function.comp_def, map_commutatorElement]
  have hG : ∀ x, G (pairGenerator g x) = PresentedGroup.of x := by
    rintro ⟨i, j⟩
    fin_cases j <;> simp [G, pairGenerator, surfaceA, surfaceB, a, b]
  refine ⟨MonoidHom.toMulEquiv F G (PresentedGroup.ext fun x => ?_) (PresentedGroup.ext ?_),
    fun x => ?_⟩
  · simpa [F] using hG x
  · rintro (i | i) <;> simp [F, G, a, b, pairGenerator, surfaceA, surfaceB]
  · simp [F]

end ThetaMetric
