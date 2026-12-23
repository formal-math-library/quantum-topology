/-
The completed group algebra of the fundamental group of configurations.
-/
import Canon.Lemmas.KZ.PureHolonomy
import Canon.Lemmas.Braid.Magnus.CompletionEquiv

/-!
# The completed group algebra of loops of configurations

At any configuration of `n` distinct points of the plane the linear extension of the
Knizhnik–Zamolodchikov holonomy identifies the powers of the augmentation ideal of the group
algebra of the fundamental group, the product running the left loop first, with the filtration by
degree: it detects them, every series is a value up to high degree, and coherent sequences
correspond to series. So the group algebra completed at the augmentation ideal is the completed
algebra of horizontal chord diagrams.

## Main results

* `KZ.lin_loopHolonomy_mem_degreeGE_iff`: the powers of the augmentation ideal.
* `KZ.existsUnique_limit_loopHolonomy`, `KZ.exists_coherent_loopHolonomy`: the completion.
-/

open MonoidAlgebra GroupAlgebra ChordDiagram GradedCompletion

noncomputable section

namespace KZ

variable {n : ℕ} (x : TopCat.configurationSpace (Fin n) ℂ)

/-- The loops at a configuration as a group, the product running the left loop first. -/
abbrev LoopGroup : Type :=
  (FundamentalGroup (TopCat.configurationSpace (Fin n) ℂ) x)ᵐᵒᵖ

variable {x}

/-- The linear extension of the holonomy through an isomorphism with the pure braid group. -/
theorem lin_loopHolonomy_mapDomain (ψ : ↥(Braid.PureBraidGroup n) ≃* LoopGroup x)
    (a : MonoidAlgebra ℂ ↥(Braid.PureBraidGroup n)) :
    lin ℂ (loopHolonomy x) (mapDomainAlgHom ℂ ℂ ψ.toMonoidHom a) =
      lin ℂ ((loopHolonomy x).comp ψ.toMonoidHom) a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y z hy hz => rw [map_add, map_add, map_add, hy, hz]
  | single g c => simp [mapDomainAlgHom_apply]

/-- Every element of the group algebra of loops comes from the group algebra of pure braids. -/
theorem mapDomain_symm_loop (ψ : ↥(Braid.PureBraidGroup n) ≃* LoopGroup x)
    (a : MonoidAlgebra ℂ (LoopGroup x)) :
    mapDomainAlgHom ℂ ℂ ψ.toMonoidHom (mapDomainAlgHom ℂ ℂ ψ.symm.toMonoidHom a) = a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y z hy hz => rw [map_add, map_add, hy, hz]
  | single g c => simp [mapDomainAlgHom_apply]

/-- The holonomy takes the powers of the augmentation ideal, and nothing else, into the series
without terms of lower degree. -/
theorem lin_loopHolonomy_mem_degreeGE_iff (a : MonoidAlgebra ℂ (LoopGroup x)) (d : ℕ) :
    lin ℂ (loopHolonomy x) a ∈ degreeGE (HorizontalAlgebra.gradedPart ℂ n) d ↔
      a ∈ augPow ℂ (LoopGroup x) d := by
  obtain ⟨ψ, hψ⟩ := exists_pureHolonomy x
  constructor
  · intro h
    rw [← mapDomain_symm_loop ψ a, lin_loopHolonomy_mapDomain] at h
    rw [← mapDomain_symm_loop ψ a]
    exact mapDomain_mem_augPow _ (hψ.mem_augPow_of_lin_mem_degreeGE h)
  · intro h
    rw [← mapDomain_symm_loop ψ a, lin_loopHolonomy_mapDomain]
    exact hψ.lin_mem_degreeGE (mapDomain_mem_augPow _ h)

/-- Every series is a value of the linear extension of the holonomy up to high degree. -/
theorem exists_lin_loopHolonomy_sub_mem
    (y : GradedCompletion (HorizontalAlgebra.gradedPart ℂ n)) (d : ℕ) :
    ∃ a : MonoidAlgebra ℂ (LoopGroup x),
      lin ℂ (loopHolonomy x) a - y ∈ degreeGE (HorizontalAlgebra.gradedPart ℂ n) d := by
  obtain ⟨ψ, hψ⟩ := exists_pureHolonomy x
  obtain ⟨a, ha⟩ := hψ.exists_lin_sub_mem_degreeGE y d
  exact ⟨mapDomainAlgHom ℂ ℂ ψ.toMonoidHom a, by rwa [lin_loopHolonomy_mapDomain]⟩

/-- A coherent sequence in the group algebra of loops has exactly one limit. -/
theorem existsUnique_limit_loopHolonomy (a : ℕ → MonoidAlgebra ℂ (LoopGroup x))
    (ha : ∀ d, a (d + 1) - a d ∈ augPow ℂ (LoopGroup x) d) :
    ∃! y, ∀ d, lin ℂ (loopHolonomy x) (a d) - y ∈
      degreeGE (HorizontalAlgebra.gradedPart ℂ n) d := by
  obtain ⟨ψ, hψ⟩ := exists_pureHolonomy x
  have hb : ∀ d, mapDomainAlgHom ℂ ℂ ψ.symm.toMonoidHom (a (d + 1)) -
      mapDomainAlgHom ℂ ℂ ψ.symm.toMonoidHom (a d) ∈
        augPow ℂ ↥(Braid.PureBraidGroup n) d := fun d => by
    rw [← map_sub]
    exact mapDomain_mem_augPow _ (ha d)
  simpa only [← lin_loopHolonomy_mapDomain, mapDomain_symm_loop] using
    hψ.existsUnique_limit _ hb

/-- Every series is the limit of a coherent sequence in the group algebra of loops. -/
theorem exists_coherent_loopHolonomy
    (y : GradedCompletion (HorizontalAlgebra.gradedPart ℂ n)) :
    ∃ a : ℕ → MonoidAlgebra ℂ (LoopGroup x),
      (∀ d, a (d + 1) - a d ∈ augPow ℂ (LoopGroup x) d) ∧
        ∀ d, lin ℂ (loopHolonomy x) (a d) - y ∈
          degreeGE (HorizontalAlgebra.gradedPart ℂ n) d := by
  choose a ha using exists_lin_loopHolonomy_sub_mem (x := x) y
  refine ⟨a, fun d => (lin_loopHolonomy_mem_degreeGE_iff _ d).mp ?_, ha⟩
  rw [map_sub, ← sub_sub_sub_cancel_right _ _ y]
  exact sub_mem (degreeGE_antitone _ (Nat.le_succ d) (ha (d + 1))) (ha d)

end KZ

end
