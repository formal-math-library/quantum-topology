/-
Diagrams of the unknot and of the unlink on the sphere, with two basepoints of each kind.
-/
import Canon.Lemmas.Links2.LinkFloer.OneInEachComponent
import Canon.Lemmas.Links2.LinkFloer.SphereComponents
import Canon.Published2.LinkFloer.Diagram

/-!
# Link diagrams on the sphere

The real circle and the unit circle cut the Riemann sphere into four regions, with the basepoints
`i / 2` and `-2 i` of the first kind in two opposite ones.  With the basepoints `2 i` and `-i / 2`
of the second kind in the other two regions the diagram presents the unknot; with the basepoints
`i / 3` and `-3 i`, next to those of the first kind, it presents the unlink with two components.

## Main definitions

* `Published2.LinkFloer.Sphere.unknot`, `Published2.LinkFloer.Sphere.unlink`: the two diagrams.
-/

open Set FloerAnalysis OnePoint HeegaardFloer HeegaardFloer.SphereMaslov
open Canon.Models.RiemannSphereOnePoint

noncomputable section

namespace Published2.LinkFloer.Sphere

/-- The diagram of the two great circles of the sphere with the basepoints `i / 2` and `-2 i` of the
first kind and two further basepoints `z`, which are numbered in two ways by the basepoints on the
same side of the real circle and of the unit circle. -/
@[reducible] def linkDiagram (z : Fin 2 → ℂ) (hz : Function.Injective z)
    (hwz : ∀ m n, SpherePair.basepoint m ≠ z n) (σ τ : Equiv.Perm (Fin 2))
    (hσ : ∀ m, (z m : OnePoint ℂ) ∈ connectedComponentIn (realCircle 0)ᶜ (SpherePair.basepoint (σ m)))
    (hτ : ∀ m, (z m : OnePoint ℂ) ∈
      connectedComponentIn (unitCircle 0)ᶜ (SpherePair.basepoint (τ m))) : LinkDiagram where
  toPointedDiagram := SpherePair.diagram
  z m := (z m : OnePoint ℂ)
  basepoint_injective := Function.Injective.sumElim SpherePair.diagram.w_injective
    (OnePoint.coe_injective.comp hz) hwz
  lower_component_z p hp := by
    rw [iUnion_lower_upper.1] at hp ⊢
    exact existsUnique_mem_connectedComponentIn σ hσ (SpherePair.component_real hp)
  upper_component_z p hp := by
    rw [iUnion_lower_upper.2] at hp ⊢
    exact existsUnique_mem_connectedComponentIn τ hτ (SpherePair.component_unit hp)

/-- The basepoints of the second kind lie in the components of those of the first kind that the two
permutations say. -/
theorem linkDiagram_mem {z : Fin 2 → ℂ} {hz : Function.Injective z}
    {hwz : ∀ m n, SpherePair.basepoint m ≠ z n} {σ τ : Equiv.Perm (Fin 2)}
    {hσ : ∀ m, (z m : OnePoint ℂ) ∈ connectedComponentIn (realCircle 0)ᶜ (SpherePair.basepoint (σ m))}
    {hτ : ∀ m, (z m : OnePoint ℂ) ∈
      connectedComponentIn (unitCircle 0)ᶜ (SpherePair.basepoint (τ m))} :
    (∀ m : Fin 2, (linkDiagram z hz hwz σ τ hσ hτ).z m ∈ connectedComponentIn
        (⋃ l, range ((linkDiagram z hz hwz σ τ hσ hτ).lower l))ᶜ
        ((linkDiagram z hz hwz σ τ hσ hτ).w (σ m))) ∧
      ∀ m : Fin 2, (linkDiagram z hz hwz σ τ hσ hτ).z m ∈ connectedComponentIn
        (⋃ l, range ((linkDiagram z hz hwz σ τ hσ hτ).upper l))ᶜ
        ((linkDiagram z hz hwz σ τ hσ hτ).w (τ m)) := by
  rw [iUnion_lower_upper.1, iUnion_lower_upper.2]
  exact ⟨hσ, hτ⟩

/-- Example. A diagram of the unknot: the basepoints `2 i` and `-i / 2` of the second kind. -/
@[reducible] def unknot : LinkDiagram :=
  linkDiagram ![2 * Complex.I, -(Complex.I / 2)]
    (fun m n h => by
      have h' := congrArg Complex.im h
      fin_cases m <;> fin_cases n <;> simp at h' ⊢ <;> norm_num at h')
    (fun m n h => by
      fin_cases m <;> fin_cases n <;>
        have h' := congrArg Complex.im (OnePoint.coe_injective h) <;>
        simp [regionPoint] at h' <;> norm_num at h')
    1 (Equiv.swap 0 1)
    (fun m => by
      fin_cases m
      · exact mem_component_real (by simp [regionPoint])
      · exact mem_component_real (by simp [regionPoint]))
    (fun m => by
      fin_cases m
      · exact mem_component_unit_of_gt (by simp) (by simp [regionPoint])
      · exact mem_component_unit_of_lt (by simp; norm_num) (by simp [regionPoint]; norm_num))

/-- Example. A diagram of the unlink with two components: the basepoints `i / 3` and `-3 i` of the
second kind. -/
@[reducible] def unlink : LinkDiagram :=
  linkDiagram ![Complex.I / 3, -(3 * Complex.I)]
    (fun m n h => by
      have h' := congrArg Complex.im h
      fin_cases m <;> fin_cases n <;> simp at h' ⊢ <;> norm_num at h')
    (fun m n h => by
      fin_cases m <;> fin_cases n <;>
        have h' := congrArg Complex.im (OnePoint.coe_injective h) <;>
        simp [regionPoint] at h' <;> norm_num at h')
    1 1
    (fun m => by
      fin_cases m
      · exact mem_component_real (by simp [regionPoint])
      · exact mem_component_real (by simp [regionPoint]))
    (fun m => by
      fin_cases m
      · exact mem_component_unit_of_lt (by simp; norm_num) (by simp [regionPoint]; norm_num)
      · exact mem_component_unit_of_gt (by simp) (by simp [regionPoint]))

end Published2.LinkFloer.Sphere
