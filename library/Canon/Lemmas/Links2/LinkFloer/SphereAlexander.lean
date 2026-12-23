/-
Multiplicities at the basepoints of a diagram of the unknot on the sphere.
-/
import Canon.Lemmas.Links2.LinkFloer.SphereDiagrams
import Canon.Lemmas.Links2.LinkFloer.SphereTurns

/-!
# Classes of discs and the basepoints of the unknot

The four basepoints of the diagram of the unknot lie in the four regions of the two great circles,
so the multiplicities of a class of discs there are its turns.

## Main results

* `Published2.LinkFloer.Sphere.component_unknot_eq`: the link has one component.
* `Published2.LinkFloer.Sphere.grade_sub_grade`: the multiplicities give the difference of the
  gradings.
-/

open Set FloerAnalysis HeegaardFloer HeegaardFloer.SphereMaslov
open FloerAnalysis.SpherePair
open Canon.Models.RiemannSphereOnePoint

namespace Published2.LinkFloer.Sphere

/-- The link of the diagram of the unknot has at most one component. -/
theorem component_unknot_eq (κ κ' : unknot.Component) : κ = κ' := by
  have hσ : ∀ j : Fin 2, unknot.componentOfW j = unknot.componentOfZ j := fun j =>
    Quot.sound ⟨_, _, rfl, rfl, Or.inl ((linkDiagram_mem (hσ := _) (hτ := _)).1 j)⟩
  have hτ : ∀ j : Fin 2, unknot.componentOfW (Equiv.swap (0 : Fin 2) 1 j) = unknot.componentOfZ j :=
    fun j => Quot.sound ⟨_, _, rfl, rfl, Or.inr ((linkDiagram_mem (hσ := _) (hτ := _)).2 j)⟩
  have hw : ∀ i : Fin 2, unknot.componentOfW i = unknot.componentOfW (0 : Fin 2) :=
    Fin.forall_fin_two.2 ⟨rfl, (hτ 0).trans (hσ 0).symm⟩
  have h : ∀ κ : unknot.Component, κ = unknot.componentOfW (0 : Fin 2) := by
    rintro ⟨i | j⟩
    exacts [hw i, (hσ j).symm.trans (hw j)]
  exact (h κ).trans (h κ').symm

/-- The difference of the gradings `0` and `-1` of the two generators is the sum of the
multiplicities of a class of discs at the basepoints of the second kind minus the sum of those at
the basepoints of the first kind. -/
theorem grade_sub_grade (x y : diagram.Generator)
    (φ : WhitneyClass (torus (range ∘ diagram.lower)) (torus (range ∘ diagram.upper))
      (x : SymmetricProductSpace diagram.Surface diagram.d) y) {nw nz : Fin 2 → ℤ}
    (hw : ∀ i : Fin 2, IsClassMultiplicity (range ∘ diagram.lower) (range ∘ diagram.upper)
      (diagram.w i) φ (nw i))
    (hz : ∀ j : Fin 2, IsClassMultiplicity (range ∘ diagram.lower) (range ∘ diagram.upper)
      (unknot.z j) φ (nz j)) :
    grade x - grade y = nz 0 + nz 1 - (nw 0 + nw 1) := by
  obtain ⟨n, hg, -, hn⟩ := exists_turns x y φ
  have h : ∀ i : Fin 4, ∀ m : ℤ, IsClassMultiplicity (range ∘ diagram.lower) (range ∘ diagram.upper)
      (regionPoint i : OnePoint ℂ) φ m → m = n i := fun i m =>
    hn i (regionPoint i) m (im_regionPoint_ne_zero i) (norm_regionPoint_ne_one i)
      (sameRegion_regionPoint_iff.2 rfl)
  rw [hg, h 0 _ (hw 0), h 3 _ (hw 1), h 2 _ (hz 0), h 1 _ (hz 1)]
  ring

end Published2.LinkFloer.Sphere
