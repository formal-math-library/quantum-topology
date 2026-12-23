/-
The signed count of the generators of a diagram as a determinant of crossings.
-/
import Canon.Lemmas.KnotFloer.GenusDetection.ChoiceSums

/-!
# Counts of generators by determinants

The signed count of the generators of a diagram is the determinant of the matrix of the signed
crossings.

## Main results

* `FloerAnalysis.GenusDetection.exists_crossings`: the crossings and their signs.
* `FloerAnalysis.GenusDetection.sum_cornerSign_eq_det`: the signed count.
-/

open Set Function HeegaardFloer
open HeegaardFloer.ClassMaslov (cornerSign lineSign)

noncomputable section

namespace FloerAnalysis.GenusDetection

variable {D : PointedDiagram}

/-- Each pair of circles has finitely many common points and each of them has a sign. -/
theorem exists_crossings (D : PointedDiagram) :
    ∃ (C : Fin D.d → Fin D.d → Finset D.Surface) (ν : D.Surface → ℤˣ),
      (∀ a b p, p ∈ C a b ↔ p ∈ range (D.lower a) ∧ p ∈ range (D.upper b)) ∧
      ∀ a b s t, D.lower a s = D.upper b t →
        ν (D.lower a s) = lineSign (velocity (D.lower a) s) (velocity (D.upper b) t) := by
  classical
  have hfin : ((⋃ i, range (D.lower i)) ∩ ⋃ j, range (D.upper j)).Finite :=
    finite_curves_inter D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
  obtain ⟨ν, hν⟩ := Grid.exists_crossingSign D
  refine ⟨fun a b => hfin.toFinset.filter fun p => p ∈ range (D.lower a) ∧ p ∈ range (D.upper b),
    ν, fun a b p => ?_, hν⟩
  rw [Finset.mem_filter, Finite.mem_toFinset]
  exact ⟨And.right, fun h => ⟨⟨mem_iUnion.2 ⟨a, h.1⟩, mem_iUnion.2 ⟨b, h.2⟩⟩, h⟩⟩

variable [Fintype D.Generator] {σ τ : D.Generator → Fin D.d → Circle}
  {ρ : D.Generator → Equiv.Perm (Fin D.d)}
  {C : Fin D.d → Fin D.d → Finset D.Surface} {ν : D.Surface → ℤˣ} {R : Type*} [CommRing R]

/-- **The signed count** of the generators is the determinant of the signed crossings. -/
theorem sum_cornerSign_eq_det
    (hσ : ∀ x, SymmetricProductSpace.mk (fun j => D.lower j (σ x j)) =
      (x : SymmetricProductSpace D.Surface D.d))
    (hρ : ∀ x, (fun j => D.upper j (τ x j)) = (fun j => D.lower j (σ x j)) ∘ ρ x)
    (hC : ∀ a b p, p ∈ C a b ↔ p ∈ range (D.lower a) ∧ p ∈ range (D.upper b))
    (hν : ∀ a b s t, D.lower a s = D.upper b t →
      ν (D.lower a s) = lineSign (velocity (D.lower a) s) (velocity (D.upper b) t)) :
    ∑ x, ((cornerSign D.lower D.upper (σ x) (τ x) (ρ x) : ℤ) : R) =
      (Matrix.of fun a b => ∑ p ∈ C a b, ((ν p : ℤ) : R)).det := by
  classical
  have h := Grid.sum_cornerSign_mul_eq_sum_choices hσ hρ hC hν fun _ => (1 : R)
  simp only [mul_one] at h
  rw [h, Matrix.det_apply]
  simp only [Matrix.of_apply, Finset.prod_univ_sum]

end FloerAnalysis.GenusDetection

end
