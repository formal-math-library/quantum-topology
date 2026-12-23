import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.LevelTower

/-!
# The plus complex of graded counts

The proofs about rational surgery put the complex `CF⁺` of given counts, its variable `U`, a right
inverse of `U` and its grading into one record.

## Main results

* `Published3.Links.LevelTower.polynomialHomology_levelTower`: for the counts of a Heegaard diagram,
  the homology of the record is the group `HF⁺` of the diagram.
* `Published3.Links.LevelTower.levelTower_gr`, `levelTower_S_single`: the grading and the right
  inverse of `U`.
-/

open HeegaardFloer FurtherProofs.RationalSurgery.FloerAnalysis.GradedTower
  FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula
open scoped Manifold

namespace Published3.Links.LevelTower

/-- **The homology of the record is `HF⁺`**, for the holomorphic discs of a Heegaard diagram. -/
theorem polynomialHomology_levelTower {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {a b : Fin d → Set S} {z : S}
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {G : Set ↥(torus a ∩ torus b)} [Finite G] {M : G → ℤ}
    (H : IsGradedBy (fun x y : G => levelCount SymmetricProductSpace.mk a b z J x.1.1 y.1.1) M)
    (hsq : ∀ v, levelDifferential _ Flavour.plus.levels
      (levelDifferential _ Flavour.plus.levels v) = 0) :
    polynomialHomology (levelTower H hsq).U (levelTower H hsq).d =
      floerHomology a b z J Flavour.plus G :=
  rfl

variable {G : Type*} [Finite G] {c : G → G → ℤ → ZMod 2} {M : G → ℤ} (H : IsGradedBy c M)
  (hsq : ∀ v, levelDifferential c Flavour.plus.levels
    (levelDifferential c Flavour.plus.levels v) = 0)

/-- The degree of `[x, i]` in the record is `M x + 2 i`. -/
theorem levelTower_gr (x : G) (i : Flavour.plus.levels) :
    (levelTower H hsq).gr (x, i) = M x + 2 * i :=
  rfl

/-- The right inverse of `U` in the record sends `[x, i]` to `[x, i + 1]`. -/
theorem levelTower_S_single (x : G) {i j : Flavour.plus.levels} (h : (j : ℤ) = i + 1) :
    (levelTower H hsq).S (Finsupp.single (x, i) 1) = Finsupp.single (x, j) 1 := by
  have hj : (i : ℤ) + 1 ∈ Flavour.plus.levels := h ▸ j.2
  obtain rfl : j = ⟨i + 1, hj⟩ := Subtype.ext h
  change Finsupp.linearCombination (ZMod 2)
    (_ : (G × Flavour.plus.levels) → ((G × Flavour.plus.levels) →₀ ZMod 2)) _ = _
  rw [Finsupp.linearCombination_single, dif_pos hj, one_smul]

end Published3.Links.LevelTower
