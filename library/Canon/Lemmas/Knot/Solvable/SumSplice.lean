/-
The zero surgery on a connected sum as a splice of the zero surgeries on the summands.
-/
import Canon.Lemmas.Knot.Solvable.SpliceHomology
import Canon.Lemmas.Knot.Solvable.SplicePieces
import Canon.Lemmas.Knot.Solvable.SumTubes

/-!
# The zero surgery on a connected sum

The zero surgery on a connected sum of two knots is the union of the zero surgeries on the two
summands, each without an open solid torus whose core and whose longitude give the first homology,
glued along the boundary tori by the identity of the parameters.

## Main results

* `Knot.exists_sum_splice`: the splice.
-/

open CategoryTheory AlgebraicTopology Metric Topology Function
open scoped Manifold

noncomputable section

namespace Knot

open CappedTube (Sphere₃)

/-- **The zero surgery on a connected sum is the splice of the zero surgeries on the summands.** -/
theorem exists_sum_splice (K₁ K₂ : Link (𝓡 3) Sphere₃ 1) :
    ∃ (K L₁ L₂ : Link (𝓡 3) Sphere₃ 1), K₁.IsotopicB L₁ ∧ K₂.IsotopicB L₂ ∧
      IsSphereConnectedSum K₁ K₂ K ∧
      ∃ (T : Tube K) (T₁ : Tube L₁) (T₂ : Tube L₂) (M M₁ M₂ : Type) (_ : TopologicalSpace M)
        (_ : TopologicalSpace M₁) (_ : TopologicalSpace M₂),
        T.IsZeroFramed ∧ T₁.IsZeroFramed ∧ T₂.IsZeroFramed ∧
        Manifold3.IsDehnSurgery T (fun _ => 0) (fun _ => 1) M ∧
        Manifold3.IsDehnSurgery T₁ (fun _ => 0) (fun _ => 1) M₁ ∧
        Manifold3.IsDehnSurgery T₂ (fun _ => 0) (fun _ => 1) M₂ ∧
        ∃ (z₁ : C(Circle × ℂ, M₁)) (z₂ : C(Circle × ℂ, M₂))
          (c₁ : C(Circle, ↥(z₁ '' {u | ‖u.2‖ < 1})ᶜ)) (c₂ : C(Circle, ↥(z₂ '' {u | ‖u.2‖ < 1})ᶜ))
          (a₁ : C(↥(z₁ '' {u | ‖u.2‖ < 1})ᶜ, M)) (a₂ : C(↥(z₂ '' {u | ‖u.2‖ < 1})ᶜ, M)),
          (∀ u, (c₁ u : M₁) = z₁ (u, 1)) ∧ (∀ u, (c₂ u : M₂) = z₂ (u, 1)) ∧
          Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom c₁)) ∧
          Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom c₂)) ∧
          IsOpenEmbedding z₁ ∧ IsOpenEmbedding z₂ ∧
          Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom z₁)) ∧
          Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom z₂)) ∧
          IsClosedEmbedding a₁ ∧ IsClosedEmbedding a₂ ∧
          Set.range a₁ ∪ Set.range a₂ = Set.univ ∧
          ∀ x y, a₁ x = a₂ y ↔ ∃ u, ‖u.2‖ = 1 ∧ z₁ u = x.1 ∧ z₂ u = y.1 := by
  obtain ⟨K, L₁, L₂, hL₁, hL₂, hsum, T, T₁, T₂, ε, c, hε, hε1, hc, -, hz, hz₁, hz₂, hs₁, hs₂,
    h₁, h₂, hf₁, hf₂⟩ := exists_sumTubes K₁ K₂
  have hT₁ : CappedTube.IsCapped 1 ε c T₁ :=
    { sigma := one_mul 1
      eps_pos := hε
      eps_lt_one := hε1
      gap_pos := hc
      standard := fun t w ht => hs₁ t w (by linarith)
      far := fun t w ht => by
        have := hf₁ t w (by linarith)
        linarith }
  have hT₂ : CappedTube.IsCapped (-1) ε c T₂ :=
    { sigma := by norm_num
      eps_pos := hε
      eps_lt_one := hε1
      gap_pos := hc
      standard := fun t w ht => hs₂ t w (by linarith)
      far := fun t w ht => by
        have := hf₂ t w (by linarith)
        linarith }
  obtain ⟨a₁, a₂, ha₁, ha₂, hcov, hmeet⟩ := CappedTube.exists_splice hT₁ hT₂ h₁ h₂
  obtain ⟨c₁, hc₁, hC₁⟩ := hT₁.exists_longitude hz₁
  obtain ⟨c₂, hc₂, hC₂⟩ := hT₂.exists_longitude hz₂
  exact ⟨K, L₁, L₂, hL₁, hL₂, hsum, T, T₁, T₂, T.ZeroSurgerySpace, T₁.ZeroSurgerySpace,
    T₂.ZeroSurgerySpace, inferInstance, inferInstance, inferInstance, hz, hz₁, hz₂,
    T.isDehnSurgery_zeroSurgerySpace, T₁.isDehnSurgery_zeroSurgerySpace,
    T₂.isDehnSurgery_zeroSurgerySpace, hT₁.solidTorus, hT₂.solidTorus, c₁, c₂, a₁, a₂, hc₁, hc₂,
    hC₁, hC₂, hT₁.isOpenEmbedding_solidTorus, hT₂.isOpenEmbedding_solidTorus,
    hT₁.bijective_map_solidTorus hz₁, hT₂.bijective_map_solidTorus hz₂, ha₁, ha₂, hcov, hmeet⟩

end Knot
