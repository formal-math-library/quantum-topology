/-
A cable space as a piece of the gluing of torsions.
-/
import Canon.Lemmas.CWComplex.HoledDiscPiece
import Canon.Lemmas.Kirby.CableSpace.Tube

/-!
# The torsion of a cable space

A covering with commutative group of the product of the circle with the disc less `k` holes, as a
cable space is by `Knot.Tube.exists_homeomorph_piece`, has a based complex computing its chains of
torsion `± (φ z - 1) ^ (k - 1)`, `z` the monodromy of the circle factor.

## Main results

* `Knot.Tube.exists_cableDiscPiece`.
-/

open CategoryTheory Set Metric Topology

universe u

namespace Knot.Tube

theorem cableDisc_eq (k : ℕ) :
    cableDisc k = closedBall (0 : ℂ) 2 \ ⋃ j, ball (cableCentre k j : ℂ) (cableRadius k) := by
  ext z
  simp [cableDisc, dist_eq_norm]

/-- **The torsion of a cable space**: `z` is the monodromy of every parallel circle. -/
theorem exists_cableDiscPiece {A F G : Type u} [TopologicalSpace A] [TopologicalSpace F]
    [CommGroup G] [MulAction G F] [ContinuousConstSMul G F] {q : F → A}
    (hq : IsQuotientCoveringMap q G) {k : ℕ} (e : A ≃ₜ UnitAddCircle × ↥(cableDisc k)) :
    ∃ z : G, (∀ h, ∃ Λ : C(ℝ, F), (∀ x : ℝ, e (q (Λ x)) = ((x : UnitAddCircle), h)) ∧
        ∀ x, Λ (x + 1) = z • Λ x) ∧
      ∃ (N : ℕ → ℕ) (P : ChainComplex (ModuleCat.{u} (MonoidAlgebra ℤ G)) ℕ)
        (b : ∀ n, Module.Basis (Fin (N n)) (MonoidAlgebra ℤ G) (P.X n))
        (g : P ⟶ RelCWComplex.equivariantSingularComplex ℤ F G),
        ChainComplex.InjectiveOnHomology g ∧ ChainComplex.SurjectiveOnHomology g ∧
        (∀ i, k + 1 < i → N i = 0) ∧
        ∀ {K : Type u} [Field K] (φ : MonoidAlgebra ℤ G →+* K),
          φ (MonoidAlgebra.of ℤ G z) ≠ 1 →
          ∃ ε : ℤˣ, Torsion.acyclicTorsion (ExtendScalars.complex φ P)
              (fun n => ExtendScalars.basis φ (b n)) =
            ((ε : ℤ) : K) * (φ (MonoidAlgebra.of ℤ G z) - 1) ^ ((k : ℤ) - 1) := by
  let ρ : ℝ := if k = 0 then 1 else cableRadius k
  have hρ : 0 < ρ := by
    simp only [ρ]
    split_ifs with h
    · exact one_pos
    · exact cableRadius_pos (⟨0, Nat.pos_of_ne_zero h⟩ : Fin k)
  have hρe : ∀ j : Fin k, ρ = cableRadius k := fun j => if_neg (Fin.pos j).ne'
  have hX : cableDisc k = closedBall (0 : ℂ) 2 \ ⋃ j, ball (cableCentre k j : ℂ) ρ := by
    rw [cableDisc_eq]
    exact congrArg _ (iUnion_congr fun j => by rw [hρe j])
  have hin : ∀ j, closedBall (cableCentre k j : ℂ) ρ ⊆ interior (closedBall (0 : ℂ) 2) := by
    intro j w hw
    rw [interior_closedBall _ (by norm_num : (2 : ℝ) ≠ 0), mem_ball_zero_iff]
    have h₁ : ‖w - cableCentre k j‖ ≤ ρ := by simpa [dist_eq_norm] using mem_closedBall.1 hw
    have h₂ := norm_sub_norm_le w (cableCentre k j)
    linarith [norm_cableCentre j, abs_cableCentre_add_le j, cableRadius_pos j, hρe j]
  have hsep : ∀ i j, i < j → cableCentre k i + 2 * ρ < cableCentre k j := fun i j h => by
    linarith [cableCentre_add_le h, cableRadius_pos j, hρe j]
  let ψ := (Homeomorph.refl UnitAddCircle).prodCongr (Homeomorph.setCongr hX)
  obtain ⟨z, hz, hP⟩ := RelCWComplex.exists_holedDiscPiece hq (convex_closedBall (0 : ℂ) 2)
    (isCompact_closedBall (0 : ℂ) 2) ⟨0, by simp⟩ hρ hin hsep (e.trans ψ)
  refine ⟨z, fun h => ?_, hP⟩
  obtain ⟨Λ, hΛ, hΛs⟩ := hz (Homeomorph.setCongr hX h)
  exact ⟨Λ, fun x => ψ.injective (hΛ x), hΛs⟩

end Knot.Tube
