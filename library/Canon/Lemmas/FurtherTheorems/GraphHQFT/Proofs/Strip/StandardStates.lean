/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.SystemSum
import Canon.Lemmas.DefectTQFT.HQFT.BasisReps
import Canon.FurtherTheorems.GraphHQFT.StateSum
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Subdivision.Move

/-!
# The `6j`-symbols of a plexus as weights of tetrahedra

The state sum of a plexus is computed in the standard bases of the spaces of morphisms.  Its
`6j`-symbols are the weights of tetrahedra for the representatives with these bases.

## Main results

* `FurtherTheory.GraphHQFT.cellWeight_ofFamily`
-/

open CategoryTheory MonoidalCategory TensorCat TensorNetwork DefectTQFT DefectTQFT.SurgeryHQFT
open HQFT.StateSum (Reps)
open HQFT.StateSum.Reps (ofFamily exists_dual_finBasis)

universe w w' v u

noncomputable section

/-- A member of a dual family is the preimage of a coordinate under the pairing. -/
theorem StateSum.inverseOrZero_flip_coord {k X Y ι : Type*} [Field k] [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] [Fintype ι] {p : X →ₗ[k] Y →ₗ[k] k} {b : Module.Basis ι k X}
    {b' : ι → Y} (h : IsDualPair p b b') (hb : ∀ x j, p x (b' j) = b.repr x j) (j : ι) :
    inverseOrZero p.flip (b.coord j) = b' j := by
  have hinj : Function.Injective p.flip := (injective_iff_map_eq_zero _).2 fun y hy => by
    rw [← h.2 y]
    exact Finset.sum_eq_zero fun i _ => by
      rw [show p (b i) y = 0 from LinearMap.congr_fun hy (b i), zero_smul]
  have hsurj : Function.Surjective p.flip := fun φ =>
    ⟨∑ i, φ (b i) • b' i, LinearMap.ext fun x => by
      conv_rhs => rw [← h.1 x]
      simp [mul_comm]⟩
  have hj : p.flip (b' j) = b.coord j := LinearMap.ext fun x => hb x j
  rw [inverseOrZero, dif_pos ⟨hinj, hsurj⟩, ← hj]
  exact LinearEquiv.symm_apply_apply (LinearEquiv.ofBijective p.flip ⟨hinj, hsurj⟩) (b' j)

namespace FurtherTheory.GraphHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  (hγ : γ.IsGFusion k) {n : G → ℕ} {I : ∀ a, Fin (n a) → C}
  (hI : ∀ a, γ.IsRepresentativeSimples k a (I a))

theorem ofFamily_B'_eq (a b c : (ofFamily hγ n I hI).Label) (i : ℕ) :
    (ofFamily hγ n I hI).B' a b c i = covec k _ _ i := by
  have h := (exists_dual_finBasis hγ (I b.1 b.2) (I a.1 a.2 ⊗ I c.1 c.2)).choose_spec
  refine dite_congr rfl (fun hi => ?_) fun _ => rfl
  exact (StateSum.inverseOrZero_flip_coord h.1 h.2 _).symm

variable {W : Type} [TopologicalSpace W] {B : Set W} (T : TetraSystem W B) {t : Fin T.card}

/-- **The weight of a tetrahedron** is its `6j`-symbol. -/
theorem cellWeight_ofFamily {pos : Prop} [Decidable pos] (hpos : T.positive t ↔ pos)
    {χ : W → (ofFamily hγ n I hI).Label} {r : W → ℕ} {a b c d e f : (ofFamily hγ n I hI).Label}
    {s : Fin 4 → ℕ} (h₀₁ : χ (T.edgeCentre t 0 1) = a) (h₀₂ : χ (T.edgeCentre t 0 2) = b)
    (h₁₂ : χ (T.edgeCentre t 1 2) = c) (h₂₃ : χ (T.edgeCentre t 2 3) = d)
    (h₁₃ : χ (T.edgeCentre t 1 3) = e) (h₀₃ : χ (T.edgeCentre t 0 3) = f)
    (hs : ∀ i, r (T.faceCentre t i) = s i) :
    cellWeight T (ofFamily hγ n I hI).gp (ofFamily hγ n I hI).gn t χ r =
      sixJ k pos (I a.1 a.2) (I b.1 b.2) (I c.1 c.2) (I d.1 d.2) (I e.1 e.2) (I f.1 f.2) s := by
  subst h₀₁ h₀₂ h₁₂ h₂₃ h₁₃ h₀₃
  obtain rfl : (fun i => r (T.faceCentre t i)) = s := funext hs
  unfold cellWeight sixJ
  by_cases h : pos
  · rw [if_pos (hpos.2 h), if_pos h, Reps.gp, ofFamily_B'_eq, ofFamily_B'_eq]
    exact StateSum.posWeightₗ_apply _ _ _ _ _ _ _ _ _ _ _
  · rw [if_neg (mt hpos.1 h), if_neg h, Reps.gn, ofFamily_B'_eq, ofFamily_B'_eq]
    exact StateSum.negWeightₗ_apply _ _ _ _ _ _ _ _ _ _ _

/-- The weight of a tetrahedron is zero if a face is not in one of its states. -/
theorem cellWeight_eq_zero (R : Reps k γ) {χ : W → R.Label} {r : W → ℕ} {j : Fin 4}
    (h : r (T.faceCentre t j) ∉
      stateSet T (fun a b e => Finset.range (R.rank a b e)) χ (T.faceCentre t j)) :
    cellWeight T R.gp R.gn t χ r = 0 := by
  rw [stateSet_faceCentre, Finset.mem_range, not_lt] at h
  have h' : R.rank (χ (T.edgeCentre t 2 3)) (χ (T.edgeCentre t 1 3)) (χ (T.edgeCentre t 1 2)) ≤
        r (T.faceCentre t 0) ∨
      R.rank (χ (T.edgeCentre t 2 3)) (χ (T.edgeCentre t 0 3)) (χ (T.edgeCentre t 0 2)) ≤
        r (T.faceCentre t 1) ∨
      R.rank (χ (T.edgeCentre t 1 3)) (χ (T.edgeCentre t 0 3)) (χ (T.edgeCentre t 0 1)) ≤
        r (T.faceCentre t 2) ∨
      R.rank (χ (T.edgeCentre t 1 2)) (χ (T.edgeCentre t 0 2)) (χ (T.edgeCentre t 0 1)) ≤
        r (T.faceCentre t 3) := by
    fin_cases j
    exacts [.inl h, .inr (.inl h), .inr (.inr (.inl h)), .inr (.inr (.inr h))]
  unfold cellWeight
  split_ifs
  exacts [R.gp_eq_zero_of_rank_le h', R.gn_eq_zero_of_rank_le h']

end FurtherTheory.GraphHQFT

end
