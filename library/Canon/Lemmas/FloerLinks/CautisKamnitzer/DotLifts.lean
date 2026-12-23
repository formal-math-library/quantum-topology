/-
Lifts of the kernels of caps, cups, identities and turns.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.CapLiftSheaf
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.DiagonalLiftSheaf
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.TransformLift
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.TurnLiftSheaf
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TwistLift

/-!
# Lifts of the kernels of caps, cups, identities and turns

The sheaves of a cap, of a cup, of the diagonal and of the component of a turn lift to products of
deformations in the related directions, and a twist of a lifted kernel is lifted by the twist of
the lift.

## Main results

* `CautisKamnitzer.isKernelLift_cap`, `CautisKamnitzer.isKernelLift_cup`
* `CautisKamnitzer.isKernelLift_diagonal`, `CautisKamnitzer.isKernelLift_turn`
* `CautisKamnitzer.IsKernelLift.twist`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry GradedRingDiagram

namespace CautisKamnitzer

/-- **A twist of a lift lifts the twist.** -/
theorem IsKernelLift.twist {N a b : ℕ} {ha : a < N} {hb : b < N} {c : Fin a → ℂ}
    {c' : Fin b → ℂ} {d : ℤ} {w : Fin 2 → ℤ} {P : (chartPair ha hb d w).Modules}
    {Pt : (deformedPair ha hb c c' d w).Modules}
    {p : Pt ⟶ (deformedProductImage ha hb c c' d w).directImage.obj P}
    (hP : IsKernelLift ha hb c c' d w p) (t : ℤ) :
    IsKernelLift ha hb c c' d w ((deformedProductImage ha hb c c' d w).twistMap t p) where
  surjective := (deformedProductImage ha hb c c' d w).surjective_twistMap t p hP.surjective
  exists_map_eq U _ _ hj x hx :=
    (deformedProductImage ha hb c c' d w).exists_map_eq_of_twistMap_eq_zero t p (e := -d)
      (f := fun U => productEps ha hb c c' d w U)
      (fun U _ _ h => productEps_mem_piece ha hb c c' d w U h)
      (fun U _ _ h x hx => hP.exists_map_eq U h x hx) U hj x hx
  smul_exact U := smulExact_tot_twist t (hP.smul_exact U)
  smul_eq U z := smul_eq_tot_twist t (hP.smul_eq U) z

variable {N n : ℕ} (hn : n < N) (hn₂ : n + 2 < N) (i : Fin (n + 1)) (a : ℂ) (c : Fin n → ℂ)
  (d : ℤ) (w : Fin 2 → ℤ)

/-- **The sheaf of a cap has a lift**, inserting two equal entries. -/
theorem isKernelLift_cap :
    IsKernelLift hn hn₂ c (capInsert i a c) d w (deformedCapSheafImage hn hn₂ i a c d w) where
  surjective := surjective_deformedCapSheafImage hn hn₂ i a c d w
  exists_map_eq U _ _ hj x hx :=
    exists_map_eq_of_deformedCapSheafImage_eq_zero hn hn₂ i a c d w U hj x hx
  smul_exact := smulExact_tot_deformedCapSheaf hn hn₂ i a c d w
  smul_eq := productEps_smul_eq_deformedCapSheaf hn hn₂ i a c d w

/-- **The sheaf of a cup has a lift**, deleting them. -/
theorem isKernelLift_cup :
    IsKernelLift hn₂ hn (capInsert i a c) c d w (deformedCupSheafImage hn hn₂ i a c d w) where
  surjective := surjective_deformedCupSheafImage hn hn₂ i a c d w
  exists_map_eq U _ _ hj x hx :=
    exists_map_eq_of_deformedCupSheafImage_eq_zero hn hn₂ i a c d w U hj x hx
  smul_exact := smulExact_tot_deformedCupSheaf hn hn₂ i a c d w
  smul_eq := productEps_smul_eq_deformedCupSheaf hn hn₂ i a c d w

/-- **The sheaf of the diagonal has a lift** in every direction. -/
theorem isKernelLift_diagonal :
    IsKernelLift hn hn c c d w (diagonalSheafLift hn d w c) where
  surjective := surjective_diagonalSheafLift hn d w c
  exists_map_eq U _ _ hj x hx := exists_map_eq_of_diagonalSheafLift_eq_zero hn d w c U hj x hx
  smul_exact := smulExact_tot_diagonalSheafLift hn d w c
  smul_eq := productEps_smul_eq_diagonalSheafLift hn d w c

/-- **The sheaf of the component of a turn has a lift** in every inserted direction. -/
theorem isKernelLift_turn :
    IsKernelLift hn₂ hn₂ (capInsert i a c) (capInsert i a c) d w
      (deformedTurnSheafImage hn₂ d w i a c) where
  surjective := surjective_deformedTurnSheafImage hn₂ d w i a c
  exists_map_eq U _ _ hj x hx :=
    exists_map_eq_of_deformedTurnSheafImage_eq_zero hn₂ d w i a c U hj x hx
  smul_exact := smulExact_tot_deformedTurnSheaf hn₂ d w i a c
  smul_eq := productEps_smul_eq_deformedTurnSheaf hn₂ d w i a c

end CautisKamnitzer

end
