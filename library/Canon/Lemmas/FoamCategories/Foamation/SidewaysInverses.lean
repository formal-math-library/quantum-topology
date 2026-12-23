/-
The inverse of the sideways crossing of two colours, as a foam.
-/
import Canon.Lemmas.FoamCategories.Foamation.SidewaysCrossings

/-!
# The inverse sideways crossing of two colours

* `FoamCat.psiFoam`: for `i ≠ j` the foam inverse to `FoamCat.sigmaFoam`, and zero where that is
  not invertible.
* `FoamCat.genFoam_sigma_psi`, `FoamCat.genFoam_psi_sigma`: with this foam as the image of the
  further generator `ψ` of Rouquier's 2-category, the inversion relations of two colours go to
  relations of foams.
-/

universe u

open PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {m n : ℕ} {k : Type u} [CommRing k] {lam : Fin m → ℤ} {i j : Fin (m - 1)}

variable (n k) in
open scoped Classical in
/-- The foam inverse to the sideways crossing from `E_i F_j` to `F_j E_i`, zero where there is
none. -/
def psiFoam (i j : Fin (m - 1)) (lam : Fin m → ℤ) : FoamCell k :=
  if h : IsFoamIso k n (weightLabels n lam) (rungWord n [(1, i), (-1, j)] lam)
      (rungWord n [(-1, j), (1, i)] lam) (sigmaFoam n k i j lam) then
    h.exists_inverse.choose
  else 0

/-- The inverse sideways crossing goes from `F_j E_i` to `E_i F_j`. -/
theorem psiFoam_mem :
    psiFoam n k i j lam ∈ foamCells k n (weightLabels n lam) (rungWord n [(-1, j), (1, i)] lam)
      (rungWord n [(1, i), (-1, j)] lam) := by
  rw [psiFoam]
  split_ifs with h
  · exact h.exists_inverse.choose_spec.1
  · exact zero_mem _

/-- The defining equations of the inverse sideways crossing. -/
theorem psiFoam_spec (hij : i ≠ j) (h : WordBounded n [((1 : ℤˣ), i), (-1, j)] lam) :
    FoamEq k n (weightLabels n lam) (rungWord n [(1, i), (-1, j)] lam)
        (rungWord n [(1, i), (-1, j)] lam) (sigmaFoam n k i j lam * psiFoam n k i j lam) 1 ∧
      FoamEq k n (weightLabels n lam) (rungWord n [(-1, j), (1, i)] lam)
        (rungWord n [(-1, j), (1, i)] lam) (psiFoam n k i j lam * sigmaFoam n k i j lam) 1 := by
  rw [psiFoam, dif_pos (isFoamIso_sigmaFoam hij h)]
  exact (isFoamIso_sigmaFoam hij h).exists_inverse.choose_spec.2

section Relations

variable {h : Fin (m - 1) → (Fin m → ℤ) →+ ℤ}
  {img : Gen (Fin (m - 1)) (Fin m → ℤ) (InvGen h) → FoamCell k}
  (hu : ∀ l mu, img (Gen.unit l mu) = generatorFoam k (Gen.unit l mu))
  (hx : ∀ l l' mu, img (Gen.cross l l' mu) = generatorFoam k (Gen.cross l l' mu))
  (hc : ∀ l mu, img (Gen.counit l mu) = generatorFoam k (Gen.counit l mu))
  (hij : i ≠ j) (hψ : img (Gen.extra (Sum.inl (i, j, lam))) = psiFoam n k i j lam)
  (hb : WordBounded n [((1 : ℤˣ), i), (-1, j)] lam)
include hij hψ hb

/-- The foam of the further generator `ψ` is the inverse sideways crossing. -/
theorem genFoam_psi :
    genFoam n k (Gen.dom (invDom h)) (Gen.cod (invCod h)) img lam (psi k h lam i j) =
      psiFoam n k i j lam := by
  classical
  have hb' := (wordBounded_EF_iff_FE hij).1 hb
  rw [psi, genFoam_ι]
  simp only [Gen.extra, Gen.dom, Gen.cod, invDom, invCod, List.append_nil, hb, hb', and_self,
    ↓reduceIte, rungWord_nil]
  rw [← hψ]
  simp [Gen.extra]

include hu hx hc

/-- The first inversion relation of two colours in foams. -/
theorem genFoam_sigma_psi :
    FoamEq k n (weightLabels n lam) (rungWord n [(1, i), (-1, j)] lam)
      (rungWord n [(1, i), (-1, j)] lam)
      (genFoam n k (Gen.dom (invDom h)) (Gen.cod (invCod h)) img lam
        (sigma k (glRoot m) lam i j * psi k h lam i j - 1)) 0 := by
  rw [map_sub, map_mul, map_one, genFoam_sigma hu hx hc hij hb, genFoam_psi hij hψ hb]
  exact FoamEq.trans (FoamEq.sub (psiFoam_spec (k := k) hij hb).1 (FoamEq.refl 1))
    (FoamEq.of_eq (sub_self _))

/-- The second inversion relation of two colours in foams. -/
theorem genFoam_psi_sigma :
    FoamEq k n (weightLabels n lam) (rungWord n [(-1, j), (1, i)] lam)
      (rungWord n [(-1, j), (1, i)] lam)
      (genFoam n k (Gen.dom (invDom h)) (Gen.cod (invCod h)) img lam
        (psi k h lam i j * sigma k (glRoot m) lam i j - 1)) 0 := by
  rw [map_sub, map_mul, map_one, genFoam_sigma hu hx hc hij hb, genFoam_psi hij hψ hb]
  exact FoamEq.trans (FoamEq.sub (psiFoam_spec (k := k) hij hb).2 (FoamEq.refl 1))
    (FoamEq.of_eq (sub_self _))

end Relations

end FoamCat
