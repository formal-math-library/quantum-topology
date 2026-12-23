/-
The relations of gl_m in foams from inverses of rho with the cups and caps as last components.
-/
import Canon.Lemmas.FoamCategories.Foamation.AdjointAgreement
import Canon.Lemmas.FoamCategories.Foamation.RhoCuts

/-!
# Agreement with a foamation from the last components of `ρ⁻¹`

Brundan's substitution sends the cup of the second duality at a weight with `⟨h_i, λ⟩ > 0` to a
multiple of the last `φ`, and the cap at `⟨h_i, λ⟩ < 0` to a multiple of the last `χ`.

* `FoamCat.imgUAFoam_lunit_of_top`, `FoamCat.imgUAFoam_lcounit_of_top`: if these components are
  the cup and cap of foams, the substituted ones are those of a foamation.
* `FoamCat.respectsRelations_of_top`: inverses of all `ρ_{i,λ}` with these last components make
  the relations of categorified `gl_m` hold in foams.
-/

universe u

open PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {m n : ℕ} {k : Type u} [CommRing k] {lam : Fin m → ℤ} {i : Fin (m - 1)}
  {L R : List ℕ} {a b : ℕ}
  {ψ : Fin (m - 1) → (Fin m → ℤ) → FoamCell k}
  {φ χ : Fin (m - 1) → (Fin m → ℤ) → ℕ → FoamCell k}

/-- The last `φ` gives the substituted cup. -/
theorem imgUAFoam_lunit_of_top (hd : 0 < (QuantumGroup.ReductiveDatum.gl m).coroot i lam)
    (hb : WordBounded n [((1 : ℤˣ), i), (-1, i)] lam) (hL : L.length = i)
    (hcut : labels lam = L ++ (a + 1) :: b :: R)
    (htop : FoamEq k n (weightLabels n lam) [] (rungWord n [(1, i), (-1, i)] lam)
      (φ i lam (((QuantumGroup.ReductiveDatum.gl m).coroot i lam).toNat - 1))
      (cupEFFoam k L a b R)) :
    FoamEq k n (weightLabels n lam) [] (rungWord n [(1, i), (-1, i)] lam)
      (imgUAFoam n (rouquierImage n k ψ φ χ) (Gen.lunit i lam))
      (generatorFoam k (Gen.lunit i lam)) := by
  classical
  rw [(capEFImage_of_cut k hL hcut).2, imgUAFoam,
    show (Gen.lunit i lam : Gen (Fin (m - 1)) (Fin m → ℤ)
      (LeftGen (Fin (m - 1)) (Fin m → ℤ))).reg leftReg = lam from rfl,
    imgUA_lunit_of_pos i lam hd, map_smul]
  refine FoamEq.smul _ ((FoamEq.of_eq ?_).trans htop)
  have hnil : WordBounded n ([] : List (Letter (Fin (m - 1)))) lam := hb.source
  rw [phi, genFoam_ι, if_pos ⟨by simpa [Gen.extra, Gen.dom, invDom] using hnil,
    by simpa [Gen.extra, Gen.cod, invCod] using hb⟩]
  simp [rungWord, Gen.extra, rouquierImage]

/-- The last `χ` gives the substituted cap. -/
theorem imgUAFoam_lcounit_of_top (hd : (QuantumGroup.ReductiveDatum.gl m).coroot i lam < 0)
    (hb : WordBounded n [((-1 : ℤˣ), i), (1, i)] lam) (hL : L.length = i)
    (hcut : labels lam = L ++ a :: (b + 1) :: R)
    (htop : FoamEq k n (weightLabels n lam) (rungWord n [(-1, i), (1, i)] lam) []
      (χ i lam ((-(QuantumGroup.ReductiveDatum.gl m).coroot i lam).toNat - 1))
      (capFEFoam k L a b R)) :
    FoamEq k n (weightLabels n lam) (rungWord n [(-1, i), (1, i)] lam) []
      (imgUAFoam n (rouquierImage n k ψ φ χ) (Gen.lcounit i lam))
      (generatorFoam k (Gen.lcounit i lam)) := by
  classical
  rw [(cupFEImage_of_cut k hL hcut).2, imgUAFoam,
    show (Gen.lcounit i lam : Gen (Fin (m - 1)) (Fin m → ℤ)
      (LeftGen (Fin (m - 1)) (Fin m → ℤ))).reg leftReg = lam from rfl,
    imgUA_lcounit_of_neg i lam hd, map_smul,
    show (((glBubble k m lam i)⁻¹ : kˣ) : k) = (glBubble k m lam i : k) from
      Units.inv_eq_of_mul_eq_one_right
        (by rw [← Units.val_mul, glBubble, ← mul_zpow]; simp)]
  refine FoamEq.smul _ ((FoamEq.of_eq ?_).trans htop)
  have hnil : WordBounded n ([] : List (Letter (Fin (m - 1)))) lam := hb.source
  rw [chi, genFoam_ι, if_pos ⟨by simpa [Gen.extra, Gen.dom, invDom] using hb,
    by simpa [Gen.extra, Gen.cod, invCod] using hnil⟩]
  simp [rungWord, Gen.extra, rouquierImage]

/-- **Categorified `gl_m` keeps its relations in foams**, given inverses of all `ρ_{i,λ}` whose
last components are the cups from `1` to `E_i F_i` and the caps from `F_i E_i` to `1`. -/
theorem respectsRelations_of_top
    (hρ : ∀ i lam, IsRhoInverse n k lam i (ψ i lam) (φ i lam) (χ i lam))
    (hφ : ∀ i lam L a b R, 0 < (QuantumGroup.ReductiveDatum.gl m).coroot i lam →
      WordBounded n [((1 : ℤˣ), i), (-1, i)] lam → L.length = (i : ℕ) →
      labels lam = L ++ (a + 1) :: b :: R →
      FoamEq k n (weightLabels n lam) [] (rungWord n [(1, i), (-1, i)] lam)
        (φ i lam (((QuantumGroup.ReductiveDatum.gl m).coroot i lam).toNat - 1))
        (cupEFFoam k L a b R))
    (hχ : ∀ i lam L a b R, (QuantumGroup.ReductiveDatum.gl m).coroot i lam < 0 →
      WordBounded n [((-1 : ℤˣ), i), (1, i)] lam → L.length = (i : ℕ) →
      labels lam = L ++ a :: (b + 1) :: R →
      FoamEq k n (weightLabels n lam) (rungWord n [(-1, i), (1, i)] lam) []
        (χ i lam ((-(QuantumGroup.ReductiveDatum.gl m).coroot i lam).toNat - 1))
        (capFEFoam k L a b R)) :
    RespectsRelations k n m := by
  refine respectsRelations_of_positive (img := rouquierImage n k ψ φ χ) (rouquierImage_mem hρ)
    (fun mu x y σ hx hy hσ _ => genFoam_rouquier_rel hρ mu x y σ hx hy hσ) ?_ ?_
    rouquierImage_dot rouquierImage_cross rouquierImage_unit rouquierImage_counit
  · intro i lam hd hb
    obtain ⟨L, a, b, R, hcut, hL, -, -⟩ :=
      exists_cut_neg i (wordBounded_EF_iff.1 hb).1 (wordBounded_EF_iff.1 hb).2
    exact imgUAFoam_lunit_of_top hd hb hL hcut (hφ i lam L a b R hd hb hL hcut)
  · intro i lam hd hb
    obtain ⟨L, a, b, R, hcut, hL, -, -⟩ :=
      exists_cut i (wordBounded_FE_iff.1 hb).1 (wordBounded_FE_iff.1 hb).2
    exact imgUAFoam_lcounit_of_top hd hb hL hcut (hχ i lam L a b R hd hb hL hcut)

end FoamCat
