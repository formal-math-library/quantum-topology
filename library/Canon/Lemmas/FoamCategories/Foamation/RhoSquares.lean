/-
From the relations of sl_2 on bent squares to inverses of rho and the relations of gl_m in foams.
-/
import Canon.Lemmas.FoamCategories.Foamation.RhoDigon
import Canon.Lemmas.FoamCategories.Foamation.RhoExistence

/-!
# Inverses of `ρ` from the foams between bent squares

Around a node with uprights `A + 1` and `B + 1` the entries of `ρ` are, up to sign, the bent
crossing and the dotted caps or cups between the squares `E F`, `F E` and the identity.

* `FoamCat.bentSigma`, `FoamCat.bentCap`, `FoamCat.bentCup`: these foams without signs.
* `FoamCat.IsBentInverse`: their two-sided inverse with the top components.
* `FoamCat.respectsRelations_of_bent`: such inverses, and those of the two full edges, give all
  relations of categorified `gl_m` in foams.
-/

universe u

open PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {m n : ℕ} {k : Type u} [CommRing k]

variable (k) in
/-- The bent crossing from `E F` to `F E` at the uprights `A + 1`, `B + 1`, without its sign. -/
def bentSigma (L : List ℕ) (A B : ℕ) (R : List ℕ) : FoamCell k :=
  whisk k [] (eRung L A (B + 1) 1 ++ fRung L A (B + 1) 1) (cupFEFoam k L (A + 1) B R) *
      whisk k (fRung L (A + 1) B 1) (fRung L A (B + 1) 1) (crossSameFoam k L A B R) *
    whisk k (fRung L (A + 1) B 1 ++ eRung L (A + 1) B 1) [] (capEFFoam k L A (B + 1) R)

variable (k) in
/-- The cap from `E F` at the uprights `A + 1`, `b` under `l` dots, without its sign. -/
def bentCap (L : List ℕ) (A b : ℕ) (R : List ℕ) (l : ℕ) : FoamCell k :=
  whisk k [] (fRung L A b 1) (dotFoam k L A b R) ^ l * capEFFoam k L A b R

variable (k) in
/-- The cup into `F E` at the uprights `a`, `B + 1` under `l` dots, without its sign. -/
def bentCup (L : List ℕ) (a B : ℕ) (R : List ℕ) (l : ℕ) : FoamCell k :=
  cupFEFoam k L a B R * whisk k (fRung L a B 1) [] (dotFoam k L a B R) ^ l

/-- The labels `A + 1`, `B + 1` between `L` and `R`. -/
abbrev bentLabels (L : List ℕ) (A B : ℕ) (R : List ℕ) : Option (List ℕ) :=
  some (eraseZeros (L ++ [A + 1, B + 1] ++ R))

variable (n) in
/-- The foams `ψ`, `φ l` and `χ l` invert the bent crossing with the bent caps and cups, and the
last `φ` and `χ` are multiples of the cup and the cap. -/
structure IsBentInverse (L : List ℕ) (A B : ℕ) (R : List ℕ) (ψ : FoamCell k)
    (φ χ : ℕ → FoamCell k) : Prop where
  /-- `ψ` goes from `F E` to `E F`. -/
  psi_mem : ψ ∈ foamCells k n (bentLabels L A B R)
    (fRung L (A + 1) B 1 ++ eRung L (A + 1) B 1) (eRung L A (B + 1) 1 ++ fRung L A (B + 1) 1)
  /-- `φ l` goes from `1` to `E F`. -/
  phi_mem : ∀ l < A - B, φ l ∈ foamCells k n (bentLabels L A B R) []
    (eRung L A (B + 1) 1 ++ fRung L A (B + 1) 1)
  /-- `χ l` goes from `F E` to `1`. -/
  chi_mem : ∀ l < B - A, χ l ∈ foamCells k n (bentLabels L A B R)
    (fRung L (A + 1) B 1 ++ eRung L (A + 1) B 1) []
  /-- The identity of `E F`. -/
  sigma_psi : FoamEq k n (bentLabels L A B R) (eRung L A (B + 1) 1 ++ fRung L A (B + 1) 1)
    (eRung L A (B + 1) 1 ++ fRung L A (B + 1) 1)
    (bentSigma k L A B R * ψ + ∑ l ∈ Finset.range (A - B), bentCap k L A (B + 1) R l * φ l) 1
  /-- The identity of `F E`. -/
  psi_sigma : FoamEq k n (bentLabels L A B R) (fRung L (A + 1) B 1 ++ eRung L (A + 1) B 1)
    (fRung L (A + 1) B 1 ++ eRung L (A + 1) B 1)
    (ψ * bentSigma k L A B R + ∑ l ∈ Finset.range (B - A), χ l * bentCup k L (A + 1) B R l) 1
  /-- `ψ` kills the caps. -/
  psi_cap : ∀ l < A - B, FoamEq k n (bentLabels L A B R)
    (fRung L (A + 1) B 1 ++ eRung L (A + 1) B 1) [] (ψ * bentCap k L A (B + 1) R l) 0
  /-- `φ` kills the crossing. -/
  phi_sigma : ∀ l < A - B, FoamEq k n (bentLabels L A B R) []
    (fRung L (A + 1) B 1 ++ eRung L (A + 1) B 1) (φ l * bentSigma k L A B R) 0
  /-- `φ` is dual to the caps. -/
  phi_cap : ∀ l < A - B, ∀ l' < A - B, FoamEq k n (bentLabels L A B R) [] []
    (φ l * bentCap k L A (B + 1) R l') (if l' = l then 1 else 0)
  /-- The crossing kills `χ`. -/
  sigma_chi : ∀ l < B - A, FoamEq k n (bentLabels L A B R)
    (eRung L A (B + 1) 1 ++ fRung L A (B + 1) 1) [] (bentSigma k L A B R * χ l) 0
  /-- The cups kill `ψ`. -/
  cup_psi : ∀ l < B - A, FoamEq k n (bentLabels L A B R) []
    (eRung L A (B + 1) 1 ++ fRung L A (B + 1) 1) (bentCup k L (A + 1) B R l * ψ) 0
  /-- `χ` is dual to the cups. -/
  cup_chi : ∀ l < B - A, ∀ l' < B - A, FoamEq k n (bentLabels L A B R) [] []
    (bentCup k L (A + 1) B R l' * χ l) (if l' = l then 1 else 0)
  /-- The last `φ`. -/
  phi_top : B < A → FoamEq k n (bentLabels L A B R) []
    (eRung L A (B + 1) 1 ++ fRung L A (B + 1) 1)
    (φ (A - B - 1)) ((-1 : k) ^ (B + 1) • cupEFFoam k L A (B + 1) R)
  /-- The last `χ`. -/
  chi_top : A < B → FoamEq k n (bentLabels L A B R)
    (fRung L (A + 1) B 1 ++ eRung L (A + 1) B 1) []
    (χ (B - A - 1)) ((-1 : k) ^ B • capFEFoam k L (A + 1) B R)

/-- The square of a power of `-1`. -/
theorem neg_one_pow_mul_self (e : ℕ) : (-1 : k) ^ e * (-1 : k) ^ e = 1 := by
  rw [← mul_pow]
  simp

section Node

variable {lam : Fin m → ℤ} {i : Fin (m - 1)} {L R : List ℕ} {A B : ℕ}
  (h : IsBounded n lam) (hi : L.length = i) (hd : labels lam = L ++ (A + 1) :: (B + 1) :: R)
include h hd

/-- The object of a node with uprights `A + 1` and `B + 1`. -/
theorem weightLabels_node : weightLabels n lam = bentLabels L A B R := by
  rw [weightLabels, if_pos h, hd]
  simp [bentLabels]

include hi

/-- Where both squares are non-zero, a bent inverse gives the inverse of `ρ_{i,λ}`. -/
theorem exists_isRhoInverse_of_bent (hA : A + 2 ≤ n) (hB : B + 2 ≤ n) {ψ : FoamCell k}
    {φ χ : ℕ → FoamCell k} (H : IsBentInverse n L A B R ψ φ χ) :
    ∃ ψ' φ' χ', IsRhoInverse n k lam i ψ' φ' χ' ∧
      (B < A → FoamEq k n (weightLabels n lam) [] (rungWord n [(1, i), (-1, i)] lam)
        (φ' (A - B - 1)) (cupEFFoam k L A (B + 1) R)) ∧
      (A < B → FoamEq k n (weightLabels n lam) (rungWord n [(-1, i), (1, i)] lam) []
        (χ' (B - A - 1)) (capFEFoam k L (A + 1) B R)) := by
  have hl := h (leftUpright i)
  have hr := h (rightUpright i)
  obtain ⟨-, ea, eb, -⟩ := toNat_of_cut hi hd
  have hEF : WordBounded n [((1 : ℤˣ), i), (-1, i)] lam := by
    rw [wordBounded_EF_iff, isBounded_step_iff _ h, Units.val_neg, Units.val_one]
    exact ⟨h, by omega⟩
  have hFE : WordBounded n [((-1 : ℤˣ), i), (1, i)] lam := by
    rw [wordBounded_FE_iff, isBounded_step_iff _ h, Units.val_one]
    exact ⟨h, by omega⟩
  obtain ⟨-, hμ⟩ := wordBounded_EF_iff.1 hEF
  obtain ⟨-, hν⟩ := wordBounded_FE_iff.1 hFE
  obtain ⟨w₁, d₁⟩ := rungWord_of_cut_neg hi hd h hμ
  obtain ⟨w₂, -⟩ := rungWord_of_cut (n := n) hi d₁ hμ (by rwa [(act_neg_act lam).2])
  obtain ⟨w₃, d₃⟩ := rungWord_of_cut hi hd h hν
  obtain ⟨w₄, -⟩ := rungWord_of_cut_neg (n := n) hi d₃ hν (by rwa [(act_neg_act lam).1])
  have eEF : rungWord n [(1, i), (-1, i)] lam = eRung L A (B + 1) 1 ++ fRung L A (B + 1) 1 := by
    rw [rungWord_pair, w₁, w₂]
  have eFE : rungWord n [(-1, i), (1, i)] lam =
      fRung L (A + 1) B 1 ++ eRung L (A + 1) B 1 := by
    rw [rungWord_pair, w₃, w₄]
  have eσ : sameSigmaFoam n k lam i = -bentSigma k L A B R :=
    sameSigmaFoam_of_cut hi hd hEF hFE
  have eC : ∀ l, dottedCapFoam n k lam i l = (-1 : k) ^ (B + 1) • bentCap k L A (B + 1) R l :=
    fun l => dottedCapFoam_of_cut hi hd hEF l
  have eU : ∀ l, dottedCupFoam n k lam i l = (-1 : k) ^ B • bentCup k L (A + 1) B R l :=
    fun l => dottedCupFoam_of_cut hi hd hFE l
  have ed : ((QuantumGroup.ReductiveDatum.gl m).coroot i lam).toNat = A - B := by
    rw [coroot_of_cut h hi hd]
    omega
  have ed' : (-(QuantumGroup.ReductiveDatum.gl m).coroot i lam).toNat = B - A := by
    rw [coroot_of_cut h hi hd]
    omega
  have eo := weightLabels_node h hd
  refine ⟨-ψ, fun l => (-1 : k) ^ (B + 1) • φ l, fun l => (-1 : k) ^ B • χ l, ?_,
    fun hBA => ?_, fun hAB => ?_⟩
  · constructor <;> simp only [eo, eEF, eFE, eσ, eC, eU, ed, ed', neg_mul, mul_neg, neg_neg,
      smul_mul_assoc, mul_smul_comm, smul_smul, neg_one_pow_mul_self, one_smul]
    · exact neg_mem H.psi_mem
    · exact fun l hl => Submodule.smul_mem _ _ (H.phi_mem l hl)
    · exact fun l hl => Submodule.smul_mem _ _ (H.chi_mem l hl)
    · exact H.sigma_psi
    · exact H.psi_sigma
    · intro l hl
      simpa using ((H.psi_cap l hl).smul ((-1 : k) ^ (B + 1))).smul (-1 : k)
    · intro l hl
      simpa using ((H.phi_sigma l hl).smul ((-1 : k) ^ (B + 1))).smul (-1 : k)
    · exact H.phi_cap
    · intro l hl
      simpa using ((H.sigma_chi l hl).smul ((-1 : k) ^ B)).smul (-1 : k)
    · intro l hl
      simpa using ((H.cup_psi l hl).smul ((-1 : k) ^ B)).smul (-1 : k)
    · exact H.cup_chi
  · have e := (H.phi_top hBA).smul ((-1 : k) ^ (B + 1))
    rw [smul_smul, neg_one_pow_mul_self, one_smul] at e
    simpa only [eo, eEF] using e
  · have e := (H.chi_top hAB).smul ((-1 : k) ^ B)
    rw [smul_smul, neg_one_pow_mul_self, one_smul] at e
    simpa only [eo, eFE] using e

end Node

section Edges

variable {lam : Fin m → ℤ} {i : Fin (m - 1)} {L R : List ℕ} {A B : ℕ}
  (h : IsBounded n lam) (hi : L.length = i) (hd : labels lam = L ++ (A + 1) :: (B + 1) :: R)
include h hi hd

/-- Where `F E` is zero, the duals of the caps give the inverse of `ρ_{i,λ}`. -/
theorem exists_isRhoInverse_of_bent_left_full (hA : A + 1 = n) (hB : B + 2 ≤ n)
    {φ : ℕ → FoamCell k}
    (hφ : ∀ l < A - B, φ l ∈ foamCells k n (bentLabels L A B R) []
      (eRung L A (B + 1) 1 ++ fRung L A (B + 1) 1))
    (hsum : FoamEq k n (bentLabels L A B R) (eRung L A (B + 1) 1 ++ fRung L A (B + 1) 1)
      (eRung L A (B + 1) 1 ++ fRung L A (B + 1) 1)
      (∑ l ∈ Finset.range (A - B), bentCap k L A (B + 1) R l * φ l) 1)
    (hdual : ∀ l < A - B, ∀ l' < A - B, FoamEq k n (bentLabels L A B R) [] []
      (φ l * bentCap k L A (B + 1) R l') (if l' = l then 1 else 0))
    (htop : FoamEq k n (bentLabels L A B R) [] (eRung L A (B + 1) 1 ++ fRung L A (B + 1) 1)
      (φ (A - B - 1)) ((-1 : k) ^ (B + 1) • cupEFFoam k L A (B + 1) R)) :
    ∃ φ', IsRhoInverse n k lam i 0 φ' (fun _ => 0) ∧
      FoamEq k n (weightLabels n lam) [] (rungWord n [(1, i), (-1, i)] lam)
        (φ' (A - B - 1)) (cupEFFoam k L A (B + 1) R) := by
  have hl := h (leftUpright i)
  have hr := h (rightUpright i)
  obtain ⟨-, ea, eb, -⟩ := toNat_of_cut hi hd
  have hEF : WordBounded n [((1 : ℤˣ), i), (-1, i)] lam := by
    rw [wordBounded_EF_iff, isBounded_step_iff _ h, Units.val_neg, Units.val_one]
    exact ⟨h, by omega⟩
  have hFE : ¬ WordBounded n [((-1 : ℤˣ), i), (1, i)] lam := by
    rw [wordBounded_FE_iff, isBounded_step_iff _ h, Units.val_one]
    omega
  obtain ⟨-, hμ⟩ := wordBounded_EF_iff.1 hEF
  obtain ⟨w₁, d₁⟩ := rungWord_of_cut_neg hi hd h hμ
  obtain ⟨w₂, -⟩ := rungWord_of_cut (n := n) hi d₁ hμ (by rwa [(act_neg_act lam).2])
  have eEF : rungWord n [(1, i), (-1, i)] lam = eRung L A (B + 1) 1 ++ fRung L A (B + 1) 1 := by
    rw [rungWord_pair, w₁, w₂]
  have eC : ∀ l, dottedCapFoam n k lam i l = (-1 : k) ^ (B + 1) • bentCap k L A (B + 1) R l :=
    fun l => dottedCapFoam_of_cut hi hd hEF l
  have ed : ((QuantumGroup.ReductiveDatum.gl m).coroot i lam).toNat = A - B := by
    rw [coroot_of_cut h hi hd]
    omega
  have eo := weightLabels_node h hd
  refine ⟨fun l => (-1 : k) ^ (B + 1) • φ l,
    isRhoInverse_of_not_FE (by rw [coroot_of_cut h hi hd]; omega) hFE ?_ ?_ ?_, ?_⟩
  all_goals simp only [eo, eEF, eC, ed, smul_mul_assoc, mul_smul_comm, smul_smul,
    neg_one_pow_mul_self, one_smul]
  · exact fun l hl => Submodule.smul_mem _ _ (hφ l hl)
  · exact hsum
  · exact hdual
  · simpa only [smul_smul, neg_one_pow_mul_self, one_smul] using htop.smul ((-1 : k) ^ (B + 1))

/-- Where `E F` is zero, the duals of the cups give the inverse of `ρ_{i,λ}`. -/
theorem exists_isRhoInverse_of_bent_right_full (hA : A + 2 ≤ n) (hB : B + 1 = n)
    {χ : ℕ → FoamCell k}
    (hχ : ∀ l < B - A, χ l ∈ foamCells k n (bentLabels L A B R)
      (fRung L (A + 1) B 1 ++ eRung L (A + 1) B 1) [])
    (hsum : FoamEq k n (bentLabels L A B R) (fRung L (A + 1) B 1 ++ eRung L (A + 1) B 1)
      (fRung L (A + 1) B 1 ++ eRung L (A + 1) B 1)
      (∑ l ∈ Finset.range (B - A), χ l * bentCup k L (A + 1) B R l) 1)
    (hdual : ∀ l < B - A, ∀ l' < B - A, FoamEq k n (bentLabels L A B R) [] []
      (bentCup k L (A + 1) B R l' * χ l) (if l' = l then 1 else 0))
    (htop : FoamEq k n (bentLabels L A B R) (fRung L (A + 1) B 1 ++ eRung L (A + 1) B 1) []
      (χ (B - A - 1)) ((-1 : k) ^ B • capFEFoam k L (A + 1) B R)) :
    ∃ χ', IsRhoInverse n k lam i 0 (fun _ => 0) χ' ∧
      FoamEq k n (weightLabels n lam) (rungWord n [(-1, i), (1, i)] lam) []
        (χ' (B - A - 1)) (capFEFoam k L (A + 1) B R) := by
  have hl := h (leftUpright i)
  have hr := h (rightUpright i)
  obtain ⟨-, ea, eb, -⟩ := toNat_of_cut hi hd
  have hFE : WordBounded n [((-1 : ℤˣ), i), (1, i)] lam := by
    rw [wordBounded_FE_iff, isBounded_step_iff _ h, Units.val_one]
    exact ⟨h, by omega⟩
  have hEF : ¬ WordBounded n [((1 : ℤˣ), i), (-1, i)] lam := by
    rw [wordBounded_EF_iff, isBounded_step_iff _ h, Units.val_neg, Units.val_one]
    omega
  obtain ⟨-, hν⟩ := wordBounded_FE_iff.1 hFE
  obtain ⟨w₁, d₁⟩ := rungWord_of_cut hi hd h hν
  obtain ⟨w₂, -⟩ := rungWord_of_cut_neg (n := n) hi d₁ hν (by rwa [(act_neg_act lam).1])
  have eFE : rungWord n [(-1, i), (1, i)] lam =
      fRung L (A + 1) B 1 ++ eRung L (A + 1) B 1 := by
    rw [rungWord_pair, w₁, w₂]
  have eU : ∀ l, dottedCupFoam n k lam i l = (-1 : k) ^ B • bentCup k L (A + 1) B R l :=
    fun l => dottedCupFoam_of_cut hi hd hFE l
  have ed : (-(QuantumGroup.ReductiveDatum.gl m).coroot i lam).toNat = B - A := by
    rw [coroot_of_cut h hi hd]
    omega
  have eo := weightLabels_node h hd
  refine ⟨fun l => (-1 : k) ^ B • χ l,
    isRhoInverse_of_not_EF (by rw [coroot_of_cut h hi hd]; omega) hEF ?_ ?_ ?_, ?_⟩
  all_goals simp only [eo, eFE, eU, ed, smul_mul_assoc, mul_smul_comm, smul_smul,
    neg_one_pow_mul_self, one_smul]
  · exact fun l hl => Submodule.smul_mem _ _ (hχ l hl)
  · exact hsum
  · exact hdual
  · simpa only [smul_smul, neg_one_pow_mul_self, one_smul] using htop.smul ((-1 : k) ^ B)

end Edges

/-- **Categorified `gl_m` keeps its relations in foams** if the bent squares have inverses: both
squares present, or one of the uprights full. -/
theorem respectsRelations_of_bent
    (h₁ : ∀ L A B R, A + 2 ≤ n → B + 2 ≤ n →
      ∃ (ψ : FoamCell k) (φ χ : ℕ → FoamCell k), IsBentInverse n L A B R ψ φ χ)
    (h₂ : ∀ L A B R, A + 1 = n → B + 2 ≤ n → ∃ φ : ℕ → FoamCell k,
      (∀ l < A - B, φ l ∈ foamCells k n (bentLabels L A B R) []
        (eRung L A (B + 1) 1 ++ fRung L A (B + 1) 1)) ∧
      FoamEq k n (bentLabels L A B R) (eRung L A (B + 1) 1 ++ fRung L A (B + 1) 1)
        (eRung L A (B + 1) 1 ++ fRung L A (B + 1) 1)
        (∑ l ∈ Finset.range (A - B), bentCap k L A (B + 1) R l * φ l) 1 ∧
      (∀ l < A - B, ∀ l' < A - B, FoamEq k n (bentLabels L A B R) [] []
        (φ l * bentCap k L A (B + 1) R l') (if l' = l then 1 else 0)) ∧
      FoamEq k n (bentLabels L A B R) [] (eRung L A (B + 1) 1 ++ fRung L A (B + 1) 1)
        (φ (A - B - 1)) ((-1 : k) ^ (B + 1) • cupEFFoam k L A (B + 1) R))
    (h₃ : ∀ L A B R, A + 2 ≤ n → B + 1 = n → ∃ χ : ℕ → FoamCell k,
      (∀ l < B - A, χ l ∈ foamCells k n (bentLabels L A B R)
        (fRung L (A + 1) B 1 ++ eRung L (A + 1) B 1) []) ∧
      FoamEq k n (bentLabels L A B R) (fRung L (A + 1) B 1 ++ eRung L (A + 1) B 1)
        (fRung L (A + 1) B 1 ++ eRung L (A + 1) B 1)
        (∑ l ∈ Finset.range (B - A), χ l * bentCup k L (A + 1) B R l) 1 ∧
      (∀ l < B - A, ∀ l' < B - A, FoamEq k n (bentLabels L A B R) [] []
        (bentCup k L (A + 1) B R l' * χ l) (if l' = l then 1 else 0)) ∧
      FoamEq k n (bentLabels L A B R) (fRung L (A + 1) B 1 ++ eRung L (A + 1) B 1) []
        (χ (B - A - 1)) ((-1 : k) ^ B • capFEFoam k L (A + 1) B R)) :
    RespectsRelations k n m := by
  refine respectsRelations_of_exists_rhoInverse fun i lam hb => ?_
  have h : IsBounded n lam := hb.elim (fun h => h.source) fun h => h.source
  have hl := h (leftUpright i)
  have hr := h (rightUpright i)
  have hL : ((labels lam).take i).length = (i : ℕ) := by simp [labels]; omega
  have hcut : labels lam = (labels lam).take i ++ (lam (leftUpright i)).toNat ::
      (lam (rightUpright i)).toNat :: (labels lam).drop (i + 2) :=
    labels_eq_cut₂ lam i (by omega)
  simp only [wordBounded_EF_iff, wordBounded_FE_iff, isBounded_step_iff _ h, Units.val_neg,
    Units.val_one] at hb
  set L := (labels lam).take i with hL₀
  set R := (labels lam).drop (i + 2) with hR₀
  obtain ⟨a, ea⟩ : ∃ a, (lam (leftUpright i)).toNat = a := ⟨_, rfl⟩
  obtain ⟨b, eb⟩ : ∃ b, (lam (rightUpright i)).toNat = b := ⟨_, rfl⟩
  rw [ea, eb] at hcut
  have huniq : ∀ {L' : List ℕ} {x y : ℕ} {R' : List ℕ}, L'.length = (i : ℕ) →
      labels lam = L' ++ x :: y :: R' → L' = L ∧ x = a ∧ y = b ∧ R' = R := by
    intro L' x y R' h' e
    have t := List.append_inj (e.symm.trans hcut) (h'.trans hL.symm)
    simpa using t
  have hdiff := coroot_of_cut h hL hcut
  rcases b.eq_zero_or_pos with rfl | hb₀
  · obtain ⟨A, rfl⟩ : ∃ A, a = A + 1 := ⟨a - 1, by omega⟩
    obtain ⟨φ, H, htop⟩ := exists_isRhoInverse_right_zero (k := k) h hL hcut
    refine ⟨_, _, _, H, fun L' x y R' hd' hL' hc' => ?_, fun _ _ _ _ hd' => absurd hd' (by omega)⟩
    obtain ⟨rfl, e, rfl, rfl⟩ := huniq hL' hc'
    obtain rfl : x = A := by omega
    rw [hdiff]
    exact .of_eq (by simpa using htop)
  rcases a.eq_zero_or_pos with rfl | ha₀
  · obtain ⟨B, rfl⟩ : ∃ B, b = B + 1 := ⟨b - 1, by omega⟩
    obtain ⟨χ, H, htop⟩ := exists_isRhoInverse_left_zero (k := k) h hL hcut
    refine ⟨_, _, _, H, fun _ _ _ _ hd' => absurd hd' (by omega), fun L' x y R' hd' hL' hc' => ?_⟩
    obtain ⟨rfl, rfl, e, rfl⟩ := huniq hL' hc'
    obtain rfl : y = B := by omega
    rw [hdiff]
    exact .of_eq (by simpa using htop)
  obtain ⟨A, rfl⟩ : ∃ A, a = A + 1 := ⟨a - 1, by omega⟩
  obtain ⟨B, rfl⟩ : ∃ B, b = B + 1 := ⟨b - 1, by omega⟩
  by_cases hA : A + 2 ≤ n <;> by_cases hB : B + 2 ≤ n
  · obtain ⟨ψ, φ, χ, H⟩ := h₁ L A B R hA hB
    obtain ⟨ψ', φ', χ', H', hφ', hχ'⟩ := exists_isRhoInverse_of_bent h hL hcut hA hB H
    refine ⟨ψ', φ', χ', H', fun L' x y R' hd' hL' hc' => ?_, fun L' x y R' hd' hL' hc' => ?_⟩
    · obtain ⟨rfl, e, rfl, rfl⟩ := huniq hL' hc'
      obtain rfl : x = A := by omega
      rw [show ((QuantumGroup.ReductiveDatum.gl m).coroot i lam).toNat = x - B by omega]
      exact hφ' (by omega)
    · obtain ⟨rfl, rfl, e, rfl⟩ := huniq hL' hc'
      obtain rfl : y = B := by omega
      rw [show (-(QuantumGroup.ReductiveDatum.gl m).coroot i lam).toNat = y - A by omega]
      exact hχ' (by omega)
  · obtain ⟨χ, hχ, hs, hd₁, ht⟩ := h₃ L A B R hA (by omega)
    obtain ⟨χ', H', hχ'⟩ :=
      exists_isRhoInverse_of_bent_right_full h hL hcut hA (by omega) hχ hs hd₁ ht
    refine ⟨_, _, χ', H', fun _ _ _ _ hd' => absurd hd' (by omega), fun L' x y R' hd' hL' hc' => ?_⟩
    obtain ⟨rfl, rfl, e, rfl⟩ := huniq hL' hc'
    obtain rfl : y = B := by omega
    rw [show (-(QuantumGroup.ReductiveDatum.gl m).coroot i lam).toNat = y - A by omega]
    exact hχ'
  · obtain ⟨φ, hφ, hs, hd₁, ht⟩ := h₂ L A B R (by omega) hB
    obtain ⟨φ', H', hφ'⟩ :=
      exists_isRhoInverse_of_bent_left_full h hL hcut (by omega) hB hφ hs hd₁ ht
    refine ⟨_, φ', _, H', fun L' x y R' hd' hL' hc' => ?_, fun _ _ _ _ hd' => absurd hd' (by omega)⟩
    obtain ⟨rfl, e, rfl, rfl⟩ := huniq hL' hc'
    obtain rfl : x = A := by omega
    rw [show ((QuantumGroup.ReductiveDatum.gl m).coroot i lam).toNat = x - B by omega]
    exact hφ'
  · omega

end FoamCat
