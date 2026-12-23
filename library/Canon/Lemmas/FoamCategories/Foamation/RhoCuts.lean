/-
The maps rho in terms of the labels around a node.
-/
import Canon.Lemmas.FoamCategories.Foamation.RhoInverse

/-!
# The maps `ρ_{i,λ}` around a node

* `FoamCat.wordBounded_EF_of_pos`, `FoamCat.wordBounded_FE_of_neg`: the side of `ρ_{i,λ}` with
  the identities of `1_λ` goes through bounded weights.
* `FoamCat.isRhoInverse_zero`: zero is the inverse where neither word does.
* `FoamCat.isRhoInverse_of_nonneg`, `FoamCat.isRhoInverse_of_nonpos`,
  `FoamCat.isRhoInverse_of_not_FE`, `FoamCat.isRhoInverse_of_not_EF`: the equations that remain
  for each sign of `⟨h_i, λ⟩`.
* `FoamCat.sameSigmaFoam_of_cut`, `FoamCat.dottedCapFoam_of_cut`,
  `FoamCat.dottedCupFoam_of_cut`: the entries in terms of the labels.
-/

universe u

open PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {m n : ℕ} {k : Type u} [CommRing k] {lam : Fin m → ℤ} {i : Fin (m - 1)}
  {L R : List ℕ} {a b : ℕ}

/-- The pairing with a simple coroot is the difference of the entries at its uprights. -/
theorem coroot_eq_sub (i : Fin (m - 1)) (lam : Fin m → ℤ) :
    (QuantumGroup.ReductiveDatum.gl m).coroot i lam =
      lam (leftUpright i) - lam (rightUpright i) := by
  simp [QuantumGroup.ReductiveDatum.gl, leftUpright, rightUpright]

/-- A step from a bounded weight leads to a bounded one when its two entries allow it. -/
theorem isBounded_step_iff (e : ℤˣ) (h : IsBounded n lam) :
    IsBounded n (act (glRoot m) (e, i) lam) ↔
      (0 ≤ lam (leftUpright i) + e ∧ lam (leftUpright i) + e ≤ n) ∧
        0 ≤ lam (rightUpright i) - e ∧ lam (rightUpright i) - e ≤ n := by
  have hv : ∀ p, act (glRoot m) (e, i) lam p = lam p + signedRoot e i p := fun _ => rfl
  constructor
  · intro h'
    have h₁ := h' (leftUpright i)
    have h₂ := h' (rightUpright i)
    simp only [hv, signedRoot_apply, leftUpright, rightUpright, ↓reduceIte,
      Nat.succ_ne_self, ← sub_eq_add_neg] at h₁ h₂ ⊢
    exact ⟨h₁, h₂⟩
  · intro h' p
    have hp := h p
    rw [hv, signedRoot_apply]
    split_ifs with h₁ h₂
    · obtain rfl : p = leftUpright i := Fin.ext h₁
      exact h'.1
    · obtain rfl : p = rightUpright i := Fin.ext h₂
      rw [← sub_eq_add_neg]
      exact h'.2
    · simpa using hp

/-- `E_i F_i` goes through bounded weights when `F_i` does. -/
theorem wordBounded_EF_iff :
    WordBounded n [((1 : ℤˣ), i), (-1, i)] lam ↔
      IsBounded n lam ∧ IsBounded n (act (glRoot m) (-1, i) lam) := by
  simp only [WordBounded, Translation.Good, wordAct_cons, wordAct_nil, and_assoc,
    (act_neg_act lam).2]
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, h.1⟩⟩

/-- `F_i E_i` goes through bounded weights when `E_i` does. -/
theorem wordBounded_FE_iff :
    WordBounded n [((-1 : ℤˣ), i), (1, i)] lam ↔
      IsBounded n lam ∧ IsBounded n (act (glRoot m) (1, i) lam) := by
  simp only [WordBounded, Translation.Good, wordAct_cons, wordAct_nil, and_assoc,
    (act_neg_act lam).1]
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, h.1⟩⟩

/-- For a positive pairing `E_i F_i` goes through bounded weights. -/
theorem wordBounded_EF_of_pos (h : IsBounded n lam)
    (hd : 0 < (QuantumGroup.ReductiveDatum.gl m).coroot i lam) :
    WordBounded n [((1 : ℤˣ), i), (-1, i)] lam := by
  rw [coroot_eq_sub] at hd
  have hl := h (leftUpright i)
  have hr := h (rightUpright i)
  rw [wordBounded_EF_iff, isBounded_step_iff _ h, Units.val_neg, Units.val_one]
  exact ⟨h, by omega⟩

/-- For a negative pairing `F_i E_i` goes through bounded weights. -/
theorem wordBounded_FE_of_neg (h : IsBounded n lam)
    (hd : (QuantumGroup.ReductiveDatum.gl m).coroot i lam < 0) :
    WordBounded n [((-1 : ℤˣ), i), (1, i)] lam := by
  rw [coroot_eq_sub] at hd
  have hl := h (leftUpright i)
  have hr := h (rightUpright i)
  rw [wordBounded_FE_iff, isBounded_step_iff _ h, Units.val_one]
  exact ⟨h, by omega⟩

/-- A foam out of a ladder through an unbounded weight is any other. -/
theorem foamEq_of_not_bounded {x : List (Letter (Fin (m - 1)))} {y : List WebStep}
    {p p' : FoamCell k} (h : ¬ WordBounded n x lam)
    (hp : p ∈ foamCells k n (weightLabels n lam) (rungWord n x lam) y)
    (hp' : p' ∈ foamCells k n (weightLabels n lam) (rungWord n x lam) y) :
    FoamEq k n (weightLabels n lam) (rungWord n x lam) y p p' :=
  .of_wordAct_none (wordAct_rungWord_of_not h) hp hp'

/-- A zero or a one is a foam from the identity to itself. -/
theorem ite_one_zero_mem {o : Option (List ℕ)} (c : Prop) [Decidable c] :
    (if c then 1 else 0 : FoamCell k) ∈ foamCells k n o [] [] := by
  split_ifs
  · exact one_mem_cells _ _
  · exact zero_mem _

/-- **The inverse is zero where neither word goes through bounded weights.** -/
theorem isRhoInverse_zero (hEF : ¬ WordBounded n [((1 : ℤˣ), i), (-1, i)] lam)
    (hFE : ¬ WordBounded n [((-1 : ℤˣ), i), (1, i)] lam) :
    IsRhoInverse n k lam i 0 (fun _ => 0) (fun _ => 0) where
  psi_mem := zero_mem _
  phi_mem _ _ := zero_mem _
  chi_mem _ _ := zero_mem _
  sigma_psi := foamEq_of_not_bounded hEF (by simp) (one_mem_cells _ _)
  psi_sigma := foamEq_of_not_bounded hFE (by simp) (one_mem_cells _ _)
  psi_cap _ _ := .of_eq (zero_mul _)
  phi_sigma _ _ := .of_eq (zero_mul _)
  phi_cap l hl l' _ := by
    refine foamEq_of_not_bounded (x := []) (y := []) (fun h => hEF ?_) (by simp)
      (ite_one_zero_mem _)
    exact wordBounded_EF_of_pos h (by omega)
  sigma_chi _ _ := .of_eq (mul_zero _)
  cup_psi _ _ := .of_eq (mul_zero _)
  cup_chi l hl l' _ := by
    refine foamEq_of_not_bounded (x := []) (y := []) (fun h => hFE ?_) (by simp)
      (ite_one_zero_mem _)
    exact wordBounded_FE_of_neg h (by omega)

variable {ψ : FoamCell k} {φ χ : ℕ → FoamCell k}

/-- For a pairing that is not negative there is nothing to check about `χ`. -/
theorem isRhoInverse_of_nonneg (hd : 0 ≤ (QuantumGroup.ReductiveDatum.gl m).coroot i lam)
    (hψ : ψ ∈ foamCells k n (weightLabels n lam) (rungWord n [(-1, i), (1, i)] lam)
      (rungWord n [(1, i), (-1, i)] lam))
    (hφ : ∀ l < ((QuantumGroup.ReductiveDatum.gl m).coroot i lam).toNat,
      φ l ∈ foamCells k n (weightLabels n lam) [] (rungWord n [(1, i), (-1, i)] lam))
    (h₁ : FoamEq k n (weightLabels n lam) (rungWord n [(1, i), (-1, i)] lam)
      (rungWord n [(1, i), (-1, i)] lam)
      (sameSigmaFoam n k lam i * ψ +
        ∑ l ∈ Finset.range ((QuantumGroup.ReductiveDatum.gl m).coroot i lam).toNat,
          dottedCapFoam n k lam i l * φ l) 1)
    (h₂ : FoamEq k n (weightLabels n lam) (rungWord n [(-1, i), (1, i)] lam)
      (rungWord n [(-1, i), (1, i)] lam) (ψ * sameSigmaFoam n k lam i) 1)
    (h₃ : ∀ l < ((QuantumGroup.ReductiveDatum.gl m).coroot i lam).toNat,
      FoamEq k n (weightLabels n lam) (rungWord n [(-1, i), (1, i)] lam) []
        (ψ * dottedCapFoam n k lam i l) 0)
    (h₄ : ∀ l < ((QuantumGroup.ReductiveDatum.gl m).coroot i lam).toNat,
      FoamEq k n (weightLabels n lam) [] (rungWord n [(-1, i), (1, i)] lam)
        (φ l * sameSigmaFoam n k lam i) 0)
    (h₅ : ∀ l < ((QuantumGroup.ReductiveDatum.gl m).coroot i lam).toNat,
      ∀ l' < ((QuantumGroup.ReductiveDatum.gl m).coroot i lam).toNat,
      FoamEq k n (weightLabels n lam) [] []
        (φ l * dottedCapFoam n k lam i l') (if l' = l then 1 else 0)) :
    IsRhoInverse n k lam i ψ φ χ where
  psi_mem := hψ
  phi_mem := hφ
  chi_mem _ hl := absurd hl (by omega)
  sigma_psi := h₁
  psi_sigma := by
    rw [show (-(QuantumGroup.ReductiveDatum.gl m).coroot i lam).toNat = 0 by omega,
      Finset.sum_range_zero, add_zero]
    exact h₂
  psi_cap := h₃
  phi_sigma := h₄
  phi_cap := h₅
  sigma_chi _ hl := absurd hl (by omega)
  cup_psi _ hl := absurd hl (by omega)
  cup_chi _ hl := absurd hl (by omega)

/-- For a pairing that is not positive there is nothing to check about `φ`. -/
theorem isRhoInverse_of_nonpos (hd : (QuantumGroup.ReductiveDatum.gl m).coroot i lam ≤ 0)
    (hψ : ψ ∈ foamCells k n (weightLabels n lam) (rungWord n [(-1, i), (1, i)] lam)
      (rungWord n [(1, i), (-1, i)] lam))
    (hχ : ∀ l < (-(QuantumGroup.ReductiveDatum.gl m).coroot i lam).toNat,
      χ l ∈ foamCells k n (weightLabels n lam) (rungWord n [(-1, i), (1, i)] lam) [])
    (h₁ : FoamEq k n (weightLabels n lam) (rungWord n [(-1, i), (1, i)] lam)
      (rungWord n [(-1, i), (1, i)] lam)
      (ψ * sameSigmaFoam n k lam i +
        ∑ l ∈ Finset.range (-(QuantumGroup.ReductiveDatum.gl m).coroot i lam).toNat,
          χ l * dottedCupFoam n k lam i l) 1)
    (h₂ : FoamEq k n (weightLabels n lam) (rungWord n [(1, i), (-1, i)] lam)
      (rungWord n [(1, i), (-1, i)] lam) (sameSigmaFoam n k lam i * ψ) 1)
    (h₃ : ∀ l < (-(QuantumGroup.ReductiveDatum.gl m).coroot i lam).toNat,
      FoamEq k n (weightLabels n lam) (rungWord n [(1, i), (-1, i)] lam) []
        (sameSigmaFoam n k lam i * χ l) 0)
    (h₄ : ∀ l < (-(QuantumGroup.ReductiveDatum.gl m).coroot i lam).toNat,
      FoamEq k n (weightLabels n lam) [] (rungWord n [(1, i), (-1, i)] lam)
        (dottedCupFoam n k lam i l * ψ) 0)
    (h₅ : ∀ l < (-(QuantumGroup.ReductiveDatum.gl m).coroot i lam).toNat,
      ∀ l' < (-(QuantumGroup.ReductiveDatum.gl m).coroot i lam).toNat,
      FoamEq k n (weightLabels n lam) [] []
        (dottedCupFoam n k lam i l' * χ l) (if l' = l then 1 else 0)) :
    IsRhoInverse n k lam i ψ φ χ where
  psi_mem := hψ
  phi_mem _ hl := absurd hl (by omega)
  chi_mem := hχ
  sigma_psi := by
    rw [show ((QuantumGroup.ReductiveDatum.gl m).coroot i lam).toNat = 0 by omega,
      Finset.sum_range_zero, add_zero]
    exact h₂
  psi_sigma := h₁
  psi_cap _ hl := absurd hl (by omega)
  phi_sigma _ hl := absurd hl (by omega)
  phi_cap _ hl := absurd hl (by omega)
  sigma_chi := h₃
  cup_psi := h₄
  cup_chi := h₅

/-- Where `F_i E_i` leaves the bounded weights only the dotted caps are left to invert. -/
theorem isRhoInverse_of_not_FE (hd : 0 ≤ (QuantumGroup.ReductiveDatum.gl m).coroot i lam)
    (hFE : ¬ WordBounded n [((-1 : ℤˣ), i), (1, i)] lam)
    (hφ : ∀ l < ((QuantumGroup.ReductiveDatum.gl m).coroot i lam).toNat,
      φ l ∈ foamCells k n (weightLabels n lam) [] (rungWord n [(1, i), (-1, i)] lam))
    (h₁ : FoamEq k n (weightLabels n lam) (rungWord n [(1, i), (-1, i)] lam)
      (rungWord n [(1, i), (-1, i)] lam)
      (∑ l ∈ Finset.range ((QuantumGroup.ReductiveDatum.gl m).coroot i lam).toNat,
        dottedCapFoam n k lam i l * φ l) 1)
    (h₂ : ∀ l < ((QuantumGroup.ReductiveDatum.gl m).coroot i lam).toNat,
      ∀ l' < ((QuantumGroup.ReductiveDatum.gl m).coroot i lam).toNat,
      FoamEq k n (weightLabels n lam) [] []
        (φ l * dottedCapFoam n k lam i l') (if l' = l then 1 else 0)) :
    IsRhoInverse n k lam i 0 φ χ :=
  isRhoInverse_of_nonneg hd (zero_mem _) hφ (by simpa using h₁)
    (foamEq_of_not_bounded hFE (by simp) (one_mem_cells _ _)) (fun _ _ => .of_eq (zero_mul _))
    (fun l hl => foamEq_zero_of_not_bounded (x := []) (mul_mem_cells (hφ l hl) sameSigmaFoam_mem)
      (Or.inr hFE))
    h₂

/-- Where `E_i F_i` leaves the bounded weights only the dotted cups are left to invert. -/
theorem isRhoInverse_of_not_EF (hd : (QuantumGroup.ReductiveDatum.gl m).coroot i lam ≤ 0)
    (hEF : ¬ WordBounded n [((1 : ℤˣ), i), (-1, i)] lam)
    (hχ : ∀ l < (-(QuantumGroup.ReductiveDatum.gl m).coroot i lam).toNat,
      χ l ∈ foamCells k n (weightLabels n lam) (rungWord n [(-1, i), (1, i)] lam) [])
    (h₁ : FoamEq k n (weightLabels n lam) (rungWord n [(-1, i), (1, i)] lam)
      (rungWord n [(-1, i), (1, i)] lam)
      (∑ l ∈ Finset.range (-(QuantumGroup.ReductiveDatum.gl m).coroot i lam).toNat,
        χ l * dottedCupFoam n k lam i l) 1)
    (h₂ : ∀ l < (-(QuantumGroup.ReductiveDatum.gl m).coroot i lam).toNat,
      ∀ l' < (-(QuantumGroup.ReductiveDatum.gl m).coroot i lam).toNat,
      FoamEq k n (weightLabels n lam) [] []
        (dottedCupFoam n k lam i l' * χ l) (if l' = l then 1 else 0)) :
    IsRhoInverse n k lam i 0 φ χ :=
  isRhoInverse_of_nonpos hd (zero_mem _) hχ (by simpa using h₁)
    (foamEq_of_not_bounded hEF (by simp) (one_mem_cells _ _))
    (fun l hl => foamEq_of_not_bounded hEF (mul_mem_cells sameSigmaFoam_mem (hχ l hl))
      (zero_mem _))
    (fun _ _ => .of_eq (mul_zero _)) h₂

/-- The dotted cap in terms of the labels. -/
theorem dottedCapFoam_of_cut (hi : L.length = i) (hd : labels lam = L ++ (a + 1) :: b :: R)
    (h : WordBounded n [((1 : ℤˣ), i), (-1, i)] lam) (l : ℕ) :
    dottedCapFoam n k lam i l =
      (-1 : k) ^ b •
        (whisk k [] (fRung L a b 1) (dotFoam k L a b R) ^ l * capEFFoam k L a b R) := by
  classical
  obtain ⟨h₀, h₁⟩ := wordBounded_EF_iff.1 h
  obtain ⟨w₁, d₁⟩ := rungWord_of_cut_neg hi hd h₀ h₁
  have hnil : WordBounded n ([] : List (Letter (Fin (m - 1)))) lam := h₀
  rw [dottedCapFoam, map_mul, map_pow, gen, gen, diagramFoam_ι, diagramFoam_ι]
  simp only [Gen.dot, Gen.counit, Gen.dom, Gen.cod, List.nil_append, List.cons_append,
    List.append_nil, h, hnil, and_self, ↓reduceIte, rungWord_nil, wordAct_cons, wordAct_nil, w₁]
  have eD := dotImage_of_cut k hi d₁
  have eC := (capEFImage_of_cut k hi hd).1
  simp only [Gen.dot, Gen.counit] at eD eC
  rw [eD, eC]
  simp [map_smul]

/-- The dotted cup in terms of the labels. -/
theorem dottedCupFoam_of_cut (hi : L.length = i) (hd : labels lam = L ++ a :: (b + 1) :: R)
    (h : WordBounded n [((-1 : ℤˣ), i), (1, i)] lam) (l : ℕ) :
    dottedCupFoam n k lam i l =
      (-1 : k) ^ b •
        (cupFEFoam k L a b R * whisk k (fRung L a b 1) [] (dotFoam k L a b R) ^ l) := by
  classical
  obtain ⟨h₀, h₁⟩ := wordBounded_FE_iff.1 h
  obtain ⟨w₁, d₁⟩ := rungWord_of_cut hi hd h₀ h₁
  obtain ⟨w₂, -⟩ := rungWord_of_cut_neg hi d₁ h₁ (by rwa [(act_neg_act lam).1])
  have hnil : WordBounded n ([] : List (Letter (Fin (m - 1)))) lam := h₀
  have hE : WordBounded n [((1 : ℤˣ), i)] lam := ⟨h₀, h₁⟩
  rw [dottedCupFoam, map_mul, map_pow, gen, gen, diagramFoam_ι, diagramFoam_ι]
  simp only [Gen.dot, Gen.unit, Gen.dom, Gen.cod,
    List.append_nil, h, hnil, hE, and_self, ↓reduceIte, rungWord_nil, wordAct_cons, wordAct_nil,
    w₂]
  have eD := dotImage_of_cut k hi hd
  have eU := (cupFEImage_of_cut k hi hd).1
  simp only [Gen.dot, Gen.unit] at eD eU
  rw [eD, eU]
  simp [map_smul]

/-- The sideways crossing of one colour in terms of the labels. -/
theorem sameSigmaFoam_of_cut (hi : L.length = i)
    (hd : labels lam = L ++ (a + 1) :: (b + 1) :: R)
    (hEF : WordBounded n [((1 : ℤˣ), i), (-1, i)] lam)
    (hFE : WordBounded n [((-1 : ℤˣ), i), (1, i)] lam) :
    sameSigmaFoam n k lam i =
      -(whisk k [] (eRung L a (b + 1) 1 ++ fRung L a (b + 1) 1) (cupFEFoam k L (a + 1) b R) *
          whisk k (fRung L (a + 1) b 1) (fRung L a (b + 1) 1) (crossSameFoam k L a b R) *
        whisk k (fRung L (a + 1) b 1 ++ eRung L (a + 1) b 1) [] (capEFFoam k L a (b + 1) R)) := by
  classical
  obtain ⟨h₀, hμ⟩ := wordBounded_EF_iff.1 hEF
  obtain ⟨-, hρ⟩ := wordBounded_FE_iff.1 hFE
  obtain ⟨w₁, d₁⟩ := rungWord_of_cut_neg hi hd h₀ hμ
  obtain ⟨w₂, -⟩ := rungWord_of_cut hi d₁ hμ (by rwa [(act_neg_act lam).2])
  obtain ⟨w₃, d₃⟩ := rungWord_of_cut hi hd h₀ hρ
  obtain ⟨w₄, -⟩ := rungWord_of_cut_neg hi d₃ hρ (by rwa [(act_neg_act lam).1])
  simp only [sameSigmaFoam, sigma, gen, map_mul, diagramFoam_ι]
  simp only [Gen.unit, Gen.cross, Gen.counit, Gen.dom, Gen.cod, List.nil_append,
    List.cons_append, List.append_nil, WordBounded, Translation.Good, wordAct_cons, wordAct_nil,
    (act_neg_act lam).1, (act_neg_act lam).2, h₀, hμ, hρ, and_self, ↓reduceIte, rungWord_nil]
  have eU := (cupFEImage_of_cut k hi hd).1
  have eX := crossFoam_same_of_cut k hi d₁
  have eC := (capEFImage_of_cut k hi hd).1
  simp only [Gen.unit, Gen.cross, Gen.counit] at eU eX eC
  rw [eU, eX, eC, rungWord_pair, rungWord_pair]
  simp only [w₁, w₂, w₃, w₄, map_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [← pow_add, Odd.neg_one_pow ⟨b, by omega⟩, neg_one_smul]

end FoamCat
