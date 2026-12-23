/-
The sideways crossings of two colours are invertible foams at every weight.
-/
import Canon.Lemmas.FoamCategories.Foamation.RelationsZigzag
import Canon.Lemmas.FoamCategories.Sideways.AdjacentDown
import Canon.Lemmas.FoamCategories.Sideways.AdjacentUp
import Canon.Lemmas.FoamCategories.Sideways.DistantDown
import Canon.Lemmas.FoamCategories.Sideways.DistantUp

/-!
# The sideways crossings of two colours in foams

For `i ≠ j` the sideways crossing from `E_i F_j` to `F_j E_i` has the same foam for all choices
of the foams of further generators, and that foam is invertible at every weight.

* `FoamCat.sigmaFoam`: the foam of the sideways crossing, a composite of three generators.
* `FoamCat.isFoamIso_sigmaFoam`: it is invertible when the weights are bounded.
-/

universe u

open PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {m n : ℕ} {k : Type u} [CommRing k] {lam : Fin m → ℤ} {i j : Fin (m - 1)}

/-- A multiple by a square root of one of an invertible foam is invertible. -/
theorem IsFoamIso.smul {o : Option (List ℕ)} {x y : List WebStep} {p : FoamCell k} {c : k}
    (h : IsFoamIso k n o x y p) (hc : c * c = 1) : IsFoamIso k n o x y (c • p) := by
  obtain ⟨hp, q, hq, e₁, e₂⟩ := h
  refine .of_inverse (Submodule.smul_mem _ _ hp) (m' := c • q) (Submodule.smul_mem _ _ hq) ?_ ?_
  · rw [smul_mul_assoc, mul_smul_comm, smul_smul, hc, one_smul]
    exact e₁
  · rw [smul_mul_assoc, mul_smul_comm, smul_smul, hc, one_smul]
    exact e₂

/-- If the ends of two steps of different colours are bounded, so is the other middle. -/
theorem isBounded_other_middle (hij : i ≠ j) :
    (IsBounded n lam →
        IsBounded n (act (glRoot m) (1, i) (act (glRoot m) (-1, j) lam)) →
        IsBounded n (act (glRoot m) (1, i) lam)) ∧
      (IsBounded n lam →
        IsBounded n (act (glRoot m) (1, i) (act (glRoot m) (-1, j) lam)) →
        IsBounded n (act (glRoot m) (-1, j) lam)) := by
  have hne : (i : ℕ) ≠ j := fun e => hij (Fin.ext e)
  have e : ∀ (s : ℤˣ) (l : Fin (m - 1)) (mu : Fin m → ℤ) (p : Fin m),
      act (glRoot m) (s, l) mu p = mu p + signedRoot s l p := fun _ _ _ _ => rfl
  constructor <;> intro h h' p <;>
    (have h₁ := h p; have h₂ := h' p;
     simp only [e, signedRoot_apply, Units.val_one, Units.val_neg] at h₂ ⊢;
     split_ifs at h₂ ⊢ <;> omega)

/-- For `i ≠ j` the words `E_i F_j` and `F_j E_i` go through bounded weights at the same time. -/
theorem wordBounded_EF_iff_FE (hij : i ≠ j) :
    WordBounded n [((1 : ℤˣ), i), (-1, j)] lam ↔ WordBounded n [((-1 : ℤˣ), j), (1, i)] lam := by
  have hc : act (glRoot m) (1, i) (act (glRoot m) (-1, j) lam) =
      act (glRoot m) (-1, j) (act (glRoot m) (1, i) lam) := add_right_comm _ _ _
  simp only [WordBounded, Translation.Good, wordAct_cons, wordAct_nil, and_assoc, ← hc]
  exact ⟨fun h => ⟨h.1, (isBounded_other_middle hij).1 h.1 h.2.2, h.2.2⟩,
    fun h => ⟨h.1, (isBounded_other_middle hij).2 h.1 h.2.2, h.2.2⟩⟩

/-- The ladder of a word of two letters. -/
theorem rungWord_pair (l l' : Letter (Fin (m - 1))) (lam : Fin m → ℤ) :
    rungWord n [l, l'] lam =
      rungWord n [l] (act (glRoot m) l' lam) ++ rungWord n [l'] lam := by
  rw [rungWord_cons, wordAct_cons, wordAct_nil]

variable (n k) in
/-- The foam of the sideways crossing from `E_i F_j` to `F_j E_i`: a cup of `j` on the left, a
crossing in the middle and a cap of `j` on the right. -/
def sigmaFoam (i j : Fin (m - 1)) (lam : Fin m → ℤ) : FoamCell k :=
  whisk k [] (rungWord n [(1, i), (-1, j)] lam)
      (generatorFoam k (Gen.unit j (act (glRoot m) (1, i) (act (glRoot m) (-1, j) lam)))) *
    whisk k (rungWord n [(-1, j)] (act (glRoot m) (1, i) lam)) (rungWord n [(-1, j)] lam)
      (generatorFoam k (Gen.cross j i (act (glRoot m) (-1, j) lam))) *
    whisk k (rungWord n [(-1, j), (1, i)] lam) [] (generatorFoam k (Gen.counit j lam))

/-- The sideways crossing of `E_i` and `F_{i+1}` is an invertible foam. -/
theorem isFoamIso_sigmaFoam_up (hij : (j : ℕ) = i + 1) (h₀ : IsBounded n lam)
    (hμ : IsBounded n (act (glRoot m) (-1, j) lam))
    (hν : IsBounded n (act (glRoot m) (1, i) (act (glRoot m) (-1, j) lam)))
    (hρ : IsBounded n (act (glRoot m) (1, i) lam)) :
    IsFoamIso k n (weightLabels n lam) (rungWord n [(1, i), (-1, j)] lam)
      (rungWord n [(-1, j), (1, i)] lam) (sigmaFoam n k i j lam) := by
  obtain ⟨L', p, c, R, hd, hL', hp, hc⟩ := exists_cut_neg j h₀ hμ
  obtain ⟨w₁, d₁⟩ := rungWord_of_cut_neg hL' hd h₀ hμ
  obtain ⟨L, a, b, R', hd', hL, ha, hb⟩ := exists_cut i hμ hν
  obtain ⟨rfl, rfl, rfl⟩ : L' = L ++ [a] ∧ p = b + 1 ∧ R' = (c + 1) :: R := by
    have e := d₁.symm.trans hd'
    rw [show L ++ a :: (b + 1) :: R' = L ++ [a] ++ (b + 1) :: R' by simp] at e
    obtain ⟨e₁, e₂⟩ := List.append_inj e (by simp; omega)
    simp_all
  obtain ⟨w₂, d₂⟩ := rungWord_of_cut hL hd' hμ hν
  have hd₀ : labels lam = L ++ a :: (b + 1 + 1) :: c :: R := by simpa using hd
  obtain ⟨w₃, d₃⟩ := rungWord_of_cut hL hd₀ h₀ hρ
  obtain ⟨w₄, -⟩ := rungWord_of_cut_neg (n := n) (L := L ++ [a + 1]) (a := b) (b := c) (R := R)
    (i := j) (by simp; omega) (by simpa using d₃) hρ
    (by rwa [show act (glRoot m) (-1, j) (act (glRoot m) (1, i) lam) =
      act (glRoot m) (1, i) (act (glRoot m) (-1, j) lam) from add_right_comm _ _ _])
  have eU := (cupFEImage_of_cut k (L := L ++ [a + 1]) (a := b) (b := c) (R := R) (i := j)
    (lam := act (glRoot m) (1, i) (act (glRoot m) (-1, j) lam)) (by simp; omega)
    (by simpa using d₂)).1
  have iso := isFoamIso_sideways_up (k := k) (n := n) L a b c R ha (by omega) (by omega)
  simp only [sigmaFoam, rungWord_pair,
    w₁, w₂, w₃, w₄, eU, (capEFImage_of_cut k hL' hd).1,
    (crossFoam_adjacent_of_cut k hij hL hd').2, map_smul, smul_mul_assoc, mul_smul_comm,
    smul_smul, weightLabels, if_pos h₀]
  rw [show eraseZeros (labels lam) = eraseZeros (L ++ [a, b + 1 + 1, c] ++ R) by rw [hd₀]; simp]
  refine IsFoamIso.smul ?_ (by rw [← pow_add, ← mul_pow]; simp)
  simpa [cupFEFoam, capEFFoam, crossDownFoam] using iso

/-- The sideways crossing of `E_{i+1}` and `F_i` is an invertible foam. -/
theorem isFoamIso_sigmaFoam_down (hij : (i : ℕ) = j + 1) (h₀ : IsBounded n lam)
    (hμ : IsBounded n (act (glRoot m) (-1, j) lam))
    (hν : IsBounded n (act (glRoot m) (1, i) (act (glRoot m) (-1, j) lam)))
    (hρ : IsBounded n (act (glRoot m) (1, i) lam)) :
    IsFoamIso k n (weightLabels n lam) (rungWord n [(1, i), (-1, j)] lam)
      (rungWord n [(-1, j), (1, i)] lam) (sigmaFoam n k i j lam) := by
  obtain ⟨L, a, b, R', hd, hL, ha, hb₀⟩ := exists_cut_neg j h₀ hμ
  obtain ⟨w₁, d₁⟩ := rungWord_of_cut_neg hL hd h₀ hμ
  obtain ⟨L'', q, c, R, hd', hL'', hq, hc⟩ := exists_cut i hμ hν
  obtain ⟨rfl, rfl, rfl⟩ : L'' = L ++ [a] ∧ q = b + 1 ∧ R' = (c + 1) :: R := by
    have e := d₁.symm.trans hd'
    rw [show L ++ a :: (b + 1) :: R' = L ++ [a] ++ (b + 1) :: R' by simp] at e
    obtain ⟨e₁, e₂⟩ := List.append_inj e (by simp; omega)
    simp_all
  obtain ⟨w₂, d₂⟩ := rungWord_of_cut hL'' hd' hμ hν
  obtain ⟨w₃, d₃⟩ := rungWord_of_cut (L := L ++ [a + 1]) (a := b) (b := c) (R := R) (i := i)
    (by simp; omega) (by simpa using hd) h₀ hρ
  obtain ⟨w₄, -⟩ := rungWord_of_cut_neg (n := n) (L := L) (a := a) (b := b + 1) (R := c :: R)
    hL (by simpa using d₃) hρ
    (by rwa [show act (glRoot m) (-1, j) (act (glRoot m) (1, i) lam) =
      act (glRoot m) (1, i) (act (glRoot m) (-1, j) lam) from add_right_comm _ _ _])
  have eU := (cupFEImage_of_cut k (L := L) (a := a) (b := b + 1) (R := c :: R) (i := j)
    (lam := act (glRoot m) (1, i) (act (glRoot m) (-1, j) lam)) hL (by simpa using d₂)).1
  have iso := isFoamIso_sideways_down (k := k) (n := n) L a b c R ha (by omega)
  simp only [sigmaFoam, rungWord_pair,
    w₁, w₂, w₃, w₄, eU, (capEFImage_of_cut k hL hd).1,
    (crossFoam_adjacent_of_cut k hij hL d₁).1, map_smul, smul_mul_assoc, mul_smul_comm,
    smul_smul, weightLabels, if_pos h₀]
  rw [show eraseZeros (labels lam) = eraseZeros (L ++ [a + 1, b, c + 1] ++ R) by rw [hd]; simp]
  refine IsFoamIso.smul ?_ (by rw [← pow_add, ← mul_pow]; simp)
  simpa [cupFEFoam, capEFFoam, crossUpFoam] using iso

/-- The labels of two nodes apart split with a list between them. -/
theorem exists_between {L L' T T' : List ℕ} {a b : ℕ} (h : L ++ a :: b :: T = L' ++ T')
    (hl : L.length + 2 ≤ L'.length) : ∃ K, L' = L ++ a :: b :: K ∧ T = K ++ T' := by
  rw [show L ++ a :: b :: T = (L ++ [a, b]) ++ T by simp] at h
  rcases List.append_eq_append_iff.1 h with ⟨K, e₁, e₂⟩ | ⟨K, e₁, e₂⟩
  · exact ⟨K, by simpa using e₁, e₂⟩
  · obtain rfl : K = [] := by
      have := congrArg List.length e₁
      simp only [List.length_append, List.length_cons, List.length_nil] at this
      exact List.length_eq_zero_iff.1 (by omega)
    exact ⟨[], by simpa using e₁.symm, by simpa using e₂.symm⟩

/-- The sideways crossing of `E_i` and `F_j` for `i + 1 < j` is an invertible foam. -/
theorem isFoamIso_sigmaFoam_farRight (hij : (i : ℕ) + 1 < j) (h₀ : IsBounded n lam)
    (hμ : IsBounded n (act (glRoot m) (-1, j) lam))
    (hν : IsBounded n (act (glRoot m) (1, i) (act (glRoot m) (-1, j) lam)))
    (hρ : IsBounded n (act (glRoot m) (1, i) lam)) :
    IsFoamIso k n (weightLabels n lam) (rungWord n [(1, i), (-1, j)] lam)
      (rungWord n [(-1, j), (1, i)] lam) (sigmaFoam n k i j lam) := by
  obtain ⟨L', c, d, R, hd, hL', hc, hd₁⟩ := exists_cut_neg j h₀ hμ
  obtain ⟨w₁, d₁⟩ := rungWord_of_cut_neg hL' hd h₀ hμ
  obtain ⟨L, a, b, T, hd', hL, ha, hb⟩ := exists_cut i hμ hν
  obtain ⟨K, rfl, rfl⟩ := exists_between (hd'.symm.trans d₁) (by omega)
  obtain ⟨w₂, d₂⟩ := rungWord_of_cut hL hd' hμ hν
  have hd₀ : labels lam = L ++ a :: (b + 1) :: (K ++ (c + 1) :: d :: R) := by simpa using hd
  obtain ⟨w₃, d₃⟩ := rungWord_of_cut hL hd₀ h₀ hρ
  have hl : ((L ++ [a + 1, b] ++ K).length : ℕ) = j := by simp at hL' ⊢; omega
  obtain ⟨w₄, -⟩ := rungWord_of_cut_neg (n := n) (L := L ++ [a + 1, b] ++ K) (a := c) (b := d)
    (R := R) (i := j) hl (by simpa using d₃) hρ
    (by rwa [show act (glRoot m) (-1, j) (act (glRoot m) (1, i) lam) =
      act (glRoot m) (1, i) (act (glRoot m) (-1, j) lam) from add_right_comm _ _ _])
  have eU := (cupFEImage_of_cut k (L := L ++ [a + 1, b] ++ K) (a := c) (b := d) (R := R) (i := j)
    (lam := act (glRoot m) (1, i) (act (glRoot m) (-1, j) lam)) hl (by simpa using d₂)).1
  have iso := isFoamIso_sideways_farRight (k := k) (n := n) L a b K c d R ha hc hd₁
  simp only [sigmaFoam, rungWord_pair,
    w₁, w₂, w₃, w₄, eU, (capEFImage_of_cut k hL' hd).1,
    crossFoam_farInv_of_cut k hL hL' hd', map_smul, smul_mul_assoc, mul_smul_comm,
    smul_smul, weightLabels, if_pos h₀]
  rw [show eraseZeros (labels lam) = eraseZeros (L ++ [a, b + 1] ++ K ++ [c + 1, d] ++ R) by
    rw [hd₀]; simp]
  refine IsFoamIso.smul ?_ (by rw [← pow_add, ← mul_pow]; simp)
  simpa [cupFEFoam, capEFFoam, crossFarInvFoam] using iso

/-- The sideways crossing of `E_i` and `F_j` for `j + 1 < i` is an invertible foam. -/
theorem isFoamIso_sigmaFoam_farLeft (hij : (j : ℕ) + 1 < i) (h₀ : IsBounded n lam)
    (hμ : IsBounded n (act (glRoot m) (-1, j) lam))
    (hν : IsBounded n (act (glRoot m) (1, i) (act (glRoot m) (-1, j) lam)))
    (hρ : IsBounded n (act (glRoot m) (1, i) lam)) :
    IsFoamIso k n (weightLabels n lam) (rungWord n [(1, i), (-1, j)] lam)
      (rungWord n [(-1, j), (1, i)] lam) (sigmaFoam n k i j lam) := by
  obtain ⟨L, a, b, T, hd, hL, ha, hb⟩ := exists_cut_neg j h₀ hμ
  obtain ⟨w₁, d₁⟩ := rungWord_of_cut_neg hL hd h₀ hμ
  obtain ⟨L', c, d, R, hd', hL', hc, hd₁⟩ := exists_cut i hμ hν
  obtain ⟨K, rfl, rfl⟩ := exists_between (d₁.symm.trans hd') (by omega)
  obtain ⟨w₂, d₂⟩ := rungWord_of_cut hL' hd' hμ hν
  have hl : ((L ++ [a + 1, b] ++ K).length : ℕ) = i := by simp at hL' ⊢; omega
  obtain ⟨w₃, d₃⟩ := rungWord_of_cut (L := L ++ [a + 1, b] ++ K) (a := c) (b := d) (R := R)
    (i := i) hl (by simpa using hd) h₀ hρ
  obtain ⟨w₄, -⟩ := rungWord_of_cut_neg (n := n) (L := L) (a := a) (b := b)
    (R := K ++ (c + 1) :: d :: R) hL (by simpa using d₃) hρ
    (by rwa [show act (glRoot m) (-1, j) (act (glRoot m) (1, i) lam) =
      act (glRoot m) (1, i) (act (glRoot m) (-1, j) lam) from add_right_comm _ _ _])
  have eU := (cupFEImage_of_cut k (L := L) (a := a) (b := b) (R := K ++ (c + 1) :: d :: R)
    (i := j) (lam := act (glRoot m) (1, i) (act (glRoot m) (-1, j) lam)) hL
    (by simpa using d₂)).1
  have iso := isFoamIso_sideways_farLeft (k := k) (n := n) L a b K c d R ha hb hc
  simp only [sigmaFoam, rungWord_pair,
    w₁, w₂, w₃, w₄, eU, (capEFImage_of_cut k hL hd).1,
    crossFoam_far_of_cut k hL hL' d₁, map_smul, smul_mul_assoc, mul_smul_comm,
    smul_smul, weightLabels, if_pos h₀]
  rw [show eraseZeros (labels lam) = eraseZeros (L ++ [a + 1, b] ++ K ++ [c, d + 1] ++ R) by
    rw [hd]; simp]
  refine IsFoamIso.smul ?_ (by rw [← pow_add, ← mul_pow]; simp)
  simpa [cupFEFoam, capEFFoam, crossFarFoam] using iso

/-- The sideways crossing of two colours is an invertible foam. -/
theorem isFoamIso_sigmaFoam (hij : i ≠ j) (h : WordBounded n [((1 : ℤˣ), i), (-1, j)] lam) :
    IsFoamIso k n (weightLabels n lam) (rungWord n [(1, i), (-1, j)] lam)
      (rungWord n [(-1, j), (1, i)] lam) (sigmaFoam n k i j lam) := by
  have hν : IsBounded n (act (glRoot m) (1, i) (act (glRoot m) (-1, j) lam)) := h.2
  have h₀ : IsBounded n lam := h.1.1
  have hμ : IsBounded n (act (glRoot m) (-1, j) lam) := h.1.2
  have hρ := (isBounded_other_middle hij).1 h₀ hν
  have hne : (i : ℕ) ≠ j := fun e => hij (Fin.ext e)
  rcases lt_trichotomy ((i : ℕ) + 1) j with h₁ | h₁ | h₁
  · exact isFoamIso_sigmaFoam_farRight h₁ h₀ hμ hν hρ
  · exact isFoamIso_sigmaFoam_up h₁.symm h₀ hμ hν hρ
  · rcases lt_trichotomy ((j : ℕ) + 1) i with h₂ | h₂ | h₂
    · exact isFoamIso_sigmaFoam_farLeft h₂ h₀ hμ hν hρ
    · exact isFoamIso_sigmaFoam_down h₂.symm h₀ hμ hν hρ
    · omega

/-- The sideways crossing is a combination of diagrams from `E_i F_j` to `F_j E_i`. -/
theorem sigma_mem_cells {Ex : Type*} {regEx : Ex → Fin m → ℤ}
    {domEx codEx : Ex → List (Letter (Fin (m - 1)))} :
    (sigma k (glRoot m) lam i j : PreCell k (Letter (Fin (m - 1)))
        (Gen (Fin (m - 1)) (Fin m → ℤ) Ex)) ∈
      cells k (act (glRoot m)) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) lam
        [(1, i), (-1, j)] [(-1, j), (1, i)] := by
  refine mul_mem_cells (y := [(-1, j), (1, i), (1, j), (-1, j)])
    (mul_mem_cells (y := [(-1, j), (1, j), (1, i), (-1, j)]) ?_ ?_) ?_ <;>
    refine ι_mem_cells ⟨rfl, ?_, rfl, rfl⟩ <;>
    simp [Gen.unit, Gen.cross, Gen.counit, Gen.dom, Gen.cod, Gen.reg, wordAct_cons, wordAct_nil,
      act]
  abel

section Sigma

variable {Ex : Type*} {regEx : Ex → Fin m → ℤ} {domEx codEx : Ex → List (Letter (Fin (m - 1)))}
  {img : Gen (Fin (m - 1)) (Fin m → ℤ) Ex → FoamCell k}
  (hu : ∀ l mu, img (Gen.unit l mu) = generatorFoam k (Gen.unit l mu))
  (hx : ∀ l l' mu, img (Gen.cross l l' mu) = generatorFoam k (Gen.cross l l' mu))
  (hc : ∀ l mu, img (Gen.counit l mu) = generatorFoam k (Gen.counit l mu))
include hu hx hc

/-- The foam of the sideways crossing when its words go through bounded weights. -/
theorem genFoam_sigma (hij : i ≠ j) (h : WordBounded n [((1 : ℤˣ), i), (-1, j)] lam) :
    genFoam n k (Gen.dom domEx) (Gen.cod codEx) img lam (sigma k (glRoot m) lam i j) =
      sigmaFoam n k i j lam := by
  classical
  have h₀ : IsBounded n lam := h.1.1
  have hμ : IsBounded n (act (glRoot m) (-1, j) lam) := h.1.2
  have hν : IsBounded n (act (glRoot m) (1, i) (act (glRoot m) (-1, j) lam)) := h.2
  have hρ := (isBounded_other_middle hij).1 h₀ hν
  have e₁ : act (glRoot m) (1, j) (act (glRoot m) (-1, j) lam) = lam := (act_neg_act lam).2
  have e₂ : act (glRoot m) (1, j) (act (glRoot m) (1, i) (act (glRoot m) (-1, j) lam)) =
      act (glRoot m) (1, i) lam := by
    rw [show act (glRoot m) (1, j) (act (glRoot m) (1, i) (act (glRoot m) (-1, j) lam)) =
      act (glRoot m) (1, i) (act (glRoot m) (1, j) (act (glRoot m) (-1, j) lam)) from
      add_right_comm _ _ _, e₁]
  have e₃ : act (glRoot m) (-1, j) (act (glRoot m) (1, i) lam) =
      act (glRoot m) (1, i) (act (glRoot m) (-1, j) lam) := add_right_comm _ _ _
  simp only [sigma, gen, map_mul, genFoam_ι, hu, hx, hc]
  simp only [Gen.unit, Gen.cross, Gen.counit, Gen.dom, Gen.cod, List.nil_append,
    List.cons_append, List.append_nil, WordBounded, Translation.Good, wordAct_cons, wordAct_nil,
    e₁, e₂, e₃, h₀, hμ, hν, hρ, and_self, ↓reduceIte, rungWord_nil]
  rfl

end Sigma

end FoamCat
