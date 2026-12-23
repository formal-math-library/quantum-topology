/-
The labels around the uprights of a node, and the foams of the generators on them.
-/
import Canon.FoamCategories.Foamation
import Canon.Lemmas.FoamCategories.Foamation.GeneratorFoams
import Canon.Lemmas.FoamCategories.SkewHowe.Weights

/-!
# The uprights of a node

* `FoamCat.exists_cut`, `FoamCat.exists_cut_neg`: the labels around a node at which `E`, resp.
  `F`, leads to a bounded weight.
* `FoamCat.rungWord_of_cut`, `FoamCat.rungWord_of_cut_neg`: the ladders and the labels after
  them, in terms of the labels around the node.
* `FoamCat.dotImage_of_cut`, `FoamCat.crossFoam_same_of_cut` and the like: the foams of the
  generators in these terms.
-/

universe u

open PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {m n : ℕ} {i : Fin (m - 1)} {lam : Fin m → ℤ} {L R : List ℕ} {a b : ℕ}

/-- The entries at the two uprights of a node. -/
theorem toNat_of_cut (hi : L.length = i) (hd : labels lam = L ++ a :: b :: R) :
    (labels lam).take i = L ∧ (lam (leftUpright i)).toNat = a ∧
      (lam (rightUpright i)).toNat = b ∧ (labels lam).drop (i + 2) = R := by
  have h₁ := getElem?_pos (labels lam) (i : ℕ) (by simp [labels]; omega)
  have h₂ := getElem?_pos (labels lam) ((i : ℕ) + 1) (by simp [labels]; omega)
  rw [getElem_labels _ _ (by omega)] at h₁ h₂
  rw [hd] at h₁ h₂ ⊢
  simp [hi] at h₁ h₂
  refine ⟨by simp [← hi], h₁.symm, h₂.symm, ?_⟩
  rw [← hi, List.drop_append, List.drop_eq_nil_of_le (by omega)]
  simp

/-- The labels around a node after a rung. -/
theorem labels_rung_of_cut (hi : L.length = i) (hd : labels lam = L ++ a :: b :: R) (e : ℤˣ)
    (h : IsBounded n lam) :
    labels (act (glRoot m) (e, i) lam) =
      if e = 1 then L ++ (a + 1) :: (b - 1) :: R else L ++ (a - 1) :: (b + 1) :: R := by
  obtain ⟨hL, ha, hb, hR⟩ := toNat_of_cut hi hd
  rw [labels_add n h (mu := act (glRoot m) (e, i) lam) (e := e) (i := i) rfl, shiftAt, hL, hR,
    getD_labels _ _ (by omega), getD_labels _ _ (by omega),
    show (lam ⟨i, by omega⟩).toNat = a from ha, show (lam ⟨i + 1, by omega⟩).toNat = b from hb]
  split_ifs <;> simp

/-- A weight from which `E_i` leads to a bounded weight. -/
theorem exists_cut (i : Fin (m - 1)) (h : IsBounded n lam)
    (h' : IsBounded n (act (glRoot m) (1, i) lam)) :
    ∃ L a b R, labels lam = L ++ a :: (b + 1) :: R ∧ L.length = (i : ℕ) ∧ a + 1 ≤ n ∧
      b + 1 ≤ n := by
  have hi : (i : ℕ) + 1 < m := by omega
  have hl := h' ⟨i, by omega⟩
  have hr := h' ⟨i + 1, hi⟩
  have hr₀ := h ⟨i + 1, hi⟩
  have hl₀ := h ⟨i, by omega⟩
  have el : act (glRoot m) (1, i) lam ⟨i, by omega⟩ = lam ⟨i, by omega⟩ + 1 := by
    change lam _ + signedRoot 1 i _ = _
    rw [signedRoot_apply, if_pos rfl]
    rfl
  have er : act (glRoot m) (1, i) lam ⟨i + 1, hi⟩ = lam ⟨i + 1, hi⟩ - 1 := by
    change lam _ + signedRoot 1 i _ = _
    rw [signedRoot_apply, if_neg (by simp), if_pos rfl]
    simp [sub_eq_add_neg]
  rw [el] at hl
  rw [er] at hr
  refine ⟨_, (lam ⟨i, by omega⟩).toNat, (lam ⟨i + 1, hi⟩).toNat - 1, _,
    (labels_eq_cut₂ lam i hi).trans (by
      rw [show (lam ⟨i + 1, hi⟩).toNat - 1 + 1 = (lam ⟨i + 1, hi⟩).toNat by omega]),
    by simp [labels]; omega, by omega, by omega⟩

/-- A weight from which `F_i` leads to a bounded weight. -/
theorem exists_cut_neg (i : Fin (m - 1)) (h : IsBounded n lam)
    (h' : IsBounded n (act (glRoot m) (-1, i) lam)) :
    ∃ L a b R, labels lam = L ++ (a + 1) :: b :: R ∧ L.length = (i : ℕ) ∧ a + 1 ≤ n ∧
      b + 1 ≤ n := by
  have hi : (i : ℕ) + 1 < m := by omega
  have hl := h' ⟨i, by omega⟩
  have hr := h' ⟨i + 1, hi⟩
  have hr₀ := h ⟨i + 1, hi⟩
  have hl₀ := h ⟨i, by omega⟩
  have el : act (glRoot m) (-1, i) lam ⟨i, by omega⟩ = lam ⟨i, by omega⟩ - 1 := by
    change lam _ + signedRoot (-1) i _ = _
    rw [signedRoot_apply, if_pos rfl]
    simp [sub_eq_add_neg]
  have er : act (glRoot m) (-1, i) lam ⟨i + 1, hi⟩ = lam ⟨i + 1, hi⟩ + 1 := by
    change lam _ + signedRoot (-1) i _ = _
    rw [signedRoot_apply, if_neg (by simp), if_pos rfl]
    simp
  rw [el] at hl
  rw [er] at hr
  refine ⟨_, (lam ⟨i, by omega⟩).toNat - 1, (lam ⟨i + 1, hi⟩).toNat, _,
    (labels_eq_cut₂ lam i hi).trans (by
      rw [show (lam ⟨i, by omega⟩).toNat - 1 + 1 = (lam ⟨i, by omega⟩).toNat by omega]),
    by simp [labels]; omega, by omega, by omega⟩

/-- The ladder of `E_i` and the labels above it, in terms of the labels around the node. -/
theorem rungWord_of_cut (hi : L.length = i) (hd : labels lam = L ++ a :: (b + 1) :: R)
    (h : IsBounded n lam) (h' : IsBounded n (act (glRoot m) (1, i) lam)) :
    rungWord n [(1, i)] lam = eRung L a b 1 ∧
      labels (act (glRoot m) (1, i) lam) = L ++ (a + 1) :: b :: R := by
  obtain ⟨hL, ha, hb, -⟩ := toNat_of_cut hi hd
  refine ⟨?_, by simpa using labels_rung_of_cut hi hd 1 h⟩
  rw [rungWord, rungWord, wordAct_nil, rungLetter, if_pos ⟨h, h'⟩]
  simp [hL, ha, hb]

/-- The ladder of `F_i` and the labels above it, in terms of the labels around the node. -/
theorem rungWord_of_cut_neg (hi : L.length = i) (hd : labels lam = L ++ (a + 1) :: b :: R)
    (h : IsBounded n lam) (h' : IsBounded n (act (glRoot m) (-1, i) lam)) :
    rungWord n [(-1, i)] lam = fRung L a b 1 ∧
      labels (act (glRoot m) (-1, i) lam) = L ++ a :: (b + 1) :: R := by
  obtain ⟨hL, ha, hb, -⟩ := toNat_of_cut hi hd
  refine ⟨?_, by simpa using labels_rung_of_cut hi hd (-1) h⟩
  rw [rungWord, rungWord, wordAct_nil, rungLetter, if_pos ⟨h, h'⟩]
  simp [hL, ha, hb]

variable (k : Type u) [CommRing k]

/-- The foam of a dot. -/
theorem dotImage_of_cut (hi : L.length = i) (hd : labels lam = L ++ a :: (b + 1) :: R) :
    generatorFoam k (Gen.dot i lam) = dotFoam k L a b R := by
  obtain ⟨hL, ha, hb, hR⟩ := toNat_of_cut hi hd
  simp [Gen.dot, generatorFoam, hL, ha, hb, hR]

/-- The foam of a crossing of one colour. -/
theorem crossFoam_same_of_cut (hi : L.length = i) (hd : labels lam = L ++ a :: (b + 2) :: R) :
    generatorFoam k (Gen.cross i i lam) = crossSameFoam k L a b R := by
  obtain ⟨hL, ha, hb, hR⟩ := toNat_of_cut hi hd
  simp [Gen.cross, generatorFoam, crossFoam, hd, ← hi, List.getD_eq_getElem?_getD]

/-- The foams of the crossings of two neighbouring colours. -/
theorem crossFoam_adjacent_of_cut {j : Fin (m - 1)} {c : ℕ} (hij : (j : ℕ) = i + 1)
    (hi : L.length = i) (hd : labels lam = L ++ a :: (b + 1) :: (c + 1) :: R) :
    generatorFoam k (Gen.cross i j lam) = crossUpFoam k L a b c R ∧
      generatorFoam k (Gen.cross j i lam) = crossDownFoam k L a b c R := by
  have hne : i ≠ j := fun h => by subst h; omega
  simp [Gen.cross, generatorFoam, crossFoam, hd, ← hi, hij, hne, hne.symm,
    List.getD_eq_getElem?_getD, List.drop_append, add_assoc,
    List.drop_eq_nil_of_le (Nat.le_add_right L.length 3)]

/-- The foam of a crossing to a distant larger colour. -/
theorem crossFoam_far_of_cut {j : Fin (m - 1)} {c d : ℕ} {K : List ℕ} (hi : L.length = i)
    (hj : (L ++ a :: (b + 1) :: K).length = j)
    (hd : labels lam = L ++ a :: (b + 1) :: (K ++ c :: (d + 1) :: R)) :
    generatorFoam k (Gen.cross i j lam) = crossFarFoam k L a b c d R K := by
  simp only [List.length_append, List.length_cons] at hj
  have hne : i ≠ j := fun h => by subst h; omega
  obtain ⟨hL, ha, hb, -⟩ := toNat_of_cut hi hd
  obtain ⟨hL', hc, hd', hR'⟩ := toNat_of_cut (L := L ++ a :: (b + 1) :: K) (a := c) (b := d + 1)
    (R := R) (i := j) (lam := lam) (by simp; omega) (by simp [hd])
  simp only [leftUpright, rightUpright] at ha hb hc hd'
  simp only [Gen.cross, generatorFoam, crossFoam, if_neg hne,
    if_neg (show ¬ (j : ℕ) = i + 1 by omega), if_neg (show ¬ (i : ℕ) = j + 1 by omega),
    if_pos (show (i : ℕ) < j by omega), getD_labels _ _ (show (i : ℕ) < m by omega),
    getD_labels _ _ (show (i : ℕ) + 1 < m by omega), getD_labels _ _ (show (j : ℕ) < m by omega),
    getD_labels _ _ (show (j : ℕ) + 1 < m by omega)]
  rw [hL, ha, hb, hc, hd', hL', hR']
  simp [← hi, List.drop_append, List.drop_eq_nil_of_le]

/-- The foam of a crossing to a distant smaller colour. -/
theorem crossFoam_farInv_of_cut {j : Fin (m - 1)} {c d : ℕ} {K : List ℕ} (hi : L.length = i)
    (hj : (L ++ a :: (b + 1) :: K).length = j)
    (hd : labels lam = L ++ a :: (b + 1) :: (K ++ c :: (d + 1) :: R)) :
    generatorFoam k (Gen.cross j i lam) = crossFarInvFoam k L a b c d R K := by
  simp only [List.length_append, List.length_cons] at hj
  have hne : j ≠ i := fun h => by subst h; omega
  obtain ⟨hL, ha, hb, -⟩ := toNat_of_cut hi hd
  obtain ⟨hL', hc, hd', hR'⟩ := toNat_of_cut (L := L ++ a :: (b + 1) :: K) (a := c) (b := d + 1)
    (R := R) (i := j) (lam := lam) (by simp; omega) (by simp [hd])
  simp only [leftUpright, rightUpright] at ha hb hc hd'
  simp only [Gen.cross, generatorFoam, crossFoam, if_neg hne,
    if_neg (show ¬ (i : ℕ) = j + 1 by omega), if_neg (show ¬ (j : ℕ) = i + 1 by omega),
    if_neg (show ¬ (j : ℕ) < i by omega), getD_labels _ _ (show (i : ℕ) < m by omega),
    getD_labels _ _ (show (i : ℕ) + 1 < m by omega), getD_labels _ _ (show (j : ℕ) < m by omega),
    getD_labels _ _ (show (j : ℕ) + 1 < m by omega)]
  rw [hL, ha, hb, hc, hd', hL', hR']
  simp [← hi, List.drop_append, List.drop_eq_nil_of_le]

/-- The foams of the cup and cap between `1` and `F_i E_i`. -/
theorem cupFEImage_of_cut (hi : L.length = i) (hd : labels lam = L ++ a :: (b + 1) :: R) :
    generatorFoam k (Gen.unit i lam) = (-1 : k) ^ b • cupFEFoam k L a b R ∧
      generatorFoam k (Gen.lcounit i lam) =
        (glBubble k m lam i : k) • capFEFoam k L a b R := by
  obtain ⟨hL, ha, hb, hR⟩ := toNat_of_cut hi hd
  simp [Gen.unit, Gen.lcounit, Gen.extra, generatorFoam, hL, ha, hb, hR, pow_succ]

/-- The foams of the cup and cap between `1` and `E_i F_i`. -/
theorem capEFImage_of_cut (hi : L.length = i) (hd : labels lam = L ++ (a + 1) :: b :: R) :
    generatorFoam k (Gen.counit i lam) = (-1 : k) ^ b • capEFFoam k L a b R ∧
      generatorFoam k (Gen.lunit i lam) =
        (glBubble k m lam i : k) • cupEFFoam k L a b R := by
  obtain ⟨hL, ha, hb, hR⟩ := toNat_of_cut hi hd
  simp [Gen.counit, Gen.lunit, Gen.extra, generatorFoam, hL, ha, hb, hR]

end FoamCat
