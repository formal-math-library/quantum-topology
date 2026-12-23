import Canon.Lemmas.FurtherTheory.LinkAugmentation.AddStrand

/-!
# The equations of an augmentation after a stabilisation

A braid word is read on one more strand, and a crossing of the two last strands is put in front of
it. The equations then determine the cords to and from the new strand, and the others satisfy the
old equations.
-/

noncomputable section

namespace FurtherTheory.LinkAugmentation

open KnotContact Equiv Matrix

variable {K : Type*} [Field K] {n : ℕ}

section Border

variable (a : {q : Fin (n + 1) × Fin (n + 1) // q.1 ≠ q.2} → K)

/-- The values of the cords to the new strand. -/
def toNew (i : Fin n) : K := a ⟨(i.castSucc, Fin.last n), (Fin.castSucc_lt_last i).ne⟩

/-- The values of the cords from the new strand. -/
def fromNew (j : Fin n) : K := a ⟨(Fin.last n, j.castSucc), (Fin.castSucc_lt_last j).ne'⟩

theorem cordVal_snoc (x : K) (μ : Fin n → Kˣ) (y : Kˣ) :
    cordVal x (Fin.snoc μ y : Fin (n + 1) → Kˣ) a = border (cordVal x μ (oldCords a))
      (fun i => x * toNew a i) (fun j => -(μ j * fromNew a j)) (x - y) := by
  ext i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp [linkMatrix]
    | cast j =>
      simp [linkMatrix, fromNew, (Fin.castSucc_lt_last j).ne', (Fin.castSucc_lt_last j).not_gt]
  | cast i =>
    induction j using Fin.lastCases with
    | last => simp [linkMatrix, toNew, (Fin.castSucc_lt_last i).ne, Fin.castSucc_lt_last i]
    | cast j => by_cases h : i = j <;> simp [linkMatrix, h, Fin.castSucc_inj, oldCords]

theorem unitDiag_snoc_mul_border (c : Fin n → Kˣ) (χ : Kˣ) (M : Matrix (Fin n) (Fin n) K)
    (u v : Fin n → K) (d : K) :
    unitDiag (Fin.snoc c χ : Fin (n + 1) → Kˣ) * border M u v d =
      border (unitDiag c * M) (fun i => c i * u i) (fun j => χ * v j) (χ * d) := by
  ext i j
  rw [unitDiag_mul_apply]
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [unitDiag_mul_apply]

theorem border_mul_unitDiag_snoc (c : Fin n → Kˣ) (χ : Kˣ) (M : Matrix (Fin n) (Fin n) K)
    (u v : Fin n → K) (d : K) :
    border M u v d * unitDiag (Fin.snoc c χ : Fin (n + 1) → Kˣ) =
      border (M * unitDiag c) (fun i => u i * χ) (fun j => v j * c j) (d * χ) := by
  ext i j
  rw [mul_unitDiag_apply]
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [mul_unitDiag_apply]

end Border

variable {m : ℕ} {w : List (Fin (m + 1 - 1) × Bool)} {c μ : Fin (m + 1) → Kˣ} {Q : Kˣ}
  (a : {q : Fin (m + 1 + 1) × Fin (m + 1 + 1) // q.1 ≠ q.2} → K)

theorem newLetter_eq (m : ℕ) :
    (letterFst (n := m + 1 + 1) (Fin.last m)) = (Fin.last m).castSucc ∧
      (letterSnd (n := m + 1 + 1) (Fin.last m)) = Fin.last (m + 1) :=
  ⟨rfl, rfl⟩

/-- The meridians after a stabilisation. -/
abbrev snocLast (μ : Fin (m + 1) → Kˣ) : Fin (m + 1 + 1) → Kˣ := Fin.snoc μ (μ (Fin.last m))

theorem newLetter_values (e : Bool) :
    leftVal [(Fin.last m, e)] (snocLast μ) a = (if e then
        blockMatrix (Fin.last m).castSucc (Fin.last _) (-fromNew a (Fin.last m)) 1 1 0
      else blockMatrix (Fin.last m).castSucc (Fin.last _) 0 1 1 (-toNew a (Fin.last m))) ∧
    rightVal [(Fin.last m, e)] (snocLast μ) a = (if e then
        blockMatrix (Fin.last m).castSucc (Fin.last _) (-toNew a (Fin.last m)) 1 1 0
      else blockMatrix (Fin.last m).castSucc (Fin.last _) 0 1 1 (-fromNew a (Fin.last m))) := by
  have h := (Fin.castSucc_lt_last (Fin.last m)).ne
  rw [(leftVal_letter _ _ _).1, (leftVal_letter _ _ _).2]
  obtain ⟨h₁, h₂⟩ := newLetter_eq m
  cases e <;> constructor <;>
    simp [homologyLetterLeft, homologyLetterRight, blockMatrix_map, h₁, h₂,
      homologyLift_cord _ _ _ h, homologyLift_cord _ _ _ h.symm, toNew, fromNew, mul_assoc,
      mul_comm]

variable (μ Q) in
/-- The cords to and from the new strand take the values that the equations force. -/
structure IsStabilised (e : Bool) : Prop where
  /-- The cords to the new strand. -/
  toNew_eq (i : Fin (m + 1)) : toNew a i =
    cordVal (Q : K) μ (oldCords a) i (Fin.last m) / if e then (μ (Fin.last m) : K) else Q
  /-- The cords from the new strand. -/
  fromNew_eq (j : Fin (m + 1)) : μ j * fromNew a j =
    -((if e then (μ (Fin.last m) : K) else 1) * cordVal 1 μ (oldCords a) (Fin.last m) j)

/-- The longitude of the new strand. -/
def newLongitude (e : Bool) (M Q : Kˣ) : Kˣ := if e then M else Q / M

theorem cordVal_last (x : K) (μ : Fin (m + 1) → Kˣ)
    (a : {q : Fin (m + 1) × Fin (m + 1) // q.1 ≠ q.2} → K) {i : Fin (m + 1)} (h : i ≠ Fin.last m) :
    cordVal x μ a i (Fin.last m) = x * cordVal 1 μ a i (Fin.last m) ∧
      cordVal x μ a (Fin.last m) i = cordVal 1 μ a (Fin.last m) i := by
  simp [linkMatrix, h, h.symm, Fin.lt_last_iff_ne_last, (Fin.le_last i).not_gt]

theorem cordVal_self (x : K) (μ : Fin n → Kˣ) (a : {q : Fin n × Fin n // q.1 ≠ q.2} → K)
    (i : Fin n) : cordVal x μ a i i = x - μ i := by
  simp [linkMatrix]

variable {a}

theorem IsStabilised.last {e : Bool} (h : IsStabilised μ Q a e) :
    toNew a (Fin.last m) = (Q - μ (Fin.last m)) / (if e then (μ (Fin.last m) : K) else Q) ∧
      fromNew a (Fin.last m) =
        -((if e then (μ (Fin.last m) : K) else 1) * (1 - μ (Fin.last m))) / μ (Fin.last m) := by
  rw [eq_div_iff (Units.ne_zero (μ _)), mul_comm (fromNew a _), h.toNew_eq, h.fromNew_eq,
    cordVal_self, cordVal_self]
  exact ⟨rfl, rfl⟩

theorem IsStabilised.left {e : Bool} (h : IsStabilised μ Q a e) :
    leftVal [(Fin.last m, e)] (snocLast μ) a * cordVal 1 (snocLast μ) a =
      border (cordVal 1 μ (oldCords a))
        (fun i => (if e then (Q : K) / μ (Fin.last m) else 1) *
          cordVal 1 μ (oldCords a) i (Fin.last m))
        (fun j => (newLongitude e (μ (Fin.last m)) Q)⁻¹ * -(μ j * fromNew a j))
        ((newLongitude e (μ (Fin.last m)) Q)⁻¹ * (Q - μ (Fin.last m))) := by
  have hne := (Fin.castSucc_lt_last (Fin.last m)).ne
  obtain ⟨hup, hvp⟩ := h.last
  obtain ⟨hu, hv⟩ := h
  rw [(newLetter_values a e).1, cordVal_snoc]
  ext i j
  cases e <;> simp only [Bool.false_eq_true, ↓reduceIte, blockMatrix_mul_apply hne] <;>
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last =>
        simp [hne.symm, newLongitude, hup]
        field_simp <;> ring
      | cast j => simp [hne.symm, newLongitude, hv, hup] <;> field_simp <;> ring
    | cast i =>
      by_cases hi : i = Fin.last m
      · subst hi
        induction j using Fin.lastCases with
        | last => simp [newLongitude, hup, hvp, cordVal_self] <;> field_simp <;> ring
        | cast j => simp [newLongitude, hv, hvp] <;> field_simp <;> ring
      · induction j using Fin.lastCases with
        | last =>
          simp [newLongitude, hi, Fin.castSucc_inj, (Fin.castSucc_lt_last _).ne, hu,
            cordVal_last (Q : K) μ (oldCords a) hi] <;> field_simp
        | cast j => simp [hi, Fin.castSucc_inj, (Fin.castSucc_lt_last _).ne]

theorem IsStabilised.right {e : Bool} (h : IsStabilised μ Q a e) :
    cordVal (Q : K) (snocLast μ) a * rightVal [(Fin.last m, e)] (snocLast μ) a =
      border (cordVal (Q : K) μ (oldCords a))
        (fun i => newLongitude e (μ (Fin.last m)) Q * toNew a i)
        (fun j => (if e then (μ (Fin.last m) : K) else 1) *
          cordVal (Q : K) μ (oldCords a) (Fin.last m) j)
        (newLongitude e (μ (Fin.last m)) Q * (1 - μ (Fin.last m))) := by
  have hne := (Fin.castSucc_lt_last (Fin.last m)).ne
  obtain ⟨hup, hvp⟩ := h.last
  obtain ⟨hu, hv⟩ := h
  rw [(newLetter_values a e).2, cordVal_snoc]
  ext i j
  cases e <;> simp only [Bool.false_eq_true, ↓reduceIte, mul_blockMatrix_apply hne] <;>
    induction j using Fin.lastCases with
    | last =>
      induction i using Fin.lastCases with
      | last => simp [hne.symm, newLongitude, hv, hvp, cordVal_self] <;> field_simp <;> ring
      | cast i =>
        simp [hne.symm, newLongitude, hu, hvp]
        field_simp <;> ring
    | cast j =>
      by_cases hj : j = Fin.last m
      · subst hj
        induction i using Fin.lastCases with
        | last => simp [hup, hv, cordVal_self] <;> field_simp <;> ring
        | cast i =>
          simp [hu, cordVal_self]
          field_simp <;> ring
      · induction i using Fin.lastCases with
        | last =>
          simp [hj, Fin.castSucc_inj, (Fin.castSucc_lt_last _).ne, hv,
            cordVal_last (Q : K) μ (oldCords a) hj]
        | cast i => simp [hj, Fin.castSucc_inj, (Fin.castSucc_lt_last _).ne]

theorem snocLast_comp (μ : Fin (m + 1) → Kˣ) (e : Bool) :
    snocLast μ ∘ wordPerm [(Fin.last m, e)] = snocLast μ := by
  rw [wordPerm, toPerm_cons, ← FreeGroup.one_eq_mk, map_one, map_one, mul_one, (newLetter_eq m).1,
    (newLetter_eq m).2]
  funext i
  rw [Function.comp_apply, swap_apply_def]
  split_ifs with h₁ h₂ <;> simp [*]

theorem IsStabilised.oldCords_moved {e : Bool} (h : IsStabilised μ Q a e) :
    oldCords (moved [(Fin.last m, e)] (snocLast μ) a) = oldCords a := by
  have hne := (Fin.castSucc_lt_last (Fin.last m)).ne
  have h₁ := cordVal_moved (snocLast μ) a [(Fin.last m, e)] 1
  rw [snocLast_comp, Units.val_one, h.left, cordVal_snoc, (newLetter_values a e).2] at h₁
  refine cordVal_injective μ (Matrix.ext fun i j => ?_)
  have h₂ := congrFun (congrFun h₁ i.castSucc) j.castSucc
  rw [border_castSucc_castSucc] at h₂
  rw [h₂]
  cases e <;> simp only [Bool.false_eq_true, ↓reduceIte, mul_blockMatrix_apply hne] <;>
    by_cases hj : j = Fin.last m <;>
      simp [hj, h.last, Fin.castSucc_inj, (Fin.castSucc_lt_last _).ne]
  field_simp
  ring

theorem solves_cons_iff (e : Bool) (χ : Kˣ) :
    Solves ((Fin.last m, e) :: w.map inclLetter) (Fin.snoc c χ : Fin (m + 1 + 1) → Kˣ)
        (snocLast μ) Q a ↔
      cordVal (Q : K) (snocLast μ) a = unitDiag (Fin.snoc c χ : Fin (m + 1 + 1) → Kˣ) *
          (addStrand (leftVal w μ (oldCords (moved [(Fin.last m, e)] (snocLast μ) a))) *
            (leftVal [(Fin.last m, e)] (snocLast μ) a * cordVal 1 (snocLast μ) a)) ∧
        cordVal 1 (snocLast μ) a =
          cordVal (Q : K) (snocLast μ) a * rightVal [(Fin.last m, e)] (snocLast μ) a *
            addStrand (rightVal w μ (oldCords (moved [(Fin.last m, e)] (snocLast μ) a))) *
              unitDiag (Fin.snoc c χ : Fin (m + 1 + 1) → Kˣ)⁻¹ := by
  have hμ : snocLast μ ∘ Fin.castSucc = μ := funext fun i => by simp
  rw [Solves, ← List.singleton_append, leftVal_append, rightVal_append, snocLast_comp,
    (inclWord_values _ _ w).1, (inclWord_values _ _ w).2, hμ]
  simp only [mul_assoc]

theorem addStrand_mul_last (L : Matrix (Fin n) (Fin n) K)
    (X : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (j : Fin (n + 1)) :
    (addStrand L * X : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (Fin.last n) j = X (Fin.last n) j := by
  simp [Matrix.mul_apply, Fin.sum_univ_castSucc]

theorem mul_addStrand_last (L : Matrix (Fin n) (Fin n) K)
    (X : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (i : Fin (n + 1)) :
    (X * addStrand L : Matrix (Fin (n + 1)) (Fin (n + 1)) K) i (Fin.last n) = X i (Fin.last n) := by
  simp [Matrix.mul_apply, Fin.sum_univ_castSucc]

theorem snoc_inv (c : Fin n → Kˣ) (χ : Kˣ) :
    (Fin.snoc c χ : Fin (n + 1) → Kˣ)⁻¹ = Fin.snoc c⁻¹ χ⁻¹ := by
  funext i
  induction i using Fin.lastCases <;> simp

theorem IsStabilised.solves_iff {e : Bool} (h : IsStabilised μ Q a e) :
    Solves ((Fin.last m, e) :: w.map inclLetter)
        (Fin.snoc c (newLongitude e (μ (Fin.last m)) Q) : Fin (m + 1 + 1) → Kˣ) (snocLast μ) Q a ↔
      Solves w c μ Q (oldCords a) := by
  rw [solves_cons_iff, h.oldCords_moved, h.left, h.right, cordVal_snoc, cordVal_snoc,
    addStrand_mul_border, unitDiag_snoc_mul_border, border_mul_addStrand, snoc_inv,
    border_mul_unitDiag_snoc, Solves, mul_assoc (unitDiag c)]
  refine and_congr ⟨fun h₁ => ?_, fun h₁ => ?_⟩ ⟨fun h₁ => ?_, fun h₁ => ?_⟩
  · ext i j
    simpa using congrFun (congrFun h₁ i.castSucc) j.castSucc
  · have h₂ : ∀ i, (Q : K) * toNew a i = c i * (leftVal w μ (oldCords a) *ᵥ fun i =>
        (if e then (Q : K) / μ (Fin.last m) else 1) *
          cordVal 1 μ (oldCords a) i (Fin.last m)) i := fun i => by
      have h₃ := congrFun (congrFun h₁ i) (Fin.last m)
      rw [unitDiag_mul_apply, Matrix.mul_apply] at h₃
      rw [h.toNew_eq, h₃]
      simp only [Matrix.mulVec, dotProduct, mul_left_comm _ (ite _ _ _), ← Finset.mul_sum]
      cases e <;> simp <;> field_simp
    simp only [← h₁, ← h₂, Units.mul_inv_cancel_left]
  · ext i j
    simpa using congrFun (congrFun h₁ i.castSucc) j.castSucc
  · have h₂ : ∀ j, -(μ j * fromNew a j) = ((fun j => (if e then (μ (Fin.last m) : K) else 1) *
        cordVal (Q : K) μ (oldCords a) (Fin.last m) j) ᵥ* rightVal w μ (oldCords a)) j *
          (c⁻¹) j := fun j => by
      have h₃ := congrFun (congrFun h₁ (Fin.last m)) j
      rw [mul_unitDiag_apply, Matrix.mul_apply] at h₃
      rw [h.fromNew_eq, h₃]
      simp only [Matrix.vecMul, dotProduct, mul_assoc, ← Finset.mul_sum, neg_neg]
    simp only [← h₁, ← h₂, one_mul, mul_comm (newLongitude e (μ (Fin.last m)) Q : K),
      Units.mul_inv_cancel_right]

theorem Solves.isStabilised {e : Bool}
    (h : Solves ((Fin.last m, e) :: w.map inclLetter)
      (Fin.snoc c (newLongitude e (μ (Fin.last m)) Q) : Fin (m + 1 + 1) → Kˣ) (snocLast μ) Q a) :
    IsStabilised μ Q a e := by
  have hne := (Fin.castSucc_lt_last (Fin.last m)).ne
  have hM := (μ (Fin.last m)).ne_zero
  have hQ := Q.ne_zero
  rw [solves_cons_iff] at h
  obtain ⟨h₁, h₂⟩ := h
  have h₃ := fun j => congrFun (congrFun h₁ (Fin.last _)) j
  have h₄ := fun i => congrFun (congrFun h₂ i) (Fin.last _)
  simp only [unitDiag_mul_apply, addStrand_mul_last, Fin.snoc_last] at h₃
  simp only [mul_unitDiag_apply, mul_addStrand_last, snoc_inv, Fin.snoc_last] at h₄
  simp only [cordVal_snoc, (newLetter_values a e).1] at h₃
  simp only [cordVal_snoc, (newLetter_values a e).2] at h₄
  have h₅ := fun j => h₃ (Fin.castSucc j)
  have h₆ := h₃ (Fin.last _)
  have h₇ := fun i => h₄ (Fin.castSucc i)
  cases e <;> simp [blockMatrix_mul_apply hne, mul_blockMatrix_apply hne, hne.symm, newLongitude]
    at h₅ h₆ h₇
  · have hup : toNew a (Fin.last m) = (Q - μ (Fin.last m)) / Q := by
      rw [eq_div_iff hQ]
      refine mul_left_cancel₀ hM ?_
      field_simp at h₆
      linear_combination -h₆
    have hv : ∀ j, μ j * fromNew a j = -cordVal 1 μ (oldCords a) (Fin.last m) j := fun j => by
      have h₈ := h₅ j
      rw [hup] at h₈
      field_simp at h₈
      refine mul_left_cancel₀ hQ ?_
      linear_combination -h₈
    refine ⟨fun i => ?_, fun j => by simp [hv]⟩
    have h₈ := h₇ i
    have h₉ := hv (Fin.last m)
    rw [cordVal_self] at h₉
    field_simp at h₈
    rw [if_neg Bool.false_ne_true, eq_div_iff hQ]
    refine mul_left_cancel₀ hM ?_
    linear_combination h₈ - Q * toNew a i * h₉
  · refine ⟨fun i => ?_, fun j => ?_⟩
    · simp [h₇ i, div_eq_mul_inv]
    · simp [← h₅ j]

/-- A stabilisation does not change whether there is a solution, the new strand having the longitude
`newLongitude`. -/
theorem exists_solves_stabilised_iff (e : Bool) :
    (∃ a, Solves ((Fin.last m, e) :: w.map inclLetter)
      (Fin.snoc c (newLongitude e (μ (Fin.last m)) Q) : Fin (m + 1 + 1) → Kˣ) (snocLast μ) Q a) ↔
      ∃ a, Solves w c μ Q a := by
  refine ⟨fun ⟨a, h⟩ => ⟨oldCords a, h.isStabilised.solves_iff.1 h⟩, fun ⟨b, h⟩ => ?_⟩
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
    .of fun i j => if h : i = j then 0 else b ⟨(i, j), h⟩
  let u i : K := cordVal (Q : K) μ b i (Fin.last m) / if e then (μ (Fin.last m) : K) else Q
  let v j : K := -((if e then (μ (Fin.last m) : K) else 1) * cordVal 1 μ b (Fin.last m) j) / μ j
  let a : {q : Fin (m + 1 + 1) × Fin (m + 1 + 1) // q.1 ≠ q.2} → K :=
    fun q => border M u v 0 q.1.1 q.1.2
  have ha : oldCords a = b := by
    funext ⟨⟨i, j⟩, hij⟩
    exact (border_castSucc_castSucc M u v 0 i j).trans (dif_neg hij)
  have hs : IsStabilised μ Q a e := by
    refine ⟨fun i => ?_, fun j => ?_⟩
    · rw [ha]
      exact border_castSucc_last M u v 0 i
    · rw [ha, fromNew, show a _ = v j from border_last_castSucc M u v 0 j]
      simp only [v]
      field_simp
  exact ⟨a, hs.solves_iff.2 (by rwa [ha])⟩

end FurtherTheory.LinkAugmentation
