/-
A crossing of two rungs `E_{i+1} E_{i+1}` passes a rung of the colour `i`.
-/
import Canon.Lemmas.FoamCategories.FoamKLR.Braid.BraidDown
import Canon.Lemmas.FoamCategories.FoamKLR.Mixed.AdjacentColours
import Canon.Lemmas.FoamCategories.FoamKLR.Mixed.PairPastRung
import Canon.Lemmas.FoamCategories.FoamKLR.SameColour.NilHecke

/-!
# The braid relations on `E_{i+1} E_{i+1} E_i` and `E_i E_{i+1} E_{i+1}`

* `FoamCat.braid_jji`: from `E_{i+1} E_{i+1} E_i` to `E_i E_{i+1} E_{i+1}`.
* `FoamCat.braid_ijj`: from `E_i E_{i+1} E_{i+1}` to `E_{i+1} E_{i+1} E_i`.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ} {L : List ℕ} {A f c : ℕ} {R : List ℕ}

/-- The crossing of two rungs `E_{i+1} E_{i+1}` passes the two crossings with a rung `E_i`, in
both directions. -/
theorem braid_jji_and_back (hA : A + 1 ≤ n) (hf : f + 3 ≤ n) (hc : c + 2 ≤ n) :
    let o : Option (List ℕ) := some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R))
    let X := eRung (L ++ [A + 1]) (f + 1) c 1 ++ downWeb L A f (1 + c)
    let Z := upWeb L A (f + 1) c ++ eRung (L ++ [A]) (f + 1) (1 + c) 1
    let p := whisk k (eRung (L ++ [A + 1]) (f + 1) c 1) [] (crossDownFoam k L A f (1 + c) R)
    let p' := whisk k (eRung (L ++ [A + 1]) (f + 1) c 1) [] (crossUpFoam k L A f (1 + c) R)
    let q := whisk k [] (eRung (L ++ [A]) (f + 1) (1 + c) 1) (crossDownFoam k L A (f + 1) c R)
    let q' := whisk k [] (eRung (L ++ [A]) (f + 1) (1 + c) 1) (crossUpFoam k L A (f + 1) c R)
    let d := whisk k [] (eRung L A f 1) (eeCrossing k (L ++ [A + 1]) f c R)
    let e := whisk k (eRung L A (f + 2) 1) [] (eeCrossing k (L ++ [A]) (f + 1) c R)
    FoamEq k n o X Z (d * (p * q)) (p * q * e) ∧
      FoamEq k n o Z X (e * (q' * p')) (q' * p' * d) := by
  intro o X Z p p' q q' d e
  let Y := braidWebDown L A (f + 1) c
  have ho' : o = some (eraseZeros (L ++ [A, f + 1, (1 + c) + 1] ++ R)) := by
    simp [o, show 1 + c + 1 = c + 2 by omega]
  have hbase : wordAct (webAct n) (eRung (L ++ [A]) (f + 1) (1 + c) 1) o =
      some (eraseZeros (L ++ [A, f + 2, c + 1] ++ R)) := by
    simpa [o] using wordAct_downBase (n := n) (L := L) (A := A) (c := c) (R := R) (e := f + 1)
      (by omega)
  have hrow : wordAct (webAct n) (eRung L A f 1) o =
      some (eraseZeros (L ++ [A + 1] ++ [f, c + 2] ++ R)) := wordAct_secondDownRung hA
  have hY : eRung (L ++ [A + 1]) (f + 1) c 1 ++ upWeb L A f (1 + c) = Y := by
    simp [Y, braidWebDown, upWeb, downWeb]
  have hXe : eeWeb (L ++ [A + 1]) f c ++ eRung L A f 1 = X := by
    simp [X, downWeb, eeWeb]
  have hZe : eRung L A (f + 2) 1 ++ eeWeb (L ++ [A]) (f + 1) c = Z := by
    simp [Z, upWeb, eeWeb, Nat.add_assoc]
  -- foams between the three webs
  have hp : p ∈ foamCells k n o X Y := whisk_mem _ _
    (crossDownFoam_mem L A f (1 + c) R hA (by omega)) (by rw [ho']; rfl) (by simp [X])
    (by simp [← hY])
  have hp' : p' ∈ foamCells k n o Y X := whisk_mem _ _
    (crossUpFoam_mem L A f (1 + c) R hA (by omega)) (by rw [ho']; rfl) (by simp [← hY])
    (by simp [X])
  have hq : q ∈ foamCells k n o Y Z := whisk_mem _ _
    (crossDownFoam_mem L A (f + 1) c R hA (by omega)) hbase (by simp [Y, braidWebDown])
    (by simp [Z])
  have hq' : q' ∈ foamCells k n o Z Y := whisk_mem _ _
    (crossUpFoam_mem L A (f + 1) c R hA (by omega)) hbase (by simp [Z])
    (by simp [Y, braidWebDown])
  have hd : d ∈ foamCells k n o X X := whisk_mem _ _
    (eeCrossing_mem (L := L ++ [A + 1]) (A := f) (f := c) (R := R) (by omega))
    (hrow.trans (by simp)) (by simp [← hXe]) (by simp [← hXe])
  have he : e ∈ foamCells k n o Z Z := whisk_mem _ _
    (eeCrossing_mem (L := L ++ [A]) (A := f + 1) (f := c) (R := R) (by omega))
    (by simp [o]) (by simp [← hZe]) (by simp [← hZe])
  -- the dots
  let x₁ := whisk k [] (eRung L A f 1) (eeLastDot k (L ++ [A + 1]) f c R)
  let x₂ := whisk k [] (eRung L A f 1) (eeFirstDot k (L ++ [A + 1]) f c R)
  let x₃ := whisk k (eeWeb (L ++ [A + 1]) f c) [] (dotFoam k L A f ((c + 2) :: R))
  let z₁ := whisk k [] (eeWeb (L ++ [A]) (f + 1) c) (dotFoam k L A (f + 2) (c :: R))
  let z₂ := whisk k (eRung L A (f + 2) 1) [] (eeLastDot k (L ++ [A]) (f + 1) c R)
  let z₃ := whisk k (eRung L A (f + 2) 1) [] (eeFirstDot k (L ++ [A]) (f + 1) c R)
  have x₂_eq : whisk k (eRung (L ++ [A + 1]) (f + 1) c 1) []
      (downDotJ k L A f (1 + c) R) = x₂ := by
    simp [x₂, eeFirstDot, placed, ← dotFoam_downWeb.2, dotFoam, whisk_whisk]
  have x₃_eq : whisk k (eRung (L ++ [A + 1]) (f + 1) c 1) []
      (downDotI k L A f (1 + c) R) = x₃ := by
    simp [x₃, ← dotFoam_downWeb.1, eeWeb, whisk_whisk, show 1 + c + 1 = c + 2 by omega]
  have z₁_eq : whisk k [] (eRung (L ++ [A]) (f + 1) (1 + c) 1)
      (upDotI k L A (f + 1) c R) = z₁ := by
    simp [z₁, ← dotFoam_upWeb.1, eeWeb, whisk_whisk, Nat.add_assoc]
  have z₂_eq : whisk k [] (eRung (L ++ [A]) (f + 1) (1 + c) 1)
      (upDotJ k L A (f + 1) c R) = z₂ := by
    simp [z₂, eeLastDot, placed, ← dotFoam_upWeb.2, dotFoam, eRung, whisk_whisk, Nat.add_assoc]
  -- double crossings
  have hpp : FoamEq k n o X X (p * p') (x₂ - x₃) := by
    have h := (crossDownFoam_mul_crossUpFoam (k := k) (L := L) (c := 1 + c) (R := R) (a := A)
      (b := f) hA (show f + 2 ≤ n by omega)).whisk (eRung (L ++ [A + 1]) (f + 1) c 1) []
      (o := o) (by rw [ho']; rfl) (X := X) (Y := X) (by simp [X]) (by simp [X])
    simpa [map_mul, map_sub, x₂_eq, x₃_eq] using h
  have hqq : FoamEq k n o Z Z (q' * q) (z₂ - z₁) := by
    have h := (crossUpFoam_mul_crossDownFoam (k := k) (L := L) (c := c) (R := R) (a := A)
      (b := f + 1) hA (by omega)).whisk [] (eRung (L ++ [A]) (f + 1) (1 + c) 1)
      (o := o) hbase (X := Z) (Y := Z) (by simp [Z]) (by simp [Z])
    simpa [map_mul, map_sub, z₁_eq, z₂_eq] using h
  have hp'p : FoamEq k n o Y Y (p' * p)
      (whisk k (downWeb L A (f + 1) c) [] (dotFoam k (L ++ [A]) (f + 1) (1 + c) R) -
        whisk k [] (eRung (L ++ [A]) (f + 1) (1 + c) 1) (downDotI k L A (f + 1) c R)) := by
    have h := (crossUpFoam_mul_crossDownFoam (k := k) (L := L) (c := 1 + c) (R := R) (a := A)
      (b := f) hA (show f + 2 ≤ n by omega)).whisk (eRung (L ++ [A + 1]) (f + 1) c 1) []
      (o := o) (by rw [ho']; rfl) (X := Y) (Y := Y) (by simp [← hY]) (by simp [← hY])
    simpa [p, p', map_mul, map_sub, ← dotFoam_upWeb.1, ← dotFoam_upWeb.2, ← dotFoam_downWeb.1,
      downWeb, whisk_whisk, add_comm 1 c] using h
  -- the dot of the lowest rung passes the upper crossing
  have hrung : dotFoam k (L ++ [A]) (f + 1) (1 + c) R ∈ foamCells k n o
      (eRung (L ++ [A]) (f + 1) (1 + c) 1) (eRung (L ++ [A]) (f + 1) (1 + c) 1) := by
    have h : dotFoam k (L ++ [A]) (f + 1) (1 + c) R ∈
        foamCells k n (some (eraseZeros (L ++ [A] ++ [f + 1, 1 + c + 1] ++ R)))
          (eRung (L ++ [A]) (f + 1) (1 + c) 1) (eRung (L ++ [A]) (f + 1) (1 + c) 1) :=
      dotFoam_mem _ _ _ _
    simpa [o, show 1 + c + 1 = c + 2 by omega] using h
  have hYd : downWeb L A (f + 1) c ++ eRung (L ++ [A]) (f + 1) (1 + c) 1 = Y := rfl
  have z₃_eq : whisk k (upWeb L A (f + 1) c) []
      (dotFoam k (L ++ [A]) (f + 1) (1 + c) R) = z₃ := by
    simp [z₃, eeFirstDot, placed, dotFoam, upWeb, whisk_whisk, Nat.add_assoc]
  have hqd : FoamEq k n o Y Z (q * z₃)
      (whisk k (downWeb L A (f + 1) c) [] (dotFoam k (L ++ [A]) (f + 1) (1 + c) R) * q) := by
    have h := FoamEq.exchange hrung hbase
      (crossDownFoam_mem (k := k) (n := n) L A (f + 1) c R hA (by omega))
    rw [hYd, z₃_eq] at h
    exact h
  have hqd' : FoamEq k n o Z Y
      (q' * whisk k (downWeb L A (f + 1) c) [] (dotFoam k (L ++ [A]) (f + 1) (1 + c) R))
      (z₃ * q') := by
    have h := FoamEq.exchange hrung hbase
      (crossUpFoam_mem (k := k) (n := n) L A (f + 1) c R hA (by omega))
    rw [hYd, z₃_eq] at h
    exact h
  have hqs : FoamEq k n o Y Z
      (whisk k [] (eRung (L ++ [A]) (f + 1) (1 + c) 1) (downDotI k L A (f + 1) c R) * q)
      (q * z₁) := by
    have h := (downDot_mul_crossDownFoam (k := k) (L := L) (c := c) (R := R) (a := A) (b := f + 1)
      hA (by omega)).1.whisk [] (eRung (L ++ [A]) (f + 1) (1 + c) 1) (o := o) hbase
      (X := Y) (Y := Z) (by simp [← hYd]) (by simp [Z])
    simpa [map_mul, z₁_eq] using h
  have hqs' : FoamEq k n o Z Y
      (q' * whisk k [] (eRung (L ++ [A]) (f + 1) (1 + c) 1) (downDotI k L A (f + 1) c R))
      (z₁ * q') := by
    have h := (upDot_mul_crossUpFoam (k := k) (L := L) (c := c) (R := R) (a := A) (b := f + 1)
      hA (by omega)).1.whisk [] (eRung (L ++ [A]) (f + 1) (1 + c) 1) (o := o) hbase
      (X := Z) (Y := Y) (by simp [Z]) (by simp [← hYd])
    simpa [map_mul, z₁_eq] using h.symm
  have hppq : FoamEq k n o Y Z (p' * p * q) (q * (z₃ - z₁)) := by
    refine (hp'p.mul_right hq).trans ?_
    simpa [sub_mul, mul_sub] using hqd.symm.sub hqs
  have hqpp : FoamEq k n o Z Y (q' * (p' * p)) ((z₃ - z₁) * q') := by
    refine (FoamEq.mul_left hq' hp'p).trans ?_
    simpa [sub_mul, mul_sub] using hqd'.sub hqs'
  -- nilHecke
  have mX₃ : dotFoam k L A f ((c + 2) :: R) ∈ foamCells k n o (eRung L A f 1) (eRung L A f 1) := by
    simpa [o] using dotFoam_mem (k := k) (n := n) L A f ((c + 2) :: R)
  have hcX : FoamEq k n o X X (d * x₃) (x₃ * d) := by
    have h := FoamEq.exchange mX₃ hrow
      (eeCrossing_mem (k := k) (n := n) (L := L ++ [A + 1]) (A := f) (f := c) (R := R)
        (by omega))
    rw [hXe] at h
    exact h
  have hwz : wordAct (webAct n) (eeWeb (L ++ [A]) (f + 1) c) o =
      some (eraseZeros (L ++ [A, f + 2 + 1] ++ c :: R)) := by
    have h := eRung_act (n := n) (L ++ [A]) (f + 2) c R (by omega)
    rw [eeWeb, wordAct_append, hbase]
    simpa using h
  have hcZ : FoamEq k n o Z Z (z₁ * e) (e * z₁) := by
    have h := FoamEq.exchange
      (eeCrossing_mem (k := k) (n := n) (L := L ++ [A]) (A := f + 1) (f := c) (R := R) (by omega))
      (o := some (eraseZeros ((L ++ [A]) ++ [f + 1, c + 2] ++ R))) (by simpa [o] using hwz)
      (dotFoam_mem (k := k) (n := n) L A (f + 2) (c :: R))
    rw [hZe] at h
    simpa [o] using h
  have wX : ∀ {m m'}, FoamEq k n (some (eraseZeros (L ++ [A + 1] ++ [f, c + 2] ++ R)))
      (eeWeb (L ++ [A + 1]) f c) (eeWeb (L ++ [A + 1]) f c) m m' →
      FoamEq k n o X X (whisk k [] (eRung L A f 1) m) (whisk k [] (eRung L A f 1) m') :=
    fun h => h.whisk _ _ hrow (by simp [← hXe]) (by simp [← hXe])
  have wZ : ∀ {m m'}, FoamEq k n (some (eraseZeros (L ++ [A] ++ [f + 1, c + 2] ++ R)))
      (eeWeb (L ++ [A]) (f + 1) c) (eeWeb (L ++ [A]) (f + 1) c) m m' →
      FoamEq k n o Z Z (whisk k (eRung L A (f + 2) 1) [] m)
        (whisk k (eRung L A (f + 2) 1) [] m') :=
    fun h => h.whisk _ _ (by simp [o]) (by simp [← hZe]) (by simp [← hZe])
  have nX₁ : FoamEq k n o X X (x₁ * d - d * x₂) 1 := by
    simpa [x₁, x₂, d, map_sub, map_mul] using
      wX (eeCrossing_dot (k := k) (L := L ++ [A + 1]) (A := f) (f := c) (R := R) (by omega) hc)
  have nX₂ : FoamEq k n o X X (d * x₁ - x₂ * d) 1 := by
    simpa [x₁, x₂, d, map_sub, map_mul] using
      wX (eeCrossing_dot' (k := k) (L := L ++ [A + 1]) (A := f) (f := c) (R := R) (by omega) hc)
  have nZ₁ : FoamEq k n o Z Z (z₂ * e - e * z₃) 1 := by
    simpa [z₂, z₃, e, map_sub, map_mul] using
      wZ (eeCrossing_dot (k := k) (L := L ++ [A]) (A := f + 1) (f := c) (R := R) (by omega) hc)
  have nZ₂ : FoamEq k n o Z Z (e * z₂ - z₃ * e) 1 := by
    simpa [z₂, z₃, e, map_sub, map_mul] using
      wZ (eeCrossing_dot' (k := k) (L := L ++ [A]) (A := f + 1) (f := c) (R := R) (by omega) hc)
  have hdd : FoamEq k n o X X (-d * -d) 0 := by
    simpa [d, map_mul] using
      wX (eeCrossing_mul_self (k := k) (L := L ++ [A + 1]) (A := f) (f := c) (R := R) (by omega)
        hc)
  have hee : FoamEq k n o Z Z (-e * -e) 0 := by
    simpa [e, map_mul] using
      wZ (eeCrossing_mul_self (k := k) (L := L ++ [A]) (A := f + 1) (f := c) (R := R) (by omega)
        hc)
  have hx₁ : x₁ ∈ foamCells k n o X X := whisk_mem _ _ (eeLastDot_mem (by omega))
    (hrow.trans (by simp)) (by simp [← hXe]) (by simp [← hXe])
  have hx₃ : x₃ ∈ foamCells k n o X X :=
    whisk_mem _ _ mX₃ rfl (by simp [← hXe]) (by simp [← hXe])
  have hbraid : FoamEq k n o Y Y (p' * -d * p - q * -e * q') 1 := by
    refine (FoamEq.of_eq ?_).trans (braidDown (k := k) (L := L) (c := c) (R := R) hA hf hc)
    simp [braidFirstDown, braidSecondDown, p, p', q, q', d, e, show f + 1 + 1 = f + 2 by omega]
    abel
  constructor
  · have key := FoamEq.comm_of_braid hp hq (neg_mem hd) (neg_mem he) (sub_mem hx₁ hx₃) hpp hppq
      hqq hbraid ?_ ?_ hdd hee
    · simpa [neg_mul, mul_neg] using key.smul (-1 : k)
    · refine (FoamEq.of_eq ?_).trans ((nX₁.add (hcX.sub (FoamEq.refl (x₃ * d)))).trans
        (FoamEq.of_eq (by rw [sub_self, add_zero])))
      noncomm_ring
    · refine (FoamEq.of_eq ?_).trans ((nZ₂.add (hcZ.sub (FoamEq.refl (e * z₁)))).trans
        (FoamEq.of_eq (by rw [sub_self, add_zero])))
      noncomm_ring
  · have key := FoamEq.comm_of_braid_back hp' hq' (neg_mem hd) (neg_mem he) (sub_mem hx₁ hx₃) hpp
      hqpp hqq hbraid ?_ ?_ hdd hee
    · simpa [neg_mul, mul_neg] using key.smul (-1 : k)
    · refine (FoamEq.of_eq ?_).trans ((nX₂.add (hcX.symm.sub (FoamEq.refl (d * x₃)))).trans
        (FoamEq.of_eq (by rw [sub_self, add_zero])))
      noncomm_ring
    · refine (FoamEq.of_eq ?_).trans ((nZ₁.add (hcZ.symm.sub (FoamEq.refl (z₁ * e)))).trans
        (FoamEq.of_eq (by rw [sub_self, add_zero])))
      noncomm_ring

/-- The braid relation from `E_{i+1} E_{i+1} E_i` to `E_i E_{i+1} E_{i+1}`. -/
theorem braid_jji (hA : A + 1 ≤ n) (hf : f + 3 ≤ n) (hc : c + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R)))
      (eRung (L ++ [A + 1]) (f + 1) c 1 ++ downWeb L A f (1 + c))
      (upWeb L A (f + 1) c ++ eRung (L ++ [A]) (f + 1) (1 + c) 1)
      (whisk k [] (eRung L A f 1) (eeCrossing k (L ++ [A + 1]) f c R) *
        whisk k (eRung (L ++ [A + 1]) (f + 1) c 1) [] (crossDownFoam k L A f (1 + c) R) *
        whisk k [] (eRung (L ++ [A]) (f + 1) (1 + c) 1) (crossDownFoam k L A (f + 1) c R))
      (whisk k (eRung (L ++ [A + 1]) (f + 1) c 1) [] (crossDownFoam k L A f (1 + c) R) *
        whisk k [] (eRung (L ++ [A]) (f + 1) (1 + c) 1) (crossDownFoam k L A (f + 1) c R) *
        whisk k (eRung L A (f + 2) 1) [] (eeCrossing k (L ++ [A]) (f + 1) c R)) := by
  simpa [mul_assoc] using (braid_jji_and_back (k := k) (L := L) (R := R) hA hf hc).1

/-- The braid relation from `E_i E_{i+1} E_{i+1}` to `E_{i+1} E_{i+1} E_i`. -/
theorem braid_ijj (hA : A + 1 ≤ n) (hf : f + 3 ≤ n) (hc : c + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R)))
      (upWeb L A (f + 1) c ++ eRung (L ++ [A]) (f + 1) (1 + c) 1)
      (eRung (L ++ [A + 1]) (f + 1) c 1 ++ downWeb L A f (1 + c))
      (whisk k (eRung L A (f + 2) 1) [] (eeCrossing k (L ++ [A]) (f + 1) c R) *
        whisk k [] (eRung (L ++ [A]) (f + 1) (1 + c) 1) (crossUpFoam k L A (f + 1) c R) *
        whisk k (eRung (L ++ [A + 1]) (f + 1) c 1) [] (crossUpFoam k L A f (1 + c) R))
      (whisk k [] (eRung (L ++ [A]) (f + 1) (1 + c) 1) (crossUpFoam k L A (f + 1) c R) *
        whisk k (eRung (L ++ [A + 1]) (f + 1) c 1) [] (crossUpFoam k L A f (1 + c) R) *
        whisk k [] (eRung L A f 1) (eeCrossing k (L ++ [A + 1]) f c R)) := by
  simpa [mul_assoc] using (braid_jji_and_back (k := k) (L := L) (R := R) hA hf hc).2

end FoamCat
