/-
A crossing of two rungs `E_i E_i` passes a rung of the colour `i + 1`.
-/
import Canon.Lemmas.FoamCategories.FoamKLR.Braid.BraidUp
import Canon.Lemmas.FoamCategories.FoamKLR.Mixed.AdjacentColours
import Canon.Lemmas.FoamCategories.FoamKLR.Mixed.PairPastRung
import Canon.Lemmas.FoamCategories.FoamKLR.SameColour.NilHecke

/-!
# The braid relations on `E_i E_i E_{i+1}` and `E_{i+1} E_i E_i`

* `FoamCat.braid_iij`: from `E_i E_i E_{i+1}` to `E_{i+1} E_i E_i`.
* `FoamCat.braid_jii`: from `E_{i+1} E_i E_i` to `E_i E_i E_{i+1}`.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ} {L : List ℕ} {A f c : ℕ} {R : List ℕ}

/-- The crossing of two rungs `E_i E_i` passes the two crossings with a rung `E_{i+1}`, in both
directions. -/
theorem braid_iij_and_back (hA : A + 2 ≤ n) (hf : f + 3 ≤ n) :
    let o : Option (List ℕ) := some (eraseZeros (L ++ [A, f + 2, c + 1] ++ R))
    let X := eRung L (A + 1) (f + 1) 1 ++ upWeb L A (f + 1) c
    let Z := downWeb L (A + 1) f c ++ eRung L A (1 + f) 1
    let p := whisk k (eRung L (A + 1) (f + 1) 1) [] (crossUpFoam k L A (f + 1) c R)
    let p' := whisk k (eRung L (A + 1) (f + 1) 1) [] (crossDownFoam k L A (f + 1) c R)
    let q := whisk k [] (eRung L A (1 + f) 1) (crossUpFoam k L (A + 1) f c R)
    let q' := whisk k [] (eRung L A (1 + f) 1) (crossDownFoam k L (A + 1) f c R)
    let d := whisk k [] (eRung (L ++ [A]) (f + 2) c 1) (eeCrossing k L A (f + 1) (c :: R))
    let e := whisk k (eRung (L ++ [A + 2]) f c 1) [] (eeCrossing k L A f ((c + 1) :: R))
    FoamEq k n o X Z (d * (p * q)) (p * q * e) ∧
      FoamEq k n o Z X (e * (q' * p')) (q' * p' * d) := by
  intro o X Z p p' q q' d e
  let Y := braidWeb L A (f + 1) c
  have hbot : wordAct (webAct n) (eRung L A (1 + f) 1) o =
      some (eraseZeros (L ++ [A + 1, f + 1, c + 1] ++ R)) := wordAct_lowestRung hA
  have hlow : wordAct (webAct n) (eRung (L ++ [A]) (f + 2) c 1) o =
      some (eraseZeros (L ++ [A, f + 3] ++ c :: R)) := by
    simpa [o] using wordAct_lowerRung (L := L) (A := A) (c := c) (R := R) (e := f + 1)
      (show f + 1 + 2 ≤ n by omega)
  have hY : upWeb L (A + 1) f c ++ eRung L A (1 + f) 1 = Y := by
    simp [Y, braidWeb, upWeb, downWeb, add_comm 1 f]
  have hXe : eeWeb L A (f + 1) ++ eRung (L ++ [A]) (f + 2) c 1 = X := by
    simp [X, upWeb, eeWeb, show 1 + (f + 1) = f + 2 by omega]
  have hZe : eRung (L ++ [A + 2]) f c 1 ++ eeWeb L A f = Z := by
    simp [Z, downWeb, eeWeb]
  have ho : wordAct (webAct n) [] o = some (eraseZeros (L ++ [A, f + 2] ++ (c + 1) :: R)) := by
    simp [o]
  -- foams between the three webs
  have hp : p ∈ foamCells k n o X Y := whisk_mem _ _
    (crossUpFoam_mem L A (f + 1) c R (by omega) (by omega)) rfl (by simp [X])
    (by simp [Y, braidWeb])
  have hp' : p' ∈ foamCells k n o Y X := whisk_mem _ _
    (crossDownFoam_mem L A (f + 1) c R (by omega) (by omega)) rfl (by simp [Y, braidWeb])
    (by simp [X])
  have hq : q ∈ foamCells k n o Y Z := whisk_mem _ _
    (crossUpFoam_mem L (A + 1) f c R (by omega) (by omega)) hbot (by simp [← hY]) (by simp [Z])
  have hq' : q' ∈ foamCells k n o Z Y := whisk_mem _ _
    (crossDownFoam_mem L (A + 1) f c R (by omega) (by omega)) hbot (by simp [Z]) (by simp [← hY])
  have hd : d ∈ foamCells k n o X X := whisk_mem _ _
    (eeCrossing_mem (L := L) (f := f + 1) (R := c :: R) hA) hlow (by simp [← hXe]) (by simp [← hXe])
  have he : e ∈ foamCells k n o Z Z := whisk_mem _ _
    (eeCrossing_mem (L := L) (f := f) (R := (c + 1) :: R) hA) ho (by simp [← hZe]) (by simp [← hZe])
  -- the dots
  let x₁ := whisk k [] (eRung (L ++ [A]) (f + 2) c 1) (eeLastDot k L A (f + 1) (c :: R))
  let x₂ := whisk k [] (eRung (L ++ [A]) (f + 2) c 1) (eeFirstDot k L A (f + 1) (c :: R))
  let x₃ := whisk k (eeWeb L A (f + 1)) [] (dotFoam k (L ++ [A]) (f + 2) c R)
  let z₁ := whisk k [] (eeWeb L A f) (dotFoam k (L ++ [A + 2]) f c R)
  let z₂ := whisk k (eRung (L ++ [A + 2]) f c 1) [] (eeLastDot k L A f ((c + 1) :: R))
  let z₃ := whisk k (eRung (L ++ [A + 2]) f c 1) [] (eeFirstDot k L A f ((c + 1) :: R))
  have x₂_eq : whisk k (eRung L (A + 1) (f + 1) 1) [] (upDotI k L A (f + 1) c R) = x₂ := by
    simp [x₂, eeFirstDot, placed, ← dotFoam_upWeb.1, dotFoam, whisk_whisk,
      show 1 + (f + 1) = f + 2 by omega]
  have x₃_eq : whisk k (eRung L (A + 1) (f + 1) 1) [] (upDotJ k L A (f + 1) c R) = x₃ := by
    simp [x₃, ← dotFoam_upWeb.2, eeWeb, whisk_whisk, show 1 + (f + 1) = f + 2 by omega]
  have z₁_eq : whisk k [] (eRung L A (1 + f) 1) (downDotJ k L (A + 1) f c R) = z₁ := by
    simp [z₁, ← dotFoam_downWeb.2, eeWeb, whisk_whisk]
  have z₂_eq : whisk k [] (eRung L A (1 + f) 1) (downDotI k L (A + 1) f c R) = z₂ := by
    simp [z₂, eeLastDot, placed, ← dotFoam_downWeb.1, dotFoam, eRung, whisk_whisk]
  -- double crossings
  have hpp : FoamEq k n o X X (p * p') (x₃ - x₂) := by
    have h := (crossUpFoam_mul_crossDownFoam (k := k) (L := L) (c := c) (R := R) (a := A)
      (b := f + 1) (show A + 1 ≤ n by omega) (by omega)).whisk (eRung L (A + 1) (f + 1) 1) []
      (o := o) rfl (X := X) (Y := X) (by simp [X]) (by simp [X])
    simpa [map_mul, map_sub, x₂_eq, x₃_eq] using h
  have hqq : FoamEq k n o Z Z (q' * q) (z₁ - z₂) := by
    have h := (crossDownFoam_mul_crossUpFoam (k := k) (L := L) (c := c) (R := R) (a := A + 1)
      (b := f) (show A + 1 + 1 ≤ n by omega) (by omega)).whisk [] (eRung L A (1 + f) 1)
      (o := o) hbot (X := Z) (Y := Z) (by simp [Z]) (by simp [Z])
    simpa [map_mul, map_sub, z₁_eq, z₂_eq] using h
  have hp'p : FoamEq k n o Y Y (p' * p)
      (whisk k [] (eRung L A (1 + f) 1) (upDotJ k L (A + 1) f c R) -
        whisk k (upWeb L (A + 1) f c) [] (dotFoam k L A (1 + f) ((c + 1) :: R))) := by
    have h := (crossDownFoam_mul_crossUpFoam (k := k) (L := L) (c := c) (R := R) (a := A)
      (b := f + 1) (show A + 1 ≤ n by omega) (by omega)).whisk (eRung L (A + 1) (f + 1) 1) []
      (o := o) rfl (X := Y) (Y := Y) (by simp [Y, braidWeb]) (by simp [Y, braidWeb])
    simpa [p, p', map_mul, map_sub, ← dotFoam_upWeb.2, ← dotFoam_downWeb.1, ← dotFoam_downWeb.2,
      upWeb, whisk_whisk, add_comm 1 f] using h
  -- the dot of the lowest rung passes the upper crossing
  have hrung : dotFoam k L A (1 + f) ((c + 1) :: R) ∈ foamCells k n o
      (eRung L A (1 + f) 1) (eRung L A (1 + f) 1) := by
    simpa [o, show 1 + f + 1 = f + 2 by omega] using
      dotFoam_mem (k := k) (n := n) L A (1 + f) ((c + 1) :: R)
  have z₃_eq : whisk k (downWeb L (A + 1) f c) [] (dotFoam k L A (1 + f) ((c + 1) :: R)) = z₃ := by
    simp [z₃, eeFirstDot, placed, dotFoam, downWeb, whisk_whisk]
  have hqd : FoamEq k n o Y Z
      (q * z₃) (whisk k (upWeb L (A + 1) f c) [] (dotFoam k L A (1 + f) ((c + 1) :: R)) * q) := by
    have h := FoamEq.exchange hrung hbot
      (crossUpFoam_mem (k := k) (n := n) L (A + 1) f c R (by omega) (by omega))
    rw [hY, z₃_eq] at h
    exact h
  have hqd' : FoamEq k n o Z Y
      (q' * whisk k (upWeb L (A + 1) f c) [] (dotFoam k L A (1 + f) ((c + 1) :: R))) (z₃ * q') := by
    have h := FoamEq.exchange hrung hbot
      (crossDownFoam_mem (k := k) (n := n) L (A + 1) f c R (by omega) (by omega))
    rw [hY, z₃_eq] at h
    exact h
  have hqs : FoamEq k n o Y Z
      (whisk k [] (eRung L A (1 + f) 1) (upDotJ k L (A + 1) f c R) * q) (q * z₁) := by
    have h := (upDot_mul_crossUpFoam (k := k) (L := L) (c := c) (R := R) (a := A + 1) (b := f)
      (show A + 1 + 1 ≤ n by omega) (by omega)).2.whisk [] (eRung L A (1 + f) 1) (o := o) hbot
      (X := Y) (Y := Z) (by simp [← hY]) (by simp [Z])
    simpa [map_mul, z₁_eq] using h
  have hqs' : FoamEq k n o Z Y
      (q' * whisk k [] (eRung L A (1 + f) 1) (upDotJ k L (A + 1) f c R)) (z₁ * q') := by
    have h := (downDot_mul_crossDownFoam (k := k) (L := L) (c := c) (R := R) (a := A + 1) (b := f)
      (show A + 1 + 1 ≤ n by omega) (by omega)).2.whisk [] (eRung L A (1 + f) 1) (o := o) hbot
      (X := Z) (Y := Y) (by simp [Z]) (by simp [← hY])
    simpa [map_mul, z₁_eq] using h.symm
  have hppq : FoamEq k n o Y Z (p' * p * q) (q * (z₁ - z₃)) := by
    refine (hp'p.mul_right hq).trans ?_
    simpa [sub_mul, mul_sub] using hqs.sub hqd.symm
  have hqpp : FoamEq k n o Z Y (q' * (p' * p)) ((z₁ - z₃) * q') := by
    refine (FoamEq.mul_left hq' hp'p).trans ?_
    simpa [sub_mul, mul_sub] using hqs'.sub hqd'
  -- nilHecke
  have mX₃ : dotFoam k (L ++ [A]) (f + 2) c R ∈ foamCells k n o
      (eRung (L ++ [A]) (f + 2) c 1) (eRung (L ++ [A]) (f + 2) c 1) := by
    have hm : dotFoam k (L ++ [A]) (f + 2) c R ∈
        foamCells k n (some (eraseZeros ((L ++ [A]) ++ [f + 2, c + 1] ++ R)))
          (eRung (L ++ [A]) (f + 2) c 1) (eRung (L ++ [A]) (f + 2) c 1) := dotFoam_mem _ _ _ _
    simpa [o] using hm
  have hcX : FoamEq k n o X X (d * x₃) (x₃ * d) := by
    have h := FoamEq.exchange mX₃ hlow
      (eeCrossing_mem (k := k) (n := n) (L := L) (f := f + 1) (R := c :: R) hA)
    rw [hXe] at h
    exact h
  have hwz : wordAct (webAct n) (eeWeb L A f) o =
      some (eraseZeros (L ++ [A + 2] ++ [f, c + 1] ++ R)) := by
    have h := eRung_act (n := n) L (A + 1) f ((c + 1) :: R) (by omega)
    rw [eeWeb, wordAct_append, hbot]
    simpa [add_comm 1 f] using h
  have hcZ : FoamEq k n o Z Z (z₁ * e) (e * z₁) := by
    have h := FoamEq.exchange
      (eeCrossing_mem (k := k) (n := n) (L := L) (f := f) (R := (c + 1) :: R) hA)
      (o := some (eraseZeros (L ++ [A, f + 2] ++ (c + 1) :: R))) (by simpa [o] using hwz)
      (dotFoam_mem (k := k) (n := n) (L ++ [A + 2]) f c R)
    rw [hZe] at h
    simpa [o] using h
  have wX : ∀ {m m'}, FoamEq k n (some (eraseZeros (L ++ [A, f + 3] ++ c :: R)))
      (eeWeb L A (f + 1)) (eeWeb L A (f + 1)) m m' →
      FoamEq k n o X X (whisk k [] (eRung (L ++ [A]) (f + 2) c 1) m)
        (whisk k [] (eRung (L ++ [A]) (f + 2) c 1) m') := fun h =>
    h.whisk _ _ hlow (by simp [← hXe]) (by simp [← hXe])
  have wZ : ∀ {m m'}, FoamEq k n (some (eraseZeros (L ++ [A, f + 2] ++ (c + 1) :: R)))
      (eeWeb L A f) (eeWeb L A f) m m' →
      FoamEq k n o Z Z (whisk k (eRung (L ++ [A + 2]) f c 1) [] m)
        (whisk k (eRung (L ++ [A + 2]) f c 1) [] m') := fun h =>
    h.whisk _ _ ho (by simp [← hZe]) (by simp [← hZe])
  have nX₁ : FoamEq k n o X X (x₁ * d - d * x₂) 1 := by
    simpa [x₁, x₂, d, map_sub, map_mul] using
      wX (eeCrossing_dot (k := k) (L := L) (A := A) (f := f + 1) (R := c :: R) hA (by omega))
  have nX₂ : FoamEq k n o X X (d * x₁ - x₂ * d) 1 := by
    simpa [x₁, x₂, d, map_sub, map_mul] using
      wX (eeCrossing_dot' (k := k) (L := L) (A := A) (f := f + 1) (R := c :: R) hA (by omega))
  have nZ₁ : FoamEq k n o Z Z (z₂ * e - e * z₃) 1 := by
    simpa [z₂, z₃, e, map_sub, map_mul] using
      wZ (eeCrossing_dot (k := k) (L := L) (A := A) (f := f) (R := (c + 1) :: R) hA (by omega))
  have nZ₂ : FoamEq k n o Z Z (e * z₂ - z₃ * e) 1 := by
    simpa [z₂, z₃, e, map_sub, map_mul] using
      wZ (eeCrossing_dot' (k := k) (L := L) (A := A) (f := f) (R := (c + 1) :: R) hA (by omega))
  have hdd : FoamEq k n o X X (d * d) 0 := by
    simpa [d, map_mul] using
      wX (eeCrossing_mul_self (k := k) (L := L) (A := A) (f := f + 1) (R := c :: R) hA (by omega))
  have hee : FoamEq k n o Z Z (e * e) 0 := by
    simpa [e, map_mul] using
      wZ (eeCrossing_mul_self (k := k) (L := L) (A := A) (f := f) (R := (c + 1) :: R) hA (by omega))
  have hx₁ : x₁ ∈ foamCells k n o X X := whisk_mem _ _ (eeLastDot_mem (by omega)) hlow
    (by simp [← hXe]) (by simp [← hXe])
  have hx₃ : x₃ ∈ foamCells k n o X X :=
    whisk_mem _ _ mX₃ rfl (by simp [← hXe]) (by simp [← hXe])
  have hbraid : FoamEq k n o Y Y (p' * d * p - q * e * q') 1 :=
    braidUp (k := k) (L := L) (c := c) (R := R) hA hf
  constructor
  · refine FoamEq.comm_of_braid hp hq hd he (sub_mem hx₃ hx₁) hpp hppq hqq hbraid ?_ ?_ hdd hee
    · refine (FoamEq.of_eq ?_).trans ((nX₁.add (hcX.sub (FoamEq.refl (x₃ * d)))).trans
        (FoamEq.of_eq (by rw [sub_self, add_zero])))
      noncomm_ring
    · refine (FoamEq.of_eq ?_).trans ((nZ₂.add (hcZ.sub (FoamEq.refl (e * z₁)))).trans
        (FoamEq.of_eq (by rw [sub_self, add_zero])))
      noncomm_ring
  · refine FoamEq.comm_of_braid_back hp' hq' hd he (sub_mem hx₃ hx₁) hpp hqpp hqq hbraid ?_ ?_
      hdd hee
    · refine (FoamEq.of_eq ?_).trans ((nX₂.add (hcX.symm.sub (FoamEq.refl (d * x₃)))).trans
        (FoamEq.of_eq (by rw [sub_self, add_zero])))
      noncomm_ring
    · refine (FoamEq.of_eq ?_).trans ((nZ₁.add (hcZ.symm.sub (FoamEq.refl (z₁ * e)))).trans
        (FoamEq.of_eq (by rw [sub_self, add_zero])))
      noncomm_ring

/-- The braid relation from `E_i E_i E_{i+1}` to `E_{i+1} E_i E_i`. -/
theorem braid_iij (hA : A + 2 ≤ n) (hf : f + 3 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, f + 2, c + 1] ++ R)))
      (eRung L (A + 1) (f + 1) 1 ++ upWeb L A (f + 1) c)
      (downWeb L (A + 1) f c ++ eRung L A (1 + f) 1)
      (whisk k [] (eRung (L ++ [A]) (f + 2) c 1) (eeCrossing k L A (f + 1) (c :: R)) *
        whisk k (eRung L (A + 1) (f + 1) 1) [] (crossUpFoam k L A (f + 1) c R) *
        whisk k [] (eRung L A (1 + f) 1) (crossUpFoam k L (A + 1) f c R))
      (whisk k (eRung L (A + 1) (f + 1) 1) [] (crossUpFoam k L A (f + 1) c R) *
        whisk k [] (eRung L A (1 + f) 1) (crossUpFoam k L (A + 1) f c R) *
        whisk k (eRung (L ++ [A + 2]) f c 1) [] (eeCrossing k L A f ((c + 1) :: R))) := by
  simpa [mul_assoc] using (braid_iij_and_back (k := k) (L := L) (c := c) (R := R) hA hf).1

/-- The braid relation from `E_{i+1} E_i E_i` to `E_i E_i E_{i+1}`. -/
theorem braid_jii (hA : A + 2 ≤ n) (hf : f + 3 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [A, f + 2, c + 1] ++ R)))
      (downWeb L (A + 1) f c ++ eRung L A (1 + f) 1)
      (eRung L (A + 1) (f + 1) 1 ++ upWeb L A (f + 1) c)
      (whisk k (eRung (L ++ [A + 2]) f c 1) [] (eeCrossing k L A f ((c + 1) :: R)) *
        whisk k [] (eRung L A (1 + f) 1) (crossDownFoam k L (A + 1) f c R) *
        whisk k (eRung L (A + 1) (f + 1) 1) [] (crossDownFoam k L A (f + 1) c R))
      (whisk k [] (eRung L A (1 + f) 1) (crossDownFoam k L (A + 1) f c R) *
        whisk k (eRung L (A + 1) (f + 1) 1) [] (crossDownFoam k L A (f + 1) c R) *
        whisk k [] (eRung (L ++ [A]) (f + 2) c 1) (eeCrossing k L A (f + 1) (c :: R))) := by
  simpa [mul_assoc] using (braid_iij_and_back (k := k) (L := L) (c := c) (R := R) hA hf).2

end FoamCat
