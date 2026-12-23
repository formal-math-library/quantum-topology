import Canon.Lemmas.KnotContact.Bordered
import Mathlib.Tactic.LinearCombination

/-!
# Augmentability does not change under stabilisation

A twist of `m + 1` strands is extended by a strand and followed by a crossing of the two last
strands and a scaling of the new one: by `μ` for a generator, by `U / (V μ)` for its inverse. A
character augments the new twist exactly when its restriction augments the old one and its values
on the new cords are the ones forced by the equations.
-/

noncomputable section

namespace KnotContact

open NgDGA Matrix

variable {R : Type*} [CommRing R] {m : ℕ}

/-- The scaling of the new strand only. -/
def lastScale (χ : Rˣ) : Fin (m + 1 + 1) → Rˣ := Fin.snoc (fun _ => 1) χ

variable {T : Twist R (Fin (m + 1 + 1))} {t : Twist R (Fin (m + 1))}

private theorem castSucc_last_ne : (Fin.last m).castSucc ≠ Fin.last (m + 1) :=
  (Fin.castSucc_lt_last _).ne

private theorem swap_castSucc {i : Fin (m + 1)} (hi : i ≠ Fin.last m) :
    Equiv.swap (Fin.last m).castSucc (Fin.last (m + 1)) i.castSucc = i.castSucc :=
  Equiv.swap_apply_of_ne_of_ne ((Fin.castSucc_injective _).ne hi) (Fin.castSucc_lt_last i).ne

private theorem swap_castSucc' {i : Fin (m + 1)} (hi : i ≠ Fin.last m) :
    Equiv.swap (Fin.last (m + 1)) (Fin.last m).castSucc i.castSucc = i.castSucc := by
  rw [Equiv.swap_comm, swap_castSucc hi]

/-- A restriction to the old cords augments the old twist when the character augments the twist
after a positive stabilisation. -/
theorem Augments.of_stab_pos (hT : Extends T t) {μ U V : Rˣ}
    {ε' : CordAlg R (Fin (m + 1 + 1)) →ₐ[R] R}
    (h : Augments (augWeight (μ : R) U V (m + 1 + 1))
      (T * swapTwist R (castSucc_last_ne (m := m)) * scaleTwist (lastScale μ)) ε') :
    Augments (augWeight (μ : R) U V (m + 1)) t (ε'.comp cordEmb) := by
  set ε := ε'.comp cordEmb with hε
  set A := (augWeight (μ : R) U V (m + 1)).mA.map ε with hA
  set H := (augWeight (μ : R) U V (m + 1)).mH.map ε with hH
  set L := t.L.map ε with hL
  set N := t.R'.map ε with hN
  set u := toLastVal ε' with hu
  set w := fromLastVal ε' with hw
  set p := (L *ᵥ u) (Fin.last m) with hp
  set q := (w ᵥ* N) (Fin.last m) with hq
  have hμ : (μ : R) * (μ⁻¹ : Rˣ) = 1 := μ.mul_inv
  have el := congrFun₂ h.left
  have er := congrFun₂ h.right
  rw [hT.eval_left ε' castSucc_last_ne (lastScale μ)] at el
  rw [hT.eval_right ε' castSucc_last_ne (lastScale μ)] at er
  simp only [mA_map_eq_border, mH_map_eq_border, Matrix.mul_assoc,
    addStrand_mul_border, Matrix.diagonal_mul, swapMat_mul_apply, hT.eval_from_last,
    ← hε, ← hA, ← hH, ← hL, ← hN, ← hu, ← hw, ← hq] at el
  simp only [mA_map_eq_border, mH_map_eq_border, ← Matrix.mul_assoc,
    border_mul_addStrand, Matrix.mul_diagonal, mul_swapMat_apply, hT.eval_to_last,
    ← hε, ← hA, ← hH, ← hL, ← hN, ← hu, ← hw, ← hp] at er
  have el0 : ∀ i j, i ≠ Fin.last m → H i j = (L * A) i j := fun i j hi => by
    simpa [lastScale, swap_castSucc hi, hi] using el i.castSucc j.castSucc
  have elk : ∀ j, H (Fin.last m) j = -((V : R) * μ * w j) - q * (L * A) (Fin.last m) j :=
    fun j => by
    simpa [lastScale, castSucc_last_ne] using el (Fin.last m).castSucc j.castSucc
  have ell : ∀ j, -((μ : R) * w j) = (μ : R) * (L * A) (Fin.last m) j := fun j => by
    simpa [lastScale, castSucc_last_ne.symm] using el (Fin.last (m + 1)) j.castSucc
  have elc : (U : R) - μ = μ * p := by
    simpa [lastScale, castSucc_last_ne.symm, ← hp] using el (Fin.last (m + 1)) (Fin.last (m + 1))
  have er0 : ∀ i j, j ≠ Fin.last m → A i j = (H * N) i j := fun i j hj => by
    simpa [lastScale, swap_castSucc hj, hj] using er i.castSucc j.castSucc
  have erk : ∀ i, A i (Fin.last m) = (U : R) * u i - (H * N) i (Fin.last m) * p := fun i => by
    simpa [lastScale, castSucc_last_ne] using er i.castSucc (Fin.last m).castSucc
  have erl : ∀ i, u i = (H * N) i (Fin.last m) * (μ⁻¹ : Rˣ) := fun i => by
    simpa [lastScale, castSucc_last_ne.symm] using er i.castSucc (Fin.last (m + 1))
  have hqv : 1 - (V : R) * μ = -q := by
    have := er (Fin.last (m + 1)) (Fin.last (m + 1))
    simp [lastScale, castSucc_last_ne.symm, Matrix.vecMul, dotProduct] at this
    rw [this, hq]
    simp [Matrix.vecMul, dotProduct, Finset.mul_sum, mul_assoc, mul_comm, mul_left_comm]
  have hleft : H = L * A := by
    ext i j
    by_cases hi : i = Fin.last m
    · subst hi
      have h1 : (μ : R) * (w j + (L * A) (Fin.last m) j) = 0 := by linear_combination -(ell j)
      rw [Units.mul_right_eq_zero] at h1
      linear_combination elk j - (L * A) (Fin.last m) j * hqv - (V : R) * μ * h1
    · exact el0 i j hi
  have hright : A = H * N := by
    ext i j
    by_cases hj : j = Fin.last m
    · subst hj
      linear_combination erk i + (U : R) * erl i +
        (H * N) i (Fin.last m) * (μ⁻¹ : Rˣ) * elc + ((H * N) i (Fin.last m)) * (1 + p) * hμ
    · exact er0 i j hj
  refine ⟨?_, hleft, hright⟩
  ext ⟨⟨i, j⟩, hij⟩
  simp only [Function.comp_apply]
  have hne : ∀ x : Fin (m + 1), x.castSucc ≠ Fin.last (m + 1) := fun x =>
    (Fin.castSucc_lt_last x).ne
  have key := fun a => DFunLike.congr_fun h.fix (FreeAlgebra.ι R a)
  simp only [AlgHom.comp_apply, eval_phi_mul_swapTwist_mul_scaleTwist] at key
  by_cases hj : j = Fin.last m
  · subst hj
    have h1 := key ⟨(i.castSucc, Fin.last (m + 1)), hne i⟩
    rw [swapVal_right_q castSucc_last_ne (hne i) ((Fin.castSucc_injective _).ne hij)] at h1
    have hAi : A i (Fin.last m) = ε (FreeAlgebra.ι R ⟨(i, Fin.last m), hij⟩) := by
      simp [hA, Weight.mA, augWeight, weighted, hij, Fin.lt_last_iff_ne_last]
    have h2 : ε' (T.φ (cordEmb (FreeAlgebra.ι R ⟨(i, Fin.last m), hij⟩))) * (μ⁻¹ : Rˣ) = u i := by
      simpa [lastScale, hu, toLastVal, mul_comm] using h1
    rw [hT.eval_cord] at h2
    rw [← hAi, congrFun₂ hright i]
    simp only [AlgHom.comp_apply]
    linear_combination (μ : R) * (h2.trans (erl i)) -
      (ε (t.φ (FreeAlgebra.ι R ⟨(i, Fin.last m), hij⟩)) - (H * N) i (Fin.last m)) * hμ
  · by_cases hi : i = Fin.last m
    · subst hi
      have h1 := key ⟨(Fin.last (m + 1), j.castSucc), (hne j).symm⟩
      rw [swapVal_left_q castSucc_last_ne (hne j).symm ((Fin.castSucc_injective _).ne hij)] at h1
      have hHj : H (Fin.last m) j = -(μ : R) * ε (FreeAlgebra.ι R ⟨(Fin.last m, j), hij⟩) := by
        simp [hH, Weight.mH, augWeight, weighted, hij, (Fin.le_last j).not_gt]
      have h2 : (μ : R) * ε' (T.φ (cordEmb (FreeAlgebra.ι R ⟨(Fin.last m, j), hij⟩))) = w j := by
        simpa [lastScale, hw, fromLastVal] using h1
      rw [hT.eval_cord] at h2
      have h3 := ell j
      rw [← congrFun₂ hleft (Fin.last m), hHj] at h3
      simp only [AlgHom.comp_apply]
      linear_combination ((μ⁻¹ : Rˣ) : R) * (h2 - (μ⁻¹ : Rˣ) * h3) -
        (ε (t.φ (FreeAlgebra.ι R ⟨(Fin.last m, j), hij⟩)) + (μ⁻¹ : Rˣ) * w j -
          ε (FreeAlgebra.ι R ⟨(Fin.last m, j), hij⟩) * (μ * (μ⁻¹ : Rˣ) + 1)) * hμ
    · have h1 := key ⟨(i.castSucc, j.castSucc), (Fin.castSucc_injective _).ne hij⟩
      rw [swapVal_away castSucc_last_ne _ ((Fin.castSucc_injective _).ne hi) (hne i)
        ((Fin.castSucc_injective _).ne hj) (hne j)] at h1
      have h2 : ε' (T.φ (cordEmb (FreeAlgebra.ι R ⟨(i, j), hij⟩))) =
          ε (FreeAlgebra.ι R ⟨(i, j), hij⟩) := by
        simpa [lastScale, hε] using h1
      rwa [hT.eval_cord] at h2

/-- A character that augments the old twist extends to one that augments the twist after a positive
stabilisation. -/
theorem Augments.stab_pos (hT : Extends T t) {μ U V : Rˣ}
    {ε : CordAlg R (Fin (m + 1)) →ₐ[R] R} (h : Augments (augWeight (μ : R) U V (m + 1)) t ε) :
    Augments (augWeight (μ : R) U V (m + 1 + 1))
      (T * swapTwist R (castSucc_last_ne (m := m)) * scaleTwist (lastScale μ))
      (borderChar ε
        (fun i => (μ⁻¹ : Rˣ) * (augWeight (μ : R) U V (m + 1)).mA.map ε i (Fin.last m))
        (fun j => -(augWeight (μ : R) U V (m + 1)).mH.map ε (Fin.last m) j)) := by
  set A := (augWeight (μ : R) U V (m + 1)).mA.map ε with hA
  set H := (augWeight (μ : R) U V (m + 1)).mH.map ε with hH
  set u : Fin (m + 1) → R := fun i => (μ⁻¹ : Rˣ) * A i (Fin.last m) with hu
  set w : Fin (m + 1) → R := fun j => -H (Fin.last m) j with hw
  set ε' := borderChar ε u w with hε'
  have hε : ε'.comp cordEmb = ε := borderChar_comp_cordEmb ..
  set L := t.L.map ε with hL
  set N := t.R'.map ε with hN
  have hμ : (μ : R) * (μ⁻¹ : Rˣ) = 1 := μ.mul_inv
  have hLA : H = L * A := h.left
  have hHN : A = H * N := h.right
  have hu' : toLastVal ε' = u := toLastVal_borderChar ..
  have hw' : fromLastVal ε' = w := fromLastVal_borderChar ..
  have hu1 : ∀ i, u i = (μ⁻¹ : Rˣ) * A i (Fin.last m) := fun _ => rfl
  have hw1 : ∀ j, w j = -H (Fin.last m) j := fun _ => rfl
  have hLu : ∀ i, (L *ᵥ u) i = (μ⁻¹ : Rˣ) * H i (Fin.last m) := fun i => by
    rw [hLA]
    simp [hu, Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
  have hwN : ∀ j, (w ᵥ* N) j = -A (Fin.last m) j := fun j => by
    rw [hHN]
    simp [hw, Matrix.mul_apply, Matrix.vecMul, dotProduct, Finset.sum_neg_distrib]
  have hr : (fun j => -(μ : R) * w j) ᵥ* N = fun j => (μ : R) * A (Fin.last m) j := by
    ext j
    have : (fun j => -(μ : R) * w j) = -(μ : R) • w := rfl
    rw [this, Matrix.smul_vecMul, Pi.smul_apply, hwN, smul_eq_mul]
    ring
  have hAkk : A (Fin.last m) (Fin.last m) = 1 - (V : R) * μ := by
    simp [hA, Weight.mA, augWeight]
  have hHkk : H (Fin.last m) (Fin.last m) = (U : R) - μ := by
    simp [hH, Weight.mH, augWeight]
  refine ⟨?_, Matrix.ext fun i j => ?_, Matrix.ext fun i j => ?_⟩
  · ext ⟨⟨i, j⟩, hij⟩
    simp only [Function.comp_apply, AlgHom.comp_apply, eval_phi_mul_swapTwist_mul_scaleTwist]
    have hne : ∀ x : Fin (m + 1), x.castSucc ≠ Fin.last (m + 1) := fun x =>
      (Fin.castSucc_lt_last x).ne
    have hcast : ∀ {a b : Fin (m + 1)}, a ≠ b → a.castSucc ≠ b.castSucc := fun hab =>
      (Fin.castSucc_injective _).ne hab
    have hcord : ∀ {a b : Fin (m + 1)} (hab : a ≠ b),
        ε' (T.φ (FreeAlgebra.ι R ⟨(a.castSucc, b.castSucc), hcast hab⟩)) =
          ε (FreeAlgebra.ι R ⟨(a, b), hab⟩) := fun hab => by
      rw [← cordEmb_ι ⟨(_, _), hab⟩, hT.eval_cord, hε, ← AlgHom.comp_apply, h.fix]
    have hAk : ∀ {a : Fin (m + 1)} (ha : a ≠ Fin.last m),
        A a (Fin.last m) = ε (FreeAlgebra.ι R ⟨(a, Fin.last m), ha⟩) ∧
        H a (Fin.last m) = U * ε (FreeAlgebra.ι R ⟨(a, Fin.last m), ha⟩) := fun ha => by
      simp [hA, hH, Weight.mA, Weight.mH, augWeight, weighted, ha, Fin.lt_last_iff_ne_last]
    have hkA : ∀ {b : Fin (m + 1)} (hb : Fin.last m ≠ b),
        A (Fin.last m) b = -(V * μ) * ε (FreeAlgebra.ι R ⟨(Fin.last m, b), hb⟩) ∧
        H (Fin.last m) b = -(μ : R) * ε (FreeAlgebra.ι R ⟨(Fin.last m, b), hb⟩) := fun hb => by
      simp [hA, hH, Weight.mA, Weight.mH, augWeight, weighted, hb, (Fin.le_last _).not_gt]
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact absurd rfl hij
      | cast b =>
        by_cases hb : b = Fin.last m
        · subst hb
          rw [swapVal_qp castSucc_last_ne hij]
          simp [lastScale, hT.eval_to_last, hε, ← hL, hu', hLu, hHkk]
          simp [hε', borderChar, hw1, hHkk]
        · rw [swapVal_left_q castSucc_last_ne hij (hcast (Ne.symm hb)), hcord (Ne.symm hb)]
          simp [lastScale, hε', borderChar, hw, hkA (Ne.symm hb)]
    | cast a =>
      induction j using Fin.lastCases with
      | last =>
        by_cases ha : a = Fin.last m
        · subst ha
          rw [swapVal_pq castSucc_last_ne hij]
          simp [lastScale, hT.eval_from_last, hε, ← hN, hw', hwN, hAkk]
          simp [hε', borderChar, hu1, hAkk]
        · rw [swapVal_right_q castSucc_last_ne hij (hcast ha), hcord ha]
          simp [lastScale, hε', borderChar, hu, hAk ha, mul_comm]
      | cast b =>
        have hab : a ≠ b := fun e => hij (by rw [e])
        have hv : ε' (FreeAlgebra.ι R ⟨(a.castSucc, b.castSucc), hij⟩) =
            ε (FreeAlgebra.ι R ⟨(a, b), hab⟩) := by
          simp [hε', borderChar, hab]
        by_cases hb : b = Fin.last m
        · subst hb
          rw [swapVal_right_p castSucc_last_ne hij (hne a), hv, map_sub, map_mul, map_sub, map_mul,
            hT.eval_to_last, hT.eval_to_last, hε, ← hL, hcord hab, hu',
            hLu, hLu, (hAk hab).2, hHkk]
          simp only [lastScale, Fin.snoc_castSucc, Units.val_one, inv_one, one_mul, mul_one]
          linear_combination ε (FreeAlgebra.ι R ⟨(a, Fin.last m), hab⟩) * hμ
        · by_cases ha : a = Fin.last m
          · subst ha
            rw [swapVal_left_p castSucc_last_ne hij (hne b).symm, hv, map_sub, map_mul, map_sub,
              map_mul, hT.eval_from_last, hT.eval_from_last, hε, ← hN, hcord hab, hw', hwN, hwN, (hkA hab).1, hAkk]
            simp only [lastScale, Fin.snoc_castSucc, Units.val_one, inv_one, one_mul, mul_one]
            ring
          · rw [swapVal_away castSucc_last_ne hij (hcast ha) (hne a) (hcast hb) (hne b), hv,
              hcord hab]
            simp [lastScale]
  · rw [hT.eval_left ε' castSucc_last_ne (lastScale μ), mA_map_eq_border, mH_map_eq_border, hε,
      ← hL, ← hA, ← hH, Matrix.mul_assoc, Matrix.mul_assoc, addStrand_mul_border,
      Matrix.diagonal_mul, swapMat_mul_apply, hT.eval_from_last, hε, ← hN, hu', hw', hwN, hAkk, ← hLA]
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last =>
        simp [lastScale, castSucc_last_ne.symm, hLu, hHkk]
      | cast b => simp [lastScale, castSucc_last_ne.symm, hw1]
    | cast a =>
      by_cases ha : a = Fin.last m
      · subst ha
        induction j using Fin.lastCases with
        | last =>
          simp [lastScale, hLu, hHkk, hu1, hAkk]
          linear_combination (1 - (V : R) * μ) * hμ
        | cast b =>
          simp [lastScale, hw1]
          ring
      · induction j using Fin.lastCases with
        | last =>
          simp [lastScale, swap_castSucc ha, ha, hLu]
          simp [hu1, hA, hH, Weight.mA, Weight.mH, augWeight, weighted, ha,
            Fin.lt_last_iff_ne_last]
          ring
        | cast b => simp [lastScale, swap_castSucc ha, ha]
  · rw [hT.eval_right ε' castSucc_last_ne (lastScale μ), mA_map_eq_border, mH_map_eq_border, hε,
      ← hN, ← hA, ← hH, ← Matrix.mul_assoc, ← Matrix.mul_assoc, border_mul_addStrand,
      Matrix.mul_diagonal, mul_swapMat_apply, hT.eval_to_last, hε, ← hL, hu',
      hw', hr, hLu, hHkk, ← hHN]
    induction j using Fin.lastCases with
    | last =>
      induction i using Fin.lastCases with
      | last =>
        simp [lastScale, castSucc_last_ne.symm, hAkk]
        linear_combination -(1 - (V : R) * μ) * hμ
      | cast a =>
        simp [lastScale, castSucc_last_ne.symm, hu1]
        ring
    | cast b =>
      by_cases hb : b = Fin.last m
      · subst hb
        induction i using Fin.lastCases with
        | last =>
          simp [lastScale, hw1, hHkk, hAkk]
          linear_combination (1 - (V : R) * μ) * ((U : R) - μ) * hμ
        | cast a =>
          simp [lastScale, hu1]
          linear_combination -(A a (Fin.last m)) * hμ
      · induction i using Fin.lastCases with
        | last =>
          simp [lastScale, swap_castSucc hb, hb]
          simp [hw1, hA, hH, Weight.mA, Weight.mH, augWeight, weighted, Ne.symm hb,
            (Fin.le_last _).not_gt]
          ring
        | cast a => simp [lastScale, swap_castSucc hb, hb]

private theorem scale_inv (μ U V : Rˣ) :
    ((U * (V * μ)⁻¹ : Rˣ) : R) = U * ((V * μ)⁻¹ : Rˣ) ∧
      (((U * (V * μ)⁻¹)⁻¹ : Rˣ) : R) = (U⁻¹ : Rˣ) * ((V : R) * μ) := by
  refine ⟨Units.val_mul _ _, ?_⟩
  rw [mul_inv, inv_inv, Units.val_mul, Units.val_mul]

/-- A restriction to the old cords augments the old twist when the character augments the twist
after a negative stabilisation. -/
theorem Augments.of_stab_neg (hT : Extends T t) {μ U V : Rˣ}
    {ε' : CordAlg R (Fin (m + 1 + 1)) →ₐ[R] R}
    (h : Augments (augWeight (μ : R) U V (m + 1 + 1))
      (T * swapTwist R (castSucc_last_ne (m := m)).symm *
        scaleTwist (lastScale (U * (V * μ)⁻¹))) ε') :
    Augments (augWeight (μ : R) U V (m + 1)) t (ε'.comp cordEmb) := by
  set ε := ε'.comp cordEmb with hε
  set A := (augWeight (μ : R) U V (m + 1)).mA.map ε with hA
  set H := (augWeight (μ : R) U V (m + 1)).mH.map ε with hH
  set L := t.L.map ε with hL
  set N := t.R'.map ε with hN
  set u := toLastVal ε' with hu
  set w := fromLastVal ε' with hw
  set g : R := (((V * μ)⁻¹ : Rˣ) : R) with hg'
  set U' : R := ((U⁻¹ : Rˣ) : R) with hU'
  set P := (L *ᵥ u) (Fin.last m) with hP
  set Q := (w ᵥ* N) (Fin.last m) with hQ
  have hU : (U : R) * U' = 1 := U.mul_inv
  have hg : (V : R) * μ * g = 1 := by rw [hg', ← Units.val_mul, Units.mul_inv]
  obtain ⟨hχ, hχ'⟩ := scale_inv μ U V
  rw [← hg'] at hχ
  rw [← hU'] at hχ'
  generalize U * (V * μ)⁻¹ = χ at h hχ hχ'
  have el := congrFun₂ h.left
  have er := congrFun₂ h.right
  rw [hT.eval_left ε' castSucc_last_ne.symm] at el
  rw [hT.eval_right ε' castSucc_last_ne.symm] at er
  simp only [mA_map_eq_border, mH_map_eq_border, Matrix.mul_assoc, addStrand_mul_border,
    Matrix.diagonal_mul, swapMat_mul_apply, hT.eval_to_last, ← hε, ← hA, ← hH, ← hL, ← hu, ← hw,
    ← hP] at el
  simp only [mA_map_eq_border, mH_map_eq_border, ← Matrix.mul_assoc, border_mul_addStrand,
    Matrix.mul_diagonal, mul_swapMat_apply, hT.eval_from_last, ← hε, ← hA, ← hH, ← hN,
    ← hu, ← hw, ← hQ] at er
  have el0 : ∀ i j, i ≠ Fin.last m → H i j = (L * A) i j := fun i j hi => by
    simpa [lastScale, swap_castSucc' hi] using el i.castSucc j.castSucc
  have elk : ∀ j, H (Fin.last m) j = -((V : R) * μ * w j) := fun j => by
    simpa [lastScale] using el (Fin.last m).castSucc j.castSucc
  have ell : ∀ j, -((μ : R) * w j) =
      U * g * ((L * A) (Fin.last m) j + P * ((V : R) * μ * w j)) := fun j => by
    simpa [lastScale, hχ] using el (Fin.last (m + 1)) j.castSucc
  have elc : (U : R) - μ = U * g * (P - P * (1 - (V : R) * μ)) := by
    simpa [lastScale, hχ, ← hP] using el (Fin.last (m + 1)) (Fin.last (m + 1))
  have er0 : ∀ i j, j ≠ Fin.last m → A i j = (H * N) i j := fun i j hj => by
    simpa [lastScale, swap_castSucc' hj] using er i.castSucc j.castSucc
  have erk : ∀ i, A i (Fin.last m) = (U : R) * u i := fun i => by
    simpa [lastScale] using er i.castSucc (Fin.last m).castSucc
  have erl : ∀ i, u i = ((H * N) i (Fin.last m) - U * u i * Q) * (U' * (V * μ)) := fun i => by
    simpa [lastScale, hχ'] using er i.castSucc (Fin.last (m + 1))
  have erc : 1 - (V : R) * μ = -(U' * U * (V * μ) * Q) := by
    have := er (Fin.last (m + 1)) (Fin.last (m + 1))
    have hr : ((fun j => -(μ : R) * w j) ᵥ* N) (Fin.last m) = -(μ : R) * Q := by
      have e : (fun j => -(μ : R) * w j) = -(μ : R) • w := rfl
      rw [e, Matrix.smul_vecMul, Pi.smul_apply, ← hQ, smul_eq_mul]
    simp [lastScale, hχ', -neg_mul, hr] at this
    rw [this]
    ring
  have hleft : H = L * A := by
    ext i j
    by_cases hi : i = Fin.last m
    · subst hi
      linear_combination elk j + (V : R) * μ * U' * (ell j - w j * elc) +
        ((V : R) * μ * w j + V * μ * g * (L * A) (Fin.last m) j) * hU +
        (L * A) (Fin.last m) j * hg
    · exact el0 i j hi
  have hright : A = H * N := by
    ext i j
    by_cases hj : j = Fin.last m
    · subst hj
      linear_combination erk i + g * ((U : R) * erl i - U * u i * erc) - (U : R) * u i * hg +
        (H * N) i (Fin.last m) * ((V : R) * μ * g * hU + hg)
    · exact er0 i j hj
  refine ⟨?_, hleft, hright⟩
  ext ⟨⟨i, j⟩, hij⟩
  simp only [Function.comp_apply]
  have hne : ∀ x : Fin (m + 1), x.castSucc ≠ Fin.last (m + 1) := fun x =>
    (Fin.castSucc_lt_last x).ne
  have hcast : ∀ {a b : Fin (m + 1)}, a ≠ b → a.castSucc ≠ b.castSucc := fun hab =>
    (Fin.castSucc_injective _).ne hab
  have key := fun a => DFunLike.congr_fun h.fix (FreeAlgebra.ι R a)
  simp only [AlgHom.comp_apply, eval_phi_mul_swapTwist_mul_scaleTwist] at key
  have hv : ∀ {a b : Fin (m + 1)} (hab : a ≠ b),
      ε' (FreeAlgebra.ι R ⟨(a.castSucc, b.castSucc), hcast hab⟩) =
        ε (FreeAlgebra.ι R ⟨(a, b), hab⟩) := fun hab => by
    simp [hε]
  by_cases hj : j = Fin.last m
  · subst hj
    have h1 := key ⟨(i.castSucc, (Fin.last m).castSucc), hcast hij⟩
    rw [swapVal_right_q castSucc_last_ne.symm (hcast hij) (hne i), hT.eval_to_last, ← hε, ← hL,
      ← hu, hv hij] at h1
    have h2 := key ⟨(i.castSucc, Fin.last (m + 1)), hne i⟩
    rw [swapVal_right_p castSucc_last_ne.symm (hne i) (hcast hij), map_sub, map_mul, map_sub,
      map_mul, ← cordEmb_ι ⟨(_, _), hij⟩, hT.eval_cord, hT.eval_to_last, hT.eval_from_last, ← hε,
      ← hL, ← hN, ← hu, ← hw, ← hQ] at h2
    simp [lastScale] at h1
    simp [lastScale, hχ', hε] at h2
    change _ = u i at h2
    have h3 := erk i
    simp [hA, Weight.mA, augWeight, weighted, hij, Fin.lt_last_iff_ne_last] at h3
    simp only [AlgHom.comp_apply, hε]
    simp only [hε, AlgHom.comp_apply] at h3
    rw [h1] at h2
    simp only [hε, AlgHom.comp_apply] at h2
    linear_combination g * ((U : R) * h2 +
        ε' (cordEmb (FreeAlgebra.ι R ⟨(i, Fin.last m), hij⟩)) * erc - h3) -
      ε' (cordEmb (t.φ (FreeAlgebra.ι R ⟨(i, Fin.last m), hij⟩))) * g * V * μ * hU -
      (ε' (cordEmb (t.φ (FreeAlgebra.ι R ⟨(i, Fin.last m), hij⟩))) -
        ε' (cordEmb (FreeAlgebra.ι R ⟨(i, Fin.last m), hij⟩))) * hg
  · by_cases hi : i = Fin.last m
    · subst hi
      have h1 := key ⟨((Fin.last m).castSucc, j.castSucc), hcast hij⟩
      rw [swapVal_left_q castSucc_last_ne.symm (hcast hij) (hne j).symm, hT.eval_from_last, ← hε,
        ← hN, ← hw, hv hij] at h1
      have h2 := key ⟨(Fin.last (m + 1), j.castSucc), (hne j).symm⟩
      rw [swapVal_left_p castSucc_last_ne.symm (hne j).symm (hcast hij), map_sub, map_mul, map_sub,
        map_mul, ← cordEmb_ι ⟨(_, _), hij⟩, hT.eval_cord, hT.eval_to_last, hT.eval_from_last,
        ← hε, ← hL, ← hN, ← hu, ← hw, ← hP] at h2
      simp [lastScale] at h1
      simp [lastScale, hχ, hε] at h2
      change _ = w j at h2
      have h3 := elk j
      simp [hH, Weight.mH, augWeight, weighted, hij, (Fin.le_last j).not_gt] at h3
      simp only [AlgHom.comp_apply, hε]
      simp only [hε, AlgHom.comp_apply] at h3
      rw [h1] at h2
      simp only [hε, AlgHom.comp_apply] at h2
      linear_combination U' * ((V : R) * μ * h2 -
          ε' (cordEmb (FreeAlgebra.ι R ⟨(Fin.last m, j), hij⟩)) * elc - h3) -
        (ε' (cordEmb (t.φ (FreeAlgebra.ι R ⟨(Fin.last m, j), hij⟩))) -
          ε' (cordEmb (FreeAlgebra.ι R ⟨(Fin.last m, j), hij⟩))) * hU -
        ε' (cordEmb (t.φ (FreeAlgebra.ι R ⟨(Fin.last m, j), hij⟩))) * U * U' * hg
    · have h1 := key ⟨(i.castSucc, j.castSucc), (Fin.castSucc_injective _).ne hij⟩
      rw [swapVal_away castSucc_last_ne.symm _ (hne i) (hcast hi) (hne j) (hcast hj)] at h1
      have h2 : ε' (T.φ (cordEmb (FreeAlgebra.ι R ⟨(i, j), hij⟩))) =
          ε (FreeAlgebra.ι R ⟨(i, j), hij⟩) := by
        simpa [lastScale, hε] using h1
      rwa [hT.eval_cord] at h2

/-- A character that augments the old twist extends to one that augments the twist after a negative
stabilisation. -/
theorem Augments.stab_neg (hT : Extends T t) {μ U V : Rˣ}
    {ε : CordAlg R (Fin (m + 1)) →ₐ[R] R} (h : Augments (augWeight (μ : R) U V (m + 1)) t ε) :
    Augments (augWeight (μ : R) U V (m + 1 + 1))
      (T * swapTwist R (castSucc_last_ne (m := m)).symm *
        scaleTwist (lastScale (U * (V * μ)⁻¹)))
      (borderChar ε
        (fun i => (U⁻¹ : Rˣ) * (augWeight (μ : R) U V (m + 1)).mA.map ε i (Fin.last m))
        (fun j => -(((V * μ)⁻¹ : Rˣ) *
          (augWeight (μ : R) U V (m + 1)).mH.map ε (Fin.last m) j))) := by
  set A := (augWeight (μ : R) U V (m + 1)).mA.map ε with hA
  set H := (augWeight (μ : R) U V (m + 1)).mH.map ε with hH
  set g : R := (((V * μ)⁻¹ : Rˣ) : R) with hg'
  set U' : R := ((U⁻¹ : Rˣ) : R) with hU'
  have hU : (U : R) * U' = 1 := U.mul_inv
  have hg : (V : R) * μ * g = 1 := by rw [hg', ← Units.val_mul, Units.mul_inv]
  obtain ⟨hχ, hχ'⟩ := scale_inv μ U V
  rw [← hg'] at hχ
  rw [← hU'] at hχ'
  generalize U * (V * μ)⁻¹ = χ at hχ hχ' ⊢
  set u : Fin (m + 1) → R := fun i => U' * A i (Fin.last m) with hu
  set w : Fin (m + 1) → R := fun j => -(g * H (Fin.last m) j) with hw
  set ε' := borderChar ε u w with hε'
  have hε : ε'.comp cordEmb = ε := borderChar_comp_cordEmb ..
  set L := t.L.map ε with hL
  set N := t.R'.map ε with hN
  have hLA : H = L * A := h.left
  have hHN : A = H * N := h.right
  have hu' : toLastVal ε' = u := toLastVal_borderChar ..
  have hw' : fromLastVal ε' = w := fromLastVal_borderChar ..
  have hu1 : ∀ i, u i = U' * A i (Fin.last m) := fun _ => rfl
  have hw1 : ∀ j, w j = -(g * H (Fin.last m) j) := fun _ => rfl
  have hLu : ∀ i, (L *ᵥ u) i = U' * H i (Fin.last m) := fun i => by
    rw [hLA]
    simp [hu, Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
  have hwN : ∀ j, (w ᵥ* N) j = -(g * A (Fin.last m) j) := fun j => by
    rw [hHN]
    simp [hw, Matrix.mul_apply, Matrix.vecMul, dotProduct, Finset.sum_neg_distrib, Finset.mul_sum,
      mul_assoc]
  have hr : (fun j => -(μ : R) * w j) ᵥ* N = fun j => (μ : R) * (g * A (Fin.last m) j) := by
    ext j
    have : (fun j => -(μ : R) * w j) = -(μ : R) • w := rfl
    rw [this, Matrix.smul_vecMul, Pi.smul_apply, hwN, smul_eq_mul]
    ring
  have hAkk : A (Fin.last m) (Fin.last m) = 1 - (V : R) * μ := by
    simp [hA, Weight.mA, augWeight]
  have hHkk : H (Fin.last m) (Fin.last m) = (U : R) - μ := by
    simp [hH, Weight.mH, augWeight]
  have hne : ∀ x : Fin (m + 1), x.castSucc ≠ Fin.last (m + 1) := fun x =>
    (Fin.castSucc_lt_last x).ne
  have hcast : ∀ {a b : Fin (m + 1)}, a ≠ b → a.castSucc ≠ b.castSucc := fun hab =>
    (Fin.castSucc_injective _).ne hab
  have hAk : ∀ {a : Fin (m + 1)} (ha : a ≠ Fin.last m),
      A a (Fin.last m) = ε (FreeAlgebra.ι R ⟨(a, Fin.last m), ha⟩) ∧
      H a (Fin.last m) = U * ε (FreeAlgebra.ι R ⟨(a, Fin.last m), ha⟩) := fun ha => by
    simp [hA, hH, Weight.mA, Weight.mH, augWeight, weighted, ha, Fin.lt_last_iff_ne_last]
  have hkA : ∀ {b : Fin (m + 1)} (hb : Fin.last m ≠ b),
      A (Fin.last m) b = -(V * μ) * ε (FreeAlgebra.ι R ⟨(Fin.last m, b), hb⟩) ∧
      H (Fin.last m) b = -(μ : R) * ε (FreeAlgebra.ι R ⟨(Fin.last m, b), hb⟩) := fun hb => by
    simp [hA, hH, Weight.mA, Weight.mH, augWeight, weighted, hb, (Fin.le_last _).not_gt]
  refine ⟨?_, Matrix.ext fun i j => ?_, Matrix.ext fun i j => ?_⟩
  · ext ⟨⟨i, j⟩, hij⟩
    simp only [Function.comp_apply, AlgHom.comp_apply, eval_phi_mul_swapTwist_mul_scaleTwist]
    have hcord : ∀ {a b : Fin (m + 1)} (hab : a ≠ b),
        ε' (T.φ (FreeAlgebra.ι R ⟨(a.castSucc, b.castSucc), hcast hab⟩)) =
          ε (FreeAlgebra.ι R ⟨(a, b), hab⟩) := fun hab => by
      rw [← cordEmb_ι ⟨(_, _), hab⟩, hT.eval_cord, hε, ← AlgHom.comp_apply, h.fix]
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact absurd rfl hij
      | cast b =>
        by_cases hb : b = Fin.last m
        · subst hb
          rw [swapVal_pq castSucc_last_ne.symm hij]
          simp [lastScale, hχ, hT.eval_to_last, hε, ← hL, hu', hLu, hHkk]
          simp [hε', borderChar, hw1, hHkk]
          linear_combination (g * ((U : R) - μ)) * hU
        · rw [swapVal_left_p castSucc_last_ne.symm hij (hcast (Ne.symm hb)), map_sub, map_mul,
            map_sub, map_mul, hcord (Ne.symm hb), hT.eval_to_last, hT.eval_from_last, hε, ← hL,
            ← hN, hu', hw', hLu, hwN, hHkk, (hkA (Ne.symm hb)).1]
          simp [lastScale, hχ, hε', borderChar, hw1, hkA (Ne.symm hb)]
          linear_combination
            g * ε (FreeAlgebra.ι R ⟨(Fin.last m, b), Ne.symm hb⟩) * ((μ : R) - U) * hU +
            g * ε (FreeAlgebra.ι R ⟨(Fin.last m, b), Ne.symm hb⟩) * (U * U') *
              ((μ : R) - U) * hg
    | cast a =>
      induction j using Fin.lastCases with
      | last =>
        by_cases ha : a = Fin.last m
        · subst ha
          rw [swapVal_qp castSucc_last_ne.symm hij]
          simp [lastScale, hχ', hT.eval_from_last, hε, ← hN, hw', hwN, hAkk]
          simp [hε', borderChar, hu1, hAkk]
          linear_combination (1 - (V : R) * μ) * U' * hg
        · rw [swapVal_right_p castSucc_last_ne.symm hij (hcast ha), map_sub, map_mul, map_sub,
            map_mul, hcord ha, hT.eval_to_last, hT.eval_from_last, hε, ← hL, ← hN, hu', hw', hLu,
            hwN, hAkk, (hAk ha).2]
          simp [lastScale, hχ', hε', borderChar, hu1, hAk ha]
          linear_combination
            U' * ε (FreeAlgebra.ι R ⟨(a, Fin.last m), ha⟩) * (1 - (V : R) * μ) * ((V : R) * μ * g) *
              hU + U' * ε (FreeAlgebra.ι R ⟨(a, Fin.last m), ha⟩) * (1 - (V : R) * μ) * hg
      | cast b =>
        have hab : a ≠ b := fun e => hij (by rw [e])
        have hv : ε' (FreeAlgebra.ι R ⟨(a.castSucc, b.castSucc), hij⟩) =
            ε (FreeAlgebra.ι R ⟨(a, b), hab⟩) := by
          simp [hε', borderChar, hab]
        by_cases hb : b = Fin.last m
        · subst hb
          rw [swapVal_right_q castSucc_last_ne.symm hij (hne a), hv, hT.eval_to_last, hε, ← hL,
            hu', hLu, (hAk hab).2]
          simp [lastScale]
          linear_combination ε (FreeAlgebra.ι R ⟨(a, Fin.last m), hab⟩) * hU
        · by_cases ha : a = Fin.last m
          · subst ha
            rw [swapVal_left_q castSucc_last_ne.symm hij (hne b).symm, hv, hT.eval_from_last, hε,
              ← hN, hw', hwN, (hkA hab).1]
            simp [lastScale]
            linear_combination ε (FreeAlgebra.ι R ⟨(Fin.last m, b), hab⟩) * hg
          · rw [swapVal_away castSucc_last_ne.symm hij (hne a) (hcast ha) (hne b) (hcast hb), hv,
              hcord hab]
            simp [lastScale]
  · rw [hT.eval_left ε' castSucc_last_ne.symm (lastScale χ), mA_map_eq_border, mH_map_eq_border,
      hε, ← hL, ← hA, ← hH, Matrix.mul_assoc, Matrix.mul_assoc, addStrand_mul_border,
      Matrix.diagonal_mul, swapMat_mul_apply, hT.eval_to_last, hε, ← hL, hu', hw', hLu, hHkk,
      ← hLA]
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last =>
        simp [lastScale, hχ, hLu, hHkk]
        linear_combination -(g * (V * μ) * ((U : R) - μ)) * hU - ((U : R) - μ) * hg
      | cast b =>
        simp [lastScale, hχ, hw1]
        linear_combination (g * H (Fin.last m) b * (g * (V * μ)) * ((U : R) - μ)) * hU +
          (g * H (Fin.last m) b) * ((U : R) - μ) * hg
    | cast a =>
      by_cases ha : a = Fin.last m
      · subst ha
        induction j using Fin.lastCases with
        | last =>
          simp [lastScale, hu1, hAkk]
          linear_combination (1 - (V : R) * μ) * hU
        | cast b =>
          simp [lastScale, hw1]
          linear_combination -(H (Fin.last m) b) * hg
      · induction j using Fin.lastCases with
        | last =>
          simp [lastScale, swap_castSucc' ha, hLu]
          simp [hu1, hAk ha, mul_left_comm]
        | cast b => simp [lastScale, swap_castSucc' ha]
  · rw [hT.eval_right ε' castSucc_last_ne.symm (lastScale χ), mA_map_eq_border, mH_map_eq_border,
      hε, ← hN, ← hA, ← hH, ← Matrix.mul_assoc, ← Matrix.mul_assoc, border_mul_addStrand,
      Matrix.mul_diagonal, mul_swapMat_apply, hT.eval_from_last, hε, ← hN, hu', hw', hr, hwN, hAkk,
      ← hHN]
    induction j using Fin.lastCases with
    | last =>
      induction i using Fin.lastCases with
      | last =>
        simp [lastScale, hχ', hAkk]
        linear_combination -((1 - (V : R) * μ) * (g * (V * μ))) * hU - (1 - (V : R) * μ) * hg
      | cast a =>
        simp [lastScale, hχ', hu1]
        linear_combination -(A a (Fin.last m) * U' * (1 - (V : R) * μ) * (g * (V * μ))) * hU -
          A a (Fin.last m) * U' * (1 - (V : R) * μ) * hg
    | cast b =>
      by_cases hb : b = Fin.last m
      · subst hb
        induction i using Fin.lastCases with
        | last =>
          simp [lastScale, hw1, hHkk]
          linear_combination ((U : R) - μ) * hg
        | cast a =>
          simp [lastScale, hu1]
          linear_combination -(A a (Fin.last m)) * hU
      · induction i using Fin.lastCases with
        | last =>
          simp [lastScale, swap_castSucc' hb]
          simp [hw1, hkA (Ne.symm hb)]
          ring
        | cast a => simp [lastScale, swap_castSucc' hb]

end KnotContact
