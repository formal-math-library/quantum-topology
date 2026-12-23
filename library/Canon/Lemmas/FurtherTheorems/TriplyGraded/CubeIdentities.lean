import Canon.Lemmas.KhovanovRozansky.Rasmussen.Differentials
import Canon.FurtherTheorems.TriplyGraded

/-!
# The two differentials of the cube of resolutions with the variable `a`
-/

namespace FurtherTheorems.TriplyGraded

open KhovanovRozansky KhovanovRozansky.Rasmussen

section General

variable {L m : ℕ} (p : Fin L → Fin (m - 1)) (b : Fin L → Bool) {A : Type*} [CommRing A]
  (x : Mark L m → A)

/-- The coefficients of the differential of the cube. -/
theorem cubeDiff_apply (u : Cube L m A) (ε : Fin L → Bool) (I : Finset (Mark L m)) :
    cubeDiff p b x u ε I = ∑ j, if ε j = b j then
      (-1) ^ (Finset.univ.filter fun l => l < j ∧ ε l).card *
        (if decide (toLex (j.succ, rightPos (p j)) ∈ I) = b j then 1
          else x (toLex (j.castSucc, leftPos (p j))) - x (toLex (j.succ, rightPos (p j)))) *
        u (Function.update ε j (!b j)) I
    else 0 :=
  rfl

end General

section Word

variable {m : ℕ} (w : List (Fin (m - 1) × Bool)) {A : Type*} [CommRing A] (a : A)
  (x : KhovanovRozansky.Rasmussen.Mark w → A)

/-- For the potential `x` the first coefficient of a wide edge is one. -/
theorem wideEdgeU₁_zero (x₁ x₂ x₃ x₄ : A) : wideEdgeU₁ 0 x₁ x₂ x₃ x₄ = 1 := by
  simp [wideEdgeU₁, powerSumPoly, Polynomial.evalSubFactor, Polynomial.powSubPowFactor]

/-- For the potential `x` the second coefficient of a wide edge is zero. -/
theorem wideEdgeU₂_zero (x₁ x₂ x₃ x₄ : A) : wideEdgeU₂ 0 x₁ x₂ x₃ x₄ = 0 := by
  simp only [wideEdgeU₂, powerSumPoly, Polynomial.evalSubFactor, zero_add,
    Polynomial.dickson_one, Polynomial.eval_X]
  rw [Polynomial.sum_C_index (by simp)]
  simp [Polynomial.powSubPowFactor]

/-- The Koszul pairs are Rasmussen's for the potential `x`, with the first entries multiplied by
`a`. -/
theorem koszulPair_eq_rowPair (ε : Fin w.length → Bool) (r : KhovanovRozansky.Rasmussen.Mark w) :
    koszulPair (fun j => (w.get j).1) a x ε r =
      (a * (rowPair 0 w x ε r).1, (rowPair 0 w x ε r).2) := by
  obtain ⟨⟨l, s⟩, rfl⟩ := toLex.surjective r
  induction l using Fin.cases with
  | zero =>
    rw [rowPair_zero]
    simp [koszulPair, arcRow, arcPoly]
  | succ j =>
    rw [rowPair_succ]
    have h : koszulPair (fun j => (w.get j).1) a x ε (toLex (j.succ, s)) =
      if s = leftPos (w.get j).1 then
        (a, x (below w j (leftPos (w.get j).1)) + x (below w j (rightPos (w.get j).1)) -
          x (above w j (rightPos (w.get j).1)) - x (above w j (leftPos (w.get j).1)))
      else if s = rightPos (w.get j).1 then
        (0, if ε j then
          (x (above w j (leftPos (w.get j).1)) - x (below w j (rightPos (w.get j).1))) *
          (x (below w j (rightPos (w.get j).1)) - x (above w j (rightPos (w.get j).1)))
          else x (below w j (rightPos (w.get j).1)) - x (above w j (rightPos (w.get j).1)))
      else (a, x (below w j s) - x (above w j s)) := rfl
    rw [h]
    split_ifs <;> simp_all [firstRow, secondRow, arcRow, arcPoly, wideEdgeU₁_zero, wideEdgeU₂_zero]

/-- The differential of the factorizations is the sum of Rasmussen's two horizontal differentials
for the potential `x`, the second one multiplied by `a`. -/
theorem factorizationDiff_eq :
    factorizationDiff (fun j => (w.get j).1) a x = dPlus 0 w x + a • dMinus 0 w x := by
  refine LinearMap.ext fun u => funext fun ε => funext fun I => ?_
  rw [LinearMap.add_apply, LinearMap.smul_apply]
  change wedge (fun r => (koszulPair _ a x ε r).1) (u ε) I +
      contract (fun r => (koszulPair _ a x ε r).2) (u ε) I =
    dPlus 0 w x u ε I + a * dMinus 0 w x u ε I
  rw [wedge_apply, dMinus_coeff, Finset.mul_sum, add_comm]
  congr 1
  · simp only [koszulPair_eq_rowPair]
    rfl
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [koszulPair_eq_rowPair]
    ring

/-- The differential between the resolutions is Rasmussen's vertical differential up to signs. -/
theorem dVert_eq (u : CubeSpace w A) (ε : Fin w.length → Bool)
    (I : Finset (KhovanovRozansky.Rasmussen.Mark w)) :
    dVert w x u ε I =
      (-1) ^ I.card * cubeDiff (fun j => (w.get j).1) (fun j => !(w.get j).2) x u ε I := by
  rw [dVert_apply, cubeDiff_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : ε j = !(w.get j).2
  · rw [if_pos h, if_pos h, pow_add, wideBefore, vertFactor, Bool.not_not]
    by_cases h1 : decide (secondMark w j ∈ I) = (w.get j).2
    · rw [if_pos h1, if_neg]
      · simp only [chiFactor]
        rw [← mul_assoc, ← mul_assoc]
        rfl
      · change ¬ decide (secondMark w j ∈ I) = _
        rw [h1]
        exact Bool.self_ne_not _
    · rw [if_neg h1, if_pos]
      · rw [← mul_assoc, ← mul_assoc]
      · exact Bool.eq_not_of_ne h1
  · rw [if_neg h, if_neg h, mul_zero]

end Word

section General

variable {m : ℕ} {A : Type*} [CommRing A]

/-- What holds for the crossings of every braid word, with generators and inverses exchanged, holds
for all crossings. -/
theorem forall_crossings {motive : ∀ L : ℕ, (Fin L → Fin (m - 1)) → (Fin L → Bool) → Prop}
    (h : ∀ w : List (Fin (m - 1) × Bool),
      motive w.length (fun j => (w.get j).1) fun j => !(w.get j).2)
    {L : ℕ} (p : Fin L → Fin (m - 1)) (b : Fin L → Bool) : motive L p b := by
  have key : ∀ q : Σ n, Fin n → Fin (m - 1) × Bool,
      motive q.1 (fun j => (q.2 j).1) fun j => !(q.2 j).2 := fun q => by
    obtain ⟨w, rfl⟩ := List.equivSigmaTuple.surjective q
    exact h w
  simpa using key ⟨L, fun j => (p j, !b j)⟩

variable {L : ℕ} (p : Fin L → Fin (m - 1)) (b : Fin L → Bool) (a : A) (x : Mark L m → A)

/-- The differential of the factorizations squares to zero. -/
theorem factorizationDiff_comp_self :
    factorizationDiff p a x ∘ₗ factorizationDiff p a x = 0 := by
  refine forall_crossings (motive := fun L p _ => ∀ x : Mark L m → A,
    factorizationDiff p a x ∘ₗ factorizationDiff p a x = 0) (fun w x => ?_) p (fun _ => true) x
  have h := dPlus_comp_dMinus_add 0 w x
  rw [factorizationDiff_eq, LinearMap.comp_add, LinearMap.add_comp, LinearMap.add_comp,
    dPlus_comp_dPlus, LinearMap.comp_smul, LinearMap.comp_smul, LinearMap.smul_comp,
    LinearMap.smul_comp, dMinus_comp_dMinus, smul_zero, smul_zero, add_zero, zero_add, ← smul_add,
    add_comm, h, smul_zero]

/-- The differential of the cube commutes with the multiplication by a function of the sets. -/
theorem cubeDiff_mul (c : Finset (Mark L m) → A) (u : Cube L m A) :
    cubeDiff p b x (fun ε I => c I * u ε I) = fun ε I => c I * cubeDiff p b x u ε I := by
  funext ε I
  rw [cubeDiff_apply, cubeDiff_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring

/-- The differential of the factorizations changes the parity of the exterior degree. -/
theorem factorizationDiff_sign (u : Cube L m A) :
    factorizationDiff p a x (fun ε I => (-1) ^ I.card * u ε I) =
      -fun ε I => (-1) ^ I.card * factorizationDiff p a x u ε I := by
  funext ε I
  change wedge _ (fun I => (-1) ^ I.card * u ε I) I +
      contract _ (fun I => (-1) ^ I.card * u ε I) I =
    -((-1) ^ I.card * (wedge _ (u ε) I + contract _ (u ε) I))
  rw [wedge_apply, wedge_apply, contract_coeff, contract_coeff, mul_add, neg_add, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun r hr => ?_
    rw [← Finset.card_erase_add_one hr, pow_succ]
    ring
  · refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.card_insert_of_notMem (Finset.mem_compl.1 hr), pow_succ]
    ring

/-- The differential between the resolutions squares to zero. -/
theorem cubeDiff_comp_self : cubeDiff p b x ∘ₗ cubeDiff p b x = 0 := by
  refine forall_crossings (motive := fun L p b => ∀ x : Mark L m → A,
    cubeDiff p b x ∘ₗ cubeDiff p b x = 0) (fun w x => ?_) p b x
  refine LinearMap.ext fun u => funext fun ε => funext fun I => ?_
  have h := congrFun (congrFun (LinearMap.congr_fun (dVert_comp_dVert w x) u) ε) I
  have h1 : dVert w x u = fun ε I => (-1) ^ I.card *
      cubeDiff (fun j => (w.get j).1) (fun j => !(w.get j).2) x u ε I :=
    funext fun ε => funext fun I => dVert_eq w x u ε I
  rw [LinearMap.comp_apply, h1, dVert_eq, cubeDiff_mul, ← mul_assoc, ← mul_pow] at h
  simpa using h

/-- The two differentials commute. -/
theorem cubeDiff_comp_factorizationDiff :
    cubeDiff p b x ∘ₗ factorizationDiff p a x = factorizationDiff p a x ∘ₗ cubeDiff p b x := by
  refine forall_crossings (motive := fun L p b => ∀ x : Mark L m → A,
    cubeDiff p b x ∘ₗ factorizationDiff p a x = factorizationDiff p a x ∘ₗ cubeDiff p b x)
    (fun w x => ?_) p b x
  refine LinearMap.ext fun u => funext fun ε => funext fun I => ?_
  have h : dVert w x ∘ₗ factorizationDiff (fun j => (w.get j).1) a x +
      factorizationDiff (fun j => (w.get j).1) a x ∘ₗ dVert w x = 0 := by
    have h1 := dVert_comp_dPlus_add 0 w x
    have h2 := dVert_comp_dMinus_add 0 w x
    rw [factorizationDiff_eq, LinearMap.comp_add, LinearMap.add_comp, LinearMap.comp_smul,
      LinearMap.smul_comp, add_add_add_comm, h1, ← smul_add, h2, smul_zero, add_zero]
  have h0 := congrFun (congrFun (LinearMap.congr_fun h u) ε) I
  have h1 : dVert w x u = fun ε I => (-1) ^ I.card *
      cubeDiff (fun j => (w.get j).1) (fun j => !(w.get j).2) x u ε I :=
    funext fun ε => funext fun I => dVert_eq w x u ε I
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, h1,
    factorizationDiff_sign, Pi.add_apply, Pi.add_apply, dVert_eq] at h0
  have h3 := congrArg ((-1 : A) ^ I.card * ·) h0
  have h4 : ((-1 : A) ^ I.card) * (-1) ^ I.card = 1 := by rw [← mul_pow]; simp
  simp only [LinearMap.zero_apply, Pi.zero_apply, mul_zero, mul_add, ← mul_assoc, h4, one_mul,
    Pi.neg_apply, mul_neg] at h3
  exact add_neg_eq_zero.1 h3

end General

end FurtherTheorems.TriplyGraded
