/-
The powers of the dot on a strand of categorified quantum `sl_m` are independent.
-/
import Canon.Lemmas.FoamCategories.Sl2.FoamModel.Evaluation
import Canon.Lemmas.FoamCategories.Sl2.SkewHoweRelations

/-!
# Powers of dots

On the colourings of a rung labelled `1` its dot acts as the variable of the pigment that moves
along the rung, and this variable is transcendental. So the powers of the dot are independent as
foams, and with them those of the dot on `E_i 1_λ` in categorified quantum `sl_m`.

* `FurtherTheory.DotPowers.aeval_rungDot_mem_foamIdeal_iff`: no polynomial in the dot of a rung
  vanishes.
* `FurtherTheory.DotPowers.aeval_dot_mem_ideal_iff`: no polynomial in the dot on `E_i 1_λ` vanishes.
* `FurtherTheory.DotPowers.smul_one_notMem_ideal`: no multiple of the identity of a word vanishes.
-/

namespace FurtherTheory.DotPowers

open FoamCat.Sl2 Colouring PresentedBicategory Polynomial

variable {m : ℕ} {K : Type*} [Field K] {x : Bool → K} {B : Option (Labels m)} {R : Colouring m}
  {a b : Step m} {p q : Bool}

/-- Polynomials in the dot of a rung act as their values at the variable of the pigment that moves
along the rung. -/
theorem pathOp_aeval_rungDot (hp : CanMove a p R) (hR : fits B R) (f : ℤ[X]) :
    pathOp ℤ (genOp x) (aeval (foamCell B [] (.rungDot a) []) f)
        (Finsupp.single [move a p R, R] 1) =
      f.eval₂ (Int.castRingHom K) (x p) • Finsupp.single [move a p R, R] 1 := by
  rw [← algebraMap_int_eq, ← aeval_def]
  have h1 : pathOp ℤ (genOp x) (foamCell B [] (.rungDot a) []) (Finsupp.single [move a p R, R] 1) =
      x p • Finsupp.single [move a p R, R] 1 := by
    have hs : IsPath fits rungMove B ([] ++ (Piece.rungDot a : Piece m _ _).dom ++ [])
        [move a p R, R] := ⟨isChain_single_iff.2 ⟨p, R, hp, rfl⟩, R, rfl, hR⟩
    rw [pathOp_foamCell _ hs]
    exact labelOp_rungDot (pre := []) (post := []) hp rfl rfl rfl
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add, LinearMap.add_apply, hf, hg, add_smul]
  | monomial n r =>
    have hn : pathOp ℤ (genOp x) (foamCell B [] (.rungDot a) [] ^ n)
        (Finsupp.single [move a p R, R] 1) = x p ^ n • Finsupp.single [move a p R, R] 1 := by
      induction n with
      | zero => simp [pathOp_one]
      | succ n ih =>
        rw [pow_succ', pathOp_mul, LinearMap.comp_apply, h1, map_smul, ih, smul_smul, ← pow_succ']
    rw [aeval_monomial, aeval_monomial, ← Algebra.smul_def, ← Algebra.smul_def, map_smul,
      LinearMap.smul_apply, hn, smul_assoc]

/-- The variable of a pigment satisfies no polynomial equation with integral coefficients. -/
theorem eq_zero_of_eval₂_genericVar {f : ℤ[X]} (p : Bool)
    (h : f.eval₂ (Int.castRingHom (RatFunc ℚ)) (genericVar p) = 0) : f = 0 := by
  obtain ⟨q, hq, hd⟩ : ∃ q : ℚ[X], genericVar p = algebraMap ℚ[X] (RatFunc ℚ) q ∧
      q.natDegree = 1 := by
    cases p
    · exact ⟨-Polynomial.X, by simp [genericVar, RatFunc.algebraMap_X], by simp⟩
    · exact ⟨Polynomial.X, by simp [genericVar, RatFunc.algebraMap_X], by simp⟩
  have hc : f.eval₂ (Int.castRingHom ℚ[X]) q = (f.map (Int.castRingHom ℚ)).comp q := by
    rw [Polynomial.comp, eval₂_map]
    exact congrArg (fun φ => eval₂ φ _ f) (RingHom.ext_int _ _)
  have hh := hom_eval₂ f (Int.castRingHom ℚ[X]) (algebraMap ℚ[X] (RatFunc ℚ)) q
  rw [RingHom.ext_int ((algebraMap ℚ[X] (RatFunc ℚ)).comp (Int.castRingHom ℚ[X]))
    (Int.castRingHom (RatFunc ℚ)), ← hq, h, hc] at hh
  rcases comp_eq_zero_iff.1 ((map_eq_zero_iff _ (RatFunc.algebraMap_injective ℚ)).1 hh) with
    hh | ⟨-, hh⟩
  · exact (Polynomial.map_eq_zero_iff (Int.castRingHom ℚ).injective_int).1 hh
  · rw [hh, natDegree_C] at hd
    exact absurd hd zero_ne_one

/-- Over labels that allow a rung there is a colouring with a pigment that can move along it. -/
theorem exists_canMove {ℓ : Labels m} (hs : ℓ a.source ≠ 0) (ht : ℓ a.target ≠ 2) :
    ∃ R : Colouring m, fits (some ℓ) R ∧ CanMove a true R := by
  refine ⟨fun c s => if s = a.target then !c && decide (ℓ s = 1) else
    if c then decide (ℓ s ≠ 0) else decide (ℓ s = 2), ?_, ?_, ?_⟩
  · simp only [fits, Option.some.injEq]
    funext s
    refine Fin.ext ?_
    simp only [labels_val, number]
    by_cases h : s = a.target
    · subst h
      generalize ℓ a.target = n at ht
      fin_cases n <;> simp_all
    · generalize ℓ s = n
      fin_cases n <;> simp [h]
  · simp [a.source_ne_target, hs]
  · simp

/-- The powers of the dot of a rung are independent as foams. -/
theorem aeval_rungDot_mem_foamIdeal_iff {ℓ : Labels m} (hs : ℓ a.source ≠ 0) (ht : ℓ a.target ≠ 2)
    {f : ℤ[X]} : aeval (foamCell (some ℓ) [] (.rungDot a) []) f ∈
      foamIdeal (some ℓ) [.single a] [.single a] ↔ f = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  obtain ⟨R, hR, hp⟩ := exists_canMove hs ht
  have e := pathOp_eq_zero_of_mem_ideal_relations genericVar_ne genericVar_add h
    (Finsupp.single_mem_supported (RatFunc ℚ) 1 (show [move a true R, R] ∈
      {s | IsPath fits rungMove (some ℓ) [.single a] s} from
        ⟨isChain_single_iff.2 ⟨true, R, hp, rfl⟩, R, rfl, hR⟩))
  rw [pathOp_aeval_rungDot hp hR, Finsupp.smul_single, Finsupp.single_eq_zero, smul_eq_mul,
    mul_one] at e
  exact eq_zero_of_eval₂_genericVar true e

/-- Two rungs have a colouring if pigments can move along them one after the other. -/
theorem isPath_pair (hp : CanMove a p (move b q R)) (hq : CanMove b q R) (hR : fits B R) :
    IsPath fits rungMove B [.single a, .single b] [move a p (move b q R), move b q R, R] :=
  ⟨⟨_, _, _, rfl, ⟨p, hp, rfl⟩, _, _, _, rfl, ⟨q, hq, rfl⟩, R, rfl⟩, R, rfl, hR⟩

/-- The dots of two rungs act as the variables of the pigments that move along them. -/
theorem pathOp_rungDot_pair (hp : CanMove a p (move b q R)) (hq : CanMove b q R) (hR : fits B R) :
    pathOp ℤ (genOp x) (foamCell B [] (.rungDot a) [.single b] -
        foamCell B [.single a] (.rungDot b) [])
      (Finsupp.single [move a p (move b q R), move b q R, R] 1) =
      (x p - x q) • Finsupp.single [move a p (move b q R), move b q R, R] 1 := by
  have hs := isPath_pair hp hq hR
  rw [map_sub, LinearMap.sub_apply, sub_smul]
  exact congrArg₂ _ ((pathOp_foamCell (u := []) (v := [.single b]) (.rungDot a) hs).trans
      (labelOp_rungDot (pre := []) (post := [R]) hp rfl rfl rfl))
    ((pathOp_foamCell (u := [.single a]) (v := []) (.rungDot b) hs).trans
      (labelOp_rungDot (pre := [move a p (move b q R)]) (post := []) hq rfl rfl rfl))

section Quantum

variable {lam : Fin (m - 1) → ℤ} {i : Fin (m - 1)}

/-- The dot on `E_i` between two words goes to minus the dot on the rung between their ladders. -/
theorem uFoamImage_dot (B : Option (Labels m)) (u v : List (Step m)) :
    uFoamImage B (KacMoody.gen ℤ (slRoot m) lam u (KacMoody.Gen.dot i) v) =
      -foamCell B (singles u) (.rungDot (upStep i)) (singles v) := by
  rw [uFoamImage, AlgHom.comp_apply, KacMoody.gen, subst_ι]
  refine Eq.trans (congrArg (foamImage B) ?_) (foamImage_dot lam i)
  simp [KacMoody.imgUA, KacMoody.gen, KacMoody.Gen.dot]

/-- **The powers of the dot on `E_i 1_λ` are independent** in categorified quantum `sl_m`, for a
weight of labels that allow `E_i`. -/
theorem aeval_dot_mem_ideal_iff {ℓ : Labels m} (hℓ : IsOver (some ℓ) lam)
    (hs : ℓ (upStep i).source ≠ 0) (ht : ℓ (upStep i).target ≠ 2) {f : ℤ[X]} :
    aeval (KacMoody.gen ℤ (slRoot m) lam [] (KacMoody.Gen.dot i) []) f ∈
      KacMoody.U.rel (slRoot m) (slCoroot m) ℤ (slQ ℤ m) (slBubble ℤ m) lam [upStep i] [upStep i] ↔
        f = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  have e := uFoamImage_mem_foamIdeal hℓ h
  have hn : aeval (-foamCell (some ℓ) [] (.rungDot (upStep i)) []) f =
      aeval (foamCell (some ℓ) [] (.rungDot (upStep i)) []) (f.comp (-Polynomial.X)) := by
    rw [aeval_comp, map_neg, aeval_X]
  rw [← aeval_algHom_apply, uFoamImage_dot, show singles ([] : List (Step m)) = [] from rfl,
    hn] at e
  have h0 := (aeval_rungDot_mem_foamIdeal_iff hs ht).1 e
  rw [← comp_neg_X_comp_neg_X f, h0, zero_comp]

/-- No multiple of the identity of a word vanishes in categorified quantum `sl_m` if its ladder has
a colouring. -/
theorem smul_one_notMem_ideal (hB : IsOver B lam) {w : List (Step m)} {s : List (Colouring m)}
    (hs : IsPath fits rungMove B (singles w) s) {n : ℤ} (hn : n ≠ 0) :
    n • (1 : UCell m) ∉
      KacMoody.U.rel (slRoot m) (slCoroot m) ℤ (slQ ℤ m) (slBubble ℤ m) lam w w := fun h => by
  have e := uFoamImage_mem_foamIdeal hB h
  rw [map_smul, map_one] at e
  exact smul_one_notMem_relations hs hn e

/-- No multiple of the difference of the dots on two strands vanishes in categorified quantum `sl_m`
if different pigments can move along their rungs. -/
theorem smul_dots_notMem_ideal {j : Fin (m - 1)} (hB : IsOver B lam)
    (hp : CanMove (upStep i) p (move (upStep j) (!p) R)) (hq : CanMove (upStep j) (!p) R)
    (hR : fits B R) {n : ℤ} (hn : n ≠ 0) :
    n • (KacMoody.gen ℤ (slRoot m) lam [] (KacMoody.Gen.dot i) [upStep j] -
      KacMoody.gen ℤ (slRoot m) lam [upStep i] (KacMoody.Gen.dot j) [] : UCell m) ∉
      KacMoody.U.rel (slRoot m) (slCoroot m) ℤ (slQ ℤ m) (slBubble ℤ m) lam
        [upStep i, upStep j] [upStep i, upStep j] := fun h => by
  have e := uFoamImage_mem_foamIdeal hB h
  rw [map_smul, map_sub, uFoamImage_dot, uFoamImage_dot, neg_sub_neg, ← neg_sub, smul_neg] at e
  have e1 := pathOp_eq_zero_of_mem_ideal_relations genericVar_ne genericVar_add (neg_mem e)
    (Finsupp.single_mem_supported (RatFunc ℚ) 1 (isPath_pair hp hq hR))
  rw [neg_neg, map_smul, LinearMap.smul_apply] at e1
  erw [pathOp_rungDot_pair hp hq hR] at e1
  rw [← smul_assoc, Finsupp.smul_single, Finsupp.single_eq_zero, smul_eq_mul, mul_one,
    smul_eq_zero] at e1
  refine e1.elim hn fun e2 => genericVar_ne ?_
  cases p
  · exact sub_eq_zero.1 e2
  · exact (sub_eq_zero.1 e2).symm

end Quantum

end FurtherTheory.DotPowers
