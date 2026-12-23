import Canon.Lemmas.QuantumAffine.Borel.TensorSeparation
import Canon.Lemmas.QuantumAffine.CategoryO.Triangular
import Canon.Lemmas.QuantumGroup.QuantumAffine.LoweringSimple
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# The Cartan part of the Borel algebra

The module of lowering words modulo the radical gives, for any weight and any scalars `η_{i,r}`,
`r ≠ 0`, a linear form that is zero after a lowering mode and that the `k_i` and `h_{i,r}` multiply
by `q_i` to the weight and by `η_{i,r}`.  These forms tell the polynomials in the `k_i^{±1}` and the
`h_{i,r}`, `r ≠ 0`, apart, and on the Borel algebra they see a polynomial in the `k_i^{±1}` and the
`h_{i,r}`, `r ≥ 1`.

## Main statements

* `Published2.QuantumLoop.eq_zero_of_vacuumForm`: the forms separate the Cartan polynomials.
* `Published2.QuantumLoop.mem_cartanPos_of_mem_borel`: the Cartan polynomials in the Borel algebra.
-/

open Module QuantumGroup QuantumGroup.QuantumAffine QuantumGroup.QuantumAffine.CategoryO

namespace Published2.QuantumLoop

variable {I : Type} {C : CartanDatum I} {q : ℂˣ}

variable (C q) in
/-- The polynomials in the `k_i^{±1}` and the `h_{i,r}`, `r ≠ 0`. -/
noncomputable def cartanAll : Subalgebra ℂ (QuantumLoop C q) :=
  Algebra.adjoin ℂ ((Set.range fun p : ℤˣ × I => toLoop C q (k C q p.1 p.2)) ∪
    Set.range fun p : I × {r : ℤ // r ≠ 0} => toLoop C q (h C q p.1 p.2))

/-- The Cartan currents are polynomials in the `k_i^{±1}` and the `h_{i,r}`. -/
theorem phi_mem_cartanAll (s : ℤˣ) (i : I) (n : ℤ) :
    toLoop C q (phi C q s i n) ∈ cartanAll C q := by
  have hle : Algebra.adjoin ℂ (Set.range (fun p : ℤˣ × I => freeK p.1 p.2) ∪
      Set.range (fun p : I × {r : ℤ // r ≠ 0} => freeH p.1 p.2)) ≤
        (cartanAll C q).comap ((toLoop C q).comp (mk C q)) := Algebra.adjoin_le (by
    rintro _ (⟨p, rfl⟩ | ⟨p, rfl⟩)
    exacts [Algebra.subset_adjoin (.inl ⟨p, rfl⟩), Algebra.subset_adjoin (.inr ⟨p, rfl⟩)])
  exact hle (freePhi_mem_adjoin s i n)

section Form

variable [DecidableEq I] (wt : I → ℤ) (η : I → ℤ → ℂ)

variable (C q) in
/-- The action of the quantum loop algebra on the lowering words modulo the radical. -/
noncomputable def wordAction : QuantumLoop C q →ₐ[ℂ] End ℂ ((List (I × ℤ) →₀ ℂ) ⧸
    LoweringWord.radical C q wt η Finsupp.basisSingleOne) :=
  Loop.descend C q LoweringWord.toEnd LoweringWord.toEnd_cHalf

variable (C q) in
/-- The component at the empty word. -/
noncomputable def vacuumForm : ((List (I × ℤ) →₀ ℂ) ⧸
    LoweringWord.radical C q wt η Finsupp.basisSingleOne) →ₗ[ℂ] ℂ :=
  LoweringWord.coordBar

/-- The component at the empty word vanishes after a lowering mode. -/
theorem vacuumForm_xNeg (i : I) (r : ℤ) (z) :
    vacuumForm C q wt η (wordAction C q wt η (toLoop C q (x C q (-1) i r)) z) = 0 := by
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ z
  rw [wordAction, Loop.descend_toLoop, LoweringWord.toEnd_x, if_neg (by decide),
    Submodule.mkQ_apply, LoweringWord.lowerBar_mk]
  exact LoweringWord.coord_nil_lower i r y

/-- The `k_i^{±1}` multiply the component at the empty word. -/
theorem vacuumForm_k (s : ℤˣ) (i : I) (z) :
    vacuumForm C q wt η (wordAction C q wt η (toLoop C q (k C q s i)) z) =
      ((qPow C q i ^ ((s : ℤ) * wt i) : ℂˣ) : ℂ) * vacuumForm C q wt η z := by
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ z
  rw [wordAction, Loop.descend_toLoop, LoweringWord.toEnd_k]
  exact LoweringWord.coord_nil_kOp s i y

/-- The `h_{i,r}` multiply the component at the empty word. -/
theorem vacuumForm_h (i : I) (r : {r : ℤ // r ≠ 0}) (z) :
    vacuumForm C q wt η (wordAction C q wt η (toLoop C q (h C q i r)) z) =
      η i r * vacuumForm C q wt η z := by
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ z
  rw [wordAction, Loop.descend_toLoop, LoweringWord.toEnd, QuantumAffine.h, lift_mk, freeH,
    FreeAlgebra.lift_ι_apply]
  exact LoweringWord.coord_nil_imag i r y

/-- The monomials in the `k_i` multiply the component at the empty word. -/
theorem vacuumForm_kMonomial [Fintype I] (ν : I →₀ ℤ) (z) :
    vacuumForm C q wt η (wordAction C q wt η (toLoop C q (kMonomial C q ν : (QuantumAffine C q)ˣ))
      z) = ((∏ i, (qPow C q i ^ wt i) ^ ν i : ℂˣ) : ℂ) * vacuumForm C q wt η z := by
  induction ν using Finsupp.induction_linear generalizing z with
  | zero => simp
  | add a b ha hb =>
    simp only [kMonomial_add, Units.val_mul, map_mul, End.mul_apply, ha, hb, Finsupp.add_apply,
      zpow_add, Finset.prod_mul_distrib, mul_assoc]
  | single i n =>
    have hs : ∀ (s : ℤˣ) (m : ℕ) z, vacuumForm C q wt η (wordAction C q wt η
        (toLoop C q (k C q s i ^ m)) z) =
        (((qPow C q i ^ ((s : ℤ) * wt i)) ^ m : ℂˣ) : ℂ) * vacuumForm C q wt η z := by
      intro s m
      induction m with
      | zero => simp
      | succ m ih =>
        intro z
        rw [pow_succ, map_mul, map_mul, End.mul_apply, ih, vacuumForm_k, pow_succ, Units.val_mul,
          mul_assoc]
    rw [kMonomial_single, Finset.prod_eq_single i (fun j _ hj => by
      rw [Finsupp.single_eq_of_ne hj, zpow_zero]) (by simp), Finsupp.single_eq_same]
    obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
    · rw [zpow_natCast, Units.val_pow_eq_pow_val, zpow_natCast]
      exact (hs 1 m z).trans (by rw [Units.val_one, one_mul])
    · rw [zpow_neg, ← inv_zpow, zpow_natCast, Units.val_pow_eq_pow_val, zpow_neg, ← inv_zpow,
        zpow_natCast]
      exact (hs (-1) m z).trans (by rw [Units.val_neg, Units.val_one, neg_one_mul, zpow_neg])

end Form

open scoped IsMulCommutative in
variable (C q) in
/-- The value of a polynomial at the `h_{i,r}`, `r ≠ 0`. -/
noncomputable def hPoly : MvPolynomial (I × {r : ℤ // r ≠ 0}) ℂ →ₐ[ℂ] QuantumLoop C q :=
  haveI := Algebra.isMulCommutative_adjoin ℂ
    (s := Set.range fun p : I × {r : ℤ // r ≠ 0} => toLoop C q (h C q p.1 p.2))
    (Set.forall_mem_range.2 fun p => Set.forall_mem_range.2 fun p' =>
      map_h_comm (toLoop_cHalf_one C q) p.1 p'.1 p.2 p'.2)
  (Algebra.adjoin ℂ (Set.range fun p : I × {r : ℤ // r ≠ 0} =>
    toLoop C q (h C q p.1 p.2))).val.comp
    (MvPolynomial.aeval fun p => ⟨_, Algebra.subset_adjoin ⟨p, rfl⟩⟩)

/-- The value of a variable. -/
theorem hPoly_X (p : I × {r : ℤ // r ≠ 0}) :
    hPoly C q (MvPolynomial.X p) = toLoop C q (h C q p.1 p.2) := by
  simp [hPoly]

/-- The polynomials in the `h_{i,r}` multiply the component at the empty word by their values. -/
theorem vacuumForm_hPoly [DecidableEq I] (wt : I → ℤ) (η : I → ℤ → ℂ)
    (F : MvPolynomial (I × {r : ℤ // r ≠ 0}) ℂ) (z) :
    vacuumForm C q wt η (wordAction C q wt η (hPoly C q F) z) =
      MvPolynomial.eval (fun p => η p.1 p.2) F * vacuumForm C q wt η z := by
  induction F using MvPolynomial.induction_on generalizing z with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply,
      map_smul, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C, smul_eq_mul]
  | add F G hF hG => simp only [map_add, LinearMap.add_apply, hF, hG, add_mul]
  | mul_X F p hF =>
    rw [map_mul, map_mul, End.mul_apply, hF, hPoly_X, vacuumForm_h, map_mul, MvPolynomial.eval_X,
      mul_assoc]

variable [Fintype I] [DecidableEq I]

/-- A Cartan polynomial is a sum of monomials in the `k_i` times polynomials in the `h_{i,r}`. -/
theorem exists_eq_sum {u : QuantumLoop C q} (hu : u ∈ cartanAll C q) :
    ∃ F : (I → ℤ) →₀ MvPolynomial (I × {r : ℤ // r ≠ 0}) ℂ, u = ∑ ν ∈ F.support,
      toLoop C q (kWeight C q ν : QuantumAffine C q) * hPoly C q (F ν) := by
  classical
  let Λ : ((I → ℤ) →₀ MvPolynomial (I × {r : ℤ // r ≠ 0}) ℂ) →ₗ[ℂ] QuantumLoop C q :=
    Finsupp.lsum ℂ fun ν => (LinearMap.mulLeft ℂ
      (toLoop C q (kWeight C q ν : QuantumAffine C q))).comp (hPoly C q).toLinearMap
  have hΛ : ∀ ν G, Λ (Finsupp.single ν G) =
      toLoop C q (kWeight C q ν : QuantumAffine C q) * hPoly C q G := fun ν G => by simp [Λ]
  suffices h : ∀ u ∈ cartanAll C q, ∀ x ∈ LinearMap.range Λ, u * x ∈ LinearMap.range Λ by
    obtain ⟨F, hF⟩ := h u hu 1 ⟨Finsupp.single 0 1, by simp [hΛ, kWeight_zero]⟩
    exact ⟨F, by rw [← mul_one u, ← hF, Finsupp.lsum_apply]; rfl⟩
  intro u hu
  rw [cartanAll] at hu
  induction hu using Algebra.adjoin_induction with
  | mem u hu =>
    rintro _ ⟨F, rfl⟩
    induction F using Finsupp.induction_linear with
    | zero => simp
    | add F G hF hG => rw [map_add, mul_add]; exact add_mem hF hG
    | single ν G =>
      rcases hu with ⟨⟨s, i⟩, rfl⟩ | ⟨p, rfl⟩
      · refine ⟨Finsupp.single (Pi.single i (s : ℤ) + ν) G, ?_⟩
        rw [hΛ, hΛ, kWeight_add, Units.val_mul, map_mul, mul_assoc, kWeight_single]
        rcases Int.units_eq_one_or s with rfl | rfl
        · rw [Units.val_one, zpow_one]; rfl
        · rw [Units.val_neg, Units.val_one, zpow_neg_one]; rfl
      · refine ⟨Finsupp.single ν (MvPolynomial.X p * G), ?_⟩
        have hc := map_kMonomial_mem (π := toLoop C q)
          (Subalgebra.centralizer ℂ {toLoop C q (h C q p.1 p.2)}) (fun s i => by
            rw [Subalgebra.mem_centralizer_iff]
            rintro _ rfl
            exact ((show Commute _ _ from commute_k_of_commute (k_mul_h_comm i p.1 p.2) s).map
              (toLoop C q)).eq.symm) (Finsupp.equivFunOnFinite.symm ν)
        rw [hΛ, hΛ, map_mul, hPoly_X, ← mul_assoc, ← mul_assoc]
        exact congrArg (· * _) ((Subalgebra.mem_centralizer_iff ℂ).1 hc _ rfl).symm
  | algebraMap c =>
    intro x hx
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ c hx
  | add u v _ _ hu hv => intro x hx; rw [add_mul]; exact add_mem (hu x hx) (hv x hx)
  | mul u v _ _ hu hv => intro x hx; rw [mul_assoc]; exact hu _ (hv x hx)

/-- **The forms separate the Cartan polynomials.** -/
theorem eq_zero_of_vacuumForm (hq : ¬ IsOfFinOrder q) {u : QuantumLoop C q}
    (hu : u ∈ cartanAll C q) (h : ∀ wt η, vacuumForm C q wt η (wordAction C q wt η u
      (LoweringWord.vacBar C q wt η Finsupp.basisSingleOne)) = 0) : u = 0 := by
  obtain ⟨F, rfl⟩ := exists_eq_sum hu
  refine Finset.sum_eq_zero fun ν hν => ?_
  suffices hF : F ν = 0 by rw [hF, map_zero, mul_zero]
  refine MvPolynomial.funext fun e => ?_
  have key : ∀ lam : I → ℤ, 0 ≤ lam → ∑ ν ∈ F.support,
      ((∏ i, (qPow C q i ^ lam i) ^ ν i : ℂˣ) : ℂ) • MvPolynomial.eval e (F ν) = 0 := by
    classical
    intro lam _
    have hvac : vacuumForm C q lam (fun i r => if hr : r = 0 then 0 else e (i, ⟨r, hr⟩))
        (LoweringWord.vacBar C q lam _ Finsupp.basisSingleOne) = 1 := by
      simp [vacuumForm, LoweringWord.vacBar, LoweringWord.coordBar]
    rw [← h lam fun i r => if hr : r = 0 then 0 else e (i, ⟨r, hr⟩), map_sum, LinearMap.sum_apply,
      map_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [map_mul, End.mul_apply, kWeight, vacuumForm_kMonomial, vacuumForm_hPoly, hvac, mul_one,
      smul_eq_mul]
    congr 3
    funext p
    rw [dif_neg p.2.2]
  rw [map_zero]
  exact eq_zero_of_forall_character_smul_eq_zero C q hq F.support _ key ν hν

/-- The negative vectors are polynomials in the `x^-_{i,r}`. -/
theorem negative_le_adjoin :
    negative (toLoop C q) ≤ Subalgebra.toSubmodule
      (Algebra.adjoin ℂ (Set.range fun p : I × ℤ => toLoop C q (x C q (-1) p.1 p.2))) := by
  refine Submodule.span_le.2 ?_
  rintro y ⟨β, n, hy⟩
  rw [SetLike.mem_coe, Subalgebra.mem_toSubmodule]
  induction hy with
  | one => exact one_mem _
  | gen i m => exact Algebra.subset_adjoin ⟨(i, _), rfl⟩
  | down l hy ih =>
    have hx := Algebra.subset_adjoin (R := ℂ)
      (s := Set.range fun p : I × ℤ => toLoop C q (x C q (-1) p.1 p.2)) ⟨(l, 0), rfl⟩
    rw [_root_.QuantumAffine.adLower_apply, ← mul_assoc,
      _root_.QuantumAffine.inv_conj_of_mem_adWeight hy.mem_adWeight l, smul_mul_assoc]
    exact sub_mem (mul_mem hx ih) (Subalgebra.smul_mem _ (mul_mem ih hx) _)
  | mul _ _ ih ih' => exact mul_mem ih ih'

omit [Fintype I] in
/-- A polynomial in the lowering modes multiplies the component at the empty word by its constant
term. -/
theorem exists_vacuumForm_negative {y : QuantumLoop C q}
    (hy : y ∈ Algebra.adjoin ℂ (Set.range fun p : I × ℤ => toLoop C q (x C q (-1) p.1 p.2))) :
    ∃ c : ℂ, ∀ wt η z, vacuumForm C q wt η (wordAction C q wt η y z) =
      c * vacuumForm C q wt η z := by
  induction hy using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨p, rfl⟩ := hy
    exact ⟨0, fun wt η z => by rw [vacuumForm_xNeg, zero_mul]⟩
  | algebraMap c => exact ⟨c, fun wt η z => by
      rw [AlgHom.commutes, Module.algebraMap_end_apply, map_smul, smul_eq_mul]⟩
  | add y y' _ _ hy hy' =>
    obtain ⟨c, hc⟩ := hy
    obtain ⟨c', hc'⟩ := hy'
    exact ⟨c + c', fun wt η z => by rw [map_add, LinearMap.add_apply, map_add, hc, hc', add_mul]⟩
  | mul y y' _ _ hy hy' =>
    obtain ⟨c, hc⟩ := hy
    obtain ⟨c', hc'⟩ := hy'
    exact ⟨c * c', fun wt η z => by rw [map_mul, End.mul_apply, hc, hc', mul_assoc]⟩

omit [Fintype I] in
/-- A polynomial in the raising modes multiplies the empty word by its constant term. -/
theorem exists_wordAction_positive {y : QuantumLoop C q} (hy : y ∈ positive (toLoop C q)) :
    ∃ c : ℂ, ∀ wt η, wordAction C q wt η y (LoweringWord.vacBar C q wt η Finsupp.basisSingleOne) =
      c • LoweringWord.vacBar C q wt η Finsupp.basisSingleOne := by
  rw [positive] at hy
  induction hy using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨p, rfl⟩ := hy
    refine ⟨0, fun wt η => ?_⟩
    rw [wordAction, Loop.descend_toLoop, LoweringWord.toEnd_x, if_pos rfl, LoweringWord.vacBar,
      LoweringWord.raiseBar_mk, LoweringWord.raise_basis_nil, zero_smul]
    rfl
  | algebraMap c => exact ⟨c, fun wt η => by rw [AlgHom.commutes, Module.algebraMap_end_apply]⟩
  | add y y' _ _ hy hy' =>
    obtain ⟨c, hc⟩ := hy
    obtain ⟨c', hc'⟩ := hy'
    exact ⟨c + c', fun wt η => by rw [map_add, LinearMap.add_apply, hc, hc', add_smul]⟩
  | mul y y' _ _ hy hy' =>
    obtain ⟨c, hc⟩ := hy
    obtain ⟨c', hc'⟩ := hy'
    exact ⟨c' * c, fun wt η => by rw [map_mul, End.mul_apply, hc', map_smul, hc, smul_smul]⟩

/-- **The Cartan polynomials in the Borel algebra** are the polynomials in the `k_i^{±1}` and the
`h_{i,r}`, `r ≥ 1`. -/
theorem mem_cartanPos_of_mem_borel (hq : ¬ IsOfFinOrder q) {b : QuantumLoop C q}
    (hb : b ∈ borel C q) (h : b ∈ cartanAll C q) : b ∈ cartanPos (toLoop C q) := by
  have hle : cartanPos (toLoop C q) ≤ cartanAll C q := Algebra.adjoin_le (by
    rintro _ (⟨p, rfl⟩ | ⟨p, rfl⟩)
    exacts [Algebra.subset_adjoin (.inl ⟨p, rfl⟩),
      Algebra.subset_adjoin (.inr ⟨(p.1, ⟨((p.2 + 1 : ℕ) : ℤ), by omega⟩), rfl⟩)])
  suffices hE : ∀ t ∈ triangular (toLoop C q), ∃ a ∈ cartanPos (toLoop C q), ∀ wt η,
      vacuumForm C q wt η (wordAction C q wt η (t - a)
        (LoweringWord.vacBar C q wt η Finsupp.basisSingleOne)) = 0 by
    obtain ⟨a, ha, h0⟩ := hE b (borel_le_triangular C q hb)
    rwa [sub_eq_zero.1 (eq_zero_of_vacuumForm hq (sub_mem h (hle ha)) h0)]
  intro t ht
  induction ht using Submodule.mul_induction_on' with
  | add t _ t' _ ht ht' =>
    obtain ⟨a, ha, h0⟩ := ht
    obtain ⟨a', ha', h0'⟩ := ht'
    exact ⟨a + a', add_mem ha ha', fun wt η => by
      rw [add_sub_add_comm, map_add, LinearMap.add_apply, map_add, h0, h0', add_zero]⟩
  | mem_mul_mem y hy t ht =>
    obtain ⟨c, hc⟩ := exists_vacuumForm_negative (negative_le_adjoin hy)
    induction ht using Submodule.mul_induction_on' with
    | add t _ t' _ ht ht' =>
      obtain ⟨a, ha, h0⟩ := ht
      obtain ⟨a', ha', h0'⟩ := ht'
      exact ⟨a + a', add_mem ha ha', fun wt η => by
        rw [mul_add, add_sub_add_comm, map_add, LinearMap.add_apply, map_add, h0, h0', add_zero]⟩
    | mem_mul_mem a ha z hz =>
      obtain ⟨c', hc'⟩ := exists_wordAction_positive hz
      refine ⟨(c * c') • a, Subalgebra.smul_mem _ ha _, fun wt η => ?_⟩
      rw [map_sub, LinearMap.sub_apply, map_sub, map_mul, End.mul_apply, hc, map_mul,
        End.mul_apply, hc', map_smul, map_smul, map_smul, LinearMap.smul_apply, map_smul,
        smul_eq_mul, smul_eq_mul, mul_assoc, sub_self]

end Published2.QuantumLoop
