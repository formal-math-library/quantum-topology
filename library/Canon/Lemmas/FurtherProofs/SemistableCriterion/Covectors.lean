/-
General covectors for a semistable bundle.
-/
import Canon.Lemmas.FurtherProofs.LaszloTheta.Covectors.Existence
import Canon.Lemmas.FurtherProofs.SemistableCriterion.Values
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Combinatorics.Nullstellensatz

/-!
# General covectors

Covectors `lam i` at points `x i` of a curve are general for a vector bundle when families of
sections of a twist with `∑ l, lam i l • s l = 0` at all `x i` vanish.  A bundle of degree zero has
general covectors, for suitable numbers, exactly if it is semistable.

## Main definitions

* `CurveField.IsGeneral`.

## Main results

* `CurveField.IsSemistableFamily.exists_isGeneral`, `CurveField.IsGeneral.isSemistableFamily`.
-/

open AlgebraicSet Module

namespace CurveField

/-- The degree in one variable of a determinant, when it is bounded in each row. -/
theorem degreeOf_det_le {R σ n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    {M : Matrix n n (MvPolynomial σ R)} {i : σ} {d : n → ℕ}
    (h : ∀ a b, (M a b).degreeOf i ≤ d a) : M.det.degreeOf i ≤ ∑ a, d a := by
  rw [Matrix.det_apply]
  refine (MvPolynomial.degreeOf_sum_le i _ _).trans (Finset.sup_le fun τ _ => ?_)
  have h1 : (∏ a, M (τ a) a).degreeOf i ≤ ∑ a, d a :=
    (MvPolynomial.degreeOf_prod_le i _ _).trans <|
      (Finset.sum_le_sum fun a _ => h (τ a) a).trans_eq (Equiv.sum_comp τ d)
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h2 | h2
  · rwa [h2, one_smul]
  · rw [h2, Units.neg_smul, one_smul, ← neg_one_mul, ← map_one MvPolynomial.C, ← map_neg]
    exact (MvPolynomial.degreeOf_C_mul_le _ _ _).trans h1

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {V : Type*} [AddCommGroup V] [Module k V]
  [Module K V] [IsScalarTower k K V] {L : Place k K → Submodule k V}

/-- The covectors `lam i` at the places `x i` are general for the twist of a bundle: sections `s l`
with `∑ l, lam i l • s l = 0` at each `x i` are zero. -/
def IsGeneral (L : Place k K → Submodule k V) (D : Place k K →₀ ℤ) {q r : ℕ}
    (x : Fin q → Place k K) (lam : Fin q → Fin r → k) : Prop :=
  ∀ s : Fin r → V, (∀ l, s l ∈ H0 (twist L D)) →
    (∀ i, ∑ l, lam i l • s l ∈ twist L (D - Finsupp.single (x i) 1) (x i)) → s = 0

/-- The twist of a twist. -/
theorem twist_twist (L : Place k K → Submodule k V) (D E : Place k K →₀ ℤ) (x : Place k K) :
    twist (twist L D) E x = twist L (D + E) x := by
  refine Submodule.ext fun v => ⟨fun hv f hf => ?_, fun hv f hf g hg => ?_⟩
  · obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq_one x
    have hord : ∀ n : ℤ, ord x (π ^ n) = n := fun n => by rw [ord_zpow, hπ, mul_one]
    have h := hv (π ^ E x) (Or.inr (hord _).ge) (f * π ^ (-E x)) (by
      have h := mul_mem_ordGE hf (Or.inr (hord (-E x)).ge)
      rwa [Finsupp.add_apply, add_neg_cancel_right] at h)
    rwa [smul_smul, mul_assoc, ← zpow_add₀ hπ0, neg_add_cancel, zpow_zero, mul_one] at h
  · rw [smul_smul]
    exact hv _ (mul_mem_ordGE hg hf)

/-- Covectors that are general for a subbundle and for its quotient are general. -/
theorem IsGeneral.of_restrict_of_quotient (hL : IsLatticeFamily L) {W : Submodule K V}
    {D : Place k K →₀ ℤ} {q r : ℕ} {x : Fin q → Place k K} {lam : Fin q → Fin r → k}
    (h : IsGeneral (restrict L W) D x lam) (h' : IsGeneral (quotient L W) D x lam) :
    IsGeneral L D x lam := fun s hs hsum => by
  have h1 : (fun l => W.mkQ (s l)) = 0 := h' _ (fun l => by
      rw [twist_quotient hL]
      exact mem_H0.2 fun y => ⟨s l, mem_H0.1 (hs l) y, rfl⟩) fun i => by
    rw [twist_quotient hL]
    exact ⟨_, hsum i, by simp⟩
  have h2 : ∀ l, s l ∈ W := fun l => (Submodule.Quotient.mk_eq_zero W).1 (congrFun h1 l)
  have h3 := h (fun l => ⟨s l, h2 l⟩) (fun l => mem_H0.2 fun y => mem_H0.1 (hs l) y) fun i => by
    change ((∑ l, lam i l • (⟨s l, h2 l⟩ : W) : W) : V) ∈ twist L (D - Finsupp.single (x i) 1) (x i)
    rw [Submodule.coe_sum]
    exact hsum i
  exact funext fun l => congrArg Subtype.val (congrFun h3 l)

/-- General covectors through the matrices of the values of the sections. -/
theorem isGeneral_iff {D : Place k K →₀ ℤ} {q r : ℕ} {x : Fin q → Place k K} {b e : Type*}
    [Fintype b] [DecidableEq b] [Fintype e] (β : Basis b k (H0 (twist L D)))
    (γ : ∀ i, Basis e k (fibreAt (twist L D) (x i))) {lam : Fin q → Fin r → k} :
    IsGeneral L D x lam ↔ ∀ v : Fin r → b → k, (∀ i, ∑ l, lam i l •
      (LinearMap.toMatrix β (γ i) (valueAt (twist L D) (x i))).mulVec (v l) = 0) → v = 0 := by
  have key : ∀ (s : Fin r → H0 (twist L D)) i,
      ∑ l, lam i l • (s l : V) ∈ twist L (D - Finsupp.single (x i) 1) (x i) ↔ ∑ l, lam i l •
        (LinearMap.toMatrix β (γ i) (valueAt (twist L D) (x i))).mulVec (β.repr (s l)) = 0 :=
    fun s i => by
      have h : ∑ l, lam i l • (s l : V) = (∑ l, lam i l • s l : H0 (twist L D)) := by simp
      rw [sub_eq_add_neg, ← twist_twist, h, ← valueAt_eq_zero_iff,
        ← (γ i).equivFun.map_eq_zero_iff, map_sum, map_sum]
      simp only [map_smul, LinearMap.toMatrix_mulVec_repr, Basis.equivFun_apply]
  refine ⟨fun h v hv => ?_, fun h s hs hsum => ?_⟩
  · have h1 := h (fun l => (β.equivFun.symm (v l) : V)) (fun l => Subtype.prop _) fun i =>
      (key (fun l => β.equivFun.symm (v l)) i).2 (by
        simp only [← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
        exact hv i)
    exact funext fun l => β.equivFun.symm.map_eq_zero_iff.1 (Subtype.ext (congrFun h1 l))
  · have h1 := h (fun l => β.repr ⟨s l, hs l⟩) fun i => (key (fun l => ⟨s l, hs l⟩) i).1 (hsum i)
    exact funext fun l => congrArg Subtype.val
      (β.equivFun.map_eq_zero_iff.1 (congrFun h1 l) : (⟨s l, hs l⟩ : H0 (twist L D)) = 0)

variable [IsAlgClosed k] [IsCurveField k K] [FiniteDimensional K V] [CharZero k]

/-- **The determinant of the equations**: covectors are general exactly if a polynomial in them is
not zero, whose degree in each variable is at most the rank. -/
theorem IsSemistableFamily.exists_mvPolynomial (h : IsSemistableFamily L) {D : Place k K →₀ ℤ}
    {e : ℕ} (he : degree D + 1 - genus k K = e) (hg : genus k K < e) {q r : ℕ} (hq : q = r * e)
    (x : Fin q → Place k K) :
    ∃ p : MvPolynomial (Fin q × Fin r) k, (∀ i, p.degreeOf i ≤ finrank K V) ∧
      ∀ lam : Fin q → Fin r → k,
        IsGeneral L D x lam ↔ MvPolynomial.eval (fun i => lam i.1 i.2) p ≠ 0 := by
  have hL := h.toIsLatticeFamily.twist D
  have := hL.isFiniteFamily.1
  let β := Module.finBasisOfFinrankEq k (H0 (twist L D)) (h.finrank_H0_twist he hg)
  have hfib := fun i => quotDim_twist_single hL (x i)
  have := fun i => show Module.Finite k (fibreAt (twist L D) (x i)) from (hfib i).1
  let γ := fun i => Module.finBasisOfFinrankEq k (fibreAt (twist L D) (x i)) (hfib i).2
  let E := fun i => LinearMap.toMatrix β (γ i) (valueAt (twist L D) (x i))
  let σ : Fin r × Fin (finrank K V * e) ≃ Fin q × Fin (finrank K V) :=
    Fintype.equivOfCardEq (by simp [hq]; ring)
  let M : Matrix (Fin r × Fin (finrank K V * e)) (Fin r × Fin (finrank K V * e))
      (MvPolynomial (Fin q × Fin r) k) := Matrix.of fun a c =>
    MvPolynomial.X ((σ a).1, c.1) * MvPolynomial.C (E (σ a).1 (σ a).2 c.2)
  refine ⟨M.det, fun i => (degreeOf_det_le (d := fun a => if (σ a).1 = i.1 then 1 else 0)
    fun a b => (MvPolynomial.degreeOf_mul_C_le _ _ _).trans ?_).trans ?_, fun lam => ?_⟩
  · split_ifs with h1
    · rw [MvPolynomial.degreeOf_X]
      split_ifs <;> simp
    · exact (MvPolynomial.degreeOf_X_of_ne fun h2 => h1 (congrArg Prod.fst h2).symm).le
  · rw [σ.sum_comp fun c => if c.1 = i.1 then 1 else 0, Fintype.sum_prod_type_right]
    simp
  have hM : ∀ (v : Fin r → Fin (finrank K V * e) → k) a,
      (M.map (MvPolynomial.eval fun i => lam i.1 i.2)).mulVec (fun c => v c.1 c.2) a =
        (∑ l, lam (σ a).1 l • (E (σ a).1).mulVec (v l)) (σ a).2 := fun v a => by
    simp only [M, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum, Matrix.map_apply, Matrix.of_apply, map_mul, MvPolynomial.eval_X,
      MvPolynomial.eval_C, mul_assoc]
  rw [isGeneral_iff β γ, RingHom.map_det, RingHom.mapMatrix_apply, ne_eq,
    ← Matrix.exists_mulVec_eq_zero_iff, not_exists]
  refine ⟨fun h v ⟨hv0, hv⟩ => hv0 ?_, fun h v hv => by_contra fun hv0 =>
    h (fun c => v c.1 c.2) ⟨fun h0 => hv0 ?_, funext fun a => ?_⟩⟩
  · have h1 := h (fun l j => v (l, j)) fun i => funext fun t => by
      have h2 := (hM (fun l j => v (l, j)) (σ.symm (i, t))).symm.trans (congrFun hv _)
      rwa [Equiv.apply_symm_apply] at h2
    exact funext fun c => congrFun (congrFun h1 c.1) c.2
  · exact funext fun l => funext fun j => congrFun h0 (l, j)
  · rw [hM, hv]
    rfl

omit [IsAlgClosed k] [IsCurveField k K] [FiniteDimensional K V] [CharZero k] in
/-- The image of a subspace under the matrix of the values is that of a space of sections. -/
theorem finrank_map_toMatrix_valueAt {b e : Type*} [Fintype b] [DecidableEq b] [Fintype e]
    {x : Place k K} (β : Basis b k (H0 L)) (γ : Basis e k (fibreAt L x)) (S : Submodule k (b → k)) :
    finrank k (S.map (LinearMap.toMatrix β γ (valueAt L x)).mulVecLin) =
      finrank k ((S.map β.equivFun.symm.toLinearMap).map (valueAt L x)) := by
  have h : (LinearMap.toMatrix β γ (valueAt L x)).mulVecLin =
      γ.equivFun.toLinearMap ∘ₗ valueAt L x ∘ₗ β.equivFun.symm.toLinearMap := by
    refine LinearMap.ext fun v => ?_
    have h1 := LinearMap.toMatrix_mulVec_repr β γ (valueAt L x) (β.equivFun.symm v)
    rw [← Basis.equivFun_apply, LinearEquiv.apply_symm_apply] at h1
    exact h1
  rw [h, Submodule.map_comp, Submodule.map_comp]
  exact (γ.equivFun.submoduleMap _).finrank_eq.symm

omit [IsAlgClosed k] [IsCurveField k K] [FiniteDimensional K V] [CharZero k] in
/-- The sections that vanish at a place. -/
theorem map_ker_valueAt (D : Place k K →₀ ℤ) (x : Place k K) :
    (valueAt (twist L D) x).ker.map (H0 (twist L D)).subtype =
      H0 (twist L (D - Finsupp.single x 1)) := by
  classical
  have h : ∀ y v, v ∈ twist L (D - Finsupp.single x 1) y → v ∈ twist L D y := fun y v hv f hf => by
    refine hv f (hf.imp_right fun h => le_trans ?_ h)
    rw [Finsupp.sub_apply, sub_le_self_iff, Finsupp.single_apply]
    split_ifs <;> simp
  ext v
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine mem_H0.2 fun y => ?_
    rcases eq_or_ne y x with rfl | hy
    · rw [sub_eq_add_neg, ← twist_twist]
      exact valueAt_eq_zero_iff.1 hv
    · intro f hf
      rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne hy, sub_zero] at hf
      exact mem_H0.1 v.2 y f hf
  · intro hv
    refine ⟨⟨v, mem_H0.2 fun y => h y v (mem_H0.1 hv y)⟩, ?_, rfl⟩
    refine valueAt_eq_zero_iff.2 ?_
    rw [twist_twist, ← sub_eq_add_neg]
    exact mem_H0.1 hv x

/-- The sections of a twist of a semistable bundle take all values. -/
theorem IsSemistableFamily.finrank_range_valueAt (h : IsSemistableFamily L) {D : Place k K →₀ ℤ}
    {e : ℕ} (he : degree D + 1 - genus k K = e) (hg : genus k K + 1 < e) (x : Place k K) :
    finrank k (valueAt (twist L D) x).range = finrank K V := by
  have := (h.toIsLatticeFamily.twist D).isFiniteFamily.1
  have h1 := (valueAt (twist L D) x).finrank_range_add_finrank_ker
  have hx : degree (Finsupp.single x 1 : Place k K →₀ ℤ) = 1 := Finsupp.sum_single_index rfl
  have h2 := h.finrank_H0_twist (D := D - Finsupp.single x 1) (e := e - 1)
    (by rw [degree_sub, hx]; omega) (by omega)
  rw [← map_ker_valueAt, Submodule.finrank_map_subtype_eq] at h2
  rw [h2, h.finrank_H0_twist he (by omega)] at h1
  obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  rw [Nat.add_sub_cancel, mul_add, mul_one, add_comm (finrank K V * e)] at h1
  exact Nat.add_right_cancel h1

/-- A proper space of sections of a twist of a stable bundle is smaller than its rank allows. -/
theorem IsSemistableFamily.finrank_lt_of_stable (h : IsSemistableFamily L)
    (hs : ∀ W : Submodule K V, W ≠ ⊥ → W ≠ ⊤ →
      chi (CurveField.restrict L W) < finrank K W * (1 - genus k K : ℤ))
    {D : Place k K →₀ ℤ} {e : ℕ} (he : degree D + 1 - genus k K = e) (hg : genus k K < e)
    {S : Submodule k V} (hS : S < H0 (twist L D)) (hS0 : S ≠ ⊥) :
    finrank k S < finrank K (Submodule.span K (S : Set V)) * e := by
  set W := Submodule.span K (S : Set V) with hW
  have hL := h.toIsLatticeFamily
  have hfin := (hL.twist D).isFiniteFamily.1
  by_cases hWtop : W = ⊤
  · rw [hWtop, finrank_top, ← h.finrank_H0_twist he hg]
    exact Submodule.finrank_lt_finrank_of_lt hS
  have hW0 : W ≠ ⊥ := fun h0 => hS0 <| (Submodule.eq_bot_iff _).2 fun v hv =>
    (Submodule.mem_bot K).1 (h0 ▸ Submodule.subset_span hv)
  have h1 := (finrank_H0_twist_le (hL.restrict W) (fun U => by
    rw [chi_restrict_restrict hL, ← Submodule.finrank_map_subtype_eq]
    exact h.chi_restrict_le _) he hg).2 (hs W hW0 hWtop)
  refine lt_of_le_of_lt ?_ h1
  have := ((hL.restrict W).twist D).isFiniteFamily.1
  let T : S →ₗ[k] H0 (twist (CurveField.restrict L W) D) :=
    { toFun := fun v => ⟨⟨v, Submodule.subset_span v.2⟩, mem_H0.2 fun x => mem_H0.1 (hS.le v.2) x⟩
      map_add' := fun v w => rfl
      map_smul' := fun c v => rfl }
  exact LinearMap.finrank_le_finrank_of_injective (f := T) fun v w h =>
    Subtype.ext (congrArg (fun u => (u.1 : V)) h)

/-- **A stable bundle has general covectors.** -/
theorem IsSemistableFamily.exists_isGeneral_of_stable (h : IsSemistableFamily L)
    (hs : ∀ W : Submodule K V, W ≠ ⊥ → W ≠ ⊤ →
      chi (CurveField.restrict L W) < finrank K W * (1 - genus k K : ℤ))
    {D : Place k K →₀ ℤ} {e : ℕ} (he : degree D + 1 - genus k K = e) (hg : genus k K + 1 < e)
    {q r : ℕ} (hq : q = r * e) (hr : (finrank K V * e) ^ 3 + finrank K V * degree D < r)
    {x : Fin q → Place k K} (hx : Function.Injective x) :
    ∃ lam : Fin q → Fin r → k, IsGeneral L D x lam := by
  have hL := h.toIsLatticeFamily.twist D
  have := hL.isFiniteFamily.1
  let β := Module.finBasisOfFinrankEq k (H0 (twist L D)) (h.finrank_H0_twist he (by omega))
  have hfib := fun i => quotDim_twist_single hL (x i)
  have := fun i => show Module.Finite k (fibreAt (twist L D) (x i)) from (hfib i).1
  let γ := fun i => Module.finBasisOfFinrankEq k (fibreAt (twist L D) (x i)) (hfib i).2
  let E := fun i => LinearMap.toMatrix β (γ i) (valueAt (twist L D) (x i))
  have hdim : (Fintype.card (Fin 0) + Fintype.card (Fin r)) * Fintype.card (Fin (finrank K V * e)) ≤
      ∑ i, finrank k (E i).mulVecLin.range := by
    have h1 : ∀ i, finrank k (E i).mulVecLin.range = finrank K V := fun i => by
      rw [LinearMap.range_eq_map, finrank_map_toMatrix_valueAt, Submodule.map_top,
        LinearEquiv.range, Submodule.map_top, h.finrank_range_valueAt he hg]
    simp only [h1, Fintype.card_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul, hq]
    exact le_of_eq (by ring)
  have hsub : ∀ S : Submodule k (Fin (finrank K V * e) → k), S ≠ ⊥ → S ≠ ⊤ →
      (Fintype.card (Fin 0) + Fintype.card (Fin r)) * finrank k S + finrank k S *
        ((finrank k S + Fintype.card (Fin 0)) *
          (Fintype.card (Fin (finrank K V * e)) - finrank k S)) <
        ∑ i, finrank k (S.map (E i).mulVecLin) := fun S hS hS' => by
    set S' := (S.map β.equivFun.symm.toLinearMap).map (H0 (twist L D)).subtype with hS'def
    have hrank : ∀ i, finrank k (S.map (E i).mulVecLin) = rankAt (twist L D) S' (x i) := fun i => by
      rw [finrank_map_toMatrix_valueAt, finrank_map_valueAt]
    have hdimS : finrank k S' = finrank k S := by
      rw [hS'def, Submodule.finrank_map_subtype_eq]
      exact (β.equivFun.symm.submoduleMap S).finrank_eq.symm
    have h1 : finrank k S < finrank K (Submodule.span K (S' : Set V)) * e := by
      rw [← hdimS]
      refine h.finrank_lt_of_stable hs he (by omega) (lt_of_le_of_ne ?_ ?_) ?_
      · rintro _ ⟨v, -, rfl⟩
        exact v.2
      · intro h0
        have h3 := Submodule.finrank_lt hS'
        rw [← hdimS, h0, h.finrank_H0_twist he (by omega), finrank_fin_fun] at h3
        exact h3.ne rfl
      · intro h0
        rw [h0, finrank_bot] at hdimS
        exact hS (Submodule.finrank_eq_zero.1 hdimS.symm)
    have h2 := card_mul_finrank_span_le hL (S := S') (by rintro _ ⟨v, -, rfl⟩; exact v.2)
      (Finset.univ.map ⟨x, hx⟩)
    rw [Finset.card_map, Finset.card_univ, Fintype.card_fin, Finset.sum_map,
      chi_restrict_twist h.toIsLatticeFamily he] at h2
    have h3 := h.chi_restrict_le (Submodule.span K (S' : Set V))
    have h4 : finrank K (Submodule.span K (S' : Set V)) ≤ finrank K V := Submodule.finrank_le _
    have h5 : finrank k S ≤ finrank K V * e := (Submodule.finrank_le S).trans_eq (finrank_fin_fun k)
    simp only [hrank, Fintype.card_fin, zero_add, add_zero]
    set m := finrank K (Submodule.span K (S' : Set V))
    set s := finrank k S
    set N := finrank K V * e
    have h6 : s * (s * (N - s)) ≤ N ^ 3 :=
      (Nat.mul_le_mul h5 (Nat.mul_le_mul h5 (Nat.sub_le _ _))).trans_eq (by ring)
    have h7 : r * (s + 1) ≤ q * m :=
      (Nat.mul_le_mul_left r h1).trans_eq (by rw [hq]; ring)
    have h8 : (m : ℤ) * degree D ≤ finrank K V * degree D :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h4) (by omega)
    have h9 : (m : ℤ) * e - m * (1 - genus k K) = m * degree D := by rw [← he]; ring
    have h10 : ((r * s + s * (s * (N - s)) : ℕ) : ℤ) <
        (∑ i, rankAt (twist L D) S' (x i) : ℕ) := by
      have h11 : ((s * (s * (N - s)) : ℕ) : ℤ) ≤ (N ^ 3 : ℕ) := Int.ofNat_le.2 h6
      have h12 : ((r * (s + 1) : ℕ) : ℤ) ≤ (q * m : ℕ) := Int.ofNat_le.2 h7
      simp only [Function.Embedding.coeFn_mk] at h2
      push_cast at h2 h11 h12 ⊢
      rw [show (N : ℤ) = finrank K V * e from Nat.cast_mul _ _] at h11
      linarith
    exact_mod_cast h10
  obtain ⟨y, z, hz⟩ := LaszloTheta.exists_covectors (k := k) (a := Fin 0) (c := Fin r) (J := Unit)
    (fun _ => 0) (fun _ => E) (fun _ => hdim) (fun _ => hsub)
    (fun _ f hf => absurd (Subsingleton.elim f 0) hf)
  refine ⟨z, (isGeneral_iff β γ).2 fun v hv => ?_⟩
  have h1 := LinearMap.ker_eq_bot'.1 (hz ()) (Sum.elim (fun i : Fin 0 => i.elim0) v) (by
    funext i
    rw [LaszloTheta.equations_apply, Fintype.sum_sum_type, Fintype.sum_empty, zero_add]
    simpa [LaszloTheta.constantMap, Matrix.map_id] using hv i)
  exact funext fun l => congrFun h1 (Sum.inr l)

/-- The induction for `IsSemistableFamily.exists_isGeneral`: the general covectors for the pieces of
a bundle are found together. -/
private theorem exists_isGeneral_aux.{v} {D : Place k K →₀ ℤ} {e : ℕ}
    (he : degree D + 1 - genus k K = e) (hg : genus k K + 1 < e) {q r : ℕ} (hq : q = r * e)
    {x : Fin q → Place k K} (hx : Function.Injective x) (n : ℕ) :
    ∀ {V : Type v} [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V]
      [FiniteDimensional K V] {L : Place k K → Submodule k V} (_ : IsSemistableFamily L)
      (_ : finrank K V = n) (_ : (n * e) ^ 3 + n * degree D < r),
      ∃ lam : Fin q → Fin r → k, IsGeneral L D x lam := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ _ _ _ _ L h hV hr
    by_cases hs : ∀ W : Submodule K V, W ≠ ⊥ → W ≠ ⊤ →
      chi (restrict L W) < finrank K W * (1 - genus k K : ℤ)
    · exact h.exists_isGeneral_of_stable hs he hg hq (hV ▸ hr) hx
    push Not at hs
    obtain ⟨W, hW0, hW1, hW⟩ := hs
    have hW' := le_antisymm (h.chi_restrict_le W) hW
    have hd : 0 ≤ degree D := by omega
    have hr' : ∀ m ≤ n, ((m : ℤ) * e) ^ 3 + m * degree D < r := fun m hm =>
      lt_of_le_of_lt (by gcongr) hr
    have h1 := W.finrank_quotient_add_finrank
    have h2 : finrank K W ≠ 0 := fun h => hW0 (Submodule.finrank_eq_zero.1 h)
    have h3 := Submodule.finrank_lt hW1
    obtain ⟨l₁, hl₁⟩ := ih (finrank K W) (by omega) (h.restrict hW') rfl (hr' _ (by omega))
    obtain ⟨l₂, hl₂⟩ := ih (finrank K (V ⧸ W)) (by omega) (h.quotient hW') rfl (hr' _ (by omega))
    obtain ⟨p₁, -, hp₁⟩ := (h.restrict hW').exists_mvPolynomial he (by omega) hq x
    obtain ⟨p₂, -, hp₂⟩ := (h.quotient hW').exists_mvPolynomial he (by omega) hq x
    have hp : p₁ * p₂ ≠ 0 := mul_ne_zero (fun h => (hp₁ l₁).1 hl₁ (by rw [h, map_zero]))
      fun h => (hp₂ l₂).1 hl₂ (by rw [h, map_zero])
    obtain ⟨y, hy⟩ : ∃ y, MvPolynomial.eval y (p₁ * p₂) ≠ 0 := by
      by_contra! h
      exact hp (MvPolynomial.funext fun y => by rw [h y, map_zero])
    rw [map_mul, mul_ne_zero_iff] at hy
    exact ⟨fun i l => y (i, l), .of_restrict_of_quotient h.toIsLatticeFamily ((hp₁ _).2 hy.1)
      ((hp₂ _).2 hy.2)⟩

/-- **A semistable bundle has general covectors** with values in any set of more elements than the
rank of the bundle. -/
theorem IsSemistableFamily.exists_isGeneral_mem {k₀ : Type*} [Field k₀] [Algebra k₀ k]
    (h : IsSemistableFamily L) {D : Place k K →₀ ℤ} {e : ℕ} (he : degree D + 1 - genus k K = e)
    (hg : genus k K + 1 < e) {q r : ℕ} (hq : q = r * e)
    (hr : (finrank K V * e) ^ 3 + finrank K V * degree D < r)
    {x : Fin q → Place k K} (hx : Function.Injective x) (S : Finset k₀)
    (hS : finrank K V < S.card) : ∃ lam : Fin q → Fin r → k₀, (∀ i l, lam i l ∈ S) ∧
      IsGeneral L D x fun i l => algebraMap k₀ k (lam i l) := by
  obtain ⟨l, hl⟩ := exists_isGeneral_aux he hg hq hx _ h rfl hr
  obtain ⟨p, hdeg, hp⟩ := h.exists_mvPolynomial he (by omega) hq x
  obtain ⟨y, hy, hy'⟩ : ∃ y : Fin q × Fin r → k,
      (∀ i, y i ∈ S.map ⟨_, (algebraMap k₀ k).injective⟩) ∧ MvPolynomial.eval y p ≠ 0 := by
    by_contra! h
    exact (hp l).1 hl (by
      rw [MvPolynomial.eq_zero_of_eval_zero_at_prod_finset p _
        (fun i => (hdeg i).trans_lt (hS.trans_eq (S.card_map _).symm)) h, map_zero])
  choose z hz hz' using fun i => Finset.mem_map.1 (hy i)
  exact ⟨fun i l => z (i, l), fun i l => hz _, (hp _).2 (by
    rwa [show (fun i : Fin q × Fin r => algebraMap k₀ k (z (i.1, i.2))) = y from funext hz'])⟩

/-- **A semistable bundle has general covectors**, with values in any infinite subfield. -/
theorem IsSemistableFamily.exists_isGeneral {k₀ : Type*} [Field k₀] [Infinite k₀] [Algebra k₀ k]
    (h : IsSemistableFamily L) {D : Place k K →₀ ℤ} {e : ℕ} (he : degree D + 1 - genus k K = e)
    (hg : genus k K + 1 < e) {q r : ℕ} (hq : q = r * e)
    (hr : (finrank K V * e) ^ 3 + finrank K V * degree D < r)
    {x : Fin q → Place k K} (hx : Function.Injective x) :
    ∃ lam : Fin q → Fin r → k₀, IsGeneral L D x fun i l => algebraMap k₀ k (lam i l) := by
  obtain ⟨S, hS⟩ := Infinite.exists_subset_card_eq k₀ (finrank K V + 1)
  obtain ⟨lam, -, hlam⟩ := h.exists_isGeneral_mem he hg hq hr hx S (by omega)
  exact ⟨lam, hlam⟩

omit [CharZero k] in
/-- **Conversely a bundle of degree zero with general covectors is semistable.** -/
theorem IsGeneral.isSemistableFamily (hL : IsLatticeFamily L)
    (hdeg : chi L = finrank K V * (1 - genus k K : ℤ)) {D : Place k K →₀ ℤ} {e : ℕ}
    (he : degree D + 1 - genus k K = e) {q r : ℕ} (hr : 0 < r) (hq : q = r * e)
    {x : Fin q → Place k K} {lam : Fin q → Fin r → k} (h : IsGeneral L D x lam) :
    IsSemistableFamily L where
  toIsLatticeFamily := hL
  chi_eq := hdeg
  chi_restrict_le W := by
    have hM := (hL.restrict W).twist D
    have := hM.isFiniteFamily.1
    have hfib := fun i => quotDim_twist_single hM (x i)
    have := fun i => show Module.Finite k (fibreAt (twist (restrict L W) D) (x i)) from (hfib i).1
    let T : (Fin r → H0 (twist (restrict L W) D)) →ₗ[k]
        ∀ i, fibreAt (twist (restrict L W) D) (x i) :=
      LinearMap.pi fun i =>
        ∑ l, lam i l • valueAt (twist (restrict L W) D) (x i) ∘ₗ LinearMap.proj l
    have hT : Function.Injective T := (injective_iff_map_eq_zero T).2 fun s hs => by
      have h1 := h (fun l => (s l : W)) (fun l => mem_H0.2 fun y => mem_H0.1 (s l).2 y) fun i => by
        have h2 : valueAt (twist (restrict L W) D) (x i) (∑ l, lam i l • s l) = 0 := by
          simpa [T] using congrFun hs i
        rw [valueAt_eq_zero_iff, twist_twist, ← sub_eq_add_neg] at h2
        have h3 : (((∑ l, lam i l • s l : H0 (twist (restrict L W) D)) : W) : V) ∈
          twist L (D - Finsupp.single (x i) 1) (x i) := h2
        simpa using h3
      exact funext fun l => Subtype.ext (Subtype.ext (congrFun h1 l))
    have h1 := LinearMap.finrank_le_finrank_of_injective hT
    have h2 : ∀ i, finrank k (fibreAt (twist (restrict L W) D) (x i)) = finrank K W :=
      fun i => (hfib i).2
    rw [Module.finrank_pi_fintype, Module.finrank_pi_fintype] at h1
    simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hq,
      mul_assoc] at h1
    have h3 := Nat.le_of_mul_le_mul_left h1 hr
    have h4 := chi_restrict_twist hL he W
    rw [← twist_restrict, chi] at h4
    zify at h3
    linarith [(finrank k (H1 (twist (restrict L W) D))).cast_nonneg (α := ℤ)]

end CurveField
