/-
Changing the first entries of the factorization of a web.
-/
import Canon.Lemmas.FoamCategories.ColouredKR.HomogeneousPart

/-!
# Changing the first entries of a Koszul factorization

Two families of first entries with the same second entries and the same potential differ, when
the second entries form an exact sequence, by moves that add `c b_s` to the entry `r` and
subtract `c b_r` from the entry `s`.  Each move is undone by the shear `1 + c e_r e_s`, so the
factorizations are isomorphic, by a map of parity and degree zero if the entries are homogeneous.

## Main results

* `FoamCat.Koszul.differential_shear`: a move is a shear.
* `FoamCat.MarkedWeb.exists_moves`: homogeneous first entries differ by homogeneous moves.
* `FoamCat.MarkedWeb.exists_iso_of_moves`: webs with moved first entries have isomorphic
  factorizations.
-/

open MvPolynomial

namespace FoamCat

namespace Koszul

variable {R : Type*} [CommRing R] {m : ℕ}

/-- Exterior multiplication twice by one index is zero. -/
theorem wedge_wedge_self (r : Fin m) (x : Finset (Fin m) →₀ R) : wedge r (wedge r x) = 0 := by
  ext S
  rw [wedge_apply]
  split_ifs
  · simp [wedge_apply]
  · rfl

/-- Exterior multiplications anticommute. -/
theorem wedge_wedge_comm (r s : Fin m) (x : Finset (Fin m) →₀ R) :
    wedge r (wedge s x) = -wedge s (wedge r x) := by
  rcases eq_or_ne r s with rfl | hrs
  · simp [wedge_wedge_self]
  ext T
  rw [Finsupp.neg_apply, wedge_apply, wedge_apply, wedge_apply, wedge_apply]
  by_cases hr : r ∈ T
  · by_cases hs : s ∈ T
    · set U := (T.erase r).erase s with hU
      have h₁ : T.erase r = symmDiff U {s} := by
        ext y; simp [hU, Finset.mem_symmDiff]; grind
      have h₂ : T.erase s = symmDiff U {r} := by
        ext y; simp [hU, Finset.mem_symmDiff]; grind
      have h₃ : (T.erase s).erase r = U := Finset.erase_right_comm
      rw [if_pos hr, if_pos hs, if_pos (by simp [hs, hrs.symm]), if_pos (by simp [hr, hrs]), h₃]
      simp only [placeSign]
      rw [h₁, h₂, neg_one_pow_card_filter_symmDiff, neg_one_pow_card_filter_symmDiff]
      rcases lt_or_gt_of_ne hrs with h | h <;> simp [h, h.not_gt] <;> ring
    · simp [hr, hs]
  · by_cases hs : s ∈ T <;> simp [hr, hs]

/-- The raising part is additive in its entries. -/
theorem raising_add (a a' : Fin m → R) : raising (a + a') = raising a + raising a' := by
  simp [raising, add_smul, Finset.sum_add_distrib]

/-- The raising part of one entry. -/
theorem raising_single (r : Fin m) (t : R) : raising (Pi.single r t) = t • wedge r := by
  rw [raising, Finset.sum_eq_single r (fun s _ hs => by simp [Pi.single_eq_of_ne hs]) (by simp),
    Pi.single_eq_same]

/-- The raising part anticommutes with exterior multiplication. -/
theorem raising_wedge (a : Fin m → R) (r : Fin m) (x : Finset (Fin m) →₀ R) :
    raising a (wedge r x) = -wedge r (raising a x) := by
  simp only [raising, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    wedge_wedge_comm _ r, smul_neg, Finset.sum_neg_distrib]

/-- The lowering part of a product of two generators. -/
theorem lowering_wedge_wedge (b : Fin m → R) (r s : Fin m) (x : Finset (Fin m) →₀ R) :
    lowering b (wedge r (wedge s x)) =
      b r • wedge s x - b s • wedge r x + wedge r (wedge s (lowering b x)) := by
  rw [lowering_wedge, lowering_wedge, map_sub, map_smul]
  abel

/-- The value of a sum of families. -/
theorem list_sum_apply (l : List (Fin m → R)) (r : Fin m) :
    l.sum r = (l.map fun a => a r).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

/-- The first entries added by a move. -/
def move (b : Fin m → R) (c : R) (r s : Fin m) : Fin m → R :=
  Pi.single r (c * b s) - Pi.single s (c * b r)

/-- The shear `1 + c e_r e_s`. -/
noncomputable def shear (c : R) (r s : Fin m) :
    (Finset (Fin m) →₀ R) →ₗ[R] (Finset (Fin m) →₀ R) :=
  LinearMap.id + c • (wedge r ∘ₗ wedge s)

/-- The value of a shear. -/
theorem shear_apply (c : R) (r s : Fin m) (x : Finset (Fin m) →₀ R) :
    shear c r s x = x + c • wedge r (wedge s x) :=
  rfl

/-- A product of two generators squares to zero. -/
theorem wedge_wedge_wedge_wedge (r s : Fin m) (x : Finset (Fin m) →₀ R) :
    wedge r (wedge s (wedge r (wedge s x))) = 0 := by
  rw [wedge_wedge_comm s r, map_neg, wedge_wedge_self, neg_zero]

/-- The shears by opposite multiples are inverse. -/
theorem shear_shear (c : R) (r s : Fin m) (x : Finset (Fin m) →₀ R) :
    shear c r s (shear (-c) r s x) = x := by
  simp only [shear_apply, map_add, map_smul, map_neg, neg_smul, wedge_wedge_wedge_wedge, smul_zero,
    add_zero]
  abel

/-- A shear as an automorphism. -/
noncomputable def shearEquiv (c : R) (r s : Fin m) :
    (Finset (Fin m) →₀ R) ≃ₗ[R] (Finset (Fin m) →₀ R) :=
  LinearEquiv.ofLinearMap (shear c r s) (shear (-c) r s)
    (LinearMap.ext fun x => shear_shear c r s x)
    (LinearMap.ext fun x => by simpa using shear_shear (-c) r s x)

/-- The value of the automorphism of a shear. -/
theorem shearEquiv_apply (c : R) (r s : Fin m) (x : Finset (Fin m) →₀ R) :
    shearEquiv c r s x = shear c r s x :=
  rfl

/-- The value of the inverse of a shear. -/
theorem shearEquiv_symm_apply (c : R) (r s : Fin m) (x : Finset (Fin m) →₀ R) :
    (shearEquiv c r s).symm x = shear (-c) r s x :=
  rfl

/-- **A move is a shear.** -/
theorem differential_shear (a b : Fin m → R) (c : R) (r s : Fin m)
    (x : Finset (Fin m) →₀ R) :
    differential (a + move b c r s) b (shear c r s x) = shear c r s (differential a b x) := by
  have hm : ∀ y, raising (move b c r s) y = (c * b s) • wedge r y - (c * b r) • wedge s y := by
    intro y
    rw [move, sub_eq_add_neg, ← Pi.single_neg, raising_add, raising_single, raising_single]
    simp [neg_smul, sub_eq_add_neg]
  have h₁ : wedge r (wedge r (wedge s x)) = 0 := wedge_wedge_self r _
  have h₂ : wedge s (wedge r (wedge s x)) = 0 := by
    rw [wedge_wedge_comm r s, map_neg, wedge_wedge_self, neg_zero]
  simp only [differential_eq, LinearMap.add_apply, raising_add, shear_apply, map_add, map_smul, hm,
    h₁, h₂, smul_zero, sub_zero, add_zero, raising_wedge, map_neg, neg_neg, lowering_wedge_wedge,
    smul_add, smul_sub, smul_smul]
  abel

end Koszul

/-- The component of a product with a homogeneous factor. -/
theorem weightedHomogeneousComponent_mul_right {σ k : Type*} [CommRing k] {w : σ → ℤ}
    (p : MvPolynomial σ k) {q : MvPolynomial σ k} {e : ℤ} (hq : IsWeightedHomogeneous w q e)
    (d : ℤ) :
    weightedHomogeneousComponent w d (p * q) =
      weightedHomogeneousComponent w (d - e) p * q := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial μ c =>
    have hm := isWeightedHomogeneous_monomial w μ c (m := Finsupp.weight w μ) rfl
    rw [weightedHomogeneousComponent_of_mem hm,
      weightedHomogeneousComponent_of_mem (hm.mul hq)]
    by_cases h : d - e = Finsupp.weight w μ
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega), zero_mul]
  | add p p' hp hp' => simp only [add_mul, map_add, hp, hp']

namespace MarkedWeb

variable {B : Type} {col : B → ℕ} (W : MarkedWeb B col) (k : Type) [CommRing k] (N : ℕ)

/-- The degree of a first entry. -/
def leftDegree (r : Fin W.numRows) : ℤ :=
  2 * ((N : ℤ) + 1) - 2 * ((((W.row r).2 : ℕ) : ℤ) + 1)

/-- The degree of the multiplier of a move between two rows. -/
def moveDegree (r s : Fin W.numRows) : ℤ :=
  W.leftDegree N r - 2 * ((((W.row s).2 : ℕ) : ℤ) + 1)

variable {W k N}

/-- A sum of moves. -/
noncomputable def moveSum (l : List (MvPolynomial W.Var k × Fin W.numRows × Fin W.numRows)) :
    Fin W.numRows → MvPolynomial W.Var k :=
  (l.map fun t => Koszul.move (W.rowRight k) t.1 t.2.1 t.2.2).sum

/-- Exterior multiplication by a row has parity one and the degree of the row. -/
theorem isHomogeneous_wedge (r : Fin W.numRows) :
    IsHomogeneous N ((Koszul.wedge r : W.Space k →ₗ[MvPolynomial W.Var k] W.Space k).restrictScalars k)
      1 (W.rowDegree N r) := by
  intro ε j x hx
  refine piece_induction (P := fun y => (Koszul.wedge r y : W.Space k) ∈
      W.piece k N (ε + 1) (j + W.rowDegree N r))
    (by simp) (fun y z hy hz => by rw [map_add]; exact add_mem hy hz) (fun S p hS hp => ?_) hx
  rw [Koszul.wedge, Finsupp.linearCombination_single]
  split_ifs with hr
  · simp
  · rw [Finsupp.smul_single, smul_eq_mul]
    refine single_mem_piece (by rw [Finset.card_insert_of_notMem hr, Nat.cast_add, hS]; rfl) ?_
    convert hp.mul (show IsWeightedHomogeneous varDegree
      (Koszul.placeSign (R := MvPolynomial W.Var k) S r) 0 by
        simpa [Koszul.placeSign] using
          (isWeightedHomogeneous_one k varDegree).neg.pow (S.filter (· < r)).card) using 1
    rw [genDegree, genDegree, Finset.sum_insert hr]
    ring

/-- A shear by a multiplier of the right degree keeps parity and degree. -/
theorem isHomogeneous_shear {c : MvPolynomial W.Var k} {r s : Fin W.numRows}
    (hc : IsWeightedHomogeneous varDegree c (W.moveDegree N r s)) :
    IsHomogeneous N ((Koszul.shear c r s :
      W.Space k →ₗ[MvPolynomial W.Var k] W.Space k).restrictScalars k) 0 0 := by
  intro ε j x hx
  rw [add_zero, add_zero, LinearMap.restrictScalars_apply, Koszul.shear_apply]
  refine add_mem hx ?_
  have h := isHomogeneous_smul hc _ _ _
    (isHomogeneous_wedge r _ _ _ (isHomogeneous_wedge s ε j x hx))
  rw [add_zero, add_assoc ε, show (1 : ZMod 2) + 1 = 0 from rfl, add_zero,
    show j + W.rowDegree N s + W.rowDegree N r + W.moveDegree N r s = j by
      simp only [rowDegree, moveDegree, leftDegree]; ring] at h
  simpa only [LinearMap.restrictScalars_apply, LinearMap.lsmul_apply] using h

/-- **Moved first entries give an isomorphic factorization**: the isomorphism and its inverse
keep parity and degree. -/
theorem exists_iso_of_moves :
    ∀ l : List (MvPolynomial W.Var k × Fin W.numRows × Fin W.numRows),
      (∀ t ∈ l, IsWeightedHomogeneous varDegree t.1 (W.moveDegree N t.2.1 t.2.2)) →
        ∃ φ : W.Space k ≃ₗ[MvPolynomial W.Var k] W.Space k,
          IsHomogeneous N (φ.toLinearMap.restrictScalars k) 0 0 ∧
            IsHomogeneous N (φ.symm.toLinearMap.restrictScalars k) 0 0 ∧
              ∀ x, φ (W.differential k N x) =
                Koszul.differential (W.rowLeft k N + moveSum l) (W.rowRight k) (φ x)
  | [], _ => ⟨LinearEquiv.refl _ _, fun ε j x hx => by simpa using hx,
      fun ε j x hx => by simpa using hx, fun x => by simp [moveSum]; rfl⟩
  | (c, r, s) :: l, hl => by
    obtain ⟨φ, hφ, hφ', he⟩ := exists_iso_of_moves l fun t ht => hl t (List.mem_cons_of_mem _ ht)
    have hc : IsWeightedHomogeneous varDegree c (W.moveDegree N r s) :=
      hl _ List.mem_cons_self
    refine ⟨φ.trans (Koszul.shearEquiv c r s), ?_, ?_, fun x => ?_⟩
    · intro ε j x hx
      have h := hφ ε j x hx
      rw [add_zero, add_zero, LinearMap.restrictScalars_apply, LinearEquiv.coe_coe] at h
      have h' := isHomogeneous_shear (r := r) (s := s) hc ε j (φ x) h
      rw [LinearMap.restrictScalars_apply] at h'
      rw [LinearMap.restrictScalars_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
        Koszul.shearEquiv_apply]
      exact h'
    · intro ε j x hx
      have h := isHomogeneous_shear (c := -c) (r := r) (s := s) hc.neg ε j x hx
      rw [add_zero, add_zero, LinearMap.restrictScalars_apply] at h
      have h' := hφ' ε j _ h
      rw [LinearMap.restrictScalars_apply, LinearEquiv.coe_coe] at h'
      rw [LinearMap.restrictScalars_apply, LinearEquiv.coe_coe, LinearEquiv.trans_symm,
        LinearEquiv.trans_apply, Koszul.shearEquiv_symm_apply]
      exact h'
    · rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, Koszul.shearEquiv_apply,
        Koszul.shearEquiv_apply, he, ← Koszul.differential_shear,
        show moveSum ((c, r, s) :: l) = Koszul.move (W.rowRight k) c r s + moveSum l from
          List.sum_cons, add_comm (Koszul.move _ _ _ _), add_assoc]

/-- **Homogeneous first entries with the same potential differ by homogeneous moves**, if the
second entries are exact. -/
theorem exists_moves (hexact : Koszul.IsExact (W.rowRight k))
    (δ : Fin W.numRows → MvPolynomial W.Var k)
    (hδ : ∀ r, IsWeightedHomogeneous varDegree (δ r) (W.leftDegree N r))
    (hsum : ∑ r, δ r * W.rowRight k r = 0) :
    ∃ l : List (MvPolynomial W.Var k × Fin W.numRows × Fin W.numRows),
      (∀ t ∈ l, IsWeightedHomogeneous varDegree t.1 (W.moveDegree N t.2.1 t.2.2)) ∧
        moveSum l = δ := by
  classical
  set b := W.rowRight k with hb
  set e : W.Space k := Finsupp.single ∅ 1 with he
  have hw : ∀ r, Koszul.wedge r e = Finsupp.single ({r} : Finset (Fin W.numRows)) 1 := fun r => by
    rw [he, Koszul.wedge, Finsupp.linearCombination_single, if_neg (Finset.notMem_empty r),
      one_smul, Koszul.placeSign]
    simp
  have hat : ∀ (a : Fin W.numRows → MvPolynomial W.Var k) r, Koszul.raising a e {r} = a r := by
    intro a r
    simp only [Koszul.raising, LinearMap.sum_apply, LinearMap.smul_apply, hw,
      Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply,
      Finset.singleton_inj, mul_ite, mul_one, mul_zero]
    simp
  have hle : Koszul.lowering b e = 0 :=
    Koszul.InCard.lowering_eq_zero (fun S hS => by
      rw [he, Finsupp.single_eq_of_ne]
      rintro rfl
      exact hS rfl) b
  set x := Koszul.raising δ e with hx
  have hlx : Koszul.lowering b x = 0 := by
    simp only [hx, Koszul.raising, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
      Koszul.lowering_wedge, hle, map_zero, sub_zero, smul_smul, ← Finset.sum_smul, hsum,
      zero_smul]
  have hx0 : x ∅ = 0 := by
    simp [hx, Koszul.raising, Finsupp.finsetSum_apply, Koszul.wedge_apply]
  obtain ⟨y, hy⟩ := hexact x hx0 hlx
  have hxc : Koszul.InCard 1 x := by
    refine Koszul.InCard.raising (i := 0) (fun S hS => ?_) δ
    rw [he, Finsupp.single_eq_of_ne]
    rintro rfl
    exact hS rfl
  set z := Koszul.cardPart 2 y with hz
  have hlz : Koszul.lowering b z = x := by
    rw [hz, ← Koszul.cardPart_lowering, hy, hxc.cardPart_eq]
  let P : List (Fin W.numRows × Fin W.numRows) :=
    (Finset.univ.filter fun p : Fin W.numRows × Fin W.numRows => p.1 < p.2).toList
  have hzP : z = (P.map fun p => z {p.1, p.2} • Koszul.wedge p.1 (Koszul.wedge p.2 e)).sum := by
    rw [Finset.sum_map_toList]
    refine Finsupp.ext fun T => ?_
    rw [Finsupp.finsetSum_apply]
    have hval : ∀ r s : Fin W.numRows, r < s →
        Koszul.wedge r (Koszul.wedge s e) = Finsupp.single ({r, s} : Finset _) 1 := by
      intro r s hrs
      rw [hw, Koszul.wedge, Finsupp.linearCombination_single, if_neg (by simpa using hrs.ne),
        one_smul, Koszul.placeSign, Finset.filter_singleton, if_neg hrs.asymm]
      simp
    by_cases hT : T.card = 2
    · obtain ⟨r, s, hrs, rfl⟩ := Finset.card_eq_two.1 hT
      wlog hlt : r < s generalizing r s
      · rw [Finset.pair_comm]
        exact this s r hrs.symm (by rw [Finset.pair_comm]; exact hT)
          (lt_of_le_of_ne (not_lt.1 hlt) hrs.symm)
      rw [Finset.sum_eq_single (r, s)]
      · rw [hval r s hlt]
        simp
      · rintro ⟨r', s'⟩ hp hne
        have hlt' : r' < s' := (Finset.mem_filter.1 hp).2
        rw [hval r' s' hlt', Finsupp.smul_apply, Finsupp.single_apply, if_neg, smul_zero]
        intro h
        have h₁ : r' = r ∨ r' = s := by
          have : r' ∈ ({r, s} : Finset _) := h ▸ Finset.mem_insert_self r' _
          simpa using this
        have h₂ : s' = r ∨ s' = s := by
          have : s' ∈ ({r, s} : Finset _) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self s')
          simpa using this
        rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
          first | exact hne rfl | exact lt_irrefl _ hlt' | exact lt_asymm hlt hlt'
      · intro h
        simp [hlt] at h
    · rw [hz, Koszul.cardPart_apply, if_neg hT]
      refine (Finset.sum_eq_zero fun p hp => ?_).symm
      rw [hval p.1 p.2 (Finset.mem_filter.1 hp).2, Finsupp.smul_apply, Finsupp.single_apply,
        if_neg, smul_zero]
      rintro rfl
      exact hT (Finset.card_pair (Finset.mem_filter.1 hp).2.ne)
  have hraise : ∀ (c : MvPolynomial W.Var k) r s,
      c • Koszul.lowering b (Koszul.wedge r (Koszul.wedge s e)) =
        Koszul.raising (Koszul.move b (-c) r s) e := by
    intro c r s
    rw [Koszul.lowering_wedge_wedge, hle, map_zero, map_zero, add_zero, Koszul.move,
      sub_eq_add_neg (Pi.single r _), ← Pi.single_neg, Koszul.raising_add, Koszul.raising_single,
      Koszul.raising_single]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, neg_mul, neg_neg, smul_sub, smul_smul,
      neg_smul]
    abel
  have hsumR : ∀ Q : List (Fin W.numRows → MvPolynomial W.Var k),
      Koszul.raising Q.sum e = (Q.map fun a => Koszul.raising a e).sum := fun Q => by
    induction Q with
    | nil => simp [Koszul.raising]
    | cons a Q ih => simp [Koszul.raising_add, ih]
  have hxP : x = Koszul.raising
      (P.map fun p => Koszul.move b (-(z {p.1, p.2})) p.1 p.2).sum e := by
    refine (hlz.symm.trans (congrArg (Koszul.lowering b) hzP)).trans ?_
    rw [map_list_sum, hsumR, List.map_map, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
    simp only [Function.comp_apply, map_smul]
    exact hraise _ _ _
  refine ⟨P.map fun p =>
    (weightedHomogeneousComponent varDegree (W.moveDegree N p.1 p.2) (-(z {p.1, p.2})), p.1, p.2),
    fun t ht => ?_, funext fun r => ?_⟩
  · obtain ⟨p, -, rfl⟩ := List.mem_map.1 ht
    exact weightedHomogeneousComponent_isWeightedHomogeneous _ _
  · have h := hat δ r
    rw [← hx, hxP, hat] at h
    have hc := congrArg (weightedHomogeneousComponent varDegree (W.leftDegree N r)) h
    rw [(hδ r).weightedHomogeneousComponent_same] at hc
    rw [Koszul.list_sum_apply, map_list_sum, List.map_map, List.map_map] at hc
    rw [← hc, moveSum, List.map_map, Koszul.list_sum_apply, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
    have hlt : p.1 < p.2 := (Finset.mem_filter.1 (Finset.mem_toList.1 hp)).2
    have key : ∀ (u v : Fin W.numRows) (c : MvPolynomial W.Var k),
        weightedHomogeneousComponent varDegree (W.leftDegree N u) (c * b v) =
          weightedHomogeneousComponent varDegree (W.moveDegree N u v) c * b v := fun u v c =>
      weightedHomogeneousComponent_mul_right c (W.isWeightedHomogeneous_rowRight k v) _
    have hsymm : ∀ u v : Fin W.numRows, W.moveDegree N u v = W.moveDegree N v u := fun u v => by
      simp only [moveDegree, leftDegree]
      ring
    simp only [Function.comp_apply, Koszul.move, Pi.sub_apply, map_sub, Pi.single_apply]
    split_ifs with h₁ h₂ h₂ <;> subst_vars
    · exact absurd h₂ hlt.ne
    all_goals simp [key, ← hb, hsymm p.2 p.1]

end MarkedWeb

end FoamCat
