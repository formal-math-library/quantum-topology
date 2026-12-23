/-
The meridians and bands of three solid tori on the cells of the pants times a polygon.
-/
import Canon.Lemmas.Gauge.SeifertTorsion.Cells.Capping
import Canon.Lemmas.Gauge.SeifertTorsion.Cells.Staircase

/-!
# Staircases as meridians

On the boundary circle `i` of the pants the lattice point `(x, y)` is the node `x` of the circle
in the polygon node `y`, with `x` taken in `1, …, n + 1`.  The staircases `0` and `1` are the two
meridians of the solid torus and the strips between the staircases are its bands, and these fulfil
what the projection of the capped space uses.

* `Gauge.SeifertTorsion.meridians`, `Gauge.SeifertTorsion.bands`: the chains.
* `Gauge.SeifertTorsion.isCapping_meridians`: what they fulfil.
-/

open Matrix Polynomial

namespace Gauge.SeifertTorsion

variable {n : ℕ} {A : Type*} [Ring A]

/-- The node `j` in `1, …, n + 1`. -/
def nodeRep (j : Fin (n + 1)) : ℤ := if j = 0 then n + 1 else (j : ℕ)

/-- The staircase, a number, of a disc or of a ball. -/
def capIndex (b : Bool) : ℤ := bif b then 1 else 0

/-- The chains of the two meridians of each torus. -/
def meridians (s : Fin 3 → Slope) (P : Fin 3 → A) (mid : Fin (n + 1)) :
    Matrix (ProductEdge n n) Cap A :=
  of fun e c => match e with
    | .inl (.inl (i, j), y) => if i = c.1 then
        (s i).arcCoeff (mid : ℕ) (P i) (capIndex c.2) (nodeRep j, (y : ℕ)) else 0
    | .inl (.inr _, _) => 0
    | .inr ((i, j), y) => if i = c.1 then
        (s i).fibreCoeff (mid : ℕ) (P i) (capIndex c.2) (nodeRep j, (y : ℕ)) else 0

/-- The chains of the two bands of each torus. -/
def bands (s : Fin 3 → Slope) (P : Fin 3 → A) (mid : Fin (n + 1)) :
    Matrix (ProductFace n n) Cap A :=
  of fun e c => match e with
    | .inr (.inl (i, j), y) => if i = c.1 then
        (s i).bandCoeff (mid : ℕ) (P i) (capIndex c.2) (nodeRep j, (y : ℕ)) else 0
    | _ => 0

/-- The exponents of the lifts of the discs in the boundaries of the balls. -/
def capExponent (s : Fin 3 → Slope) (i : Fin 3) : Fin 4 → ℕ :=
  ![0, 0, ((s i).b % (s i).β).toNat, 0]

/-- The predecessor of a node in `1, …, n + 1`, with the holonomy of the arc `0`. -/
theorem ite_mul_nodeRep {P : A} (hn : n ≠ 0) (F : ℤ → A)
    (hF : ∀ x, P * F (x + (n + 1 : ℕ)) = F x) (j : Fin (n + 1)) :
    (if j - 1 = 0 then P else 1) * F (nodeRep (j - 1)) = F (nodeRep j - 1) := by
  by_cases h1 : j - 1 = 0
  · rw [if_pos h1, nodeRep, if_pos h1, sub_eq_zero.1 h1, nodeRep, if_neg]
    · rw [show ((1 : Fin (n + 1)) : ℕ) = 1 by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)],
        Nat.cast_one, sub_self,
        ← hF 0, zero_add]
      push_cast
      rfl
    · intro h
      have := congrArg (fun x : Fin (n + 1) => (x : ℕ)) h
      simp [Nat.mod_eq_of_lt (show 1 < n + 1 by omega)] at this
  rw [if_neg h1, one_mul, nodeRep, if_neg h1, nodeRep]
  congr 1
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
  · rw [if_pos rfl, show (0 : Fin (n + 1)) - 1 = Fin.last n from
      sub_eq_iff_eq_add.2 (Fin.last_add_one n).symm]
    simp
  · rw [if_neg (Fin.succ_ne_zero k), show k.succ - 1 = k.castSucc from
      sub_eq_iff_eq_add.2 (Fin.coeSucc_eq_succ (a := k)).symm]
    simp

/-- A periodic function at the predecessor in the polygon. -/
theorem apply_fin_sub_one {B : Type*} (G : ℤ → B) (hG : ∀ y, G (y + (n + 1 : ℕ)) = G y)
    (y : Fin (n + 1)) : G ((y - 1 : Fin (n + 1)) : ℕ) = G ((y : ℕ) - 1) := by
  rcases Fin.eq_zero_or_eq_succ y with rfl | ⟨k, rfl⟩
  · rw [show (0 : Fin (n + 1)) - 1 = Fin.last n from
      sub_eq_iff_eq_add.2 (Fin.last_add_one n).symm, ← hG ((0 : Fin (n + 1)) - 1 : ℤ)]
    congr 1
    simp
  · rw [show k.succ - 1 = k.castSucc from
      sub_eq_iff_eq_add.2 (Fin.coeSucc_eq_succ (a := k)).symm]
    congr 1
    simp

/-- A sum over the nodes is a sum over `1, …, n + 1`. -/
theorem sum_nodeRep {B : Type*} [AddCommMonoid B] (F : ℤ → B) :
    ∑ j : Fin (n + 1), F (nodeRep j) = ∑ r ∈ Finset.range (n + 1), F (r + 1) := by
  rw [Fin.sum_univ_succ, Finset.sum_range_succ, add_comm]
  congr 1
  · rw [← Fin.sum_univ_eq_sum_range (fun r : ℕ => F (r + 1))]
    exact Finset.sum_congr rfl fun k _ => congrArg F (by simp [nodeRep, Fin.succ_ne_zero])

section

variable {P : Fin 3 → A} {mid : Fin (n + 1)} {r : Type*}

/-- The boundary of the edges of the pants times an identity, on chains which vanish on the
seams. -/
theorem tensorMatrix_pantsEdgeBoundary_mul (F : Matrix (PantsEdge n × Fin (n + 1)) r A)
    (i : Fin 3) (j y : Fin (n + 1)) (c : r) (hF : ∀ k, F (.inr k, y) c = 0) :
    (tensorMatrix (pantsEdgeBoundary P mid) (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) * F)
        ((i, j), y) c =
      (if j - 1 = 0 then P i else 1) * F (.inl (i, j - 1), y) c - F (.inl (i, j), y) c := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [tensorMatrix, of_apply, Matrix.one_apply, ite_smul, one_smul, zero_smul, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Fintype.sum_sum_type, hF, mul_zero,
    Finset.sum_const_zero, add_zero]
  simp only [pantsEdgeBoundary, of_apply, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_eq_single (i, j - 1)]
    · simp
    · rintro ⟨k, l⟩ - hne
      rw [if_neg, zero_mul]
      intro h
      simp only [Prod.mk.injEq] at h
      exact hne (Prod.ext h.1.symm (eq_sub_of_add_eq h.2.symm))
    · simp
  · simp

/-- An identity times the boundary of the polygon. -/
theorem tensorMatrix_polygonBoundary_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Matrix (ι × Fin (n + 1)) r A) (x : ι) (y : Fin (n + 1)) (c : r) :
    (tensorMatrix (1 : Matrix ι ι A) (polygonBoundary n) * F) (x, y) c =
      F (x, y - 1) c - F (x, y) c := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x]
  · simp only [tensorMatrix, polygonBoundary, of_apply, Matrix.one_apply_eq, smul_one_mul]
    simp only [sub_smul, ite_smul, one_smul, zero_smul, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_eq_single (y - 1)]
      · simp
      · intro z _ hz
        rw [if_neg fun h => hz (eq_sub_of_add_eq h.symm)]
      · simp
    · simp
  · intro z _ hz
    simp [tensorMatrix, hz.symm]
  · simp

end

variable {P : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ} {mid : Fin (n + 1)} {s : Fin 3 → Slope}

/-- **Staircases are meridians**: their chains and those of the bands are a capping. -/
theorem isCapping_meridians (hmid : 2 * (mid : ℕ) = n + 1)
    (hP : ∀ i, P i ^ (s i).β.toNat = 1) :
    IsCapping P mid (meridians s P mid) (bands s P mid) (capExponent s)
      (fun i => (s i).β.toNat) (fun i => ((s i).b % (s i).β).toNat) fun i => (s i).α := by
  have hn : n ≠ 0 := by omega
  have hh : ((mid : ℕ) : ℤ) ≠ 0 := by omega
  have hN : ((n + 1 : ℕ) : ℤ) = 2 * ((mid : ℕ) : ℤ) := by omega
  have hball : ∀ (e : ProductEdge n n) (i : Fin 3) (b : Bool),
      (meridians s P mid * ballBoundary P (capExponent s)) e (i, b) =
        if b then meridians s P mid e (i, false) * P i ^ ((s i).b % (s i).β).toNat -
          meridians s P mid e (i, true)
        else meridians s P mid e (i, true) - meridians s P mid e (i, false) := by
    intro e i b
    rw [Matrix.mul_apply, Fintype.sum_prod_type,
      Finset.sum_eq_single i (fun j _ hj => by simp [ballBoundary, hj]) (by simp),
      Fintype.sum_bool]
    cases b <;> simp [ballBoundary, capExponent, sub_eq_add_neg, add_comm]
  refine ⟨?_, ?_, fun i => ?_, fun i => ?_, fun i => by simp [capExponent]⟩
  · ext ⟨⟨i, j⟩, y⟩ ⟨i', b⟩ : 1
    rw [productBoundaryOne, ← fromRows_toRows (meridians s P mid), fromCols_mul_fromRows,
      Matrix.add_apply, tensorMatrix_pantsEdgeBoundary_mul _ _ _ _ _ fun k => rfl,
      tensorMatrix_polygonBoundary_mul, Matrix.zero_apply]
    simp only [toRows₁, toRows₂, meridians, of_apply]
    by_cases hi : i = i'
    · subst hi
      simp only [if_true]
      rw [ite_mul_nodeRep hn (fun x => (s i).arcCoeff (mid : ℕ) (P i) (capIndex b) (x, (y : ℕ)))
          (fun x => by simpa only [hN] using Slope.mul_arcCoeff_add hh (hP i) _ x _),
        apply_fin_sub_one (fun z => (s i).fibreCoeff (mid : ℕ) (P i) (capIndex b) (nodeRep j, z))
          (fun z => by simpa only [hN] using Slope.fibreCoeff_add hh (hP i) _ _ z)]
      rw [← add_sub_assoc]
      exact (s i).boundary_discCoeff _ _ _ _ _
    · simp [hi]
  · ext e ⟨i', b⟩ : 1
    rw [Matrix.add_apply, hball, Matrix.zero_apply, productBoundaryTwo,
      ← fromRows_toRows (bands s P mid), fromBlocks_mul_fromRows,
      show toRows₁ (bands s P mid) = 0 from rfl, Matrix.mul_zero, Matrix.mul_zero, zero_add,
      zero_add]
    have h2 : ∀ (x : ℤ × ℤ), (s i').arcCoeff (mid : ℕ) (P i') 2 x =
        (s i').arcCoeff (mid : ℕ) (P i') 0 x * P i' ^ ((s i').b % (s i').β).toNat := fun x => by
      simpa [Slope.rot] using Slope.arcCoeff_add_two hh (hP i') 0 x
    have h3 : ∀ (x : ℤ × ℤ), (s i').fibreCoeff (mid : ℕ) (P i') 2 x =
        (s i').fibreCoeff (mid : ℕ) (P i') 0 x * P i' ^ ((s i').b % (s i').β).toNat := fun x => by
      simpa [Slope.rot] using Slope.fibreCoeff_add_two hh (hP i') 0 x
    rcases e with ⟨e, y⟩ | ⟨⟨i, j⟩, y⟩
    · rw [fromRows_apply_inl, Matrix.neg_mul, Matrix.neg_apply, tensorMatrix_polygonBoundary_mul]
      rcases e with ⟨i, j⟩ | k
      · simp only [toRows₂, bands, meridians, of_apply]
        by_cases hi : i = i'
        · subst hi
          simp only [if_true]
          rw [apply_fin_sub_one (fun z => (s i).bandCoeff (mid : ℕ)
              (P i) (capIndex b) (nodeRep j, z))
              (fun z => by simpa only [hN] using Slope.bandCoeff_add hh (hP i) _ _ z), neg_sub,
            (s i).boundary_bandCoeff_arc]
          cases b <;> simp [capIndex, h2]
        · simp [hi]
      · simp [toRows₂, bands, meridians]
    · rw [fromRows_apply_inr, tensorMatrix_pantsEdgeBoundary_mul _ _ _ _ _ fun k => rfl]
      simp only [toRows₂, bands, meridians, of_apply]
      by_cases hi : i = i'
      · subst hi
        simp only [if_true]
        rw [ite_mul_nodeRep hn (fun x => (s i).bandCoeff (mid : ℕ) (P i) (capIndex b) (x, (y : ℕ)))
            (fun x => by simpa only [hN] using Slope.mul_bandCoeff_add hh (hP i) _ x _),
          show (s i).bandCoeff (mid : ℕ) (P i) (capIndex b) (nodeRep j - 1, (y : ℕ)) -
              (s i).bandCoeff (mid : ℕ) (P i) (capIndex b) (nodeRep j, (y : ℕ)) = _ from
            (s i).boundary_bandCoeff_fibre _ _ _ (nodeRep j, (y : ℕ))]
        cases b <;> simp [capIndex, h3]
      · simp [hi]
  · refine ⟨∑ y : Fin (n + 1), (s i).arcCoeff (mid : ℕ) (X : ℤ[X]) 0 ((n + 1 : ℕ), (y : ℕ)),
      ∑ j : Fin (n + 1), (s i).fibreCoeff (mid : ℕ) (X : ℤ[X]) 0 (nodeRep j, (n : ℕ)),
      fun j => ?_, ?_, ?_, ?_⟩
    · rw [productProjectionOne, ← fromRows_toRows (meridians s P mid), fromBlocks_mul_fromRows,
        Matrix.zero_mul, Matrix.zero_mul, add_zero, zero_add, fromRows_apply_inl, Matrix.mul_apply,
        map_sum, Finset.mul_sum, Fintype.sum_prod_type, Fintype.sum_sum_type,
        Fintype.sum_prod_type, Finset.sum_eq_single i, Finset.sum_eq_single (0 : Fin (n + 1))]
      · have hmap : ∀ t, Polynomial.aeval (P i) ((s i).potential (X : ℤ[X]) t) =
            (s i).potential (P i) t := fun t => by
          simpa using (s i).map_potential (A := ℤ[X])
            (Polynomial.aeval (P i) : ℤ[X] →ₐ[ℤ] Matrix (Fin 3) (Fin 3) ℝ).toRingHom X t
        simp [toRows₁, meridians, tensorMatrix, wedgeEdge, polygonNode, nodeRep, capIndex,
          Slope.arcCoeff, hmap]
      · intro k _ hk
        simp [toRows₁, tensorMatrix, wedgeEdge, hk]
      · simp
      · intro k _ hk
        simp [toRows₁, meridians, hk]
      · simp
    · rw [productProjectionOne, ← fromRows_toRows (meridians s P mid), fromBlocks_mul_fromRows,
        Matrix.zero_mul, Matrix.zero_mul, add_zero, zero_add, fromRows_apply_inr, Matrix.mul_apply,
        map_sum, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single i]
      · have hmap : ∀ t, Polynomial.aeval (P i) ((s i).potential (X : ℤ[X]) t) =
            (s i).potential (P i) t := fun t => by
          simpa using (s i).map_potential (A := ℤ[X])
            (Polynomial.aeval (P i) : ℤ[X] →ₐ[ℤ] Matrix (Fin 3) (Fin 3) ℝ).toRingHom X t
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_eq_single (Fin.last n)]
        · simp [toRows₂, meridians, tensorMatrix, wedgeNode, polygonEdge, capIndex,
            Slope.fibreCoeff, hmap]
        · intro z _ hz
          simp [toRows₂, tensorMatrix, polygonEdge, hz]
        · simp
      · intro k _ hk
        simp [toRows₂, meridians, hk]
      · simp
    · have hev : ∀ t, ((s i).potential (X : ℤ[X]) t).eval 1 = t := fun t => by
        have h := (s i).map_potential (Polynomial.evalRingHom (1 : ℤ)) X t
        simpa [Slope.potential_one] using h
      simp only [eval_finsetSum, Slope.arcCoeff, eval_sub, hev]
      rw [Fin.sum_univ_eq_sum_range (fun y : ℕ =>
        (s i).level (mid : ℕ) 0 ((n + 1 : ℕ), (y : ℕ)) -
          (s i).level (mid : ℕ) 0 ((n + 1 : ℕ), (y : ℤ) - 1))]
      have h := Finset.sum_range_sub
        (fun y : ℕ => (s i).level (mid : ℕ) 0 ((n + 1 : ℕ), (y : ℤ) - 1)) (n + 1)
      simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Nat.cast_zero, zero_sub] at h
      push_cast
      rw [h, show (n : ℤ) = -1 + 2 * ((mid : ℕ) : ℤ) by omega, Slope.level_add_snd hh,
        add_sub_cancel_left, Int.toNat_of_nonneg (s i).β_pos.le]
    · have hev : ∀ t, ((s i).potential (X : ℤ[X]) t).eval 1 = t := fun t => by
        have h := (s i).map_potential (Polynomial.evalRingHom (1 : ℤ)) X t
        simpa [Slope.potential_one] using h
      simp only [eval_finsetSum, Slope.fibreCoeff, eval_sub, hev]
      rw [sum_nodeRep (fun x => (s i).level (mid : ℕ) 0 (x - 1, (n : ℕ)) -
        (s i).level (mid : ℕ) 0 (x, (n : ℕ)))]
      have h := Finset.sum_range_sub'
        (fun r : ℕ => (s i).level (mid : ℕ) 0 ((r : ℤ), (n : ℕ))) (n + 1)
      simp only [add_sub_cancel_right]
      push_cast at h ⊢
      rw [h, show ((n : ℤ) + 1) = 0 + 2 * ((mid : ℕ) : ℤ) by omega, Slope.level_add_fst hh]
      ring
  · refine ⟨fun b => (s i).bandCoeff (mid : ℕ) (X : ℤ[X]) (capIndex b) ((n + 1 : ℕ), (n : ℕ)),
      fun b j => ?_, ?_⟩
    · rw [productProjectionTwo, ← fromRows_toRows (bands s P mid), fromCols_mul_fromRows,
        Matrix.zero_mul, zero_add, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sum_type,
        Fintype.sum_prod_type, Finset.sum_eq_single i, Finset.sum_eq_single (0 : Fin (n + 1)),
        Finset.sum_eq_single (Fin.last n)]
      · have hmap : ∀ t, Polynomial.aeval (P i) ((s i).potential (X : ℤ[X]) t) =
            (s i).potential (P i) t := fun t => by
          simpa using (s i).map_potential (A := ℤ[X])
            (Polynomial.aeval (P i) : ℤ[X] →ₐ[ℤ] Matrix (Fin 3) (Fin 3) ℝ).toRingHom X t
        simp [toRows₂, bands, tensorMatrix, wedgeEdge, polygonEdge, nodeRep, Slope.bandCoeff, hmap]
      · intro z _ hz
        simp [tensorMatrix, polygonEdge, hz]
      · simp
      · intro k _ hk
        simp [tensorMatrix, wedgeEdge, hk]
      · simp
      · intro k _ hk
        simp [toRows₂, bands, hk]
      · simp
    · have hev : ∀ t, ((s i).potential (X : ℤ[X]) t).eval 1 = t := fun t => by
        have h := (s i).map_potential (Polynomial.evalRingHom (1 : ℤ)) X t
        simpa [Slope.potential_one] using h
      simp only [Slope.bandCoeff, eval_sub, hev, capIndex, cond_false, cond_true]
      rw [show (1 : ℤ) + 1 = 0 + 2 by norm_num, Slope.level_add_two hh, zero_add]
      ring

end Gauge.SeifertTorsion
