/-
Lescop's sum under a blow-down, on potential families.
-/
import Canon.Lemmas.Lescop.BorderedFigureEight
import Canon.Lemmas.Lescop.TwistSum

/-!
# Lescop's sum under a blow-down

With an unknot `U` of framing `ε = ±1` and linking numbers `l` the sum of the link with `U`, and
`det (e - ε l lᵀ) / 8`, is `ε` times the sum of the link that surgery on `U` leaves.  Both sides
are the coefficient of the product of all the variables in a ring where the variables have square
zero: there the sums over sublinks are rational functions of the solution of `v = y (l + e v)`.

## Main results

* `Lescop.formulaSum_blowDown`
-/

noncomputable section

namespace Lescop

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]

/-- The sum over `S` of `y^S (-1)^|S| det E_S` is `det (1 - diag y · E)`. -/
theorem sum_prod_mul_principalMinor [Algebra ℚ R] (y : ι → R) (E : Matrix ι ι ℤ) :
    ∑ S, (∏ i ∈ S, y i) * algebraMap ℚ R ((-1) ^ S.card * (principalMinor E S : ℚ)) =
      (1 - Matrix.diagonal y * E.map (Int.cast : ℤ → R)).det := by
  rw [det_one_sub_mul_eq_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hdet : ((E.map (Int.cast : ℤ → R)).submatrix (Subtype.val : S → ι) Subtype.val).det =
      (principalMinor E S : R) := by
    rw [principalMinor, ← eq_intCast (Int.castRingHom R), RingHom.map_det]
    rfl
  rw [hdet]
  simp only [map_mul, map_pow, map_neg, map_one, map_intCast]
  ring

/-- Surgery on a new index multiplies `det (1 - diag y · e)` by `1 + ε ∑ l v`. -/
theorem det_one_sub_mul_blowDownMatrix (y v : ι → R) (e : Matrix ι ι ℤ) (l : ι → ℤ) (ε : ℤ)
    (hv : ∀ i, v i = y i * ((l i : R) + ∑ j, (e i j : R) * v j)) :
    (1 - Matrix.diagonal y * (blowDownMatrix e l ε).map (Int.cast : ℤ → R)).det =
      (1 - Matrix.diagonal y * e.map (Int.cast : ℤ → R)).det *
        (1 + (ε : R) * ∑ i, (l i : R) * v i) := by
  have h : (1 - Matrix.diagonal y * (blowDownMatrix e l ε).map (Int.cast : ℤ → R)) =
      (1 - Matrix.diagonal y * e.map (Int.cast : ℤ → R)) *
        (1 + Matrix.replicateCol Unit (fun i => (ε : R) * v i) *
          Matrix.replicateRow Unit fun i => (l i : R)) := by
    ext i j
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, ← Matrix.mul_assoc]
    simp only [Matrix.mul_apply, Fintype.sum_unique, Matrix.sub_apply, Matrix.one_apply,
      Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Matrix.map_apply, blowDownMatrix, Matrix.replicateCol_apply, Matrix.replicateRow_apply,
      sub_mul, one_mul, Finset.sum_sub_distrib]
    have hs : ∑ k, y i * (e i k : R) * ((ε : R) * v k) =
        (ε : R) * (y i * ∑ k, (e i k : R) * v k) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hs]
    push_cast
    linear_combination (-(ε : R) * (l j : R)) * hv i
  rw [h, Matrix.det_mul, Matrix.det_one_add_replicateCol_mul_replicateRow]
  congr 1
  rw [Finset.mul_sum]
  exact congrArg (1 + ·) (Finset.sum_congr rfl fun i _ => by ring)

/-- The variables with zero at the auxiliary knot. -/
def auxVar (y : ι → R) : Option ι → R := fun o => o.elim 0 y

/-- Sums weighted by the variables that vanish at the auxiliary knot reduce to the sets without
it. -/
theorem sum_prod_auxVar (y : ι → R) (f : Finset (Option ι) → R) :
    ∑ K : Finset (Option ι), (∏ o ∈ K, auxVar y o) * f K =
      ∑ J : Finset ι, (∏ i ∈ J, y i) * f (J.map Function.Embedding.some) := by
  simp [sum_finset_option, auxVar]

theorem coeff_squareFree_insertNone (K : Finset ι) (f : MvPolynomial (Option ι) ℚ) :
    MvPolynomial.coeff (squareFree K.insertNone) f =
      MvPolynomial.coeff (squareFree K) ((MvPolynomial.optionEquivLeft ℚ ι f).coeff 1) := by
  rw [MvPolynomial.optionEquivLeft_coeff_coeff]
  congr 1
  ext (_ | i) <;> simp [squareFree_apply]

variable {e : Matrix ι ι ℤ} {l : ι → ℤ} {ε : ℤ}

/-- The identity behind the blow-down in a ring with variables of square zero. -/
theorem TwistData.exists_figureEight_identity [Algebra ℚ R] (he : e.IsSymm)
    (hε : ε = 1 ∨ ε = -1) (T : TwistData (auxMatrix e) (auxVector l) ε)
    (hU : T.source.zeta {none} = -1 / 24) {Y : ι → R} (hY : ∀ i, Y i * Y i = 0) :
    ∃ vi : ι → R, (∀ i, vi i = Y i * ((l i : R) + ∑ j, (e i j : R) * vi j)) ∧
      (1 + (ε : R) * ∑ i, (l i : R) * vi i) *
          ((ε : R) * (T.target.qSum (auxVar Y) - T.base.qSum (auxVar Y)) +
            3 * algebraMap ℚ R (1 / 24) + algebraMap ℚ R (1 / 24) * ((ε : R) *
              (∑ J : Finset ι, (∏ i ∈ J, Y i) *
                  (figureEightOn (consMatrix e l ε) (J.map Function.Embedding.some) : R) -
                ∑ J : Finset ι, (∏ i ∈ J, Y i) *
                  (figureEightOn (blowDownMatrix e l ε) J : R)))) +
        (gen (auxVar Y) T.source.qCoeff ∅ - algebraMap ℚ R (1 / 24) *
          ∑ J : Finset ι, (∏ i ∈ J, Y i) *
            (figureEightOn (consMatrix e l ε) J.insertNone : R)) = 0 := by
  set y : Option ι → R := auxVar Y with hydef
  have hy : ∀ o, y o * y o = 0 := by
    rintro (_ | i)
    · simp [hydef, auxVar]
    · exact hY i
  have hy0 : y none = 0 := rfl
  obtain ⟨v, k, hv, hk, -, hQ⟩ := T.source.exists_gen_eq (e := auxMatrix e) hy
  set vi : ι → R := fun i => v (some i) with hvi
  set ki : ι → R := fun i => k (some i) with hki
  have hv0 : v none = 0 := by rw [hv, hy0, zero_mul]
  have hk0 : k none = 0 := by rw [hk, hy0, zero_mul]
  set w : ι → R := fun i => (l i : R) + ∑ j, (e i j : R) * vi j with hw
  have hvw : ∀ i, vi i = Y i * w i := fun i => by
    simp only [hvi, hw]
    rw [hv (some i), Fintype.sum_option, hv0]
    simp [hydef, auxVar, auxVector, auxMatrix, consMatrix]
  have hkw : ∀ i, ki i = Y i * (w i ^ 3 + ∑ j, (e i j : R) * ki j) := fun i => by
    simp only [hki, hw, hvi]
    rw [hk (some i), Fintype.sum_option, hv0, Fintype.sum_option, hk0]
    simp [hydef, auxVar, auxVector, auxMatrix, consMatrix]
  refine ⟨vi, hvw, ?_⟩
  set G := ∑ i, (l i : R) * vi i with hG
  set u : R := 1 + (ε : R) * G with hu
  obtain ⟨ui, hui⟩ : ∃ ui, u * ui = 1 := by
    have hx : ∀ i, (l i : R) * vi i * ((l i : R) * vi i) = 0 := fun i => by
      rw [hvw i]; linear_combination (l i : R) ^ 2 * w i ^ 2 * hY i
    have h := (one_sub_mul_sum_powerset hx (-(ε : R))).1
    rw [show (1 : R) - -(ε : R) * ∑ i, (l i : R) * vi i = u by rw [hu, hG]; ring] at h
    exact ⟨_, h⟩
  have hεsq : (ε : R) * (ε : R) = 1 := by rcases hε with rfl | rfl <;> simp
  set v' : Option ι → R := fun o => v o * ui with hv'def
  have hv' : ∀ o, v' o = y o * ((auxVector l o : R) +
      ∑ j, (blowDownMatrix (auxMatrix e) (auxVector l) ε o j : R) * v' j) := by
    rintro (_ | i)
    · simp [hv'def, hv0, hy0]
    · have h1 : ∑ j, (blowDownMatrix (auxMatrix e) (auxVector l) ε (some i) j : R) * v' j =
          (∑ j, (e i j : R) * vi j) * ui - (ε : R) * (l i : R) * G * ui := by
        rw [Fintype.sum_option, hG, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul,
          ← Finset.sum_sub_distrib]
        simp only [hv'def, hv0, zero_mul, mul_zero, zero_add]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [hvi, blowDownMatrix, auxMatrix, consMatrix, auxVector, Option.elim_some,
          Int.cast_sub, Int.cast_mul]
        ring
      rw [h1]
      have h2 := hvw i
      simp only [hv'def, hydef, auxVar, auxVector, Option.elim_some, hvi, hw] at h2 ⊢
      linear_combination ui * h2 + Y i * (l i : R) * hui
  -- the figure-eight linkings
  have hwY : ∀ i, w i = (l i : R) + ∑ m, (e i m : R) * Y m * w m := fun i => by
    refine congrArg ((l i : R) + ·) (Finset.sum_congr rfl fun m _ => ?_)
    rw [hvw m, mul_assoc]
  have hlY : ∑ m, (l m : R) * Y m * w m = G :=
    Finset.sum_congr rfl fun m _ => by rw [hvw m, mul_assoc]
  obtain ⟨c, h8s, h8i, h8A⟩ := exists_figureEight_sums he l hε hY hwY (ui := ui)
    (by rw [hlY]; exact hui)
  rw [hlY] at h8i
  have hsymm : ∀ i j, (e i j : R) = (e j i : R) := fun i j => by rw [he.apply i j]
  set W := ∑ i, Y i * w i ^ 4 with hW
  have hWk : ∑ i, (l i : R) * ki i = W := by
    have h1 : ∀ i, (l i : R) * ki i =
        w i * ki i - (∑ j, (e i j : R) * vi j) * ki i := fun i => by simp only [hw]; ring
    have h2 : ∀ i, w i * ki i = Y i * w i ^ 4 + vi i * ∑ j, (e i j : R) * ki j := fun i => by
      linear_combination w i * hkw i - (∑ j, (e i j : R) * ki j) * hvw i
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_sub_distrib,
      Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_add_distrib, ← hW, add_sub_assoc,
      add_eq_left, sub_eq_zero]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [hsymm j i]; ring
  -- the twist
  have hsum : ∀ f : Option ι → R, f none = 0 →
      ∑ o, (auxVector l o : R) * f o = ∑ i, (l i : R) * f (some i) := fun f hf => by
    rw [Fintype.sum_option, hf]; simp [auxVector]
  have hea : ∀ j : Option ι, j ≠ none → auxMatrix e none j = 1 := by
    rintro (_ | j) hj
    · exact absurd rfl hj
    · rfl
  have hm := T.sq_mul_sum_coeff_sub hy (a := none) hy0 rfl hea hv hv' (fun o => ⟨_, hk o⟩) hQ
  rw [hsum v hv0, hsum k hk0, hsum v' (by simp [hv'def, hv0]), hU] at hm
  have hG' : ∑ i, (l i : R) * v' (some i) = G * ui := by
    rw [hG, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by simp only [hv'def, hvi]; ring
  rw [hG', show ∑ i, (l i : R) * k (some i) = W from hWk,
    show algebraMap ℚ R (-1 / 24) = -algebraMap ℚ R (1 / 24) by rw [← map_neg]; norm_num] at hm
  have hA : u ^ 2 * ∑ i, Y i * (c i - (ε : R) * ui * w i * w i) ^ 2 =
      u ^ 2 * ∑ i, Y i * c i ^ 2 - 2 * (ε : R) * u * ∑ i, Y i * c i * w i ^ 2 + W := by
    simp only [hW, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination (-2 * (ε : R) * u * Y i * c i * w i ^ 2 +
      (u * ui + 1) * ((ε : R) * (ε : R)) * Y i * w i ^ 4) * hui + Y i * w i ^ 4 * hεsq
  rw [h8s, h8i, h8A]
  set t := algebraMap ℚ R (1 / 24) with ht
  set Γ := gen y T.source.qCoeff ∅
  have hkey : u * (u * ((ε : R) * (T.target.qSum y - T.base.qSum y) + 3 * t +
      t * ((ε : R) * ((∑ i, Y i * c i ^ 2 + ∑ i, Y i) -
        (∑ i, Y i * (c i - (ε : R) * ui * w i * w i) ^ 2 + ∑ i, Y i)))) +
      (Γ - t * (((ε : R) + G) ^ 2 + 1 + 2 * ∑ i, Y i * c i * w i ^ 2))) = 0 := by
    change u ^ 2 * _ = -(ε : R) * u * Γ + (ε : R) ^ 2 * t * W at hm
    linear_combination (ε : R) * hm - (ε : R) * t * hA - (ε : R) * t * u * G * hui +
      (2 * t * u - t * u ^ 2 + 2 * t * u * (∑ i, Y i * c i * w i ^ 2) + (ε : R) * t * W -
        u * Γ) * hεsq + t * u * G * (hu : u = 1 + (ε : R) * G) * (ε : R) +
      (G ^ 2 * t - 3 * t - 3 * (ε : R) * G * t + (ε : R) * G ^ 3 * t) * hεsq
  linear_combination ui * hkey - (u * ((ε : R) * (T.target.qSum y - T.base.qSum y) + 3 * t +
      t * ((ε : R) * ((∑ i, Y i * c i ^ 2 + ∑ i, Y i) -
        (∑ i, Y i * (c i - (ε : R) * ui * w i * w i) ^ 2 + ∑ i, Y i)))) +
      (Γ - t * (((ε : R) + G) ^ 2 + 1 + 2 * ∑ i, Y i * c i * w i ^ 2))) * hui

/-- The blow-down identity for Lescop's sum. -/
theorem formulaSum_blowDown (e : Matrix ι ι ℤ) (he : e.IsSymm) (l : ι → ℤ) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) (T : TwistData (auxMatrix e) (auxVector l) ε)
    (hU : T.source.zeta {none} = -1 / 24) :
    formulaSum (consMatrix e l ε)
          (fun J => T.source.zeta (J.map Function.Embedding.some.optionMap)) +
        ((blowDownMatrix e l ε).det : ℚ) / 8 =
      ε * formulaSum (blowDownMatrix e l ε)
        (fun J => T.target.zeta (J.map Function.Embedding.some)) := by
  set A := blowDownMatrix e l ε with hA
  obtain ⟨vi, hvi, hid⟩ := T.exists_figureEight_identity he hε hU
    (R := SquareZeroRing ι) (Y := squareZeroVar) squareZeroVar_mul_self
  set cs : Finset ι → ℚ := fun J => MvPolynomial.coeff
    (squareFree (J.map Function.Embedding.some)) (T.base.qPoly (J.map Function.Embedding.some))
    with hcs
  set ct : Finset ι → ℚ := fun J => MvPolynomial.coeff
    (squareFree (J.map Function.Embedding.some)) (T.target.qPoly (J.map Function.Embedding.some))
    with hct
  set g1 : Finset ι → ℚ := fun J =>
    (if J.Nonempty then (ε : ℚ) * (ct J - cs J) else 1 / 8) + 1 / 24 * ((ε : ℚ) *
      ((figureEightOn (consMatrix e l ε) (J.map Function.Embedding.some) : ℚ) -
        (figureEightOn A J : ℚ))) with hg1
  set g2 : Finset ι → ℚ := fun J => T.source.qCoeff (J.map Function.Embedding.some) ∅ -
    1 / 24 * (figureEightOn (consMatrix e l ε) J.insertNone : ℚ) with hg2
  have hzero : (∑ S, (∏ i ∈ S, squareZeroVar i) *
        algebraMap ℚ (SquareZeroRing ι) ((-1) ^ S.card * (principalMinor A S : ℚ))) *
        (∑ J, (∏ i ∈ J, squareZeroVar i) * algebraMap ℚ (SquareZeroRing ι) (g1 J)) +
      (∑ S, (∏ i ∈ S, squareZeroVar i) *
        algebraMap ℚ (SquareZeroRing ι) ((-1) ^ S.card * (principalMinor e S : ℚ))) *
        (∑ J, (∏ i ∈ J, squareZeroVar i) * algebraMap ℚ (SquareZeroRing ι) (g2 J)) = 0 := by
    set Y : ι → SquareZeroRing ι := squareZeroVar
    set φ := algebraMap ℚ (SquareZeroRing ι) with hφ
    have hqSum : ∀ {e' : Matrix (Option ι) (Option ι) ℤ} (F : PotentialFamily e'),
        F.qSum (auxVar Y) = ∑ J : Finset ι, (∏ i ∈ J, Y i) *
          if J.Nonempty then φ (MvPolynomial.coeff (squareFree (J.map Function.Embedding.some))
            (F.qPoly (J.map Function.Embedding.some))) else 0 := fun F => by
      rw [PotentialFamily.qSum, Finset.sum_filter]
      simp only [← mul_ite_zero]
      rw [sum_prod_auxVar]
      simp only [Finset.map_nonempty, hφ]
    have h8 : φ (1 / 8) = 3 * φ (1 / 24) := by
      rw [← map_ofNat φ 3, ← map_mul]; norm_num
    have hsplit : ∑ J : Finset ι, (∏ i ∈ J, Y i) *
        φ (if J.Nonempty then (ε : ℚ) * (ct J - cs J) else 1 / 8) =
        (ε : SquareZeroRing ι) * (T.target.qSum (auxVar Y) - T.base.qSum (auxVar Y)) +
          3 * φ (1 / 24) := by
      rw [hqSum, hqSum, ← Finset.sum_sub_distrib, Finset.mul_sum, ← h8,
        show φ (1 / 8) = ∑ J : Finset ι, if J = ∅ then φ (1 / 8) else 0 by simp,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun J _ => ?_
      rcases J.eq_empty_or_nonempty with rfl | hJ
      · simp
      · simp only [if_pos hJ, if_neg hJ.ne_empty, hct, hcs, map_mul, map_sub, map_intCast]
        ring
    have hgen : gen (auxVar Y) T.source.qCoeff ∅ = ∑ J : Finset ι, (∏ i ∈ J, Y i) *
        φ (T.source.qCoeff (J.map Function.Embedding.some) ∅) := by
      rw [gen, ← sum_prod_auxVar Y fun K => φ (T.source.qCoeff K ∅)]
      simp [hφ]
    rw [sum_prod_mul_principalMinor, sum_prod_mul_principalMinor, hA,
      det_one_sub_mul_blowDownMatrix Y vi e l ε hvi, mul_assoc, ← mul_add]
    convert mul_zero _ using 2
    refine Eq.trans ?_ hid
    have e1 : ∑ J : Finset ι, (∏ i ∈ J, Y i) * φ (g1 J) =
        ∑ J : Finset ι, (∏ i ∈ J, Y i) *
          φ (if J.Nonempty then (ε : ℚ) * (ct J - cs J) else 1 / 8) +
        φ (1 / 24) * ((ε : SquareZeroRing ι) * (∑ J : Finset ι, (∏ i ∈ J, Y i) *
            (figureEightOn (consMatrix e l ε) (J.map Function.Embedding.some) : SquareZeroRing ι) -
          ∑ J : Finset ι, (∏ i ∈ J, Y i) * (figureEightOn A J : SquareZeroRing ι))) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun J _ => ?_
      simp only [hg1, map_add, map_mul, map_sub, map_intCast]
      ring
    have e2 : ∑ J : Finset ι, (∏ i ∈ J, Y i) * φ (g2 J) =
        ∑ J : Finset ι, (∏ i ∈ J, Y i) * φ (T.source.qCoeff (J.map Function.Embedding.some) ∅) -
        φ (1 / 24) * ∑ J : Finset ι, (∏ i ∈ J, Y i) *
            (figureEightOn (consMatrix e l ε) J.insertNone : SquareZeroRing ι) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun J _ => ?_
      simp only [hg2, map_mul, map_sub, map_intCast]
      ring
    rw [← hsplit, hgen, e1, e2]
  have hsum := sum_compl_mul_add_eq_zero
    (fun S => (-1) ^ S.card * (principalMinor A S : ℚ)) g1
    (fun S => (-1) ^ S.card * (principalMinor e S : ℚ)) g2 hzero
  have hsrc : ∀ J : Finset ι,
      T.source.zeta ((J.map Function.Embedding.some).map Function.Embedding.some.optionMap) =
        (-1) ^ (J.card - 1) * cs J := by
    intro J
    have h := T.base.zeta_eq_coeff (J.map Function.Embedding.some)
    have h' : T.base.zeta (J.map Function.Embedding.some) = T.source.zeta
        ((J.map Function.Embedding.some).map Function.Embedding.some) :=
      T.source.restrict_zeta _ _
    rw [Finset.card_map, h'] at h
    rw [show (J.map Function.Embedding.some).map Function.Embedding.some.optionMap =
      (J.map Function.Embedding.some).map Function.Embedding.some by
        rw [Finset.map_map, Finset.map_map]; rfl, h]
  have hins : ∀ J : Finset ι, T.source.zeta (J.insertNone.map Function.Embedding.some.optionMap) =
      (-1) ^ J.card * T.source.qCoeff (J.map Function.Embedding.some) ∅ := by
    intro J
    rw [show J.insertNone.map Function.Embedding.some.optionMap =
      (J.map Function.Embedding.some).insertNone by
        ext (_ | o) <;> simp [Function.Embedding.optionMap],
      T.source.zeta_eq_coeff, Finset.card_insertNone, Finset.card_map, Nat.add_sub_cancel,
      coeff_squareFree_insertNone]
    simp [PotentialFamily.qCoeff, shiftedCoeff]
  have hsign : ∀ J : Finset ι, ((-1 : ℚ)) ^ Fintype.card ι * (-1) ^ Jᶜ.card = (-1) ^ J.card := by
    intro J
    rw [← Finset.card_add_card_compl J, ← pow_add, add_assoc, pow_add, ← two_mul, pow_mul]
    simp
  rw [← sub_eq_zero]
  refine Eq.trans ?_ (show (-1 : ℚ) ^ Fintype.card ι *
      ∑ J, ((fun S => (-1) ^ S.card * (principalMinor A S : ℚ)) Jᶜ * g1 J +
        (fun S => (-1) ^ S.card * (principalMinor e S : ℚ)) Jᶜ * g2 J) = 0 by rw [hsum, mul_zero])
  rw [formulaSum_option hε, formulaSum_eq_sum A, ← hA, ← principalMinor_univ,
    Finset.mul_sum, Finset.mul_sum,
    show ((principalMinor A univ : ℤ) : ℚ) / 8 = ∑ J : Finset ι,
      if J.Nonempty then 0 else (principalMinor A Jᶜ : ℚ) / 8 by
        rw [Finset.sum_eq_single (∅ : Finset ι)
          (fun J _ hJ => if_pos (Finset.nonempty_iff_ne_empty.mpr hJ)) (by simp)]
        simp,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun J _ => ?_
  have hs := hsign J
  rcases J.eq_empty_or_nonempty with rfl | hJ
  · simp only [Finset.not_nonempty_empty, if_false, hins, hg1, hg2, figureEightOn_empty,
      Finset.map_empty, Int.cast_zero, sub_self, mul_zero, add_zero, Finset.card_empty,
      pow_zero] at hs ⊢
    linear_combination (-((principalMinor A (∅ : Finset ι)ᶜ : ℚ) * (1 / 8) +
      (principalMinor e (∅ : Finset ι)ᶜ : ℚ) * (T.source.qCoeff ∅ ∅ -
        1 / 24 * (figureEightOn (consMatrix e l ε) (∅ : Finset ι).insertNone : ℚ)))) * hs
  · obtain ⟨m, hm⟩ : ∃ m, J.card = m + 1 := ⟨J.card - 1, by have := hJ.card_pos; omega⟩
    have htgt : T.target.zeta (J.map Function.Embedding.some) = (-1) ^ (J.card - 1) * ct J := by
      rw [T.target.zeta_eq_coeff, Finset.card_map]
    simp only [if_pos hJ, hins, hsrc J, htgt, hg1, hg2, hm, Nat.add_sub_cancel] at hs ⊢
    linear_combination (-((principalMinor A Jᶜ : ℚ) * ((ε : ℚ) * (ct J - cs J) +
        1 / 24 * ((ε : ℚ) *
          ((figureEightOn (consMatrix e l ε) (J.map Function.Embedding.some) : ℚ) -
            (figureEightOn A J : ℚ)))) +
      (principalMinor e Jᶜ : ℚ) * (T.source.qCoeff (J.map Function.Embedding.some) ∅ -
          1 / 24 * (figureEightOn (consMatrix e l ε) J.insertNone : ℚ)))) * hs

end Lescop
