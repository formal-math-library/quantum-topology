/-
The weights of a grid diagram twisted by an arc between two of its components.
-/
import Canon.Lemmas.Dowlin.TildeEndgame

/-!
# Twisted weights of the marks of a grid diagram

Fix a row `R` and a column `c` whose common cell is empty, and let `a`, `b` be the columns of the
`O` and the `X` of the row.  The twist of the weights of the marks by `t` gives the cell `(c, R)`
the weight `t` and the `X` of the row `t U_a + U_b`.  Its potential is `(t ^ 2 - 1) U_a ^ 2` less
`t - 1` times the weight of the column `c`, which vanishes where `U_c` is killed: after that the
twisted weighted complex squares to a multiple of the square of one variable.

## Main declarations

* `Grid.potential_update`: the potential is affine in the weight of one cell.
* `FloerLinks.Detection.twistWeight`, `FloerLinks.Detection.potential_twistWeight`.
-/

open Finset Function

namespace Grid

variable {n : ℕ} {A : Type*} [CommRing A]

/-- The product of a function after a change of one value. -/
theorem prod_update_one_mul (f : Fin n → A) (i : Fin n) (a : A) :
    ∏ x, update f i a x = a * ∏ x, update f i 1 x := by
  rw [prod_update_of_mem (mem_univ i), prod_update_of_mem (mem_univ i), one_mul]

/-- The weights of a row after a change of one cell. -/
theorem prod_row_update (w : Fin n × Fin n → A) (v : Fin n × Fin n) (a : A) (i : Fin n) :
    ∏ x, update w v a (x, i) = (∏ x, w (x, i)) +
      if i = v.2 then (a - w v) * ∏ x, update w v 1 (x, v.2) else 0 := by
  obtain ⟨c, r⟩ := v
  split_ifs with h
  · subst h
    have key : ∀ b, ∏ x, update w (c, i) b (x, i) = b * ∏ x, update w (c, i) 1 (x, i) := fun b => by
      have hu : ∀ b', (fun x => update w (c, i) b' (x, i)) = update (fun x => w (x, i)) c b' :=
        fun b' => funext fun x => by by_cases hx : x = c <;> simp [hx]
      rw [hu, hu, prod_update_one_mul]
    have hw := key (w (c, i))
    rw [update_eq_self] at hw
    rw [key, hw]
    ring
  · rw [add_zero]
    exact prod_congr rfl fun x _ => by rw [update_of_ne (by simp [h])]

/-- The weights of a column after a change of one cell. -/
theorem prod_col_update (w : Fin n × Fin n → A) (v : Fin n × Fin n) (a : A) (i : Fin n) :
    ∏ x, update w v a (i, x) = (∏ x, w (i, x)) +
      if i = v.1 then (a - w v) * ∏ x, update w v 1 (v.1, x) else 0 := by
  obtain ⟨c, r⟩ := v
  split_ifs with h
  · subst h
    have key : ∀ b, ∏ x, update w (i, r) b (i, x) = b * ∏ x, update w (i, r) 1 (i, x) := fun b => by
      have hu : ∀ b', (fun x => update w (i, r) b' (i, x)) = update (fun x => w (i, x)) r b' :=
        fun b' => funext fun x => by by_cases hx : x = r <;> simp [hx]
      rw [hu, hu, prod_update_one_mul]
    have hw := key (w (i, r))
    rw [update_eq_self] at hw
    rw [key, hw]
    ring
  · rw [add_zero]
    exact prod_congr rfl fun x _ => by rw [update_of_ne (by simp [h])]

/-- **The potential is affine in the weight of one cell**, with the derivative as coefficient. -/
theorem potential_update (w : Fin n × Fin n → A) (v : Fin n × Fin n) (a : A) :
    potential (update w v a) = potential w + (a - w v) * potentialDerivative w v := by
  simp only [potential, potentialDerivative]
  rw [sum_sub_distrib, sum_sub_distrib, Finset.sum_congr rfl fun i _ => prod_row_update w v a i,
    Finset.sum_congr rfl fun i _ => prod_col_update w v a i, sum_add_distrib, sum_add_distrib,
    sum_ite_eq', sum_ite_eq', if_pos (mem_univ _), if_pos (mem_univ _)]
  ring

/-- A change of rings acts on the derivative of the potential. -/
theorem map_potentialDerivative {B : Type*} [CommRing B] (φ : A →+* B) (w : Fin n × Fin n → A)
    (v : Fin n × Fin n) : φ (potentialDerivative w v) = potentialDerivative (φ ∘ w) v := by
  have h : update (φ ∘ w) v 1 = φ ∘ update w v 1 := by
    rw [comp_update, map_one]
  simp [potentialDerivative, h, map_prod]

/-- A change of rings acts on the potential. -/
theorem map_potential {B : Type*} [CommRing B] (φ : A →+* B) (w : Fin n × Fin n → A) :
    φ (potential w) = potential (φ ∘ w) := by
  simp [potential, map_prod]

end Grid

namespace FloerLinks.Detection

open Grid

variable {n : ℕ} {k B : Type*} [CommRing k] [CommRing B] (G : Grid.Diagram n)
  (φ : MvPolynomial (Fin n) k →+* B) (t : B) (R c : Fin n)

/-- The weights of the marks twisted by `t` along the row `R` and the column `c`. -/
noncomputable def twistWeight : Fin n × Fin n → B :=
  update (update (φ ∘ G.markWeight k) (G.X.symm R, R)
    (t * φ (MvPolynomial.X (G.O.symm R)) + φ (MvPolynomial.X (G.X.symm R)))) (c, R) t

/-- Away from the two cells of the twist the weights are those of the marks. -/
theorem twistWeight_of_row_ne {p : Fin n × Fin n} (h : p.2 ≠ R) :
    twistWeight G φ t R c p = φ (G.markWeight k p) := by
  rw [twistWeight, update_of_ne (fun e => h (congrArg Prod.snd e)),
    update_of_ne (fun e => h (congrArg Prod.snd e))]
  rfl

/-- Without a twist the weights are those of the marks. -/
theorem twistWeight_one (hO : c ≠ G.O.symm R) (hX : c ≠ G.X.symm R) :
    twistWeight G φ 1 R c = φ ∘ G.markWeight k := by
  have h₁ : φ (G.markWeight k (c, R)) = 1 := by
    rw [G.markWeight_of_ne (fun h : R = _ => hO (by rw [h, Equiv.symm_apply_apply]))
      (fun h : R = _ => hX (by rw [h, Equiv.symm_apply_apply])), map_one]
  have h₂ : φ (G.markWeight k (G.X.symm R, R)) =
      φ (MvPolynomial.X (G.O.symm R)) + φ (MvPolynomial.X (G.X.symm R)) := by
    have h := G.markWeight_X (k := k) (G.X.symm R)
    rw [G.X.apply_symm_apply] at h
    rw [h, map_add, add_comm]
  rw [twistWeight, one_mul, ← h₂, ← h₁]
  refine funext fun p => ?_
  rcases eq_or_ne p (c, R) with rfl | hp
  · rw [update_self]
    rfl
  rw [update_of_ne hp]
  rcases eq_or_ne p (G.X.symm R, R) with rfl | hp'
  · rw [update_self]
    rfl
  · rw [update_of_ne hp']

/-- **The potential of the twisted weights.** -/
theorem potential_twistWeight (hO : c ≠ G.O.symm R) (hX : c ≠ G.X.symm R) :
    potential (twistWeight G φ t R c) =
      (t * t - 1) * φ (MvPolynomial.X (G.O.symm R)) ^ 2 -
        (t - 1) * φ (MvPolynomial.X c *
          (MvPolynomial.X c + MvPolynomial.X (G.O.symm (G.X c)))) := by
  set b := G.X.symm R with hb
  set a := G.O.symm R with ha
  have hab : a ≠ b := fun h => G.O_ne_X a (by rw [ha, Equiv.apply_symm_apply, ← ha, h, hb,
    Equiv.apply_symm_apply])
  have hRb : G.X b = R := G.X.apply_symm_apply R
  have hv : φ (G.markWeight k (b, R)) = φ (MvPolynomial.X a) + φ (MvPolynomial.X b) := by
    rw [← hRb, G.markWeight_X, hRb, map_add, add_comm]
  have hd : φ (potentialDerivative (G.markWeight k) (b, R)) =
      φ (MvPolynomial.X a) - φ (MvPolynomial.X b) := by
    rw [← hRb, G.potentialDerivative_markWeight, hRb, map_sub]
  have hcR : φ (G.markWeight k (c, R)) = 1 := by
    rw [G.markWeight_of_ne (fun h : R = _ => hO (by rw [ha, h, Equiv.symm_apply_apply]))
      (fun h : R = _ => hX (by rw [hb, h, Equiv.symm_apply_apply])), map_one]
  set w₁ := update (φ ∘ G.markWeight k) (b, R)
    (t * φ (MvPolynomial.X a) + φ (MvPolynomial.X b)) with hw₁
  have hw₁c : w₁ (c, R) = 1 := by
    rw [hw₁, update_of_ne (by simp [hX]), comp_apply, hcR]
  have hrow : ∏ x, update w₁ (c, R) 1 (x, R) =
      φ (MvPolynomial.X a) * (t * φ (MvPolynomial.X a) + φ (MvPolynomial.X b)) := by
    rw [Fintype.prod_eq_mul a b hab fun x hx => ?_]
    · rw [update_of_ne (by simp [Ne.symm hO]), update_of_ne (by simp [Ne.symm hX]), hw₁,
        update_self, update_of_ne (by simp [hab]), comp_apply]
      conv_lhs => arg 1; rw [← G.O.apply_symm_apply R, ← ha, G.markWeight_O]
    · rcases eq_or_ne x c with rfl | hxc
      · exact update_self ..
      · rw [update_of_ne (by simp [hxc]), hw₁, update_of_ne (by simp [hx.2]), comp_apply,
          G.markWeight_of_ne (fun h : R = _ => hx.1 (by rw [ha, h, Equiv.symm_apply_apply]))
            (fun h : R = _ => hx.2 (by rw [hb, h, Equiv.symm_apply_apply])), map_one]
  have hcol : ∏ x, update w₁ (c, R) 1 (c, x) = φ (MvPolynomial.X c *
      (MvPolynomial.X c + MvPolynomial.X (G.O.symm (G.X c)))) := by
    rw [Fintype.prod_eq_mul (G.O c) (G.X c) (G.O_ne_X c) fun x hx => ?_]
    · have h1 : G.O c ≠ R := fun h => hO (by rw [ha, ← h, Equiv.symm_apply_apply])
      have h2 : G.X c ≠ R := fun h => hX (by rw [hb, ← h, Equiv.symm_apply_apply])
      rw [update_of_ne (by simp [h1]), update_of_ne (by simp [h2]), hw₁,
        update_of_ne (by simp [h1]), update_of_ne (by simp [h2]), comp_apply, comp_apply,
        G.markWeight_O, G.markWeight_X, ← map_mul]
    · rcases eq_or_ne x R with rfl | hxR
      · exact update_self ..
      · rw [update_of_ne (by simp [hxR]), hw₁, update_of_ne (by simp [hxR]), comp_apply,
          G.markWeight_of_ne hx.1 hx.2, map_one]
  rw [twistWeight, ← hw₁, potential_update, hw₁c, hw₁, potential_update, ← hw₁,
    ← map_potential, G.potential_markWeight, map_zero, comp_apply, hv,
    ← map_potentialDerivative, hd, show potentialDerivative w₁ (c, R) =
      (∏ x, update w₁ (c, R) 1 (x, R)) - ∏ x, update w₁ (c, R) 1 (c, x) from rfl, hrow, hcol]
  ring

end FloerLinks.Detection
