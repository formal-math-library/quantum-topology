/-
Two strings at a fusion vertex exchange when their mirrors do.
-/
import Canon.Lemmas.FusionTheory.WalkerWang.ExchangeBend
import Canon.Lemmas.FusionTheory.WalkerWang.ExchangeFamilies
import Canon.Lemmas.FusionTheory.WalkerWang.ExchangeSlots
import Canon.Lemmas.FusionTheory.WalkerWang.FusionFusing
import Canon.Lemmas.FusionTheory.WalkerWang.FusionVisit

/-!
# The exchange of two strings at a fusion vertex

The matrix of a visit at a fusion vertex is, between bent junctions, the transposed matrix of a
walk of the dual string at the mirrored splitting vertex. Transposing reverses the order of two
visits, and bending carries the exchange on an edge to itself with the roles of the strings
interchanged and the sense opposite. So two visits exchange when their mirrors do in the other
order.

## Main results

* `FusionTheory.sum_mul_eq_exchange_of_transpose`: the exchange of transposed, bent matrices.
* `FusionTheory.FusionVertex.bend_transpose_matrix_apply`: a bent transposed walk, entry by entry.
* `FusionTheory.FusionVertex.sum_visitMatrix_mul_eq_exchange`,
  `FusionTheory.FusionVertex.sum_visitMatrix_mul_star_eq_exchange`: the exchanges at a fusion
  vertex, from the mirrored identities.
-/

open CombinatorialMapB Matrix

-- the sums over states and junctions need a larger search for instances
set_option synthInstance.maxSize 1024

universe u

namespace FusionTheory

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

section Transpose

variable {S J : Type*} [Fintype S] [Fintype J] {c c' : ℂ} {e f : J → J → ℂ}
  {K K' W W' : Matrix (S × J) (S × J) ℂ}

omit [Fintype S] in
/-- Four sums over junctions as two sums over pairs of junctions. -/
theorem sum_four_eq_sum_pairs (g : J → J → J → J → ℂ) :
    ∑ i' : J, ∑ i : J, ∑ l' : J, ∑ l : J, g l i l' i' =
      ∑ a : J × J, ∑ b : J × J, g a.1 a.2 b.1 b.2 := by
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun x => ((x.2.2.2, x.2.1), (x.2.2.1, x.1)),
    fun x => (x.2.2, x.1.2, x.2.1, x.1.1), fun _ => rfl, fun _ => rfl⟩ _ _ fun _ => rfl

/-- The product of two transposed, bent matrices. -/
theorem sum_mul_of_transpose
    (hK : ∀ y' j' y j, K (y', j') (y, j) =
      c * ∑ r', ∑ r, e j' r' * W (y, r) (y', r') * star (e j r))
    (hK' : ∀ y' j' y j, K' (y', j') (y, j) =
      c' * ∑ r', ∑ r, f j' r' * W' (y, r) (y', r') * star (f j r))
    (y'' y : S) (j' j k' k : J) :
    ∑ y', K (y'', j') (y', j) * K' (y', k') (y, k) =
      c * c' * ∑ a : J × J, ∑ b : J × J,
        e j' b.1 * f k' b.2 * (∑ y', W' (y, a.2) (y', b.2) * W (y', a.1) (y'', b.1)) *
          star (e j a.1 * f k a.2) := by
  have hy : ∀ y', K (y'', j') (y', j) * K' (y', k') (y, k) = ∑ b : J × J, ∑ a : J × J,
      c * c' * (e j' b.1 * f k' b.2 * (W' (y, a.2) (y', b.2) * W (y', a.1) (y'', b.1)) *
        star (e j a.1 * f k a.2)) := fun y' => by
    rw [hK, hK', mul_mul_mul_comm, Finset.sum_mul_sum, Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q' _ => ?_
    rw [Finset.sum_mul_sum, Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [star_mul']
    ring
  simp only [hy]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun b _ => Finset.sum_comm).trans ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Finset.mul_sum, Finset.sum_mul]

/-- **Transposed, bent matrices exchange** when the matrices do in the other order and the gauges
bend into each other. -/
theorem sum_mul_eq_exchange_of_transpose
    (hK : ∀ y' j' y j, K (y', j') (y, j) =
      c * ∑ r', ∑ r, e j' r' * W (y, r) (y', r') * star (e j r))
    (hK' : ∀ y' j' y j, K' (y', j') (y, j) =
      c' * ∑ r', ∑ r, f j' r' * W' (y, r) (y', r') * star (f j r))
    {G G' F F' : J → J → J → J → ℂ}
    (H : ∀ y y'' r' r q' q, ∑ y', W' (y, q) (y', q') * W (y', r) (y'', r') =
      ∑ r₁', ∑ r₁, ∑ q₁', ∑ q₁, (∑ y', W (y, r₁) (y', r₁') * W' (y', q₁) (y'', q₁')) *
        (G' q₁' r₁' q' r' * G q₁ r₁ q r))
    (hz : ∀ j' k' r₁' q₁', ∑ r', ∑ q', e j' r' * f k' q' * G' q₁' r₁' q' r' =
      ∑ j₁', ∑ k₁', F' j₁' k₁' j' k' * (e j₁' r₁' * f k₁' q₁'))
    (ha : ∀ j k r₁ q₁, ∑ r, ∑ q, star (e j r * f k q) * G q₁ r₁ q r =
      ∑ j₁, ∑ k₁, F j₁ k₁ j k * star (e j₁ r₁ * f k₁ q₁))
    (y'' y : S) (j' j k' k : J) :
    ∑ y', K (y'', j') (y', j) * K' (y', k') (y, k) =
      ∑ k₁' : J, ∑ k₁ : J, ∑ j₁' : J, ∑ j₁ : J,
        (∑ y', K' (y'', k₁') (y', k₁) * K (y', j₁') (y, j₁)) *
          (F j₁ k₁ j k * F' j₁' k₁' j' k') := by
  let Cw : Matrix (J × J) (J × J) ℂ :=
    of fun a b => ∑ y', W (y, a.1) (y', b.1) * W' (y', a.2) (y'', b.2)
  let Ew : Matrix (J × J) (J × J) ℂ := of fun a b => e a.1 b.1 * f a.2 b.2
  let Gw : Matrix (J × J) (J × J) ℂ := of fun a b => G a.2 a.1 b.2 b.1
  let Gw' : Matrix (J × J) (J × J) ℂ := of fun a b => G' a.2 a.1 b.2 b.1
  let Fw : Matrix (J × J) (J × J) ℂ := of fun a b => F a.1 a.2 b.1 b.2
  let Fw' : Matrix (J × J) (J × J) ℂ := of fun a b => F' a.1 a.2 b.1 b.2
  have h1 : Ew * Gw'ᵀ = Fw'ᵀ * Ew := by
    ext ⟨j', k'⟩ ⟨r₁', q₁'⟩
    simpa [Ew, Gw', Fw', Matrix.mul_apply, Fintype.sum_prod_type] using hz j' k' r₁' q₁'
  have h2 : Gw * Ewᴴ = Ewᴴ * Fw := by
    ext ⟨r₁, q₁⟩ ⟨j, k⟩
    simpa [Ew, Gw, Fw, Matrix.mul_apply, Fintype.sum_prod_type, mul_comm] using ha j k r₁ q₁
  have h3 : ∀ a b : J × J, ∑ y', W' (y, a.2) (y', b.2) * W (y', a.1) (y'', b.1) =
      (Gwᵀ * Cw * Gw') a b := by
    intro a b
    have hq : ∀ r₁' r₁ q₁' q₁ : J, (∑ y', W (y, r₁) (y', r₁') * W' (y', q₁) (y'', q₁')) *
        (G' q₁' r₁' b.2 b.1 * G q₁ r₁ a.2 a.1) =
          (fun l i l' i' : J => Gwᵀ a (i, l) * Cw (i, l) (i', l') * Gw' (i', l') b)
            q₁ r₁ q₁' r₁' := fun r₁' r₁ q₁' q₁ => by
      simp only [Cw, Gw, Gw', transpose_apply, of_apply]
      ring
    simp only [H, hq]
    rw [sum_four_eq_sum_pairs (fun l i l' i' : J =>
      Gwᵀ a (i, l) * Cw (i, l) (i', l') * Gw' (i', l') b)]
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun _ =>
      Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun _ => rfl
  have hL : ∑ y', K (y'', j') (y', j) * K' (y', k') (y, k) =
      c * c' * (Ew * (Gwᵀ * Cw * Gw')ᵀ * Ewᴴ) (j', k') (j, k) := by
    rw [sum_mul_of_transpose hK hK', Matrix.mul_apply]
    simp only [h3, Matrix.mul_apply (M := Ew), transpose_apply, conjTranspose_apply,
      Finset.sum_mul, Ew, of_apply]
  have hR : ∀ j₁' j₁ k₁' k₁ : J, ∑ y', K' (y'', k₁') (y', k₁) * K (y', j₁') (y, j₁) =
      c * c' * (Ew * Cwᵀ * Ewᴴ) (j₁', k₁') (j₁, k₁) := by
    intro j₁' j₁ k₁' k₁
    rw [sum_mul_of_transpose hK' hK, mul_comm c', Matrix.mul_apply]
    congr 1
    simp only [Matrix.mul_apply (M := Ew), transpose_apply, conjTranspose_apply, Finset.sum_mul,
      Ew, Cw, of_apply]
    refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun _ =>
      Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun _ => ?_
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y' _ => ?_
    simp only [star_mul']
    ring
  have key : Ew * (Gwᵀ * Cw * Gw')ᵀ * Ewᴴ = Fw'ᵀ * (Ew * Cwᵀ * Ewᴴ) * Fw := by
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [h2, ← Matrix.mul_assoc Ew, h1, Matrix.mul_assoc]
  have hT : ∀ j₁' j₁ k₁' k₁ : J, (∑ y', K' (y'', k₁') (y', k₁) * K (y', j₁') (y, j₁)) *
      (F j₁ k₁ j k * F' j₁' k₁' j' k') = (fun l i l' i' : J => c * c' *
        (Fw'ᵀ (j', k') (l', i') * (Ew * Cwᵀ * Ewᴴ) (l', i') (l, i) * Fw (l, i) (j, k)))
          j₁ k₁ j₁' k₁' := fun j₁' j₁ k₁' k₁ => by
    simp only [hR, Fw, Fw', transpose_apply, of_apply]
    ring
  simp only [hT]
  rw [hL, key, sum_four_eq_sum_pairs (fun l i l' i' : J => c * c' *
    (Fw'ᵀ (j', k') (l', i') * (Ew * Cwᵀ * Ewᴴ) (l', i') (l, i) * Fw (l, i) (j, k)))]
  rw [Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]

omit [Fintype S] in
/-- The adjoint of a transposed, bent matrix is one. -/
theorem adjoint_of_transpose
    (hK : ∀ y' j' y j, K (y', j') (y, j) =
      c * ∑ r', ∑ r, e j' r' * W (y, r) (y', r') * star (e j r))
    (y' : S) (j' : J) (y : S) (j : J) :
    star (K (y, j) (y', j')) =
      star c * ∑ r', ∑ r, e j' r' * Wᴴ (y, r) (y', r') * star (e j r) := by
  simp only [hK, star_mul', star_sum, conjTranspose_apply, Finset.mul_sum, star_star]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => by ring

end Transpose

variable (B : T.Braiding) {s s' t t' : M}

/-- The exchange at one end bends to itself, shared or not. -/
theorem sum_bendJunction_mul_exchangeEnd (c : Prop) [Decidable c] (σ o : Bool)
    (qs : T.V s' s T.one) (qt : T.V t' t T.one) (j' k' r₁ q₁ : Σ a b c, T.V a b c) :
    ∑ r, ∑ q, bendJunction qs j' r * bendJunction qt k' q *
        exchangeEnd T c (fun v w => star (edgeExchange B (!σ) o t' s' v w)) q₁ r₁ q r =
      ∑ j, ∑ k, exchangeEnd T c (edgeExchange B σ o s t) j k j' k' *
        (bendJunction qs j r₁ * bendJunction qt k q₁) := by
  by_cases hc : c
  · simp only [exchangeEnd, if_pos hc]
    exact sum_bendJunction_mul_edgeExchange B σ o qs qt j' k' r₁ q₁
  · simp only [exchangeEnd, if_neg hc, ite_and, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simp

/-- The conjugate form at the other end. -/
theorem sum_star_bendJunction_mul_exchangeEnd (c : Prop) [Decidable c] (σ o : Bool)
    (qs : T.V s' s T.one) (qt : T.V t' t T.one) (j k r₁ q₁ : Σ a b c, T.V a b c) :
    ∑ r, ∑ q, star (bendJunction qs j r * bendJunction qt k q) *
        exchangeEnd T c (edgeExchange B (!σ) o t' s') q₁ r₁ q r =
      ∑ j₁, ∑ k₁, exchangeEnd T c (fun v w => star (edgeExchange B σ o s t v w)) j₁ k₁ j k *
        star (bendJunction qs j₁ r₁ * bendJunction qt k₁ q₁) := by
  have h := congrArg star (sum_bendJunction_mul_exchangeEnd B c σ o qs qt j k r₁ q₁)
  simp only [star_sum, star_mul', exchangeEnd, apply_ite star, star_star, star_one, star_zero] at h
  simpa only [star_mul', exchangeEnd] using h

/-- With the roles interchanged the sense is opposite. -/
theorem exchangeSense_swap (lt along o o' : Bool) :
    exchangeSense lt along o' o = !exchangeSense (!lt) along o o' := by
  cases lt <;> cases along <;> cases o <;> cases o' <;> rfl

/-- The sense at the mirror of two points: their order reversed, the roles interchanged. -/
theorem exchangeSense_mirror (along : Bool) {i i' m m' : ℕ} {o o' : Bool} (hi : i < m)
    (hi' : i' < m') (h : o = o' → m = m' ∧ i ≠ i') :
    exchangeSense (decide (m' - (i' + 1) < m - (i + 1))) along o' o =
        !exchangeSense (!decide (i < i')) along o o' ∧
      exchangeSense (!decide (m' - (i' + 1) < m - (i + 1))) along o' o =
        !exchangeSense (decide (i < i')) along o o' := by
  by_cases ho : o = o'
  · obtain ⟨rfl, hne⟩ := h ho
    subst ho
    have e : decide (m - (i' + 1) < m - (i + 1)) = decide (i < i') :=
      decide_eq_decide.2 ⟨fun _ => by omega, fun _ => by omega⟩
    rw [e]
    exact ⟨exchangeSense_swap _ _ o o, by rw [exchangeSense_swap _ _ o o, Bool.not_not]⟩
  · refine ⟨(exchangeSense_of_ne _ (decide (i < i')) along (Ne.symm ho)).trans
      (exchangeSense_swap _ _ o o'), ?_⟩
    rw [exchangeSense_of_ne _ (!decide (i < i')) along (Ne.symm ho),
      exchangeSense_swap _ _ o o', Bool.not_not]

namespace FusionVertex

open SplittingVertex

/-- A bent, transposed walk entry by entry. -/
theorem bend_transpose_matrix_apply (q : T.V s' s T.one) {a z : Leg}
    (w : Walk (z, true) (a, true)) (y' j' y j : Σ a b c, T.V a b c) :
    (bendMatrix q (z, true) * (w.matrix B s')ᵀ * (bendMatrix q (a, true))ᴴ) (y', j') (y, j) =
      ∑ r', ∑ r, bendJunction q j' r' * w.matrix B s' (y, r) (y', r') *
        star (bendJunction q j r) := by
  rw [bendMatrix_mul_transpose_matrix_mul, kronecker_transpose_kronecker_apply]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

/-- Exchanges at ends with the same condition are equal. -/
theorem exchangeEnd_congr {c c' : Prop} [Decidable c] [Decidable c']
    {G G' : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) →
      (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) → ℂ}
    (hc : c ↔ c') (h : c → G = G') : exchangeEnd T c G = exchangeEnd T c' G' := by
  funext j₁ k₁ j k
  unfold exchangeEnd
  by_cases hh : c
  · rw [if_pos hh, if_pos (hc.1 hh), h hh]
  · rw [if_neg hh, if_neg (fun h' => hh (hc.2 h'))]

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] [DecidableEq V] [DecidableEq E]
  {Γ : CombinatorialMapB D V E F} {b : {dir : E → D // Γ.IsBranching dir}} {P : Type*}
  {L : Γ.PlaquetteSystem P} {r : D} {p p' : P} {x x' : Γ.SidePoint L.mid L.corner}

omit [DecidableEq V] [DecidableEq E] in
/-- The mirrored index of a point on the middle of an edge. -/
theorem val_rev_of_mid {y : Γ.SidePoint L.mid L.corner} (hy : y.2.1 = false) :
    (y.2.2.2.rev : ℕ) = L.mid (Γ.edge y.1) y.2.2.1 - (y.2.2.2 + 1) := by
  obtain ⟨d, k, o, i⟩ := y
  simp only at hy
  subst hy
  simp [Fin.val_rev, sidePoints]

omit [DecidableEq V] [DecidableEq E] in
/-- Legs are equal when the darts are. -/
theorem leg_eq_leg_iff (hΓ : Γ.IsTrivalent) {d d' : D} (hd : Γ.vert d = Γ.vert r)
    (hd' : Γ.vert d' = Γ.vert r) : leg Γ r d = leg Γ r d' ↔ d = d' :=
  ⟨fun h => by rw [← dart_leg hΓ hd, h, dart_leg hΓ hd'], fun h => h ▸ rfl⟩

omit [DecidableEq V] [DecidableEq E] in
/-- A loop through the exit point of a visit of a loop is that loop. -/
theorem eq_of_exitPoint_mem_loop (hx : x ∈ L.loop p) (h : L.exitPoint x ∈ L.loop p') : p = p' := by
  obtain ⟨n, hn⟩ := L.mem_loop_iff.1 (L.iterate_mem_loop hx (L.visitLength x - 1))
  obtain ⟨m, hm⟩ := L.mem_loop_iff.1 h
  refine (L.cover (L.exitPoint x)).unique ⟨n, Or.inr ?_⟩ ⟨m, Or.inl hm⟩
  rw [PlaquetteSystem.exitPoint, L.chord_chord]
  exact hn

variable (hΓ : Γ.IsTrivalent) (hr : Γ.IsRoot b.1 r) (hout : b.1 (Γ.edge r) = r)
  (hx : x ∈ L.loop p) (hx0 : x.2.1 = false) (hxv : Γ.vert x.1 = Γ.vert r)
  (hx' : x' ∈ L.loop p') (hx'0 : x'.2.1 = false) (hxv' : Γ.vert x'.1 = Γ.vert r) (hpq : p ≠ p')
include hΓ hr hout hx hx0 hxv hx' hx'0 hxv' hpq

/-- **Two visits with equal shared darts at a fusion vertex exchange** when their mirrors do, the
mirror of the second in the place of the first. -/
theorem sum_visitMatrix_mul_eq_exchange {s t : M}
    {v : Visit ⟨leg Γ r (L.exitPoint x).1, false, (L.exitPoint x).2.2.2.rev⟩
      ⟨leg Γ r x.1, false, x.2.2.2.rev⟩}
    {v' : Visit ⟨leg Γ r (L.exitPoint x').1, false, (L.exitPoint x').2.2.2.rev⟩
      ⟨leg Γ r x'.1, false, x'.2.2.2.rev⟩}
    (hv : ∀ {s s' : M} (q : T.V s' s T.one), T.visitMatrix B Γ b L s x =
      visitTwist B Γ b L s x •
        (bendMatrix q (leg Γ r (L.exitPoint x).1, true) * (v.midWalk.matrix B s')ᵀ *
          (bendMatrix q (leg Γ r x.1, true))ᴴ))
    (hv' : ∀ {s s' : M} (q : T.V s' s T.one), T.visitMatrix B Γ b L s x' =
      visitTwist B Γ b L s x' •
        (bendMatrix q (leg Γ r (L.exitPoint x').1, true) * (v'.midWalk.matrix B s')ᵀ *
          (bendMatrix q (leg Γ r x'.1, true))ᴴ))
    (h₁ : (L.exitPoint x').1 ≠ x.1) (h₂ : (L.exitPoint x).1 ≠ x'.1)
    (H : ∀ y'' y k' k j' j : Σ a b c, T.V a b c,
      ∑ y', v'.midWalk.matrix B (T.dual t) (y'', k') (y', k) *
          v.midWalk.matrix B (T.dual s) (y', j') (y, j) =
        ∑ j₁', ∑ j₁, ∑ k₁', ∑ k₁,
          (∑ y', v.midWalk.matrix B (T.dual s) (y'', j₁') (y', j₁) *
            v'.midWalk.matrix B (T.dual t) (y', k₁') (y, k₁)) *
          (exchangeEnd T (leg Γ r (L.exitPoint x').1 = leg Γ r (L.exitPoint x).1)
              (fun u w => star (edgeExchange B (exchangeSense
                  (decide (((L.exitPoint x').2.2.2.rev : ℕ) < (L.exitPoint x).2.2.2.rev))
                  (decide (leg Γ r (L.exitPoint x').1 = .root))
                  (L.exitPoint x').2.2.1 (L.exitPoint x).2.2.1)
                (decide (leg Γ r (L.exitPoint x').1 = .root)) (T.dual t) (T.dual s) u w))
              k₁ j₁ k j *
            exchangeEnd T (leg Γ r x'.1 = leg Γ r x.1)
              (edgeExchange B (exchangeSense
                  (!decide ((x'.2.2.2.rev : ℕ) < x.2.2.2.rev))
                  (decide (leg Γ r x'.1 ≠ .root)) x'.2.2.1 x.2.2.1)
                (decide (leg Γ r x'.1 ≠ .root)) (T.dual t) (T.dual s))
              k₁' j₁' k' j'))
    (y'' y j' j k' k : Σ a b c, T.V a b c) :
    ∑ y', T.visitMatrix B Γ b L s x (y'', j') (y', j) *
        T.visitMatrix B Γ b L t x' (y', k') (y, k) =
      ∑ k₁', ∑ k₁, ∑ j₁', ∑ j₁,
        (∑ y', T.visitMatrix B Γ b L t x' (y'', k₁') (y', k₁) *
          T.visitMatrix B Γ b L s x (y', j₁') (y, j₁)) *
        exchangeFactor T L (loopEdges Γ L p ∩ loopEdges Γ L p')
          (exchangeDart Γ L p (equalExchange Γ b L B p p' s t)) x x'
          j₁' j₁ k₁' k₁ j' j k' k := by
  have hz := (L.vert_exitPoint hx0).trans hxv
  have hz' := (L.vert_exitPoint hx'0).trans hxv'
  refine (sum_mul_eq_exchange_of_transpose (c := visitTwist B Γ b L s x)
    (c' := visitTwist B Γ b L t x') (e := bendJunction (T.cupRev s))
    (f := bendJunction (T.cupRev t)) (W := v.midWalk.matrix B (T.dual s))
    (W' := v'.midWalk.matrix B (T.dual t))
    (F := exchangeEnd T (x.1 = x'.1) fun u w => star (edgeExchange B
      (exchangeSense (decide ((x.2.2.2 : ℕ) < x'.2.2.2)) (entryAlong Γ b L x) x.2.2.1 x'.2.2.1)
      (entryAlong Γ b L x) s t u w))
    (F' := exchangeEnd T ((L.exitPoint x).1 = (L.exitPoint x').1) (edgeExchange B (exchangeSense
      (!decide (((L.exitPoint x).2.2.2 : ℕ) < (L.exitPoint x').2.2.2)) (exitAlong Γ b L x)
      (L.exitPoint x).2.2.1 (L.exitPoint x').2.2.1) (exitAlong Γ b L x) s t))
    (G := exchangeEnd T (x.1 = x'.1) (edgeExchange B (!exchangeSense
      (decide ((x.2.2.2 : ℕ) < x'.2.2.2)) (entryAlong Γ b L x) x.2.2.1 x'.2.2.1)
      (entryAlong Γ b L x) (T.dual t) (T.dual s)))
    (G' := exchangeEnd T ((L.exitPoint x).1 = (L.exitPoint x').1) fun u w => star (edgeExchange B
      (!exchangeSense (!decide (((L.exitPoint x).2.2.2 : ℕ) < (L.exitPoint x').2.2.2))
        (exitAlong Γ b L x) (L.exitPoint x).2.2.1 (L.exitPoint x').2.2.1)
      (exitAlong Γ b L x) (T.dual t) (T.dual s) u w))
    (fun _ _ _ _ => by rw [hv (T.cupRev s), Matrix.smul_apply, bend_transpose_matrix_apply,
      smul_eq_mul])
    (fun _ _ _ _ => by rw [hv' (T.cupRev t), Matrix.smul_apply, bend_transpose_matrix_apply,
      smul_eq_mul])
    ?_ (fun _ _ _ _ => sum_bendJunction_mul_exchangeEnd B _ _ _ _ _ _ _ _ _)
    (fun _ _ _ _ => sum_star_bendJunction_mul_exchangeEnd B _ _ _ _ _ _ _ _ _)
    y'' y j' j k' k).trans ?_
  · intro A C a' a c' c
    rw [H]
    obtain ⟨ea, ez⟩ := along_eq hΓ hr hout hx0 hxv
    have e1 : exchangeEnd T (leg Γ r (L.exitPoint x').1 = leg Γ r (L.exitPoint x).1)
        (fun u w => star (edgeExchange B (exchangeSense
            (decide (((L.exitPoint x').2.2.2.rev : ℕ) < (L.exitPoint x).2.2.2.rev))
            (decide (leg Γ r (L.exitPoint x').1 = .root))
            (L.exitPoint x').2.2.1 (L.exitPoint x).2.2.1)
          (decide (leg Γ r (L.exitPoint x').1 = .root)) (T.dual t) (T.dual s) u w)) =
        exchangeEnd T ((L.exitPoint x).1 = (L.exitPoint x').1) fun u w => star (edgeExchange B
          (!exchangeSense (!decide (((L.exitPoint x).2.2.2 : ℕ) < (L.exitPoint x').2.2.2))
            (exitAlong Γ b L x) (L.exitPoint x).2.2.1 (L.exitPoint x').2.2.1)
          (exitAlong Γ b L x) (T.dual t) (T.dual s) u w) := by
      refine exchangeEnd_congr ((leg_eq_leg_iff hΓ hz' hz).trans eq_comm) fun hl => ?_
      have hd := ((leg_eq_leg_iff hΓ hz' hz).1 hl).symm
      rw [hl, ← ez, val_rev_of_mid (L.exitPoint_side hx0), val_rev_of_mid (L.exitPoint_side hx'0),
        (exchangeSense_mirror (exitAlong Γ b L x) (index_lt_mid (L.exitPoint_side hx0))
          (index_lt_mid (L.exitPoint_side hx'0)) fun e =>
            ⟨congrArg₂ L.mid (congrArg Γ.edge hd) e, fun hi => hpq ?_⟩).1]
      refine eq_of_mem_loop_of_mem_loop (L.nextEntry_mem_loop hx) ?_
      rw [← L.joinPoint_exitPoint hx0,
        eq_of_mid_point (L.exitPoint_side hx0) (L.exitPoint_side hx'0) hd e hi,
        L.joinPoint_exitPoint hx'0]
      exact L.nextEntry_mem_loop hx'
    have e2 : exchangeEnd T (leg Γ r x'.1 = leg Γ r x.1)
        (edgeExchange B (exchangeSense (!decide ((x'.2.2.2.rev : ℕ) < x.2.2.2.rev))
            (decide (leg Γ r x'.1 ≠ .root)) x'.2.2.1 x.2.2.1)
          (decide (leg Γ r x'.1 ≠ .root)) (T.dual t) (T.dual s)) =
        exchangeEnd T (x.1 = x'.1) (edgeExchange B (!exchangeSense
          (decide ((x.2.2.2 : ℕ) < x'.2.2.2)) (entryAlong Γ b L x) x.2.2.1 x'.2.2.1)
          (entryAlong Γ b L x) (T.dual t) (T.dual s)) := by
      refine exchangeEnd_congr ((leg_eq_leg_iff hΓ hxv' hxv).trans eq_comm) fun hl => ?_
      have hd := ((leg_eq_leg_iff hΓ hxv' hxv).1 hl).symm
      rw [hl, ← ea, val_rev_of_mid hx0, val_rev_of_mid hx'0,
        (exchangeSense_mirror (entryAlong Γ b L x) (index_lt_mid hx0) (index_lt_mid hx'0)
          fun e => ⟨congrArg₂ L.mid (congrArg Γ.edge hd) e, fun hi => hpq <|
            eq_of_mem_loop_of_mem_loop hx (eq_of_mid_point hx0 hx'0 hd e hi ▸ hx')⟩).2]
    rw [e1, e2]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  · refine Finset.sum_congr rfl fun k₁' _ => Finset.sum_congr rfl fun k₁ _ =>
      Finset.sum_congr rfl fun j₁' _ => Finset.sum_congr rfl fun j₁ _ => congrArg _ ?_
    rw [exchangeFactor_eq_mul hΓ _ hx hx0 hx' hx'0 (hxv'.trans hxv.symm) h₁ h₂]
    unfold exchangeEnd
    congr 1
    · by_cases h : x.1 = x'.1
      · rw [if_pos h, if_pos h, exchangeDart_equalExchange_entry B hx hx0 hx' hx'0 _ _ h]
      · rw [if_neg h, if_neg h]
    · by_cases h : (L.exitPoint x).1 = (L.exitPoint x').1
      · rw [if_pos h, if_pos h, exchangeDart_equalExchange_exit B hx hx0 hx' hx'0 _ _ hpq h]
      · rw [if_neg h, if_neg h]

/-- **A visit and one read backwards exchange at a fusion vertex** when their mirrors do, the
mirror of the second, read backwards, in the place of the first. -/
theorem sum_visitMatrix_mul_star_eq_exchange {s t : M}
    {v : Visit ⟨leg Γ r (L.exitPoint x).1, false, (L.exitPoint x).2.2.2.rev⟩
      ⟨leg Γ r x.1, false, x.2.2.2.rev⟩}
    {v' : Visit ⟨leg Γ r (L.exitPoint x').1, false, (L.exitPoint x').2.2.2.rev⟩
      ⟨leg Γ r x'.1, false, x'.2.2.2.rev⟩}
    (hv : ∀ {s s' : M} (q : T.V s' s T.one), T.visitMatrix B Γ b L s x =
      visitTwist B Γ b L s x •
        (bendMatrix q (leg Γ r (L.exitPoint x).1, true) * (v.midWalk.matrix B s')ᵀ *
          (bendMatrix q (leg Γ r x.1, true))ᴴ))
    (hv' : ∀ {s s' : M} (q : T.V s' s T.one), T.visitMatrix B Γ b L s x' =
      visitTwist B Γ b L s x' •
        (bendMatrix q (leg Γ r (L.exitPoint x').1, true) * (v'.midWalk.matrix B s')ᵀ *
          (bendMatrix q (leg Γ r x'.1, true))ᴴ))
    (hmix : (L.exitPoint x').1 = x.1 ∨ (L.exitPoint x).1 = x'.1)
    (H : ∀ y'' y k' k j' j : Σ a b c, T.V a b c,
      ∑ y', (v'.midWalk.matrix B (T.dual t))ᴴ (y'', k') (y', k) *
          v.midWalk.matrix B (T.dual s) (y', j') (y, j) =
        ∑ j₁', ∑ j₁, ∑ k₁', ∑ k₁,
          (∑ y', v.midWalk.matrix B (T.dual s) (y'', j₁') (y', j₁) *
            (v'.midWalk.matrix B (T.dual t))ᴴ (y', k₁') (y, k₁)) *
          (exchangeEnd T (leg Γ r x'.1 = leg Γ r (L.exitPoint x).1)
              (fun u w => star (edgeExchange B (exchangeSense
                  (decide ((x'.2.2.2.rev : ℕ) < (L.exitPoint x).2.2.2.rev))
                  (decide (leg Γ r x'.1 = .root)) x'.2.2.1 (L.exitPoint x).2.2.1)
                (decide (leg Γ r x'.1 = .root)) (T.dual t) (T.dual s) u w))
              k₁ j₁ k j *
            exchangeEnd T (leg Γ r (L.exitPoint x').1 = leg Γ r x.1)
              (edgeExchange B (exchangeSense
                  (!decide (((L.exitPoint x').2.2.2.rev : ℕ) < x.2.2.2.rev))
                  (decide (leg Γ r (L.exitPoint x').1 ≠ .root)) (L.exitPoint x').2.2.1 x.2.2.1)
                (decide (leg Γ r (L.exitPoint x').1 ≠ .root)) (T.dual t) (T.dual s))
              k₁' j₁' k' j'))
    (y'' y j' j r' r₀ : Σ a b c, T.V a b c) :
    ∑ y', T.visitMatrix B Γ b L s x (y'', j') (y', j) *
        star (T.visitMatrix B Γ b L t x' (y, r') (y', r₀)) =
      ∑ r₁', ∑ r₁, ∑ j₁', ∑ j₁,
        (∑ y', star (T.visitMatrix B Γ b L t x' (y', r₁') (y'', r₁)) *
          T.visitMatrix B Γ b L s x (y', j₁') (y, j₁)) *
        exchangeFactor T L (loopEdges Γ L p ∩ loopEdges Γ L p')
          (exchangeDart Γ L p (oppositeExchange Γ b L B p p' s t)) x x'
          j₁' j₁ r₁' r₁ j' j r' r₀ := by
  have hz := (L.vert_exitPoint hx0).trans hxv
  have hz' := (L.vert_exitPoint hx'0).trans hxv'
  refine (sum_mul_eq_exchange_of_transpose (c := visitTwist B Γ b L s x)
    (c' := star (visitTwist B Γ b L t x')) (e := bendJunction (T.cupRev s))
    (f := bendJunction (T.cupRev t)) (W := v.midWalk.matrix B (T.dual s))
    (W' := (v'.midWalk.matrix B (T.dual t))ᴴ) (K := T.visitMatrix B Γ b L s x)
    (K' := (T.visitMatrix B Γ b L t x')ᴴ)
    (F := exchangeEnd T (x.1 = (L.exitPoint x').1) fun u w => star (edgeExchange B
      (exchangeSense (decide ((x.2.2.2 : ℕ) < (L.exitPoint x').2.2.2)) (entryAlong Γ b L x)
        x.2.2.1 (L.exitPoint x').2.2.1) (entryAlong Γ b L x) s t u w))
    (F' := exchangeEnd T ((L.exitPoint x).1 = x'.1) (edgeExchange B (exchangeSense
      (!decide (((L.exitPoint x).2.2.2 : ℕ) < x'.2.2.2)) (exitAlong Γ b L x)
      (L.exitPoint x).2.2.1 x'.2.2.1) (exitAlong Γ b L x) s t))
    (G := exchangeEnd T (x.1 = (L.exitPoint x').1) (edgeExchange B (!exchangeSense
      (decide ((x.2.2.2 : ℕ) < (L.exitPoint x').2.2.2)) (entryAlong Γ b L x) x.2.2.1
      (L.exitPoint x').2.2.1) (entryAlong Γ b L x) (T.dual t) (T.dual s)))
    (G' := exchangeEnd T ((L.exitPoint x).1 = x'.1) fun u w => star (edgeExchange B
      (!exchangeSense (!decide (((L.exitPoint x).2.2.2 : ℕ) < x'.2.2.2))
        (exitAlong Γ b L x) (L.exitPoint x).2.2.1 x'.2.2.1)
      (exitAlong Γ b L x) (T.dual t) (T.dual s) u w))
    (fun _ _ _ _ => by rw [hv (T.cupRev s), Matrix.smul_apply, bend_transpose_matrix_apply,
      smul_eq_mul])
    (adjoint_of_transpose (K := T.visitMatrix B Γ b L t x') (W := v'.midWalk.matrix B (T.dual t))
      (fun _ _ _ _ => by rw [hv' (T.cupRev t), Matrix.smul_apply,
      bend_transpose_matrix_apply, smul_eq_mul]))
    ?_ (fun _ _ _ _ => sum_bendJunction_mul_exchangeEnd B _ _ _ _ _ _ _ _ _)
    (fun _ _ _ _ => sum_star_bendJunction_mul_exchangeEnd B _ _ _ _ _ _ _ _ _)
    y'' y j' j r₀ r').trans ?_
  · intro A C a' a c' c
    rw [H]
    obtain ⟨ea, ez⟩ := along_eq hΓ hr hout hx0 hxv
    have e1 : exchangeEnd T (leg Γ r x'.1 = leg Γ r (L.exitPoint x).1)
        (fun u w => star (edgeExchange B (exchangeSense
            (decide ((x'.2.2.2.rev : ℕ) < (L.exitPoint x).2.2.2.rev))
            (decide (leg Γ r x'.1 = .root)) x'.2.2.1 (L.exitPoint x).2.2.1)
          (decide (leg Γ r x'.1 = .root)) (T.dual t) (T.dual s) u w)) =
        exchangeEnd T ((L.exitPoint x).1 = x'.1) fun u w => star (edgeExchange B
          (!exchangeSense (!decide (((L.exitPoint x).2.2.2 : ℕ) < x'.2.2.2))
            (exitAlong Γ b L x) (L.exitPoint x).2.2.1 x'.2.2.1)
          (exitAlong Γ b L x) (T.dual t) (T.dual s) u w) := by
      refine exchangeEnd_congr ((leg_eq_leg_iff hΓ hxv' hz).trans eq_comm) fun hl => ?_
      have hd := ((leg_eq_leg_iff hΓ hxv' hz).1 hl).symm
      rw [hl, ← ez, val_rev_of_mid (L.exitPoint_side hx0), val_rev_of_mid hx'0,
        (exchangeSense_mirror (exitAlong Γ b L x) (index_lt_mid (L.exitPoint_side hx0))
          (index_lt_mid hx'0) fun e =>
            ⟨congrArg₂ L.mid (congrArg Γ.edge hd) e, fun hi => hpq ?_⟩).1]
      exact eq_of_exitPoint_mem_loop hx
        (eq_of_mid_point (L.exitPoint_side hx0) hx'0 hd e hi ▸ hx')
    have e2 : exchangeEnd T (leg Γ r (L.exitPoint x').1 = leg Γ r x.1)
        (edgeExchange B (exchangeSense (!decide (((L.exitPoint x').2.2.2.rev : ℕ) < x.2.2.2.rev))
            (decide (leg Γ r (L.exitPoint x').1 ≠ .root)) (L.exitPoint x').2.2.1 x.2.2.1)
          (decide (leg Γ r (L.exitPoint x').1 ≠ .root)) (T.dual t) (T.dual s)) =
        exchangeEnd T (x.1 = (L.exitPoint x').1) (edgeExchange B (!exchangeSense
          (decide ((x.2.2.2 : ℕ) < (L.exitPoint x').2.2.2)) (entryAlong Γ b L x) x.2.2.1
          (L.exitPoint x').2.2.1) (entryAlong Γ b L x) (T.dual t) (T.dual s)) := by
      refine exchangeEnd_congr ((leg_eq_leg_iff hΓ hz' hxv).trans eq_comm) fun hl => ?_
      have hd := ((leg_eq_leg_iff hΓ hz' hxv).1 hl).symm
      rw [hl, ← ea, val_rev_of_mid hx0, val_rev_of_mid (L.exitPoint_side hx'0),
        (exchangeSense_mirror (entryAlong Γ b L x) (index_lt_mid hx0)
          (index_lt_mid (L.exitPoint_side hx'0))
          fun e => ⟨congrArg₂ L.mid (congrArg Γ.edge hd) e, fun hi => hpq ?_⟩).2]
      exact (eq_of_exitPoint_mem_loop hx'
        (eq_of_mid_point hx0 (L.exitPoint_side hx'0) hd e hi ▸ hx)).symm
    rw [e1, e2]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₁' _ => Finset.sum_congr rfl fun r₁ _ =>
      Finset.sum_congr rfl fun j₁' _ => Finset.sum_congr rfl fun j₁ _ => congrArg _ ?_
    have hd := L.dart_ne_exitPoint_dart hx hx hx0 hx0
    have hd' := L.dart_ne_exitPoint_dart hx' hx' hx'0 hx'0
    rw [exchangeFactor_eq_mul_of_opposite hΓ _ hx hx0 hx' hx'0 (hxv'.trans hxv.symm)
      (fun e => hmix.elim (fun h => hd' (e.trans h.symm)) fun h => hd (e.symm.trans h.symm))
      (fun e => hmix.elim (fun h => hd (h.symm.trans e.symm)) fun h => hd' (h.symm.trans e))]
    unfold exchangeEnd
    congr 1
    · by_cases h : x.1 = (L.exitPoint x').1
      · rw [if_pos h, if_pos h, exchangeDart_oppositeExchange_entry B hx hx0 hx' hx'0 _ _ h]
      · rw [if_neg h, if_neg h]
    · by_cases h : (L.exitPoint x).1 = x'.1
      · rw [if_pos h, if_pos h, exchangeDart_oppositeExchange_exit B hx hx0 hx' hx'0 _ _ hpq h]
      · rw [if_neg h, if_neg h]

end FusionVertex

end FusionTheory
