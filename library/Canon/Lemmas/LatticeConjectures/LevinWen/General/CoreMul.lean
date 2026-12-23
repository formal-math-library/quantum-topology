import Canon.Lemmas.LatticeConjectures.LevinWen.General.CornerProducts

/-!
# Two strings at a vertex

The vertex factor of two strings, one after the other, is the sum over the channels of the vertex
factor of one string: the three exchanges bring the six corners together in pairs of one kind,
and the pairs fuse.

## Main results

* `LatticeConjectures.LevinWenNet.vertexCore_mul_vertexCore`
-/

namespace LatticeConjectures.LevinWenNet

open FusionTheory LevinWen

universe u

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- The six corners of two strings, brought together in pairs of one kind. -/
theorem vertexCore_mul_vertexCore_eq_pairs (s t : M × M × M) (ga gb gc ga' gb' gc' : Bond T) :
    vertexCore T s ga gb gc * vertexCore T t ga' gb' gc' =
      ∑ cl, ∑ cr, ∑ al, ∑ ar, ∑ bl, ∑ br,
        (star (edgeExchange T gc.1 gc'.2 cl cr) * edgeExchange T ga.1 ga'.2 al ar *
            edgeExchange T gb.1 gb'.2 bl br) •
          ((cornerR T s.2.2 gb.2 gc.2 * cornerR T t.2.2 br cr) *
            ((cornerMid T s.2.1 ga.2 bl * cornerMid T t.2.1 ar gb'.1) *
              (cornerL T s.1 al cl * cornerL T t.1 ga'.1 gc'.1))) := by
  simp only [vertexCore, mul_assoc]
  rw [← mul_assoc (cornerL T s.1 ga.1 gc.1) (cornerR T t.2.2 gb'.2 gc'.2), cornerL_mul_cornerR]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, mul_assoc]
  refine Finset.sum_congr rfl fun cl _ => Finset.sum_congr rfl fun cr _ => ?_
  rw [← mul_assoc (cornerL T s.1 ga.1 cl) (cornerMid T t.2.1 ga'.2 gb'.1), cornerL_mul_cornerMid]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, mul_assoc,
    Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun al _ => Finset.sum_congr rfl fun ar _ => ?_
  rw [← mul_assoc (cornerMid T s.2.1 ga.2 gb.1) (cornerR T t.2.2 gb'.2 cr), cornerMid_mul_cornerR]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, mul_assoc,
    Finset.smul_sum, smul_smul]

/-- Six nested sums are one sum. -/
theorem sum_six {α β γ δ ε ζ N : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [Fintype ε] [Fintype ζ] [AddCommMonoid N] (f : α → β → γ → δ → ε → ζ → N) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, f a b c d e g =
      ∑ x : α × β × γ × δ × ε × ζ, f x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 := by
  simp only [Fintype.sum_prod_type]

/-- Three nested sums are one sum. -/
theorem sum_three {α β γ N : Type*} [Fintype α] [Fintype β] [Fintype γ] [AddCommMonoid N]
    (f : α → β → γ → N) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ x : α × β × γ, f x.1 x.2.1 x.2.2 := by
  simp only [Fintype.sum_prod_type]

/-- A gauge at the three edges is a sum over the exchanged junctions. -/
theorem sum_bondGauge_prod (ga gb gc ga' gb' gc' : Bond T) (iL iM iR : State T)
    (ma mb mc : Bond T) :
    bondGauge T ga ga' iL iM ma * bondGauge T gb gb' iM iR mb *
        star (bondGauge T gc gc' iL iR mc) =
      ∑ cl, ∑ cr, ∑ al, ∑ ar, ∑ bl, ∑ br,
        (star (edgeExchange T gc.1 gc'.2 cl cr) * edgeExchange T ga.1 ga'.2 al ar *
            edgeExchange T gb.1 gb'.2 bl br) *
          ((rightFusion T gb.2 br iR mb.2 * star (rightFusion T gc.2 cr iR mc.2)) *
            (rightFusion T ga.2 ar iM ma.2 * leftFusion T bl gb'.1 iM mb.1) *
            (leftFusion T al ga'.1 iL ma.1 * star (leftFusion T cl gc'.1 iL mc.1))) := by
  have hK : ∀ (p q : Bond T) (i i' : State T) (m : Bond T), bondGauge T p q i i' m =
      ∑ k : State T × State T, edgeExchange T p.1 q.2 k.1 k.2 * leftFusion T k.1 q.1 i m.1 *
        rightFusion T p.2 k.2 i' m.2 := fun _ _ _ _ _ => by
    rw [Fintype.sum_prod_type]
    rfl
  simp only [hK, star_sum, star_mul']
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type', Finset.sum_mul_sum, ← Fintype.sum_prod_type',
    sum_six]
  refine Eq.trans (b := ∑ x : ((State T × State T) × (State T × State T)) × (State T × State T),
    (edgeExchange T ga.1 ga'.2 x.1.1.1 x.1.1.2 * leftFusion T x.1.1.1 ga'.1 iL ma.1 *
        rightFusion T ga.2 x.1.1.2 iM ma.2) *
      (edgeExchange T gb.1 gb'.2 x.1.2.1 x.1.2.2 * leftFusion T x.1.2.1 gb'.1 iM mb.1 *
        rightFusion T gb.2 x.1.2.2 iR mb.2) *
      (star (edgeExchange T gc.1 gc'.2 x.2.1 x.2.2) * star (leftFusion T x.2.1 gc'.1 iL mc.1) *
        star (rightFusion T gc.2 x.2.2 iR mc.2))) ?_ ?_
  · rfl
  · exact Fintype.sum_equiv
      ⟨fun x => (x.2.1, x.2.2, x.1.1.1, x.1.1.2, x.1.2.1, x.1.2.2),
        fun y => (((y.2.2.1, y.2.2.2.1), (y.2.2.2.2.1, y.2.2.2.2.2)), (y.1, y.2.1)),
        fun _ => rfl, fun _ => rfl⟩ _ _ fun x => by simp only [Equiv.coe_fn_mk]; ring

/-- The three fusions give the vertex factor of one string. -/
theorem pairs_eq_sum_vertexCore (s t : M × M × M) (ja jb' jc : State T) (ka kb' kc : State T)
    (la lb' lc : State T) (na nb' nc : State T) :
    (cornerR T s.2.2 ja jc * cornerR T t.2.2 ka kc) *
        ((cornerMid T s.2.1 jb' lb' * cornerMid T t.2.1 kb' nb') *
          (cornerL T s.1 la lc * cornerL T t.1 na nc)) =
      ∑ iL : State T, ∑ iM : State T, ∑ iR : State T, ∑ ma : Bond T, ∑ mb : Bond T,
        ∑ mc : Bond T,
        if IsChannel T s.1 t.1 iL ∧ IsChannel T s.2.1 t.2.1 iM ∧ IsChannel T s.2.2 t.2.2 iR then
          ((rightFusion T ja ka iR mb.2 * star (rightFusion T jc kc iR mc.2)) *
            (rightFusion T jb' kb' iM ma.2 * leftFusion T lb' nb' iM mb.1) *
            (leftFusion T la na iL ma.1 * star (leftFusion T lc nc iL mc.1))) •
            vertexCore T (iL.2.2.1, iM.2.2.1, iR.2.2.1) ma mb mc
        else 0 := by
  rw [cornerL_mul_cornerL, cornerMid_mul_cornerMid, cornerR_mul_cornerR,
    sum_six (N := Matrix (State T) (State T) ℂ)]
  rw [sum_three (N := Matrix (State T) (State T) ℂ), sum_three (N := Matrix (State T) (State T) ℂ),
    sum_three (N := Matrix (State T) (State T) ℂ), Finset.sum_mul_sum, ← Fintype.sum_prod_type',
    Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Eq.trans (b := ∑ x : (State T × State T × State T) ×
      ((State T × State T × State T) × (State T × State T × State T)),
    (((if IsChannel T s.2.2 t.2.2 x.1.1 then
        rightFusion T ja ka x.1.1 x.1.2.1 * star (rightFusion T jc kc x.1.1 x.1.2.2) else 0) •
      cornerR T x.1.1.2.2.1 x.1.2.1 x.1.2.2) *
    (((if IsChannel T s.2.1 t.2.1 x.2.1.1 then
        rightFusion T jb' kb' x.2.1.1 x.2.1.2.1 * leftFusion T lb' nb' x.2.1.1 x.2.1.2.2 else 0) •
      cornerMid T x.2.1.1.2.2.1 x.2.1.2.1 x.2.1.2.2) *
    ((if IsChannel T s.1 t.1 x.2.2.1 then
        leftFusion T la na x.2.2.1 x.2.2.2.1 * star (leftFusion T lc nc x.2.2.1 x.2.2.2.2)
        else 0) •
      cornerL T x.2.2.1.2.2.1 x.2.2.2.1 x.2.2.2.2)))) ?_ ?_
  · rfl
  · refine Fintype.sum_equiv
      ⟨fun x => (x.2.2.1, x.2.1.1, x.1.1, (x.2.2.2.1, x.2.1.2.1), (x.2.1.2.2, x.1.2.1),
          (x.2.2.2.2, x.1.2.2)),
        fun y => ((y.2.2.1, y.2.2.2.2.1.2, y.2.2.2.2.2.2),
          ((y.2.1, y.2.2.2.1.2, y.2.2.2.2.1.1), (y.1, y.2.2.2.1.1, y.2.2.2.2.2.1))),
        fun _ => rfl, fun _ => rfl⟩ _ _ fun x => ?_
    simp only [Equiv.coe_fn_mk, smul_mul_assoc, mul_smul_comm, smul_smul, vertexCore, mul_assoc]
    split_ifs <;> simp_all [mul_assoc, mul_comm, mul_left_comm]

/-- **Two strings at a vertex** are a sum of single ones, with `bondGauge` at the edges that leave
a splitting vertex and its conjugate at the one that comes in. -/
theorem vertexCore_mul_vertexCore (s t : M × M × M) (ga gb gc ga' gb' gc' : Bond T) :
    vertexCore T s ga gb gc * vertexCore T t ga' gb' gc' =
      ∑ iL : State T, ∑ iM : State T, ∑ iR : State T, ∑ ma : Bond T, ∑ mb : Bond T,
        ∑ mc : Bond T,
        if IsChannel T s.1 t.1 iL ∧ IsChannel T s.2.1 t.2.1 iM ∧ IsChannel T s.2.2 t.2.2 iR then
          (bondGauge T ga ga' iL iM ma * bondGauge T gb gb' iM iR mb *
              star (bondGauge T gc gc' iL iR mc)) •
            vertexCore T (iL.2.2.1, iM.2.2.1, iR.2.2.1) ma mb mc
        else 0 := by
  rw [vertexCore_mul_vertexCore_eq_pairs, sum_six (N := Matrix (State T) (State T) ℂ),
    sum_six (N := Matrix (State T) (State T) ℂ)]
  simp only [pairs_eq_sum_vertexCore, sum_bondGauge_prod, sum_six (N := ℂ),
    sum_six (N := Matrix (State T) (State T) ℂ), Finset.sum_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs with h
  · exact Finset.sum_congr rfl fun x _ => smul_smul _ _ _
  · exact Finset.sum_eq_zero fun x _ => smul_zero _

end LatticeConjectures.LevinWenNet
