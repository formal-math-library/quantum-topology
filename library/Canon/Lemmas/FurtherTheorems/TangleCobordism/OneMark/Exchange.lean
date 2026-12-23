import Canon.Lemmas.FurtherTheorems.TangleCobordism.CodeMatrices

/-!
# Changes in different factors of the complex of a marked tangle diagram

Changes of one choice in different tensor factors commute up to the sign of their degrees.  So the
odd generator of an arc of a marked tangle diagram makes the difference of the variables at the ends
of the arc null-homotopic.

## Main results

* `FurtherTheorems.TangleCobordism.changeOne_comm`: changes in different factors.
* `FurtherTheorems.TangleCobordism.factorDifferential_arcUp`,
  `FurtherTheorems.TangleCobordism.edgeDifferential_arcUp`: the odd generator of an arc.
-/

noncomputable section

open MatrixFactorization KhovanovRozansky LinkMarking FurtherTheorems.TangleMovie

namespace FurtherTheorems.TangleCobordism

section change

variable {A N P : Type} [CommRing A] [AddCommGroup N] [Module A N] [Fintype P] [DecidableEq P]
  {G : P → Type}

/-- The sign of passing the factors before one, when the choice in another factor is changed. -/
theorem passingSign_update_ne {t : P → P → ZMod 2} (p : ∀ r, G r → ZMod 2 × ZMod 2)
    (π : ZMod 2 × ZMod 2) {r s : P} (γ : ∀ r, G r) (h : G r) :
    passingSign t p π s (Function.update γ r h) =
      paritySign (t r s * koszul π (p r (γ r) + p r h)) * passingSign t p π s γ := by
  rw [passingSign, passingSign, ← KhovanovRozansky.DiscMatching.paritySign_add]
  refine congrArg paritySign ?_
  rw [← koszul_smul_right, ← koszul_add_right]
  refine congrArg (koszul π) ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r),
    ← Finset.add_sum_erase _ (fun s' => t s' s • p s' (γ s')) (Finset.mem_univ r),
    Function.update_self, ← add_assoc, smul_add, add_right_comm (t r s • p r (γ r)),
    add_self_bidegree, zero_add]
  refine congrArg _ (Finset.sum_congr rfl fun s' hs => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]

variable [∀ r, Fintype (G r)]

/-- Changes of one choice in different factors commute up to the sign of their degrees. -/
theorem changeOne_comm {t : P → P → ZMod 2} (ht : IsOrder t) {p : ∀ r, G r → ZMod 2 × ZMod 2}
    {ρ π : ZMod 2 × ZMod 2} {M M' : ∀ r, G r → G r → A}
    (hM : ∀ r a h, M r a h ≠ 0 → p r a + p r h = ρ)
    (hM' : ∀ r a h, M' r a h ≠ 0 → p r a + p r h = π) (hd : ∀ r, M r = 0 ∨ M' r = 0)
    (v : (∀ r, G r) → N) :
    changeOne (passingSign t p ρ) M (changeOne (passingSign t p π) M' v) =
      paritySign (koszul ρ π) •
        changeOne (passingSign t p π) M' (changeOne (passingSign t p ρ) M v) := by
  funext γ
  rw [Pi.smul_apply]
  simp only [changeOne_apply, Finset.smul_sum]
  refine (Finset.sum_congr rfl fun r _ => Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
  refine Finset.sum_congr rfl fun s _ => Eq.trans ?_ Finset.sum_comm
  refine Finset.sum_congr rfl fun r _ => Finset.sum_comm.trans ?_
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun h _ => ?_
  rcases eq_or_ne r s with rfl | hs
  · rcases hd r with h₀ | h₀ <;> simp [h₀]
  rw [Function.update_of_ne hs.symm, Function.update_of_ne hs, Function.update_comm hs,
    passingSign_update_ne, passingSign_update_ne]
  by_cases h₁ : M r (γ r) h = 0
  · simp [h₁]
  by_cases h₂ : M' s (γ s) k = 0
  · simp [h₂]
  have e : paritySign (t r s * koszul π ρ) =
      paritySign (koszul ρ π) * paritySign (t s r * koszul ρ π) := by
    rw [← KhovanovRozansky.DiscMatching.paritySign_add, koszul_comm π]
    congr 1
    linear_combination koszul ρ π * ht.add r s hs -
      t s r * koszul ρ π * (CharTwo.two_eq_zero (R := ZMod 2))
  rw [hM _ _ _ h₁, hM' _ _ _ h₂, e]
  simp only [← Int.cast_smul_eq_zsmul A, smul_smul]
  congr 1
  push_cast
  ring

end change

section chains

variable {a b n : ℕ} {ε : Fin a ⊕ Fin b → Bool} {D : MarkedCode ε}

/-- The coefficients of a chain after an exchange of two basis elements of a factor. -/
theorem replaceGen_apply_tangle (r : D.Position) (x y : FactorGen n (D.kind r)) (v : D.Chain n)
    (γ : D.Index n) :
    D.replaceGen n r x y v γ = open Classical in if γ r = y then
      passingSign (placeOrder D.positionEquiv) (fun r => bidegree n (D.kind r))
        (bidegree n (D.kind r) x + bidegree n (D.kind r) y) r γ • v (Function.update γ r x)
      else 0 := by
  rw [replaceGen_eq_changeChain, changeChain_apply, changeOne_unitMatrix]

/-- An exchange in one factor passes changes in the other ones. -/
theorem changeChain_replaceGen {ρ : ZMod 2 × ZMod 2}
    {M : ∀ r : D.Position, FactorGen n (D.kind r) → FactorGen n (D.kind r) → MvPolynomial D.Mark ℚ}
    (hM : ∀ r x y, M r x y ≠ 0 → bidegree n (D.kind r) x + bidegree n (D.kind r) y = ρ)
    {r : D.Position} (hr : M r = 0) (x y : FactorGen n (D.kind r)) (v : D.Chain n) :
    changeChain ρ M (D.replaceGen n r x y v) =
      paritySign (koszul ρ (bidegree n (D.kind r) x + bidegree n (D.kind r) y)) •
        D.replaceGen n r x y (changeChain ρ M v) := by
  rw [replaceGen_eq_changeChain]
  refine DFunLike.coe_injective (changeOne_comm (isOrder_placeOrder _) hM
    (M' := unitMatrix (G := fun r : D.Position => FactorGen n (D.kind r)) r x y)
    (fun s u w h => unitMatrix_ne_zero (fun r => bidegree n (D.kind r)) r x y s u w h)
    (fun s => ?_) _)
  rcases eq_or_ne s r with rfl | hs
  · exact Or.inl hr
  · exact Or.inr (Function.update_of_ne hs _ _)

/-- The changes in one factor and those in the other ones. -/
theorem changeChain_eq_add {ρ : ZMod 2 × ZMod 2}
    {M : ∀ r : D.Position, FactorGen n (D.kind r) → FactorGen n (D.kind r) → MvPolynomial D.Mark ℚ}
    (hM : ∀ r x y, M r x y ≠ 0 → bidegree n (D.kind r) x + bidegree n (D.kind r) y = ρ)
    (r : D.Position) (v : D.Chain n) :
    changeChain ρ M v = changeChain ρ (Function.update M r 0) v +
      ∑ x, ∑ y, M r y x • D.replaceGen n r x y v := by
  refine Finsupp.ext fun γ => ?_
  rw [Finsupp.add_apply, changeChain_apply, changeChain_apply, changeOne_apply, changeOne_apply,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ r), ← Finset.sum_erase (a := r) Finset.univ (by
      rw [Function.update_self]
      simp)]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun s hs => ?_) ?_
  · rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]
  · rw [Finsupp.finsetSum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single (γ r)]
    · rw [Finsupp.smul_apply, replaceGen_apply_tangle, if_pos rfl, smul_comm]
      by_cases h : M r (γ r) x = 0
      · rw [h, zero_smul, zero_smul]
      · rw [add_comm (bidegree n (D.kind r) x), hM r _ _ h]
    · intro y _ hy
      rw [Finsupp.smul_apply, replaceGen_apply_tangle, if_neg hy.symm, smul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h

/-- Two exchanges in one factor, one after the other. -/
theorem replaceGen_replaceGen (r : D.Position) (x y z : FactorGen n (D.kind r)) (v : D.Chain n) :
    D.replaceGen n r y z (D.replaceGen n r x y v) = D.replaceGen n r x z v := by
  refine Finsupp.ext fun γ => ?_
  rw [replaceGen_apply_tangle, replaceGen_apply_tangle r x z, replaceGen_apply_tangle,
    if_pos (Function.update_self ..), passingSign_update (isOrder_placeOrder _), smul_smul,
    Function.update_idem, passingSign, passingSign, ← KhovanovRozansky.DiscMatching.paritySign_add,
    ← koszul_add_left, (by decide : ∀ x y z : ZMod 2 × ZMod 2, y + z + (x + y) = x + z)]
  rfl

/-- An exchange that starts with a basis element that is not there. -/
theorem replaceGen_replaceGen_of_ne (r : D.Position) {x y y' z : FactorGen n (D.kind r)}
    (h : y' ≠ y) (v : D.Chain n) : D.replaceGen n r y' z (D.replaceGen n r x y v) = 0 := by
  refine Finsupp.ext fun γ => ?_
  rw [replaceGen_apply_tangle, replaceGen_apply_tangle r x y, Function.update_self, if_neg h,
    smul_zero, ite_self, Finsupp.zero_apply]

/-- The parts of a chain at the basis elements of one factor. -/
theorem sum_replaceGen_self (r : D.Position) (v : D.Chain n) :
    ∑ x, D.replaceGen n r x x v = v := by
  refine Finsupp.ext fun γ => ?_
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single (γ r)]
  · rw [replaceGen_apply_tangle, if_pos rfl, add_self_bidegree, Function.update_eq_self]
    simp [passingSign, koszul, paritySign]
  · intro x _ hx
    rw [replaceGen_apply_tangle, if_neg hx.symm]
  · exact fun h => absurd (Finset.mem_univ _) h

variable (j : Fin D.arcs.length)

/-- The differential of the factorizations, with the part of one arc. -/
theorem factorDifferential_eq_arc (v : D.Chain n) :
    D.factorDifferential n v =
      changeChain (1, 0) (Function.update (ClosureDatum.factorMatrices n D) (.inr (.inl j)) 0) v +
        ((MvPolynomial.X (D.arcs.get j).2 - MvPolynomial.X (D.arcs.get j).1 :
          MvPolynomial D.Mark ℚ) • D.replaceGen n (.inr (.inl j)) (1 : Fin 2) (0 : Fin 2) v +
        (arcPoly n (MvPolynomial.X (D.arcs.get j).2) (MvPolynomial.X (D.arcs.get j).1) :
          MvPolynomial D.Mark ℚ) • D.arcUp n j v) := by
  rw [factorDifferential_eq_changeChain, changeChain_eq_add (M := ClosureDatum.factorMatrices n D)
    (fun r x y h => factorMatrix_ne_zero n _ _ x y h) (.inr (.inl j))]
  congr 1
  refine (Fin.sum_univ_two _).trans
    ((congrArg₂ (· + ·) (Fin.sum_univ_two _) (Fin.sum_univ_two _)).trans ?_)
  show (0 : MvPolynomial D.Mark ℚ) • _ + (arcPoly n _ _ : MvPolynomial D.Mark ℚ) • _ +
    ((_ - _ : MvPolynomial D.Mark ℚ) • _ + (0 : MvPolynomial D.Mark ℚ) • _) = _
  rw [zero_smul, zero_smul, zero_add, add_zero, add_comm]
  rfl

/-- Putting in the odd generator of an arc twice gives zero. -/
theorem arcUp_arcUp (v : D.Chain n) : D.arcUp n j (D.arcUp n j v) = 0 :=
  replaceGen_replaceGen_of_ne (.inr (.inl j)) (Fin.zero_ne_one (n := 0)) v

/-- The odd generator of an arc passes changes in the other factors. -/
theorem changeChain_arcUp {ρ : ZMod 2 × ZMod 2}
    {M : ∀ r : D.Position, FactorGen n (D.kind r) → FactorGen n (D.kind r) → MvPolynomial D.Mark ℚ}
    (hM : ∀ r x y, M r x y ≠ 0 → bidegree n (D.kind r) x + bidegree n (D.kind r) y = ρ)
    (hj : M (.inr (.inl j)) = 0) (v : D.Chain n) :
    changeChain ρ M (D.arcUp n j v) = paritySign ρ.1 • D.arcUp n j (changeChain ρ M v) := by
  have h : koszul ρ (bidegree n (D.kind (.inr (.inl j))) (0 : Fin 2) +
      bidegree n (D.kind (.inr (.inl j))) (1 : Fin 2)) = ρ.1 := by
    show ρ.1 * 1 + ρ.2 * 0 = ρ.1
    rw [mul_one, mul_zero, add_zero]
  rw [MarkedCode.arcUp, changeChain_replaceGen hM hj, h]

/-- The bidegree of the differential of the factorizations without the part of one factor. -/
theorem bidegree_of_update_ne_zero (r s : D.Position) (x y : FactorGen n (D.kind s))
    (h : Function.update (ClosureDatum.factorMatrices n D) r 0 s x y ≠ 0) :
    bidegree n (D.kind s) x + bidegree n (D.kind s) y = (1, 0) := by
  rcases eq_or_ne s r with rfl | hr
  · rw [Function.update_self] at h
    exact absurd rfl h
  · rw [Function.update_of_ne hr] at h
    exact factorMatrix_ne_zero n _ _ x y h

/-- The odd generator of an arc makes the difference of the variables at its ends null-homotopic. -/
theorem factorDifferential_arcUp (v : D.Chain n) :
    D.factorDifferential n (D.arcUp n j v) + D.arcUp n j (D.factorDifferential n v) =
      (MvPolynomial.X (D.arcs.get j).2 - MvPolynomial.X (D.arcs.get j).1 :
        MvPolynomial D.Mark ℚ) • v := by
  rw [factorDifferential_eq_arc j, factorDifferential_eq_arc j v, changeChain_arcUp j
    (bidegree_of_update_ne_zero _) (Function.update_self ..), arcUp_arcUp, map_add, map_add,
    map_smul, map_smul, arcUp_arcUp]
  have e : D.replaceGen n (.inr (.inl j)) (1 : Fin 2) (0 : Fin 2) (D.arcUp n j v) +
      D.arcUp n j (D.replaceGen n (.inr (.inl j)) (1 : Fin 2) (0 : Fin 2) v) = v := by
    refine (congrArg₂ (· + ·)
      (replaceGen_replaceGen (.inr (.inl j)) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2) v)
      (replaceGen_replaceGen (.inr (.inl j)) (1 : Fin 2) (0 : Fin 2) (1 : Fin 2) v)).trans ?_
    refine Eq.trans ?_ (sum_replaceGen_self (.inr (.inl j)) v)
    exact (Fin.sum_univ_two fun x : Fin 2 => D.replaceGen n (.inr (.inl j)) x x v).symm
  conv_rhs => rw [← e, smul_add]
  rw [show paritySign ((1, 0) : ZMod 2 × ZMod 2).1 = -1 from rfl, neg_one_smul, smul_zero,
    add_zero, add_zero]
  exact (fun x y z => by abel : ∀ x y z : D.Chain n, -x + y + (x + z) = y + z) _ _ _

/-- The odd generator of an arc passes the differential of the complex. -/
theorem edgeDifferential_arcUp (v : D.Chain n) :
    D.edgeDifferential n (D.arcUp n j v) = D.arcUp n j (D.edgeDifferential n v) := by
  rw [edgeDifferential_eq_changeChain, changeChain_arcUp (M := ClosureDatum.edgeMatrices n D) j
    (fun r x y h => edgeMatrix_ne_zero n _ _ x y h) rfl]
  exact one_smul ℤ _

/-- A sum over the factors when one choice is changed. -/
theorem sum_update_add {A : Type} [AddCommMonoid A] (F : ∀ k, FactorGen n k → A) (γ : D.Index n)
    (r : D.Position) (x : FactorGen n (D.kind r)) :
    ∑ s, F (D.kind s) (Function.update γ r x s) + F (D.kind r) (γ r) =
      ∑ s, F (D.kind s) (γ s) + F (D.kind r) x := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ r),
    ← Finset.sum_erase_add _ (fun s => F (D.kind s) (γ s)) (Finset.mem_univ r),
    Function.update_self, add_right_comm]
  refine congrArg (· + _ + _) (Finset.sum_congr rfl fun s hs => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]

/-- The degrees of the odd generator of an arc. -/
theorem hasTridegree_arcUp {p : ZMod 2} {i k : ℤ} {v : D.Chain n} (hv : D.HasTridegree n p i k v) :
    D.HasTridegree n (p + 1) i (k + (1 - n)) (D.arcUp n j v) := by
  refine hasTridegree_iff.2 fun γ u hu => ?_
  rw [MarkedCode.arcUp, replaceGen_apply_tangle] at hu
  split_ifs at hu with h
  · obtain ⟨h₁, h₂, h₃⟩ := hasTridegree_iff.1 hv _ u (Finsupp.support_smul hu)
    have e₁ := sum_update_add (genParity n) γ (.inr (.inl j)) (0 : Fin 2)
    have e₂ := sum_update_add (genHeight n) γ (.inr (.inl j)) (0 : Fin 2)
    have e₃ := sum_update_add (genDeg n) γ (.inr (.inl j)) (0 : Fin 2)
    rw [h₁, h] at e₁
    rw [h₂] at e₂
    rw [h] at e₃
    have d₀ : genDeg n (D.kind (.inr (.inl j))) (0 : Fin 2) = 0 := rfl
    have d₁ : genDeg n (D.kind (.inr (.inl j))) (1 : Fin 2) = n + 1 - 2 * n := rfl
    refine ⟨(add_zero _).symm.trans e₁.symm,
      (add_zero _).symm.trans (e₂.symm.trans (add_zero _)), ?_⟩
    rw [d₀, d₁] at e₃
    linarith
  · simp at hu

end chains

end FurtherTheorems.TangleCobordism
