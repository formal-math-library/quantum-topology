/-
The long fundamental module of `U_q(g_2)` is irreducible.
-/
import Canon.FurtherNotions.G2Fundamental

/-!
# The long fundamental module of `U_q(g_2)`: generators and irreducibility

## Main results

* `FurtherNotions.G2Fundamental.E_apply`, `F_apply`, `K_apply`: the generators act by the matrices.
* `FurtherNotions.G2Fundamental.eq_single_of_singular`: the singular vectors are the multiples of the
  first basis vector.
* `FurtherNotions.G2Fundamental.eq_top_of_stable`: a non-zero stable subspace is the whole space.
* `FurtherNotions.G2Fundamental.eq_top_of_invariant`: the module is irreducible.
* `FurtherNotions.G2Fundamental.hom_ext`: a homomorphism from the module is determined by the image of
  the highest weight vector.
-/

namespace FurtherNotions.G2Fundamental

open CategoryTheory Matrix QuantumGroup

variable {K : Type} [Field K] (q : Kˣ) [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

/-- The action of `E i`. -/
theorem E_apply (i : Fin 2) (v : Fin 14 → K) : (V₂ q).ρ (Uq.E K q _ i) v = (e q i).mulVec v :=
  congrArg (fun M => M *ᵥ v) (Uq.liftRootLattice_E _ _ _ _ _ _ _ _ _ _ i)

/-- The action of `F i`. -/
theorem F_apply (i : Fin 2) (v : Fin 14 → K) : (V₂ q).ρ (Uq.F K q _ i) v = (f q i).mulVec v :=
  congrArg (fun M => M *ᵥ v) (Uq.liftRootLattice_F _ _ _ _ _ _ _ _ _ _ i)

/-- The action of `K i`. -/
theorem K_apply (i : Fin 2) (v : Fin 14 → K) : (V₂ q).ρ (Uq.K K q _ (Finsupp.single i 1)) v =
    (weightTorus CartanDatum.typeG2 q weight i).mulVec v :=
  congrArg (fun M => M *ᵥ v) (Uq.liftRootLattice_K_single _ _ _ _ _ _ _ _ _ _ i)

include hq in
/-- The determinant of the arrows into the weight zero does not vanish. -/
theorem det_ne_zero : qInt q 2 * qInt (q ^ 3) 2 - qInt q 3 ≠ 0 := by
  intro h
  refine hq.out 24 (by omega) (Units.ext ?_)
  rw [qInt_three_eq, qInt_two_eq, qInt_two_eq] at h
  have h12 : (q : K) ^ 12 = -1 := by
    have := congrArg (fun x => x * ((q : K) ^ 4 * ((q : K) ^ 4 + 1))) h
    simp only [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, zero_mul] at this
    field_simp at this
    linear_combination this
  simp only [Units.val_pow_eq_pow_val, Units.val_one]
  linear_combination ((q : K) ^ 12 - 1) * h12

include hq in
/-- The quantum integers `[2]` of the powers of the parameter do not vanish. -/
theorem qInt_two_ne_zero {d : ℕ} (hd : d ≠ 0) : qInt (q ^ d) 2 ≠ 0 := by
  intro h
  refine hq.out (4 * d) (by omega) (Units.ext ?_)
  rw [qInt_two_eq] at h
  have h2 : ((q : K) ^ d) ^ 2 = -1 := by
    have := congrArg (fun x => x * (q : K) ^ d) h
    simp only [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, zero_mul] at this
    field_simp at this
    linear_combination this
  simp only [Units.val_pow_eq_pow_val, Units.val_one]
  linear_combination (((q : K) ^ d) ^ 2 - 1) * h2

include hq in
/-- The quantum integer `[3]` does not vanish. -/
theorem qInt_three_ne_zero : qInt q 3 ≠ 0 := by
  intro h
  refine hq.out 6 (by omega) (Units.ext ?_)
  rw [qInt_three_eq] at h
  have h4 : (q : K) ^ 4 + (q : K) ^ 2 + 1 = 0 := by
    have := congrArg (fun x => x * (q : K) ^ 2) h
    simp only [Units.val_inv_eq_inv_val, zero_mul] at this
    field_simp at this
    linear_combination this
  simp only [Units.val_pow_eq_pow_val, Units.val_one]
  linear_combination ((q : K) ^ 2 - 1) * h4

/-- The vectors that both raising operators kill are multiples of the first basis vector. -/
theorem eq_single_of_singular (v : Fin 14 → K) (h : ∀ i, (e q i).mulVec v = 0) :
    v = v 0 • Pi.single 0 1 := by
  have h2 : qInt q 2 ≠ 0 := by simpa using qInt_two_ne_zero q one_ne_zero
  have h3 := qInt_three_ne_zero q
  have h₀ := fun a => congrFun (h 0) a
  have h₁ := fun a => congrFun (h 1) a
  simp [e, Matrix.add_mulVec, Matrix.single_mulVec_eq, Fin.forall_fin_succ, h2, h3] at h₀ h₁
  obtain ⟨v2, v3, v5, h67, v8, v10, v11, v12⟩ := h₀
  obtain ⟨v1, v4, h67', v9, -, v13⟩ := h₁
  have v6 : v 6 = 0 := (mul_eq_zero.1 (by
    linear_combination qInt (q ^ 3) 2 * h67 - h67')).resolve_left (det_ne_zero q)
  have v7 : v 7 = 0 := by simpa [v6] using h67
  funext a
  fin_cases a <;> simp [*]

/-- A non-zero subspace stable under the raising and lowering matrices is the whole space. -/
theorem eq_top_of_stable (W : Submodule K (Fin 14 → K)) (hW : W ≠ ⊥)
    (hE : ∀ i, ∀ v ∈ W, (e q i).mulVec v ∈ W) (hF : ∀ i, ∀ v ∈ W, (f q i).mulVec v ∈ W) :
    W = ⊤ := by
  have hup : ∀ i a b, e q i a b ≠ 0 → a < b := by
    intro i a b
    fin_cases i <;> fin_cases a <;> fin_cases b <;>
      first | (intro; decide) | (intro h; exact absurd (by simp [e]) h)
  have key : ∀ (t : ℕ) (v : Fin 14 → K), v ∈ W → (∀ a : Fin 14, t ≤ a → v a = 0) → v ≠ 0 →
      Pi.single 0 1 ∈ W := by
    intro t
    induction t with
    | zero => exact fun v _ hs hv => absurd (funext fun a => hs a (Nat.zero_le _)) hv
    | succ t ih =>
      intro v hv hs hne
      by_cases hsing : ∀ i, (e q i).mulVec v = 0
      · have hv0 := eq_single_of_singular q v hsing
        have h0 : v 0 ≠ 0 := fun h0 => hne (by rw [hv0, h0, zero_smul])
        rw [hv0] at hv
        simpa [smul_smul, h0] using W.smul_mem (v 0)⁻¹ hv
      · obtain ⟨i, hi⟩ := not_forall.1 hsing
        refine ih _ (hE i v hv) (fun a ha => ?_) hi
        change ∑ b, e q i a b * v b = 0
        refine Finset.sum_eq_zero fun b _ => ?_
        by_cases hab : e q i a b = 0
        · exact mul_eq_zero_of_left hab _
        · exact mul_eq_zero_of_right _ (hs b (lt_of_le_of_lt ha (hup i a b hab)))
  obtain ⟨v, hv, hne⟩ := (Submodule.ne_bot_iff W).1 hW
  have h2 : qInt q 2 ≠ 0 := by simpa using qInt_two_ne_zero q one_ne_zero
  have h2' := qInt_two_ne_zero q three_ne_zero
  have h3 := qInt_three_ne_zero q
  have step : ∀ i (a b : Fin 14) (c : K), c ≠ 0 → (∀ x, f q i x a = if b = x then c else 0) →
      Pi.single a 1 ∈ W → Pi.single b 1 ∈ W := by
    intro i a b c hc hab ha
    have h := hF i _ ha
    rw [Matrix.mulVec_single_one, show (f q i).col a = c • Pi.single b 1 from funext fun x => by
      simp [hab, Pi.single_apply, eq_comm]] at h
    simpa [smul_smul, hc] using W.smul_mem c⁻¹ h
  have w0 := key 14 v hv (fun a ha => absurd a.isLt (not_lt.2 ha)) hne
  have w1 := step 1 0 1 1 one_ne_zero (by simp [f, single_apply]) w0
  have w2 := step 0 1 2 1 one_ne_zero (by simp [f, single_apply]) w1
  have w3 := step 0 2 3 _ h2 (by simp [f, single_apply]) w2
  have w4 := step 1 3 4 1 one_ne_zero (by simp [f, single_apply]) w3
  have w5 := step 0 3 5 _ h3 (by simp [f, single_apply]) w3
  have w6 := step 0 4 6 1 one_ne_zero (by simp [f, single_apply]) w4
  have w7 := step 1 5 7 1 one_ne_zero (by simp [f, single_apply]) w5
  have w8 := step 0 7 8 1 one_ne_zero (by simp [f, single_apply]) w7
  have w9 := step 1 7 9 _ h2' (by simp [f, single_apply]) w7
  have w10 := step 1 8 10 1 one_ne_zero (by simp [f, single_apply]) w8
  have w11 := step 0 10 11 _ h2 (by simp [f, single_apply]) w10
  have w12 := step 0 11 12 _ h3 (by simp [f, single_apply]) w11
  have w13 := step 1 12 13 1 one_ne_zero (by simp [f, single_apply]) w12
  refine eq_top_iff.2 fun x _ => ?_
  rw [pi_eq_sum_univ' x]
  refine W.sum_mem fun a _ => W.smul_mem _ ?_
  fin_cases a <;> assumption

/-- A non-zero invariant subspace is the whole module. -/
theorem eq_top_of_invariant (W : Submodule K (V₂ q).V) (hW : W ≠ ⊥)
    (h : ∀ a, ∀ v ∈ W, (V₂ q).ρ a v ∈ W) : W = ⊤ :=
  eq_top_of_stable q W hW (fun i v hv => E_apply q i v ▸ h _ v hv)
    fun i v hv => F_apply q i v ▸ h _ v hv

/-- Two homomorphisms from the module that agree on the highest weight vector are equal. -/
theorem hom_ext {N : Hopf.FDRep K (Uq K q (RootDatum.rootLattice CartanDatum.typeG2))}
    {f g : V₂ q ⟶ N} (h : f.1 (Pi.single 0 1 : Fin 14 → K) = g.1 (Pi.single 0 1 : Fin 14 → K)) :
    f = g := by
  have htop := eq_top_of_invariant q (LinearMap.eqLocus f.1 g.1) (fun h0 => ?_) fun u v hv =>
    (LinearMap.congr_fun (f.2 u) v).trans ((congrArg (N.ρ u) hv).trans
      (LinearMap.congr_fun (g.2 u) v).symm)
  · exact Hopf.FDRep.hom_ext (LinearMap.ext fun v =>
      show v ∈ LinearMap.eqLocus f.1 g.1 from htop.symm ▸ Submodule.mem_top)
  · have h1 : (Pi.single 0 1 : Fin 14 → K) = 0 := (Submodule.mem_bot K).1 (h0 ▸ h)
    exact one_ne_zero ((Pi.single_eq_same (M := fun _ : Fin 14 => K) 0 1).symm.trans
      (congrFun h1 0))

end FurtherNotions.G2Fundamental
