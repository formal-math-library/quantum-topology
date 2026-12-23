/-
The Duflo function from the centrality of the transported Jacobian.
-/
import Canon.Lemmas.GoldmanTuraev.Centre.Substitution
import Canon.Lemmas.KashiwaraVergne.AlekseevTorossian
import Canon.Lemmas.KashiwaraVergne.EvenSolution
import Canon.Lemmas.KashiwaraVergne.JacNatural

/-!
# Duflo functions and the centre

Let `F = exp u` send `x₁ + ⋯ + xₙ` to `log (e^{x₁} ⋯ e^{xₙ})`.  Then `F`, changed by multiples of
the letters, has a Duflo function exactly when `F⁻¹` sends the Jacobian of `u` into the centre of
the necklace bracket.  The change is unique: it removes the linear terms of `uᵢ` in `xᵢ`.

## Main results

* `GoldmanTuraev.mem_tder_of_hasLeftDufloFunction`: with a Duflo function, no linear term in `xᵢ`.
* `GoldmanTuraev.exists_hasLeftDufloFunction_add_smul_gen_iff`: the criterion.
* `GoldmanTuraev.eq_of_hasLeftDufloFunction`: the change is unique.
-/

open Finset

noncomputable section

namespace KV

variable {K : Type*} [Field K]

/-- The class of a series at the empty word is its constant term. -/
theorem Ass.cyclicClass_apply_nil {X : Type*} [DecidableEq X] (f : Ass K X) :
    Ass.cyclicClass f ↑([] : List X) = Ass.coeff [] f := by
  rw [Ass.cyclicClass_apply, sum_eq_single []]
  · intro b hb hne
    exact absurd (List.length_eq_zero_iff.1 (Cycle.coe_eq_coe.1
      (Cycle.mem_lists_iff_coe_eq.1 (Multiset.mem_toFinset.1 hb))).perm.length_eq) hne
  · intro h
    exact absurd (Multiset.mem_toFinset.2 (Cycle.mem_lists_iff_coe_eq.2 rfl)) h

/-- Series with one class in `|A|` have one class in `tr`. -/
theorem tr.mk_eq_of_cyclicClass_eq [CharZero K] {X : Type*} [DecidableEq X] [Finite X]
    {f g : Ass K X} (h : Ass.cyclicClass f = Ass.cyclicClass g) : tr.mk f = tr.mk g := by
  rw [← sub_eq_zero, ← map_sub, tr.mk_eq_zero_iff_sum_coeff_rotate]
  intro w _
  rw [← Ass.rotationCount_mul_cyclicClass, map_sub, h, sub_self, Pi.zero_apply, mul_zero]

/-- The class of the value of a tangential automorphism depends only on the class. -/
theorem cyclicClass_tanExp_congr [CharZero K] {n : ℕ} (a : Fin n → Ass K (Fin n))
    {f g : Ass K (Fin n)} (h : Ass.cyclicClass f = Ass.cyclicClass g) :
    Ass.cyclicClass (tanExp a f) = Ass.cyclicClass (tanExp a g) := by
  refine GoldmanTuraev.cyclicClass_eq_of_mk_eq ?_ ?_
  · rw [← tr.map_mk_of_isFilteredAlgHom (isFilteredAlgHom_tanExp a),
      ← tr.map_mk_of_isFilteredAlgHom (isFilteredAlgHom_tanExp a), tr.mk_eq_of_cyclicClass_eq h]
  · have h0 := congrFun h ↑([] : List (Fin n))
    rw [Ass.cyclicClass_apply_nil, Ass.cyclicClass_apply_nil] at h0
    simpa [coeff_tanExp] using h0

end KV

namespace GoldmanTuraev

open KV

attribute [local instance] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

/-- A tangential automorphism fixes the class of a series in one letter. -/
theorem cyclicClass_tanExp_evalSeries_gen {a : Fin n → Ass K (Fin n)} (ha : a ∈ tder K n)
    (p : PowerSeries K) (k : Fin n) :
    Ass.cyclicClass (tanExp a (Ass.evalSeries p (Ass.gen k))) =
      Ass.cyclicClass (Ass.evalSeries p (Ass.gen k)) :=
  cyclicClass_eq_of_mk_eq (tr.mk_tanExp_evalSeries_gen ha p k) (by simp [coeff_tanExp])

/-- The class of `∑ i, hᵢ(xᵢ) - h₀(f)` under a tangential automorphism. -/
theorem cyclicClass_tanExp_sum_evalSeries_sub {a : Fin n → Ass K (Fin n)} (ha : a ∈ tder K n)
    (h : Fin n → PowerSeries K) (h₀ : PowerSeries K) {f g : Ass K (Fin n)}
    (hf : Ass.coeff [] f = 0) (hfg : tanExp a f = g) :
    Ass.cyclicClass (tanExp a
        ((∑ i, Ass.evalSeries (h i) (Ass.gen i)) - Ass.evalSeries h₀ f)) =
      Ass.cyclicClass ((∑ i, Ass.evalSeries (h i) (Ass.gen i)) - Ass.evalSeries h₀ g) := by
  simp only [map_sub, map_sum, cyclicClass_tanExp_evalSeries_gen ha,
    map_evalSeries_of_isFilteredAlgHom (isFilteredAlgHom_tanExp a) h₀ hf, hfg]

omit [CharZero K] in
/-- The necklace bracket is additive in its second argument. -/
theorem necklaceBracket_add_right (a j j' : CyclicSeries K (Fin n)) :
    necklaceBracket a (j + j') = necklaceBracket a j + necklaceBracket a j' := by
  ext c
  simp [necklaceBracket, extendBracket, mul_add, add_mul, sum_add_distrib]

/-- The Jacobian has no constant term. -/
theorem leftJacobian_apply_nil {u : Fin n → Ass K (Fin n)} (hu : ∀ i, u i ∈ lie K (Fin n)) :
    leftJacobian u ↑([] : List (Fin n)) = 0 := by
  rw [leftJacobian_eq_neg_cyclicClass_antipode hu, Pi.neg_apply, Ass.cyclicClass_apply_nil,
    Ass.coeff_antipode]
  simp [coeff_nil_jacRep]

/-- A tuple with a Duflo function has no linear term of `uₖ` in `xₖ`. -/
theorem mem_tder_of_hasLeftDufloFunction {u : Fin n → Ass K (Fin n)} (hu : ∀ i, u i ∈ lie K (Fin n))
    (hsum : tanExp u (∑ i, Ass.gen i) = bchList n) (h : HasLeftDufloFunction u) : u ∈ tder K n := by
  refine mem_tder_iff.2 fun k => ⟨hu k, ?_⟩
  obtain ⟨h, hh⟩ := h
  have hk : leftJacobian u ↑(List.replicate 1 k) = Ass.coeff [k] (u k) := by
    rw [leftJacobian_apply_replicate hu, if_pos rfl]
  have hb : Ass.coeff [k] (bchList n : Ass K (Fin n)) = 1 := by
    rw [← hsum, ← List.replicate_one (a := k), coeff_replicate_tanExp, map_sum, sum_eq_single k]
    · simp [Ass.coeff_gen]
    · intro i _ hi
      simp [Ass.coeff_gen, hi.symm]
    · simp
  rw [← hk, hh, Ass.cyclicClass_apply_replicate, map_sub, map_sum, List.replicate_one,
    Ass.coeff_evalSeries, sum_eq_single k]
  · simp [Ass.coeff_evalSeries_gen, Finset.sum_range_succ, hb, Ass.coeff_one]
  · intro i _ hi
    simp [Ass.coeff_evalSeries_gen, hi.symm]
  · simp

/-- **A Duflo function is the centrality of the transported Jacobian**, for a tuple without
linear term of `uₖ` in `xₖ`. -/
theorem hasLeftDufloFunction_iff_necklaceBracket_eq_zero {u : Fin n → Ass K (Fin n)}
    (hu : u ∈ tder K n) (hsum : tanExp u (∑ i, Ass.gen i) = bchList n) {r : Ass K (Fin n)}
    (hr : leftJacobian u = Ass.cyclicClass r) :
    HasLeftDufloFunction u ↔
      ∀ a, necklaceBracket a (Ass.cyclicClass (tanExp (-u) r)) = 0 := by
  have hlie : ∀ i, u i ∈ lie K (Fin n) := fun i => (mem_tder_iff.1 hu i).1
  have hneg : -u ∈ tder K n := (tder K n).neg_mem hu
  have hs0 : Ass.coeff [] (∑ i, Ass.gen i : Ass K (Fin n)) = 0 := by simp [Ass.coeff_gen]
  have hb0 : Ass.coeff [] (bchList n : Ass K (Fin n)) = 0 := by
    rw [← hsum, coeff_tanExp]
    simp [Ass.coeff_gen]
  have hinv : tanExp (-u) (bchList n) = ∑ i, Ass.gen i := by
    rw [← hsum]
    exact LinearMap.congr_fun (tanExp_neg_mul_tanExp u) _
  constructor
  · rintro ⟨h, hh⟩ a
    rw [cyclicClass_tanExp_congr (-u) (hr.symm.trans hh),
      cyclicClass_tanExp_sum_evalSeries_sub hneg _ h hb0 hinv]
    exact necklaceBracket_sum_evalSeries_eq_zero (fun _ => h) h a
  · intro hj
    obtain ⟨h, hh⟩ := exists_powerSeries_of_central _ hj (by
      rw [Ass.cyclicClass_apply_nil, ← leftJacobian_apply_nil hlie, hr, Ass.cyclicClass_apply_nil,
        coeff_tanExp]
      simp) fun k L => by
      rw [Ass.cyclicClass_apply_replicate, coeff_replicate_tanExp,
        ← Ass.cyclicClass_apply_replicate, ← hr, leftJacobian_apply_replicate hlie]
      split_ifs with hL
      · rw [(mem_tder_iff.1 hu k).2]
      · rfl
    refine ⟨h, ?_⟩
    have hback : tanExp u (tanExp (-u) r) = r := by
      have e := LinearMap.congr_fun (tanExp_neg_mul_tanExp (-u)) r
      rwa [neg_neg] at e
    rw [hr, ← hback, cyclicClass_tanExp_congr u hh,
      cyclicClass_tanExp_sum_evalSeries_sub hu _ h hs0 hsum]

/-- **The criterion for a Duflo function**: `exp u`, changed by multiples of the letters, has one
exactly when the inverse sends the Jacobian into the centre of the necklace bracket. -/
theorem exists_hasLeftDufloFunction_add_smul_gen_iff {u : Fin n → Ass K (Fin n)}
    (hu : ∀ i, u i ∈ lie K (Fin n)) (hsum : tanExp u (∑ i, Ass.gen i) = bchList n)
    {r : Ass K (Fin n)} (hr : leftJacobian u = Ass.cyclicClass r) :
    (∃ c : Fin n → K, HasLeftDufloFunction fun i => u i + c i • Ass.gen i) ↔
      ∀ a, necklaceBracket a (Ass.cyclicClass (tanExp (-u) r)) = 0 := by
  have htan : ∀ c : Fin n → K, tanExp (fun i => u i + c i • Ass.gen i) = tanExp u := fun c => by
    simp only [tanExp, tupleDer_add_smul_gen]
  have htan' : ∀ c : Fin n → K, tanExp (-fun i => u i + c i • Ass.gen i) = tanExp (-u) :=
    fun c => by
      have e : (-fun i => u i + c i • Ass.gen i) = fun i => (-u) i + (-c) i • Ass.gen i := by
        funext i
        simp [add_comm]
      simp only [tanExp, e, tupleDer_add_smul_gen]
  have hlie : ∀ c : Fin n → K, ∀ i, u i + c i • Ass.gen i ∈ lie K (Fin n) := fun c i =>
    add_mem (hu i) ((lie K (Fin n)).smul_mem _ (gen_mem_lie i))
  have key : ∀ c : Fin n → K, (fun i => u i + c i • Ass.gen i) ∈ tder K n →
      (HasLeftDufloFunction (fun i => u i + c i • Ass.gen i) ↔
        ∀ a, necklaceBracket a (Ass.cyclicClass (tanExp (-u) r)) = 0) := by
    intro c hc
    have hL : (∑ i, c i • Ass.gen i : Ass K (Fin n)) =
        (∑ i, Ass.evalSeries (c i • PowerSeries.X) (Ass.gen i)) -
          Ass.evalSeries 0 (∑ i, Ass.gen i) := by
      rw [Ass.evalSeries_zero, sub_zero]
      refine sum_congr rfl fun i _ => ?_
      rw [Ass.evalSeries_smul, Ass.evalSeries_X (by simp [Ass.coeff_gen])]
    have hneg := (tder K n).neg_mem hc
    rw [hasLeftDufloFunction_iff_necklaceBracket_eq_zero hc (by rw [htan, hsum])
      (r := r + ∑ i, c i • Ass.gen i) (by rw [leftJacobian_add_smul_gen, hr, map_add])]
    refine forall_congr' fun a => ?_
    rw [map_add, map_add, necklaceBracket_add_right, htan', hL, ← htan' c,
      cyclicClass_tanExp_sum_evalSeries_sub hneg (fun i => c i • PowerSeries.X) 0
        (g := tanExp (-fun i => u i + c i • Ass.gen i) (∑ i, Ass.gen i)) (by simp [Ass.coeff_gen])
        rfl, Ass.evalSeries_zero,
      ← Ass.evalSeries_zero (∑ i, Ass.gen i : Ass K (Fin n)),
      necklaceBracket_sum_evalSeries_eq_zero, add_zero]
  constructor
  · rintro ⟨c, hc⟩
    exact (key c (mem_tder_of_hasLeftDufloFunction (hlie c) (by rw [htan, hsum]) hc)).1 hc
  · intro hj
    let c : Fin n → K := fun i => -Ass.coeff [i] (u i)
    have hc : (fun i => u i + c i • Ass.gen i) ∈ tder K n := by
      refine mem_tder_iff.2 fun k => ⟨hlie c k, ?_⟩
      simp [Ass.coeff_gen, c]
    exact ⟨c, (key c hc).2 hj⟩

/-- **Uniqueness**: of the tuples that differ by multiples of the letters, one at most has a Duflo
function. -/
theorem eq_of_hasLeftDufloFunction {u u' : Fin n → Ass K (Fin n)}
    (hu : ∀ i, u i ∈ lie K (Fin n)) (hu' : ∀ i, u' i ∈ lie K (Fin n))
    (hsum : tanExp u (∑ i, Ass.gen i) = bchList n)
    (hsum' : tanExp u' (∑ i, Ass.gen i) = bchList n)
    (hdiff : ∀ i, ∃ c : K, u' i = u i + c • Ass.gen i) (h : HasLeftDufloFunction u)
    (h' : HasLeftDufloFunction u') : u = u' := by
  funext i
  obtain ⟨c, hc⟩ := hdiff i
  have e := (mem_tder_iff.1 (mem_tder_of_hasLeftDufloFunction hu' hsum' h') i).2
  rw [hc, map_add, map_smul, (mem_tder_iff.1 (mem_tder_of_hasLeftDufloFunction hu hsum h) i).2] at e
  simp only [Ass.coeff_gen, if_pos, zero_add, smul_eq_mul, mul_one] at e
  rw [hc, e, zero_smul, add_zero]

omit [CharZero K] in
/-- The class of the antipode of a series is determined by its class. -/
theorem cyclicClass_antipode_congr {f g : Ass K (Fin n)}
    (h : Ass.cyclicClass f = Ass.cyclicClass g) :
    Ass.cyclicClass (Ass.antipode f) = Ass.cyclicClass (Ass.antipode g) := by
  funext c
  rw [Ass.cyclicClass_antipode_apply, Ass.cyclicClass_antipode_apply, h]

omit [CharZero K] in
/-- The antipode of a series twice is the series. -/
theorem antipode_antipode (f : Ass K (Fin n)) : Ass.antipode (Ass.antipode f) = f := by
  refine Ass.ext fun w => ?_
  rw [Ass.coeff_antipode, Ass.coeff_antipode, List.length_reverse, List.reverse_reverse,
    ← mul_assoc, ← mul_pow]
  simp

omit [CharZero K] in
/-- The antipode of `∑ i, h(xᵢ) - h(b)` for a Lie series `b` has the same shape. -/
theorem antipode_sum_evalSeries_sub (h : PowerSeries K) {b : Ass K (Fin n)}
    (hb : b ∈ lie K (Fin n)) :
    Ass.antipode ((∑ i, Ass.evalSeries h (Ass.gen i)) - Ass.evalSeries h b) =
      (∑ i, Ass.evalSeries (PowerSeries.evalNegHom h) (Ass.gen i)) -
        Ass.evalSeries (PowerSeries.evalNegHom h) b := by
  simp only [map_sub, map_sum, Ass.antipode_evalSeries, Ass.antipode_gen,
    Ass.antipode_of_mem_lie hb, evalSeries_apply_neg]

/-- The two shapes of the condition on the Jacobian, by first and by last letters, agree. -/
theorem hasLeftDufloFunction_iff_jacobian {u : Fin n → Ass K (Fin n)}
    (hu : ∀ i, u i ∈ lie K (Fin n)) (hb : bchList n ∈ lie K (Fin n)) :
    HasLeftDufloFunction u ↔ ∃ h : PowerSeries K, jacobian u = Ass.cyclicClass
      ((∑ i, Ass.evalSeries h (Ass.gen i)) - Ass.evalSeries h (bchList n)) := by
  have hneg : ∀ (p : PowerSeries K) (f : Ass K (Fin n)),
      Ass.evalSeries (-p) f = -Ass.evalSeries p f := fun p f => evalSeries_neg p f
  constructor
  · rintro ⟨h, hh⟩
    refine ⟨-PowerSeries.evalNegHom h, ?_⟩
    rw [leftJacobian_eq_neg_cyclicClass_antipode hu, neg_eq_iff_eq_neg, ← map_neg] at hh
    rw [jacobian_eq_cyclicClass_jacRep, ← antipode_antipode (jacRep u),
      cyclicClass_antipode_congr hh, map_neg Ass.antipode, antipode_sum_evalSeries_sub h hb]
    simp only [hneg, Finset.sum_neg_distrib]
    congr 1
    abel
  · rintro ⟨h, hh⟩
    refine ⟨-PowerSeries.evalNegHom h, ?_⟩
    rw [jacobian_eq_cyclicClass_jacRep] at hh
    rw [leftJacobian_eq_neg_cyclicClass_antipode hu, cyclicClass_antipode_congr hh,
      antipode_sum_evalSeries_sub h hb, ← map_neg]
    simp only [hneg, Finset.sum_neg_distrib]
    congr 1
    abel

/-- The Jacobian of the inverse: `j(F⁻¹) = -F⁻¹ · j(F)`. -/
theorem jacobian_neg {u : Fin n → Ass K (Fin n)} (hu : u ∈ tder K n) :
    jacobian (-u) = -Ass.cyclicClass (tanExp (-u) (jacRep u)) := by
  rw [jacobian_eq_cyclicClass_jacRep, ← map_neg]
  refine cyclicClass_eq_of_mk_eq ?_ (by simp [coeff_nil_jacRep, coeff_tanExp])
  rw [map_neg, ← tr.map_mk_of_isFilteredAlgHom (isFilteredAlgHom_tanExp (-u)),
    ← jac_eq_mk_jacRep, ← jac_eq_mk_jacRep, jac_neg_of_mem_tder hu]

/-- A tuple with a Duflo function has no linear term of `uₖ` in `xₖ`. -/
theorem mem_tder_of_hasDufloFunction {u : Fin n → Ass K (Fin n)} (hu : ∀ i, u i ∈ lie K (Fin n))
    (h : HasDufloFunction u) : u ∈ tder K n := by
  refine mem_tder_iff.2 fun k => ⟨hu k, ?_⟩
  obtain ⟨h, hh⟩ := h
  have hlie : ∀ i, (-u) i ∈ lie K (Fin n) := fun i => (lie K (Fin n)).neg_mem (hu i)
  have hk : jacobian (-u) ↑(List.replicate 1 k) = -Ass.coeff [k] (u k) := by
    have e := leftJacobian_apply_replicate hlie k 1
    rw [if_pos rfl, leftJacobian_eq_neg_cyclicClass_antipode hlie, Pi.neg_apply,
      Ass.cyclicClass_antipode_apply, Cycle.reverse_coe, List.reverse_replicate,
      ← jacobian_eq_cyclicClass_jacRep, Cycle.length_coe, List.length_replicate, pow_one,
      neg_one_mul, neg_neg] at e
    rw [e, Pi.neg_apply, map_neg]
  rw [hh, dufloSeries, Ass.cyclicClass_apply_replicate, map_sub, map_sum, List.replicate_one,
    Ass.coeff_evalSeries, sum_eq_single k] at hk
  · simpa [Ass.coeff_evalSeries_gen, Finset.sum_range_succ, Ass.coeff_one, Ass.coeff_gen] using hk
  · intro i _ hi
    simp [Ass.coeff_evalSeries_gen, hi.symm]
  · simp

/-- **The source's second equation** is the first-letter condition on `exp u`, when `exp u` sends
`x₁ + ⋯ + xₙ` to `log (e^{x₁} ⋯ e^{xₙ})`. -/
theorem hasDufloFunction_iff {u : Fin n → Ass K (Fin n)} (hu : ∀ i, u i ∈ lie K (Fin n))
    (hsum : tanExp u (∑ i, Ass.gen i) = bchList n) :
    HasDufloFunction u ↔ HasLeftDufloFunction u := by
  have hb : bchList n ∈ lie K (Fin n) := by
    rw [← hsum]
    exact tanExp_mem_lie hu (Submodule.sum_mem (lie K (Fin n)).toSubmodule
      fun i _ => gen_mem_lie i)
  have hs0 : Ass.coeff [] (∑ i, Ass.gen i : Ass K (Fin n)) = 0 := by simp [Ass.coeff_gen]
  have hb0 : Ass.coeff [] (bchList n : Ass K (Fin n)) = 0 := coeff_nil_of_mem_lie hb
  have hinv : tanExp (-u) (bchList n) = ∑ i, Ass.gen i := by
    rw [← hsum]
    exact LinearMap.congr_fun (tanExp_neg_mul_tanExp u) _
  have hneg : ∀ (p : PowerSeries K) (f : Ass K (Fin n)),
      Ass.evalSeries (-p) f = -Ass.evalSeries p f := fun p f => evalSeries_neg p f
  rw [hasLeftDufloFunction_iff_jacobian hu hb]
  constructor
  · intro hd
    have hmem := mem_tder_of_hasDufloFunction hu hd
    obtain ⟨h, hh⟩ := hd
    refine ⟨-h, ?_⟩
    rw [jacobian_neg hmem, dufloSeries, neg_eq_iff_eq_neg, ← map_neg] at hh
    have hback : tanExp u (tanExp (-u) (jacRep u)) = jacRep u := by
      have e := LinearMap.congr_fun (tanExp_neg_mul_tanExp (-u)) (jacRep u)
      rwa [neg_neg] at e
    rw [jacobian_eq_cyclicClass_jacRep, ← hback, cyclicClass_tanExp_congr u hh,
      map_neg (tanExp u), map_neg, cyclicClass_tanExp_sum_evalSeries_sub hmem _ h hs0 hsum,
      ← map_neg]
    simp only [hneg, Finset.sum_neg_distrib]
    congr 1
    abel
  · intro hd
    have hmem := mem_tder_of_hasLeftDufloFunction hu hsum
      ((hasLeftDufloFunction_iff_jacobian hu hb).2 hd)
    obtain ⟨h, hh⟩ := hd
    refine ⟨-h, ?_⟩
    rw [jacobian_eq_cyclicClass_jacRep] at hh
    rw [jacobian_neg hmem, dufloSeries, cyclicClass_tanExp_congr (-u) hh,
      cyclicClass_tanExp_sum_evalSeries_sub ((tder K n).neg_mem hmem) _ h hb0 hinv, ← map_neg]
    simp only [hneg, Finset.sum_neg_distrib]
    congr 1
    abel

end GoldmanTuraev

end
