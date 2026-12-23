/-
The Jacobian of tangential automorphisms as the group cocycle that integrates the divergence.
-/
import Canon.Lemmas.GoldmanTuraev.CyclicQuotient
import Canon.Lemmas.KashiwaraVergne.JacCocycle
import Canon.Lemmas.KashiwaraVergne.PentagonDegreeTwo
import Canon.Lemmas.FurtherTheorems.GoldmanTuraev.CentralJacobian

/-!
# The Jacobian integrates the divergence

The tuples of Lie series form a Lie algebra, which is integrated by a group: the tuple `u` gives the
element `exp u`, and `exp u · exp v = exp (bch u v)` for the Campbell–Hausdorff series of the Lie
algebra.  On this group the Jacobian `GoldmanTuraev.jacobian` is a cocycle, the derivative of which
at the unit is the divergence, and no other map is one.

## Main results

* `GoldmanTuraev.jacobian_bch`: the cocycle condition.
* `GoldmanTuraev.forall_eq_jacobian_iff`: the Jacobian is the only cocycle that integrates the
  divergence.
-/

noncomputable section

open Finset GradedCompletion Polynomial

namespace GoldmanTuraev

open KV FurtherTheorems.GoldmanTuraev

attribute [local instance] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] {n : ℕ}

/-- Lie series have no constant term. -/
theorem mem_tupleDegGE_one_of_mem_lie {u : Fin n → Ass K (Fin n)}
    (hu : ∀ i, u i ∈ lie K (Fin n)) : u ∈ tupleDegGE K n 1 :=
  mem_tupleDegGE_iff.2 fun i => Ass.mem_degreeGE_one_iff.2 (coeff_nil_of_mem_lie (hu i))

/-- The bracket of two tuples of Lie series consists of Lie series. -/
theorem tbr_mem_lie {u v : Fin n → Ass K (Fin n)} (hu : ∀ i, u i ∈ lie K (Fin n))
    (hv : ∀ i, v i ∈ lie K (Fin n)) (i : Fin n) : tbr u v i ∈ lie K (Fin n) :=
  add_mem (sub_mem (tupleDer_mem_lie hu (hv i)) (tupleDer_mem_lie hv (hu i)))
    (mul_sub_mul_mem_lie (hu i) (hv i))

variable [CharZero K]

/-- The product of two elements of the group is given by a tuple of Lie series. -/
theorem bch_mem_lie {u v : Fin n → Ass K (Fin n)} (hu : ∀ i, u i ∈ lie K (Fin n))
    (hv : ∀ i, v i ∈ lie K (Fin n)) (i : Fin n) : bch u v i ∈ lie K (Fin n) := by
  have hc : ∀ y i, (![u, v] : Fin 2 → Fin n → Ass K (Fin n)) y i ∈ lie K (Fin n) := fun y i => by
    fin_cases y
    exacts [hu i, hv i]
  have hw : ∀ (w : List (Fin 2)) (i : Fin n), bracketWord ![u, v] w i ∈ lie K (Fin n) := by
    rintro (_ | ⟨y, w⟩)
    · exact fun i => zero_mem _
    · have key : ∀ a : Fin n → Ass K (Fin n), (∀ i, a i ∈ lie K (Fin n)) →
          ∀ i, w.foldl (fun acc z => tbr acc (![u, v] z)) a i ∈ lie K (Fin n) := by
        induction w with
        | nil => exact fun a ha => ha
        | cons z w ih => exact fun a ha => ih _ (tbr_mem_lie ha (hc z))
      exact key _ (hc y)
  exact sum_mem_lie fun d => (lie K (Fin n)).smul_mem _
    (Submodule.sum_mem (lie K (Fin n)).toSubmodule fun w _ => (lie K (Fin n)).smul_mem _ (hw _ i))

omit [CharZero K] in
/-- A tangential automorphism does not see the multiples of the letters. -/
theorem tanExp_add_smul_gen (u : Fin n → Ass K (Fin n)) (c : Fin n → K) :
    tanExp (fun i => u i + c i • Ass.gen i) = tanExp u := by
  rw [tanExp, tanExp, tupleDer_add_smul_gen]

/-- **The Jacobian is a group cocycle**: `j(F G) = j(F) + F · j(G)` for `F = exp u` and
`G = exp v`, where `F` acts on the class of a series `f` through its action on `f`. -/
theorem jacobian_bch {u v : Fin n → Ass K (Fin n)} (hu : ∀ i, u i ∈ lie K (Fin n))
    (hv : ∀ i, v i ∈ lie K (Fin n)) {f : Ass K (Fin n)} (hf : Ass.cyclicClass f = jacobian v) :
    jacobian (bch u v) = jacobian u + Ass.cyclicClass (tanExp u f) := by
  have hmem : ∀ {a : Fin n → Ass K (Fin n)} {c : Fin n → K}, (∀ i, a i ∈ lie K (Fin n)) →
      (∀ i, Ass.coeff [i] (a i) = -c i) → (fun i => a i + c i • Ass.gen i) ∈ tder K n :=
    fun ha hc => mem_tder_iff.2 fun i => ⟨add_mem (ha i) ((lie K (Fin n)).smul_mem _
      (gen_mem_lie i)), by simp [hc, Ass.coeff_gen]⟩
  obtain ⟨c, hc⟩ : ∃ c : Fin n → K, ∀ i, Ass.coeff [i] (u i) = -c i :=
    ⟨fun i => -Ass.coeff [i] (u i), fun i => (neg_neg _).symm⟩
  obtain ⟨d, hd⟩ : ∃ d : Fin n → K, ∀ i, Ass.coeff [i] (v i) = -d i :=
    ⟨fun i => -Ass.coeff [i] (v i), fun i => (neg_neg _).symm⟩
  have hu' := hmem hu hc
  have hv' := hmem hv hd
  have hu1 := mem_tupleDegGE_one_of_mem_lie hu
  have hv1 := mem_tupleDegGE_one_of_mem_lie hv
  have hw' := hmem (c := c + d) (bch_mem_lie hu hv) fun i => by
    rw [coeff_singleton_bch hu1 hv1, hc, hd, Pi.add_apply, neg_add]
  -- the cocycle condition for the tuples without linear terms
  have h := jac_of_tanExp_eq_mul hu' hv' hw' (by
    rw [tanExp_add_smul_gen, tanExp_add_smul_gen, tanExp_add_smul_gen, tanExp_bch hu1 hv1])
  rw [jac_eq_mk_jacRep, jac_eq_mk_jacRep, jac_eq_mk_jacRep,
    tr.map_mk_of_isFilteredAlgHom (isFilteredAlgHom_tanExp _), ← map_add] at h
  have h' := cyclicClass_eq_of_mk_eq h (by simp [coeff_nil_jacRep, coeff_tanExp])
  rw [map_add, ← jacobian_eq_cyclicClass_jacRep, ← jacobian_eq_cyclicClass_jacRep,
    jacobian_add_smul_gen, jacobian_add_smul_gen, tanExp_add_smul_gen] at h'
  -- the letters are fixed up to commutators
  have hfix : ∀ i, Ass.cyclicClass (tanExp u (Ass.gen i)) = Ass.cyclicClass (Ass.gen i) :=
    fun i => by
      have := cyclicClass_tanExp_evalSeries_gen hu' PowerSeries.X i
      rwa [Ass.evalSeries_X (by simp [Ass.coeff_gen]), tanExp_add_smul_gen] at this
  have hv0 := jacobian_add_smul_gen v d
  rw [jacobian_eq_cyclicClass_jacRep, ← hf, ← map_add] at hv0
  have e := cyclicClass_tanExp_congr u hv0
  simp only [map_add, map_sum, map_smul, hfix, Pi.add_apply, add_smul, sum_add_distrib] at e h'
  rw [e] at h'
  linear_combination (exp := 1) h'

/-- **The Jacobian integrates the divergence**: the coefficients of `j(exp (t u))` are polynomials
in `t`, and their derivatives at `t = 0` are those of the divergence of `u`. -/
theorem exists_polynomial_jacobian_smul (u : Fin n → Ass K (Fin n)) (c : Cycle (Fin n)) :
    ∃ p : K[X], (∀ t : K, jacobian (t • u) c = p.eval t) ∧
      p.derivative.eval 0 =
        Ass.cyclicClass (∑ k, Ass.gen k * Ass.partialDeriv k (u k)) c := by
  obtain ⟨D, hD⟩ : ∃ D, D = ∑ k, Ass.gen k * Ass.partialDeriv k (u k) := ⟨_, rfl⟩
  refine ⟨∑ m ∈ range (c.length + 1),
    C (((m + 1).factorial : K)⁻¹ * Ass.cyclicClass ((tupleDer u ^ m) D) c) * X ^ (m + 1),
    fun t => ?_, ?_⟩
  · rw [jacobian, cyclicClass_sum_apply, eval_finsetSum]
    refine sum_congr rfl fun m _ => ?_
    have hDt : ∑ k, Ass.gen k * Ass.partialDeriv k ((t • u) k) = t • D := by
      simp [hD, smul_sum]
    rw [hDt, tupleDer_smul, _root_.smul_pow, LinearMap.smul_apply]
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, eval_mul, eval_C, eval_pow, eval_X]
    ring
  · rw [← hD, derivative_sum, eval_finsetSum, sum_eq_single 0]
    · simp
    · intro m _ hm
      simp [hm]
    · simp

/-- The group law on a line: `exp (s u) · exp (t u) = exp ((s + t) u)`. -/
theorem bch_smul_smul {u : Fin n → Ass K (Fin n)} (hu : ∀ i, u i ∈ lie K (Fin n)) (s t : K) :
    bch (s • u) (t • u) = (s + t) • u := by
  have hs : ∀ (r : K) (i : Fin n), (r • u) i ∈ lie K (Fin n) :=
    fun r i => (lie K (Fin n)).smul_mem r (hu i)
  have h1 := fun r => mem_tupleDegGE_one_of_mem_lie (hs r)
  have hexp : tanExp (bch (s • u) (t • u)) = tanExp ((s + t) • u) := by
    rw [tanExp_bch (h1 s) (h1 t), add_smul, tanExp_add_of_commute]
    rw [tupleDer_smul, tupleDer_smul]
    exact ((Commute.refl _).smul_left s).smul_right t
  have hneg : tanExp (-((s + t) • u)) = tanExp (-bch (s • u) (t • u)) := by
    rw [← mul_one (tanExp (-((s + t) • u))), ← tanExp_mul_tanExp_neg (bch (s • u) (t • u)),
      ← mul_assoc, hexp, tanExp_neg_mul_tanExp, one_mul]
  funext i
  obtain ⟨c, hc⟩ := exists_eq_add_smul_gen_of_tanExp_gen_eq (hs (s + t))
    (bch_mem_lie (hs s) (hs t)) (fun i => by rw [hneg]) i
  have h := coeff_singleton_bch (h1 s) (h1 t) i i
  rw [hc] at h ⊢
  have hc0 : c = 0 := by
    simpa [Ass.coeff_gen, add_mul] using h
  rw [hc0, zero_smul, add_zero]

/-- A tangential automorphism fixes the first cyclic words of a series. -/
theorem cyclicClass_tanExp_apply_of_forall_lt (a : Fin n → Ass K (Fin n)) {f : Ass K (Fin n)}
    {c : Cycle (Fin n)} (hf : ∀ c' : Cycle (Fin n), c'.length < c.length →
      Ass.cyclicClass f c' = 0) :
    Ass.cyclicClass (tanExp a f) c = Ass.cyclicClass f c := by
  obtain ⟨g, hg⟩ := Ass.exists_coeff_eq (K := K) (X := Fin n) fun w =>
    if cycleWord (↑w : Cycle (Fin n)) = w then Ass.cyclicClass f ↑w else 0
  have hfg : Ass.cyclicClass f = Ass.cyclicClass g := by
    funext c
    rw [Ass.cyclicClass_apply g, sum_eq_single (cycleWord c)]
    · rw [hg, coe_cycleWord, if_pos rfl]
    · intro w hw hne
      rw [hg, if_neg]
      rw [Cycle.mem_lists_iff_coe_eq.1 (Multiset.mem_toFinset.1 hw)]
      exact Ne.symm hne
    · exact fun h => absurd
        (Multiset.mem_toFinset.2 (Cycle.mem_lists_iff_coe_eq.2 (coe_cycleWord c))) h
  have hdeg : g ∈ degreeGE (FreeAlgebra.gradedPart K (Fin n)) c.length :=
    Ass.mem_degreeGE_iff_coeff.2 fun w hw => by
      rw [hg, hf _ (by simpa using hw), ite_self]
  have h1 := cyclicClass_eq_zero_of_mem (tanExp_sub_add_mem_degreeGE a hdeg)
    (c := c) (by omega)
  have h2 := cyclicClass_eq_zero_of_mem (tupleDer_mem_degreeGE_succ a hdeg) (c := c) (by omega)
  rw [cyclicClass_tanExp_congr a hfg, hfg]
  rw [map_sub, map_add, Pi.sub_apply, Pi.add_apply, h2, add_zero, sub_eq_zero] at h1
  exact h1

/-- **The Jacobian is the group cocycle that integrates the divergence.**  The group of the Lie
algebra `tder(L)` of tuples of Lie series consists of the `exp u`, with the product
`exp u · exp v = exp (bch u v)`.  The value `J u` of a map on this group at `exp u` is the Jacobian
for all `u` exactly when the map has the two properties that define `j`: the cocycle condition
`J(F G) = J(F) + F · J(G)`, and that the derivative of `J(exp (t u))` at `t = 0` is the divergence
of `u`, the coefficients being polynomials in `t`. -/
theorem forall_eq_jacobian_iff {J : (Fin n → Ass K (Fin n)) → CyclicSeries K (Fin n)} :
    (∀ u ∈ tangentialDerivations K n, J u = jacobian u) ↔
      (∀ u ∈ tangentialDerivations K n, ∀ v ∈ tangentialDerivations K n, ∀ f : Ass K (Fin n),
        Ass.cyclicClass f = J v → J (bch u v) = J u + Ass.cyclicClass (tanExp u f)) ∧
      ∀ u ∈ tangentialDerivations K n, ∀ c : Cycle (Fin n), ∃ p : K[X],
        (∀ t : K, J (t • u) c = p.eval t) ∧ p.derivative.eval 0 =
          Ass.cyclicClass (∑ k, Ass.gen k * Ass.partialDeriv k (u k)) c := by
  simp only [mem_tangentialDerivations_iff]
  have hs : ∀ {u : Fin n → Ass K (Fin n)}, (∀ i, u i ∈ lie K (Fin n)) → ∀ (r : K) (i : Fin n),
      (r • u) i ∈ lie K (Fin n) := fun hu r i => (lie K (Fin n)).smul_mem r (hu i)
  constructor
  · intro h
    refine ⟨fun u hu v hv f hf => ?_, fun u hu c => ?_⟩
    · rw [h _ (bch_mem_lie hu hv), h u hu]
      exact jacobian_bch hu hv (hf.trans (h v hv))
    · obtain ⟨p, hp, hp'⟩ := exists_polynomial_jacobian_smul u c
      exact ⟨p, fun t => by rw [h _ (hs hu t), hp], hp'⟩
  · rintro ⟨hJ, hD⟩
    have key : ∀ (L : ℕ) (c : Cycle (Fin n)), c.length = L →
        ∀ u : Fin n → Ass K (Fin n), (∀ i, u i ∈ lie K (Fin n)) → J u c = jacobian u c := by
      intro L
      induction L using Nat.strong_induction_on with
      | _ L ih =>
        intro c hc u hu
        obtain ⟨p, hp, hp'⟩ := hD u hu c
        obtain ⟨q, hq, hq'⟩ := exists_polynomial_jacobian_smul u c
        have hadd : ∀ s t : K, (p - q).eval (s + t) = (p - q).eval s + (p - q).eval t := by
          intro s t
          obtain ⟨f, hf⟩ := Ass.cyclicClass_surjective (J (t • u))
          obtain ⟨g, hg⟩ := Ass.cyclicClass_surjective (jacobian (t • u))
          have h1 := congrFun (hJ _ (hs hu s) _ (hs hu t) f hf) c
          have h2 := congrFun (jacobian_bch (hs hu s) (hs hu t) hg) c
          have h3 := cyclicClass_tanExp_apply_of_forall_lt (s • u) (f := f - g) (c := c)
            fun c' hc' => by
              rw [map_sub, hf, hg, Pi.sub_apply, sub_eq_zero]
              exact ih _ (hc ▸ hc') c' rfl _ (hs hu t)
          rw [bch_smul_smul hu] at h1 h2
          rw [map_sub, map_sub, map_sub, Pi.sub_apply, Pi.sub_apply, hf, hg] at h3
          rw [Pi.add_apply] at h1 h2
          simp only [eval_sub, ← hp, ← hq]
          linear_combination h1 - h2 + h3
        have hder : ∀ s : K, (p - q).derivative.eval s = 0 := fun s => by
          have e : (p - q).comp (X + C s) = (p - q) + C ((p - q).eval s) :=
            Polynomial.funext fun t => by
              rw [eval_comp, eval_add, eval_X, eval_C, hadd, eval_add, eval_C]
          have h := congrArg (fun P : K[X] => P.derivative.eval 0) e
          simpa [derivative_comp, hp', hq'] using h
        have hdeg := derivative_eq_zero.1
          (Polynomial.funext fun s => (hder s).trans eval_zero.symm : (p - q).derivative = 0)
        obtain ⟨a, ha⟩ := natDegree_eq_zero.1 hdeg
        have h0 := hadd 0 0
        have h1 : (p - q).eval 1 = 0 := by
          rw [← ha] at h0 ⊢
          simpa using h0
        rw [eval_sub, ← hp, ← hq, one_smul, sub_eq_zero] at h1
        exact h1
    exact fun u hu => funext fun c => key _ c rfl u hu

end GoldmanTuraev
