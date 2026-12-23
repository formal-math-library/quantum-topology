/-
The transport of the field in exponential coordinates to the gradient.
-/
import Canon.GoldmanTuraev.KashiwaraVergne
import Canon.Lemmas.GoldmanTuraev.Algebra.ExtraDegree
import Canon.Lemmas.GoldmanTuraev.Algebra.Field
import Canon.Lemmas.GoldmanTuraev.Algebra.TupleActionBasic

/-!
# Transport of the field to the gradient

If `F = exp u` sends `x₁ + ⋯ + xₙ` to `log (e^{x₁} ⋯ e^{xₙ})`, then `F⁻¹` carries the field in
exponential coordinates of the gradient of `F b` to minus the gradient of `b` plus an inner
derivation.  Both derivations agree on `e^{x₁ + ⋯ + xₙ}`, which determines them as they are
linear in the extra letter.

## Main results

* `GoldmanTuraev.adTuple_expField_extraGradient`: the transport.
-/

noncomputable section

namespace GoldmanTuraev

open KV GradedCompletion FreeAlgebra Finset

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

/-- The series `(φ(z) - 1) / z`. -/
def toddTail (K : Type*) [Field K] [CharZero K] : PowerSeries K :=
  PowerSeries.mk fun m => PowerSeries.coeff (m + 1) (toddSeries K)

theorem X_mul_toddTail : PowerSeries.X * toddTail K = toddSeries K - 1 := by
  refine PowerSeries.ext fun m => ?_
  cases m with
  | zero => simp [constantCoeff_toddSeries]
  | succ m => simp [toddTail, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one]

/-- The series by which the transported field differs from minus the gradient of `b`. -/
def innerTerm (b : Ass K (Fin n)) : Ass K (Fin (n + 1)) :=
  -adSeries (toddTail K) (extend (∑ i, Ass.gen i)) (extend b * extra - extra * extend b)

omit [CharZero K] in
/-- `adSeries` of a series free of the extra letter keeps the degree in it. -/
theorem HasExtraDegree.adSeries {c : ℕ} (p : PowerSeries K) (x : Ass K (Fin n))
    {f : Ass K (Fin (n + 1))} (hf : HasExtraDegree c f) :
    HasExtraDegree c (GoldmanTuraev.adSeries p (GoldmanTuraev.extend x) f) := by
  have hm : ∀ m, HasExtraDegree c ((adLeft (GoldmanTuraev.extend x) ^ m) f) := by
    intro m
    induction m with
    | zero => exact hf
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply, adLeft_apply]
      have h1 := (HasExtraDegree.extend x).mul ih
      rw [Nat.zero_add] at h1
      exact h1.sub (ih.mul (HasExtraDegree.extend x))
  exact ofSum fun m => smul _ (hm m)

theorem HasExtraDegree.innerTerm (b : Ass K (Fin n)) :
    HasExtraDegree 1 (GoldmanTuraev.innerTerm b) :=
  ((isLinearExtra_extra.extend_mul b).sub
    (isLinearExtra_extra.mul_extend b)).hasExtraDegree.adSeries _ _ |>.neg

theorem HasExtraDegree.expField {v : Fin n → Ass K (Fin (n + 1))}
    (hv : ∀ k, HasExtraDegree 1 (v k)) (i : Fin (n + 1)) :
    HasExtraDegree 1 (GoldmanTuraev.expField v i) := by
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simpa [GoldmanTuraev.expField] using HasExtraDegree.zero 1
  · rw [GoldmanTuraev.expField, Fin.snoc_castSucc, ← extend_gen]
    refine ((hv k).adSeries _ _).neg.sub (HasExtraDegree.sum _ fun j _ => ?_)
    exact (IsLinearExtra.commutator_gen (hv j).isLinearExtra j).hasExtraDegree

/-- A series without constant term commutes with its exponential. -/
theorem mul_exp_self {m : ℕ} {x : Ass K (Fin m)} (hx : Ass.coeff [] x = 0) :
    x * exp x = exp x * x := by
  rw [mul_exp_eq_exp_mul_adSeries hx x]
  congr 1
  refine Ass.ext fun w => ?_
  rw [coeff_adSeries, sum_eq_single 0]
  · simp
  · intro k _ hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [pow_succ, Module.End.mul_apply, adLeft_apply, sub_self, map_zero, map_zero, mul_zero]
  · simp

/-- If `D` is a derivation, `[x, D e^x] = [e^x, D x]`. -/
theorem commutator_tupleDer_exp {m : ℕ} (a : Fin m → Ass K (Fin m)) {x : Ass K (Fin m)}
    (hx : Ass.coeff [] x = 0) :
    x * tupleDer a (exp x) - tupleDer a (exp x) * x =
      exp x * tupleDer a x - tupleDer a x * exp x := by
  have h := congrArg (tupleDer a) (mul_exp_self hx)
  rw [tupleDer_mul, tupleDer_mul] at h
  rw [sub_eq_sub_iff_add_eq_add, h]

/-- The commutator of `e^x` with `φ (ad x) v` is that of `x` with `e^x v`. -/
theorem exp_commutator_eq_commutator {m : ℕ} {x : Ass K (Fin m)} (hx : Ass.coeff [] x = 0)
    (v : Ass K (Fin m)) :
    exp x * adSeries (toddSeries K) x v - adSeries (toddSeries K) x v * exp x =
      x * (exp x * v) - exp x * v * x := by
  rw [exp_commutator_toddSeries hx, mul_sub, ← mul_assoc, ← mul_assoc x, mul_exp_self hx,
    ← mul_assoc]

/-- A series that commutes with `e^x` commutes with `x`. -/
theorem commute_of_commute_exp {m : ℕ} {x c : Ass K (Fin m)} (hx : Ass.coeff [] x = 0)
    (h : exp x * c = c * exp x) : x * c = c * x := by
  set A := adSeries (toddSeries K) x c with hA'
  have hA : exp x * A = A * exp x := by
    have hL : ∀ k, ∀ f ∈ degreeGE (gradedPart K (Fin m)) k,
        (LinearMap.mulLeft K (exp x) - LinearMap.mulRight K (exp x)) f ∈
          degreeGE (gradedPart K (Fin m)) k := fun k f hf =>
      Submodule.sub_mem _ (Ass.mul_mem_degreeGE_right _ hf) (Ass.mul_mem_degreeGE_left hf _)
    have hcomm : ∀ f, (LinearMap.mulLeft K (exp x) - LinearMap.mulRight K (exp x)) (adLeft x f) =
        adLeft x ((LinearMap.mulLeft K (exp x) - LinearMap.mulRight K (exp x)) f) := by
      intro f
      have hc : x * exp x = exp x * x := mul_exp_self hx
      have e1 : ∀ g : Ass K (Fin m), exp x * (x * g) = x * (exp x * g) := fun g => by
        rw [← mul_assoc, ← hc, mul_assoc]
      simp only [LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
        adLeft_apply, mul_sub, sub_mul, mul_assoc, e1, hc]
      abel
    have := map_adSeries (L := LinearMap.mulLeft K (exp x) - LinearMap.mulRight K (exp x)) hL
      (toddSeries K) hx hcomm c
    simpa [A, h, sub_eq_zero] using this
  have h0 := exp_commutator_toddSeries hx c
  rw [← hA', hA, sub_self] at h0
  have h1 := congrArg (exp (-x) * ·) h0.symm
  simp only [← mul_assoc, Ass.exp_neg_mul_exp hx, one_mul, mul_zero] at h1
  exact sub_eq_zero.1 h1

/-- A series linear in `T` which `e^{x₁+⋯+xₙ}` commutes with is zero. -/
theorem eq_zero_of_commute_exp_sum_gen {c : Ass K (Fin (n + 1))} (hc : IsLinearExtra c)
    (hn : 0 < n) (h : exp (∑ k : Fin n, Ass.gen k.castSucc : Ass K (Fin (n + 1))) * c =
      c * exp (∑ k : Fin n, Ass.gen k.castSucc)) : c = 0 :=
  eq_zero_of_commutator_sum_gen_eq_zero hc
    (sub_eq_zero.2 (commute_of_commute_exp (by simp [Ass.coeff_gen]) h)) hn

/-- **Transport.** -/
theorem adTuple_expField_extraGradient {u : Fin n → Ass K (Fin n)}
    (hu : ∀ k, Ass.coeff [] (u k) = 0) (hX : tanExp u (∑ i, Ass.gen i) = bchList n)
    (b : Ass K (Fin n)) (k : Fin n) :
    adTuple (extendTuple (-u)) (expField fun j => extraGradient j (tanExp u b)) k.castSucc =
      -extraGradient k b + innerTerm b := by
  have hn : 0 < n := k.pos
  set U' := extendTuple (-u)
  set E := expField fun j => extraGradient j (tanExp u b)
  set Q : Ass K (Fin (n + 1)) := extend b * extra - extra * extend b with hQ
  set X : Ass K (Fin (n + 1)) := ∑ i : Fin n, Ass.gen i.castSucc with hXdef
  have hXe : extend (∑ i : Fin n, Ass.gen i : Ass K (Fin n)) = X := by
    simp [hXdef, extend_gen]
  have hX0 : Ass.coeff [] X = 0 := by simp [hXdef, Ass.coeff_gen]
  have hs0 : Ass.coeff [] (∑ i : Fin n, Ass.gen i : Ass K (Fin n)) = 0 := by simp [Ass.coeff_gen]
  have hU' : ∀ i, Ass.coeff [] (U' i) = 0 := coeff_nil_extendTuple fun i => by simp [hu]
  set P : Ass K (Fin n) := (List.ofFn fun i => exp (Ass.gen i : Ass K (Fin n))).prod with hP
  have hP0 : component (gradedPart K (Fin n)) 0 P = 1 := by
    have : ∀ L : List (Ass K (Fin n)), (∀ f ∈ L, component (gradedPart K (Fin n)) 0 f = 1) →
        component (gradedPart K (Fin n)) 0 L.prod = 1 := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons f L ih =>
        intro h
        rw [List.prod_cons, component_zero_mul, h f (by simp), ih fun g hg => h g (by simp [hg]),
          one_mul]
    exact this _ fun f hf => by
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hf
      exact component_zero_exp _
  have hFP : tanExp u (exp (∑ i, Ass.gen i)) = P := by
    rw [(isFilteredAlgHom_tanExp u).map_exp hs0, hX, bchList, GradedCompletion.exp_log]
    exact hP0
  have hFP' : tanExp (-u) P = exp (∑ i, Ass.gen i) := by
    rw [← hFP, ← Module.End.mul_apply, tanExp_neg_mul_tanExp]
    rfl
  have hFb : tanExp (-u) (tanExp u b) = b := by
    rw [← Module.End.mul_apply, tanExp_neg_mul_tanExp]
    rfl
  have hPe : extend P =
      (List.ofFn fun i : Fin n => exp (Ass.gen i.castSucc : Ass K (Fin (n + 1)))).prod := by
    have : ∀ L : List (Ass K (Fin n)), extend L.prod = (L.map extend).prod := by
      intro L
      induction L with
      | nil => simp [extend_one]
      | cons f L ih => rw [List.prod_cons, extend_mul, List.map_cons, List.prod_cons, ih]
    rw [hP, this, List.map_ofFn]
    congr 1
    refine congrArg List.ofFn (funext fun i => ?_)
    rw [Function.comp_apply, ← extend_gen]
    exact (Ass.isFilteredAlgHom_subst _).map_exp (by simp [Ass.coeff_gen])
  -- the transported field on `e^X`
  have hexp : exp X = extend (exp (∑ i, Ass.gen i : Ass K (Fin n))) := by
    rw [← hXe]
    exact ((Ass.isFilteredAlgHom_subst _).map_exp hs0).symm
  have hE' : tupleDer (adTuple U' E) (exp X) = -(exp X * Q) := by
    have h := tupleDer_adTuple_tanExp hU' E (extend P)
    rw [tanExp_extendTuple_extend, hFP', ← hexp] at h
    rw [h, hPe, tupleDer_expField_prod, partialMoment_self, sum_commutator_extraGradient, ← hPe,
      map_neg, tanExp_mul, map_sub, tanExp_mul, tanExp_mul, tanExp_extendTuple_extend,
      tanExp_extendTuple_extend, tanExp_extendTuple_extra, hFP', hFb, ← hexp]
  -- minus the gradient plus the inner term
  set z := innerTerm b with hz
  set G : Fin (n + 1) → Ass K (Fin (n + 1)) := Fin.snoc (fun j => -extraGradient j b + z) 0
    with hGdef
  have hQlin : HasExtraDegree 1 Q :=
    (isLinearExtra_extra.extend_mul b).sub (isLinearExtra_extra.mul_extend b)
  have hzlin : HasExtraDegree 1 z := HasExtraDegree.innerTerm b
  have hGlin : ∀ i, HasExtraDegree 1 (G i) := fun i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [hGdef] using HasExtraDegree.zero 1
    · rw [hGdef, Fin.snoc_castSucc]
      exact ((isLinearExtra_extraGradient j b).hasExtraDegree.neg).add hzlin
  have hElin : ∀ i, HasExtraDegree 1 (adTuple U' E i) :=
    HasExtraDegree.adTuple (hasExtraDegree_extendTuple _) (HasExtraDegree.expField fun j =>
      (isLinearExtra_extraGradient j _).hasExtraDegree)
  have hder : ∀ a : Fin (n + 1) → Ass K (Fin (n + 1)), tupleDer a X =
      ∑ i : Fin n, (Ass.gen i.castSucc * a i.castSucc - a i.castSucc * Ass.gen i.castSucc) :=
    fun a => by simp only [hXdef, map_sum, tupleDer_gen]
  have hGX : tupleDer G X = -adSeries (toddSeries K) X Q := by
    have e : ∀ g : Fin n → Ass K (Fin (n + 1)),
        ∑ i : Fin n, (Ass.gen i.castSucc * (-g i + z) - (-g i + z) * Ass.gen i.castSucc) =
          -∑ i : Fin n, (Ass.gen i.castSucc * g i - g i * Ass.gen i.castSucc) +
            (X * z - z * X) := by
      intro g
      have e1 : ∀ x a : Ass K (Fin (n + 1)), x * (-a + z) - (-a + z) * x =
          -(x * a - a * x) + (x * z - z * x) := fun x a => by
        refine Subtype.ext ?_
        simp only [Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_add, Subalgebra.coe_neg]
        noncomm_ring
      simp only [e1, sum_add_distrib, sum_neg_distrib, hXdef, sum_mul, mul_sum, ← sum_sub_distrib]
    rw [hder]
    simp only [hGdef, Fin.snoc_castSucc]
    rw [e, sum_commutator_extraGradient, ← hQ, ← adLeft_apply, ← adSeries_X hX0, hz, innerTerm,
      hXe, ← hQ, map_neg, ← adSeries_mul _ _ hX0, X_mul_toddTail, adSeries_sub, adSeries_one]
    abel
  have hzero : ∀ a : Fin (n + 1) → Ass K (Fin (n + 1)), (∀ i, HasExtraDegree 1 (a i)) →
      IsLinearExtra (tupleDer a X) ∧ IsLinearExtra (tupleDer a (exp X)) := fun a ha =>
    ⟨((hXe ▸ HasExtraDegree.extend _ : HasExtraDegree 0 X).tupleDer ha).isLinearExtra,
      ((hexp ▸ HasExtraDegree.extend _ : HasExtraDegree 0 (exp X)).tupleDer ha).isLinearExtra⟩
  have hGexp : tupleDer G (exp X) = -(exp X * Q) := by
    have hl : IsLinearExtra (-(exp X * Q)) := by
      rw [hexp]
      exact (hQlin.isLinearExtra.extend_mul _).hasExtraDegree.neg.isLinearExtra
    refine sub_eq_zero.1 (eq_zero_of_commutator_sum_gen_eq_zero ((hzero G hGlin).2.sub hl) ?_ hn)
    rw [← hXdef, sub_neg_eq_add, mul_add, add_mul, add_sub_add_comm,
      commutator_tupleDer_exp G hX0, hGX, ← exp_commutator_eq_commutator hX0 Q]
    have e : ∀ c A : Ass K (Fin (n + 1)), c * -A - -A * c + (c * A - A * c) = 0 := fun c A => by
      refine Subtype.ext ?_
      simp only [Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_add, Subalgebra.coe_neg,
        Subalgebra.coe_zero]
      noncomm_ring
    exact e _ _
  -- the difference kills `X`
  set Δ := adTuple U' E - G with hΔ
  have hΔlin : ∀ i, HasExtraDegree 1 (Δ i) := fun i => (hElin i).sub (hGlin i)
  have hΔexp : tupleDer Δ (exp X) = 0 := by
    rw [hΔ, tupleDer_sub, LinearMap.sub_apply, hE', hGexp, sub_self]
  have hΔX : tupleDer Δ X = 0 := by
    refine eq_zero_of_commute_exp_sum_gen (hzero Δ hΔlin).1 hn ?_
    have h := commutator_tupleDer_exp Δ hX0
    rw [hΔexp, mul_zero, zero_mul, sub_zero] at h
    exact sub_eq_zero.1 h.symm
  rw [hder] at hΔX
  have := eq_zero_of_sum_commutator_eq_zero (d := fun i => Δ i.castSucc)
    (fun i => (hΔlin _).isLinearExtra) hΔX k
  simpa [hΔ, hGdef, sub_eq_zero] using this

end GoldmanTuraev

end
