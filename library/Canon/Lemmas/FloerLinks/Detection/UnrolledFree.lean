/-
Freeness over two points gives exactness of the second point on reduced homology.
-/
import Canon.Lemmas.FloerLinks.Basepoint.FreeOfContractions
import Canon.Lemmas.FloerLinks.Detection.UnrolledChains
import Mathlib.Algebra.DualNumber

/-!
# Free Khovanov modules and the reduced complex

If the homology is free over `K[X₀, X₁] / (X₀², X₁²)` for arcs `a`, `b`, then the homology of the
complex reduced at `a` has exact action of `b`.  The proof goes up the heights: the reduced
classes up to a height come from unreduced ones once those below lift injectively.

## Main results

* `FloerLinks.Detection.exists_eq_restrict_add_boundary`: reduced classes come from unreduced
  ones;
* `FloerLinks.Detection.reduced_point_exact`: exactness.
-/

namespace FloerLinks.Detection

open KhovanovB Diagram Matrix
open FloerLinks.Basepoint (var var_mul_self exists_eq_combination)

variable (K : Type) [Field K]

/-- The product of the two variables has no nonzero scalar annihilator. -/
theorem eq_zero_of_algebraMap_mul_var (x : K)
    (h : algebraMap K (BasepointAlgebra K (Fin 2)) x * (var K 0 * var K 1) = 0) : x = 0 := by
  let e : Fin 2 → DualNumber (DualNumber K) :=
    ![TrivSqZeroExt.inl DualNumber.eps, DualNumber.eps]
  have he : ∀ i, e i ^ 2 = 0 := by
    intro i
    fin_cases i
    · simp [e, pow_two, ← TrivSqZeroExt.inl_mul, DualNumber.eps_mul_eps]
    · simp [e, pow_two, DualNumber.eps_mul_eps]
  let ψ : BasepointAlgebra K (Fin 2) →ₐ[K] DualNumber (DualNumber K) :=
    Ideal.Quotient.liftₐ _ (MvPolynomial.aeval e) fun p hp => by
      refine Submodule.span_induction ?_ (map_zero _) (fun _ _ _ _ hf hg => ?_)
        (fun c _ _ hf => ?_) hp
      · rintro _ ⟨i, rfl⟩
        simp [he]
      · rw [map_add, hf, hg, add_zero]
      · rw [smul_eq_mul, map_mul, hf, mul_zero]
  have hv : ∀ i, ψ (var K i) = e i := fun i =>
    (Ideal.Quotient.lift_mk _ _ _).trans (MvPolynomial.aeval_X e i)
  have h' := congrArg ψ h
  rw [map_mul, map_mul, map_zero, hv, hv, AlgHom.commutes, ← Algebra.smul_def] at h'
  have h'' := congrArg (fun c => TrivSqZeroExt.snd (TrivSqZeroExt.snd c)) h'
  simpa only [e, Matrix.cons_val_zero, Matrix.cons_val_one, TrivSqZeroExt.snd_smul,
    TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, DualNumber.snd_eps,
    DualNumber.fst_eps, MulOpposite.op_zero, zero_smul, smul_zero, add_zero, zero_add,
    smul_eq_mul, mul_one, TrivSqZeroExt.snd_zero] using h''

/-- An element killed by the first variable is a multiple of it. -/
theorem exists_var_mul_of_var_mul_eq_zero (c : BasepointAlgebra K (Fin 2))
    (h : var K 0 * c = 0) : ∃ e, c = var K 0 * e := by
  obtain ⟨a, b, b', d, rfl⟩ := exists_eq_combination K c
  have h₀ := var_mul_self K 0
  have h₁ := var_mul_self K 1
  let ι := algebraMap K (BasepointAlgebra K (Fin 2))
  have ha : a = 0 := eq_zero_of_algebraMap_mul_var K a (by
    linear_combination var K 1 * h - (ι b * var K 1 + ι d * var K 1 * var K 1) * h₀ -
      ι b' * var K 0 * h₁)
  subst ha
  have hb : b' = 0 := eq_zero_of_algebraMap_mul_var K b' (by
    simp only [map_zero, zero_add] at h
    linear_combination h - (ι b + ι d * var K 1) * h₀)
  subst hb
  exact ⟨ι b + ι d * var K 1, by simp only [ι, map_zero]; ring⟩

/-- An element killed by the product of the variables lies in the ideal of the variables. -/
theorem exists_vars_mul_of_vars_mul_eq_zero (c : BasepointAlgebra K (Fin 2))
    (h : var K 0 * (var K 1 * c) = 0) : ∃ e e', c = var K 0 * e + var K 1 * e' := by
  obtain ⟨a, b, b', d, rfl⟩ := exists_eq_combination K c
  have h₀ := var_mul_self K 0
  have h₁ := var_mul_self K 1
  let ι := algebraMap K (BasepointAlgebra K (Fin 2))
  have ha : a = 0 := eq_zero_of_algebraMap_mul_var K a (by
    linear_combination h - (ι b * var K 1 + ι d * var K 1 * var K 1) * h₀ -
      ι b' * var K 0 * h₁)
  subst ha
  exact ⟨ι b + ι d * var K 1, ι b', by simp only [ι, map_zero]; ring⟩

variable {D : PD} (a b : D.Edge)

/-- A variable acts on a class by the action of its point. -/
theorem var_smul_mk (i : Fin 2) (z : LinearMap.ker (differential K D)) :
    letI := basepointModule K D ![a, b]
    var K i • TotalHomology.mk K D z = TotalHomology.mk K D
      ⟨basepointMap K D (![a, b] i) z, basepointMap_mem_ker K D _ z.2⟩ := by
  rw [← basepointAction_mk, ← basepointHom_X K D ![a, b] i]
  rfl

/-- A cycle has class zero exactly when it is a boundary. -/
theorem mk_eq_zero_iff (z : LinearMap.ker (differential K D)) :
    TotalHomology.mk K D z = 0 ↔ (z : EnhancedState D → K) ∈ LinearMap.range (differential K D) :=
  Submodule.Quotient.mk_eq_zero _

variable {K a b}
variable (hfree : letI := basepointModule K D ![a, b]
  Module.Free (BasepointAlgebra K (Fin 2)) (TotalHomology K D))

include hfree

/-- A cycle whose image at `a` is a boundary is the image of a cycle, up to a boundary. -/
theorem exists_of_first_boundary {c : EnhancedState D → K} (hc : differential K D c = 0)
    (h : basepointMap K D a c ∈ LinearMap.range (differential K D)) :
    ∃ e v, differential K D e = 0 ∧ c = basepointMap K D a e + differential K D v := by
  let := basepointModule K D ![a, b]
  let β := Module.Free.chooseBasis (BasepointAlgebra K (Fin 2)) (TotalHomology K D)
  let z : LinearMap.ker (differential K D) := ⟨c, hc⟩
  have hz : var K 0 • TotalHomology.mk K D z = 0 := by
    rw [var_smul_mk, mk_eq_zero_iff]
    exact h
  have hco : ∀ k, ∃ e, β.repr (TotalHomology.mk K D z) k = var K 0 * e := fun k =>
    exists_var_mul_of_var_mul_eq_zero K _ (by
      simpa using congrArg (fun m => β.repr m k) hz)
  choose e he using hco
  classical
  let g := β.repr.symm (Finsupp.onFinset (β.repr (TotalHomology.mk K D z)).support
    (fun k => if β.repr (TotalHomology.mk K D z) k = 0 then 0 else e k) (fun k hk => by
      by_contra hks
      rw [Finsupp.notMem_support_iff] at hks
      simp [hks] at hk))
  have hg : TotalHomology.mk K D z = var K 0 • g := by
    refine β.repr.injective (Finsupp.ext fun k => ?_)
    simp only [g, map_smul, LinearEquiv.apply_symm_apply, Finsupp.smul_apply,
      Finsupp.onFinset_apply, smul_eq_mul]
    split_ifs with h0
    · rw [h0, mul_zero]
    · exact he k
  obtain ⟨⟨w, hw⟩, hgw⟩ := TotalHomology.mk_surjective K D g
  rw [← hgw, var_smul_mk, ← sub_eq_zero, ← map_sub, mk_eq_zero_iff] at hg
  obtain ⟨v, hv⟩ := hg
  refine ⟨w, v, hw, ?_⟩
  rw [hv]
  simp [z]

/-- A cycle whose image at both points is a boundary is a sum of images of cycles, up to a
boundary. -/
theorem exists_of_both_boundary {c : EnhancedState D → K} (hc : differential K D c = 0)
    (h : basepointMap K D a (basepointMap K D b c) ∈ LinearMap.range (differential K D)) :
    ∃ e e' v, differential K D e = 0 ∧ differential K D e' = 0 ∧
      c = basepointMap K D a e + basepointMap K D b e' + differential K D v := by
  let := basepointModule K D ![a, b]
  let β := Module.Free.chooseBasis (BasepointAlgebra K (Fin 2)) (TotalHomology K D)
  let z : LinearMap.ker (differential K D) := ⟨c, hc⟩
  have hz : var K 0 • var K 1 • TotalHomology.mk K D z = 0 := by
    rw [var_smul_mk, var_smul_mk, mk_eq_zero_iff]
    exact h
  have hco : ∀ k, ∃ e e', β.repr (TotalHomology.mk K D z) k = var K 0 * e + var K 1 * e' :=
    fun k => exists_vars_mul_of_vars_mul_eq_zero K _ (by
      simpa using congrArg (fun m => β.repr m k) hz)
  choose e e' he using hco
  classical
  let mkVec : (Module.Free.ChooseBasisIndex (BasepointAlgebra K (Fin 2)) (TotalHomology K D) →
      BasepointAlgebra K (Fin 2)) → TotalHomology K D := fun f =>
    β.repr.symm (Finsupp.onFinset (β.repr (TotalHomology.mk K D z)).support
      (fun k => if β.repr (TotalHomology.mk K D z) k = 0 then 0 else f k) (fun k hk => by
        by_contra hks
        rw [Finsupp.notMem_support_iff] at hks
        simp [hks] at hk))
  have hg : TotalHomology.mk K D z = var K 0 • mkVec e + var K 1 • mkVec e' := by
    refine β.repr.injective (Finsupp.ext fun k => ?_)
    simp only [mkVec, map_add, map_smul, LinearEquiv.apply_symm_apply, Finsupp.add_apply,
      Finsupp.smul_apply, Finsupp.onFinset_apply, smul_eq_mul]
    split_ifs with h0
    · rw [h0, mul_zero, mul_zero, add_zero]
    · exact he k
  obtain ⟨⟨w, hw⟩, hgw⟩ := TotalHomology.mk_surjective K D (mkVec e)
  obtain ⟨⟨w', hw'⟩, hgw'⟩ := TotalHomology.mk_surjective K D (mkVec e')
  rw [← hgw, ← hgw', var_smul_mk, var_smul_mk, ← sub_eq_zero, ← map_add, ← map_sub,
    mk_eq_zero_iff] at hg
  obtain ⟨v, hv⟩ := hg
  refine ⟨w, w', v, hw, hw', ?_⟩
  rw [hv]
  simp [z]

/-- Reduced cycles below a height are restrictions of cycles up to boundaries, and reduced chains
below it that lift to boundaries are boundaries. -/
theorem restriction_below (hD : D.IsPlanar) (h : ℕ) :
    (∀ m : ReducedState D a → K, (∀ x, m x ≠ 0 → x.1.height < h) →
      lift K a m ∈ LinearMap.range (differential K D) →
        ∃ v, v ᵥ* reducedMatrix K a = m) ∧
    ∀ m : ReducedState D a → K, (∀ x, m x ≠ 0 → x.1.height < h) → m ᵥ* reducedMatrix K a = 0 →
      ∃ c v, differential K D c = 0 ∧ m = restrict K a c + v ᵥ* reducedMatrix K a := by
  classical
  let cut : ℤ → (EnhancedState D → K) → EnhancedState D → K :=
    fun i f x => if x.height < i then f x else 0
  have hcut : ∀ (i : ℤ) f, differential K D (cut i f) = cut (i + 1) (differential K D f) := by
    intro i f
    funext y
    simp only [differential_apply, cut, ite_mul, zero_mul, Finset.ite_sum_zero]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hxy : incidence D x y = 0
    · simp [hxy]
    · have := (incidence_ne_zero hD hxy).1
      simp only [this, add_lt_add_iff_right]
  have hcuta : ∀ (i : ℤ) f, cut i (basepointMap K D a f) = basepointMap K D a (cut i f) := by
    intro i f
    funext y
    simp only [cut, basepointMap_apply]
    have hh : ∀ l, (⟨y.state, l⟩ : EnhancedState D).height = y.height := fun _ => rfl
    by_cases hy : y.height < i <;> by_cases h1 : y.label (D.circleOf y.state a) = true <;>
      simp [hy, h1, hh]
  have hfix : ∀ (i : ℤ) (m : ReducedState D a → K), (∀ x, m x ≠ 0 → x.1.height < i) →
      cut i (lift K a m) = lift K a m := by
    intro i m hm
    funext y
    by_cases hy : y.height < i
    · exact if_pos hy
    · refine (if_neg hy).trans ?_
      rw [lift_apply]
      split_ifs
      · by_contra hne
        exact hy (hm _ (Ne.symm hne) : _)
      · rfl
  have hlift : ∀ m : ReducedState D a → K, basepointMap K D a (lift K a m) = 0 := by
    intro m
    rw [← lift_restrict, restrict_lift, map_zero]
  induction h with
  | zero =>
    have hm : ∀ m : ReducedState D a → K, (∀ x, m x ≠ 0 → x.1.height < ((0 : ℕ) : ℤ)) → m = 0 :=
      fun m h => funext fun x => by
        by_contra hx
        exact absurd (h x hx) (not_lt.2 (Int.natCast_nonneg _))
    exact ⟨fun m h _ => ⟨0, by rw [zero_vecMul, hm m h]⟩,
      fun m h _ => ⟨0, 0, map_zero _, by rw [map_zero, zero_vecMul, add_zero, hm m h]⟩⟩
  | succ h ih =>
    have hP : ∀ m : ReducedState D a → K, (∀ x, m x ≠ 0 → x.1.height < ((h + 1 : ℕ) : ℤ)) →
        lift K a m ∈ LinearMap.range (differential K D) →
          ∃ v, v ᵥ* reducedMatrix K a = m := by
      intro m hm ⟨v, hv⟩
      let v' := cut h v
      have hv' : differential K D v' = lift K a m := by
        rw [hcut, hv, hfix]
        simpa using hm
      have hbelow : ∀ x : ReducedState D a, restrict K a v' x ≠ 0 → x.1.height < h := fun x hx =>
        by_contra fun hlt => hx (if_neg hlt)
      obtain ⟨u, w, hu, huw⟩ := ih.2 (restrict K a v') hbelow (by
        rw [← restrict_differential hD, hv']
        exact restrict_lift a m)
      let f := v' - u - differential K D (extend K a w)
      have hf : restrict K a f = 0 := by
        rw [map_sub, map_sub, restrict_differential hD, restrict_extend, huw]
        abel
      let m' : ReducedState D a → K := fun z =>
        f ⟨z.1.state, Function.update z.1.label (D.circleOf z.1.state a) true⟩
      have hm' : lift K a m' = f := by
        funext y
        rw [lift_apply]
        by_cases hy : y.label (D.circleOf y.state a) = true
        · rw [dif_pos hy]
          simp only [m', Function.update_idem]
          rw [← hy, Function.update_eq_self]
        · rw [dif_neg hy]
          exact (congrFun hf ⟨y, Bool.eq_false_iff.2 hy⟩).symm
      refine ⟨m', lift_injective a ?_⟩
      rw [lift_reducedMatrix hD, hm', map_sub, map_sub, hu,
        ← LinearMap.comp_apply (differential K D), differential_comp_differential K hD]
      simpa using hv'
    refine ⟨hP, fun m hm hcyc => ?_⟩
    have hz : differential K D (lift K a m) = 0 := by
      rw [← lift_reducedMatrix hD, hcyc, map_zero]
    obtain ⟨e, v, he, hev⟩ := exists_of_first_boundary hfree hz
      (by rw [hlift]; exact zero_mem _)
    let i : ℤ := ((h + 1 : ℕ) : ℤ)
    have hcutadd : ∀ (j : ℤ) f g, cut j (f + g) = cut j f + cut j g := by
      intro j f g
      funext x
      simp only [cut, Pi.add_apply]
      split_ifs <;> simp
    have key : lift K a m =
        basepointMap K D a (cut i e) + differential K D (cut (i - 1) v) := by
      rw [hcut, sub_add_cancel, ← hcuta, ← hcutadd, ← hev, hfix i m hm]
    have he' : differential K D (cut i e) = 0 := by
      rw [hcut, he]
      exact funext fun x => ite_self 0
    obtain ⟨w, hw⟩ := hP (m - restrict K a (cut i e)) (fun x hx => by
      by_contra hlt
      have h1 : m x = 0 := by_contra fun h => hlt (hm x h)
      have h2 : restrict K a (cut i e) x = 0 := if_neg hlt
      exact hx (by rw [Pi.sub_apply, h1, h2, sub_zero]))
      ⟨cut (i - 1) v, by rw [map_sub, lift_restrict, key]; abel⟩
    exact ⟨cut i e, w, he', by rw [hw]; abel⟩

/-- Every reduced cycle is the restriction of a cycle up to a boundary. -/
theorem exists_eq_restrict_add_boundary (hD : D.IsPlanar) {m : ReducedState D a → K}
    (hm : m ᵥ* reducedMatrix K a = 0) :
    ∃ c v, differential K D c = 0 ∧ m = restrict K a c + v ᵥ* reducedMatrix K a :=
  (restriction_below hfree hD (D.numCrossings + 1)).2 m (fun x _ => by
    have : (Finset.univ.filter fun c => x.1.state c = true).card ≤ D.numCrossings :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
    show ((Finset.univ.filter fun c => x.1.state c = true).card : ℤ) < _
    omega) hm

/-- **Exactness.**  A reduced cycle whose image at `b` is a boundary is the image at `b` of a
cycle, up to a boundary. -/
theorem reduced_point_exact (hD : D.IsPlanar) (m v : ReducedState D a → K)
    (hm : m ᵥ* reducedMatrix K a = 0) (h : m ᵥ* pointMatrix K a b = v ᵥ* reducedMatrix K a) :
    ∃ e u, e ᵥ* reducedMatrix K a = 0 ∧
      m = e ᵥ* pointMatrix K a b + u ᵥ* reducedMatrix K a := by
  obtain ⟨c, w, hc, rfl⟩ := exists_eq_restrict_add_boundary hfree hD hm
  have hb : restrict K a (basepointMap K D b c) =
      (v - w ᵥ* pointMatrix K a b) ᵥ* reducedMatrix K a := by
    rw [sub_vecMul, ← h, add_vecMul, restrict_basepointMap, vecMul_vecMul (v := w),
      reducedMatrix_mul_pointMatrix K hD, ← vecMul_vecMul]
    abel
  obtain ⟨e, e', u, -, he', rfl⟩ := exists_of_both_boundary hfree hc ⟨lift K a
    (v - w ᵥ* pointMatrix K a b), by
      rw [← lift_restrict, hb, lift_reducedMatrix hD]⟩
  refine ⟨restrict K a e', restrict K a u + w, ?_, ?_⟩
  · rw [← restrict_differential hD, he', map_zero]
  · rw [map_add, map_add, restrict_differential hD, restrict_basepointMap a b,
      restrict_basepointMap a a, add_vecMul]
    have : restrict K a e ᵥ* pointMatrix K a a = 0 := by
      rw [← restrict_basepointMap]
      exact funext fun z => by
        show basepointMap K D a e z.1 = 0
        rw [basepointMap_apply, z.2]
        rfl
    rw [this]
    abel

end FloerLinks.Detection
