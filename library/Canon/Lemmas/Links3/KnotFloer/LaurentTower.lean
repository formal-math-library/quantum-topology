/-
The quotient of the Laurent polynomials by the multiples of the variable, as homology module.
-/
import Canon.Lemmas.FurtherTheory.KnotFloer.BasisModule
import Canon.Lemmas.KnotFloer.PlusCone.TowerHomology
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The quotient `R[U, U⁻¹] / U · R[U]`

The module `R[U, U⁻¹] / U · R[U]` over `R[U]` has the classes of `1, U⁻¹, U⁻², …` as basis over `R`.
A graded complex over `F₂[U]` with a family of cycles `t k` of degree `2 k`, carried one to the next
by `U`, which represents the homology in high degrees has it as the part of its homology that is
divisible by every power of `U`.

## Main results

* `Published3.LaurentTower.exists_lowering_equiv`: the basis.
* `Published3.LaurentTower.IsTowerFamily.exists_equiv`: the divisible part of a homology module.
-/

open HeegaardFloer HeegaardFloer.PolynomialHomology KnotFloer KnotFloer.SurgeryFormula
  FurtherTheory.SurgeryCone Polynomial
open scoped Polynomial LaurentPolynomial

noncomputable section

namespace Published3.LaurentTower

/-- The module `R[U, U⁻¹] / U · R[U]`. -/
abbrev Quot (R : Type*) [CommRing R] : Type _ :=
  R[T;T⁻¹] ⧸ Submodule.span R[X] {(LaurentPolynomial.T 1 : R[T;T⁻¹])}

section Module

variable {R : Type*} [CommRing R]

/-- The multiples of `U` among the Laurent polynomials are those without terms `U ^ (-n)`. -/
theorem mem_span_T_one {f : R[T;T⁻¹]} :
    f ∈ Submodule.span R[X] {(LaurentPolynomial.T 1 : R[T;T⁻¹])} ↔ ∀ n : ℕ, f.coeff (-n) = 0 := by
  constructor
  · intro h
    obtain ⟨p, rfl⟩ := Submodule.mem_span_singleton.1 h
    intro n
    show (toLaurent p * LaurentPolynomial.T 1).coeff (-n) = 0
    rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_mul_single_apply, mul_one,
      LaurentPolynomial.coeff_toLaurent]
    refine Finsupp.mapDomain_of_notMem_range _ _ ?_
    rintro ⟨m, hm⟩
    have : (m : ℤ) = -n - 1 := hm.trans (sub_eq_add_neg _ _).symm
    omega
  · intro h
    rw [← AddMonoidAlgebra.sum_coeff_single f]
    refine Submodule.sum_mem _ fun n hn => ?_
    have hn0 : 0 < n := by
      by_contra hle
      refine Finsupp.mem_support_iff.1 hn ?_
      have := h n.natAbs
      rwa [show (-(n.natAbs : ℤ)) = n by omega] at this
    refine Submodule.mem_span_singleton.2 ⟨C (f.coeff n) * X ^ (n - 1).toNat, ?_⟩
    show toLaurent _ * LaurentPolynomial.T 1 = _
    rw [toLaurent_C_mul_X_pow, mul_assoc, ← LaurentPolynomial.T_add,
      LaurentPolynomial.single_eq_C_mul_T]
    congr 2
    omega

/-- The scalars act on Laurent polynomials through the polynomials. -/
instance : IsScalarTower R R[X] R[T;T⁻¹] where
  smul_assoc r p f := by
    show toLaurent (r • p) * f = r • (toLaurent p * f)
    rw [smul_eq_C_mul, map_mul, toLaurent_C, ← smul_mul_assoc, LaurentPolynomial.smul_eq_C_mul]

/-- The class of `U ^ n` in the tower. -/
def cls (n : ℤ) : Quot R :=
  Submodule.Quotient.mk (LaurentPolynomial.T n)

/-- The variable carries the class of `U ^ n` to that of `U ^ (n + 1)`. -/
theorem X_smul_cls (n : ℤ) : (X : R[X]) • (cls n : Quot R) = cls (n + 1) := by
  show Submodule.Quotient.mk (toLaurent X * LaurentPolynomial.T n) = _
  rw [toLaurent_X, ← LaurentPolynomial.T_add, add_comm]
  rfl

/-- The positive powers of `U` vanish in the tower. -/
theorem cls_eq_zero {n : ℤ} (hn : 0 < n) : (cls n : Quot R) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 <| mem_span_T_one.2 fun m => by
    rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_single]
    exact Finsupp.single_eq_of_ne (by omega)

/-- The class of `1` in the tower is not zero. -/
theorem cls_zero_ne_zero [Nontrivial R] : (cls 0 : Quot R) ≠ 0 := fun h => by
  have := mem_span_T_one.1 ((Submodule.Quotient.mk_eq_zero _).1 h) 0
  rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_single] at this
  simp at this

/-- A power of the variable on the class of `U ^ n`. -/
theorem X_pow_smul_cls (N : ℕ) (n : ℤ) :
    (X ^ N : R[X]) • (cls n : Quot R) = cls (n + N) := by
  show Submodule.Quotient.mk (toLaurent (X ^ N) * LaurentPolynomial.T n) = _
  rw [toLaurent_X_pow, ← LaurentPolynomial.T_add, add_comm]
  rfl

/-- A property of the elements of the tower over the field with two elements holds when it holds for
the classes of the powers of `U` and for sums. -/
theorem induction {P : Quot (ZMod 2) → Prop} (h0 : P 0)
    (hadd : ∀ a b, P a → P b → P (a + b)) (hmk : ∀ n, P (cls n)) (a : Quot (ZMod 2)) : P a := by
  obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => exact hadd _ _ hp hq
  | C_mul_T n c =>
    obtain rfl | rfl : c = 0 ∨ c = 1 := by revert c; decide
    · simpa using h0
    · rw [map_one, one_mul]
      exact hmk n

/-- The tower is divisible by every power of `U`. -/
theorem exists_pow_smul (N : ℕ) (a : Quot R) : ∃ b, (X ^ N : R[X]) • b = a := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  refine ⟨Submodule.Quotient.mk (LaurentPolynomial.T (-N) * f), congrArg Submodule.Quotient.mk ?_⟩
  show toLaurent (X ^ N) * (LaurentPolynomial.T (-N) * f) = f
  rw [toLaurent_X_pow, ← mul_assoc, ← LaurentPolynomial.T_add, add_neg_cancel,
    LaurentPolynomial.T_zero, one_mul]

/-- The multiples of the classes of the powers of `U`. -/
theorem smul_cls (r : R) (n : ℤ) : r • (cls n : Quot R) =
    Submodule.Quotient.mk (LaurentPolynomial.C r * LaurentPolynomial.T n) := by
  rw [cls, ← Submodule.Quotient.mk_smul, LaurentPolynomial.smul_eq_C_mul]

end Module

/-- The predecessor of a natural number, if there is one. -/
def below : ℕ → Option ℕ
  | 0 => none
  | n + 1 => some n

/-- The vector space with the basis `0, 1, 2, …`, on which `U` lowers the basis elements by one, is
the tower. -/
theorem exists_lowering_equiv : ∃ E : Module.AEval' (lowering below) ≃ₗ[(ZMod 2)[X]]
    Quot (ZMod 2), ∀ v, E (Module.AEval'.of _ v) =
      v.sum fun n c => c • (cls (-n) : Quot (ZMod 2)) := by
  let g : (ℕ →₀ ZMod 2) →ₗ[ZMod 2] Quot (ZMod 2) :=
    Finsupp.linearCombination (ZMod 2) fun n : ℕ => cls (-n)
  have hg : ∀ v, g (lowering below v) = (X : (ZMod 2)[X]) • g v := fun v => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add u w hu hw => rw [map_add, map_add, hu, hw, map_add, smul_add]
    | single n c =>
      rw [← Finsupp.smul_single_one, map_smul, map_smul, map_smul, smul_comm]
      congr 1
      rw [lowering_single]
      cases n with
      | zero => simp [below, g, X_smul_cls, cls_eq_zero]
      | succ n => simp [below, g, X_smul_cls]
  let G : Module.AEval' (lowering below) →ₗ[(ZMod 2)[X]] Quot (ZMod 2) :=
    LinearMap.ofAEval _ g hg
  have hG : ∀ v, G (Module.AEval'.of _ v) = g v := fun v => rfl
  let lift : (ℕ →₀ ZMod 2) →+ (ZMod 2)[T;T⁻¹] :=
    Finsupp.liftAddHom fun n => AddMonoidAlgebra.singleAddHom (-(n : ℤ))
  have hmk : ∀ v, g v = Submodule.Quotient.mk (lift v) := fun v => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add u w hu hw => rw [map_add, hu, hw, map_add, Submodule.Quotient.mk_add]
    | single n c =>
      rw [Finsupp.liftAddHom_apply_single]
      refine (Finsupp.linearCombination_single _ _ _).trans ?_
      rw [cls, ← Submodule.Quotient.mk_smul]
      congr 1
      show c • AddMonoidAlgebra.single _ 1 = AddMonoidAlgebra.single _ c
      rw [AddMonoidAlgebra.smul_single', mul_one]
  have hcoeff : ∀ v (n : ℕ), (lift v).coeff (-n) = v n := fun v n => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add u w hu hw => rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hu, hw,
        Finsupp.add_apply]
    | single m c =>
      rw [Finsupp.liftAddHom_apply_single]
      show (AddMonoidAlgebra.single (-(m : ℤ)) c).coeff (-n) = _
      rw [AddMonoidAlgebra.coeff_single]
      simp [Finsupp.single_apply]
  refine ⟨LinearEquiv.ofBijective G ⟨fun a b hab => ?_, fun a => ?_⟩, fun v => hG v⟩
  · obtain ⟨v, rfl⟩ := (Module.AEval'.of _).surjective a
    obtain ⟨w, rfl⟩ := (Module.AEval'.of _).surjective b
    rw [hG, hG, hmk, hmk, Submodule.Quotient.eq, ← map_sub, mem_span_T_one] at hab
    rw [sub_eq_zero.1 (Finsupp.ext fun n => (hcoeff (v - w) n).symm.trans (hab n))]
  · obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    have hi : Function.Injective fun n : ℕ => -(n : ℤ) := fun _ _ h => by simpa using h
    refine ⟨Module.AEval'.of _ (f.coeff.comapDomain _ hi.injOn), (hG _).trans ((hmk _).trans ?_)⟩
    rw [Submodule.Quotient.eq, mem_span_T_one]
    intro n
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hcoeff]
    exact sub_self _

/-- The cycles `t k` of degree `2 k` are carried one to the next by `U`, those with `k < m` are the
boundaries among them, and in high degrees they represent the homology. -/
structure IsTowerFamily {B : Type*} (T : Tower B) (t : ℤ → B →₀ ZMod 2) (m : ℤ) : Prop where
  /-- The cycle `t k` has degree `2 k`. -/
  mem_deg : ∀ k, t k ∈ T.deg (2 * k)
  /-- They are cycles. -/
  d_eq : ∀ k, T.d (t k) = 0
  /-- They are carried one to the next by `U`. -/
  U_eq : ∀ k, T.U (t (k + 1)) = t k
  /-- The boundaries among them. -/
  mem_range_iff : ∀ k, t k ∈ LinearMap.range T.d ↔ k < m
  /-- In high degrees they represent the homology. -/
  span_high : ∃ K, ∀ e, K ≤ e → ∀ z ∈ T.deg e, T.d z = 0 →
    z ∈ LinearMap.range T.d ∨ ∃ k, e = 2 * k ∧ z - t k ∈ LinearMap.range T.d

/-- A complex with such a family has the tower `T⁺` as the part of its homology divisible by all
powers of `U`, with the classes of the cycles `t m, t (m + 1), …` as basis. -/
theorem IsTowerFamily.exists_equiv {B : Type*} {T : Tower B} {t : ℤ → B →₀ ZMod 2} {m : ℤ}
    (ht : IsTowerFamily T t m) (h : Commute T.U T.d) :
    ∃ e : Quot (ZMod 2) ≃ₗ[(ZMod 2)[X]] (⨅ N : ℕ,
      LinearMap.range (LinearMap.lsmul (ZMod 2)[X] (polynomialHomology T.U T.d) (X ^ N)) :
        Submodule (ZMod 2)[X] (polynomialHomology T.U T.d)),
      ∀ n : ℤ, (e (cls n) : polynomialHomology T.U T.d) =
        cycleClass h (t (m - n)) (ht.d_eq _) := by
  classical
  set f : (ℕ →₀ ZMod 2) →ₗ[ZMod 2] (B →₀ ZMod 2) :=
    Finsupp.linearCombination (ZMod 2) fun n : ℕ => t (m + n) with hf
  have hf1 : ∀ n : ℕ, f (Finsupp.single n 1) = t (m + n) := fun n => by simp [f]
  have hUt : ∀ k, T.U (t k) = t (k - 1) := fun k => by
    have := ht.U_eq (k - 1)
    rwa [sub_add_cancel] at this
  have hcyc : ∀ a, T.d (f a) = 0 := fun a => by
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
    | single i c => rw [← Finsupp.smul_single_one i c, map_smul, map_smul, hf1, ht.d_eq, smul_zero]
  have hfU : ∀ a, f (lowering below a) - T.U (f a) ∈ LinearMap.range T.d := fun a => by
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb =>
      have := add_mem ha hb
      simp only [map_add] at this ⊢
      convert this using 1
      abel
    | single i c =>
      rw [← Finsupp.smul_single_one i c]
      simp only [map_smul, ← smul_sub]
      refine Submodule.smul_mem _ _ ?_
      rw [lowering_single, hf1, hUt]
      cases i with
      | zero => simpa [below] using (ht.mem_range_iff (m - 1)).2 (by omega)
      | succ n =>
        rw [show m + ((n + 1 : ℕ) : ℤ) - 1 = m + n by push_cast; ring]
        simp [below, hf1]
  have hpow : ∀ (N : ℕ) k, (T.U ^ N) (t k) = t (k - N) := fun N => by
    induction N with
    | zero => simp
    | succ N ih =>
      intro k
      rw [pow_succ, Module.End.mul_apply, hUt, ih]
      congr 1
      push_cast
      ring
  have hhom : IsHomogeneous (fun n : ℕ => 2 * (m + n)) T.gr 0 f := fun n b hb => by
    rw [hf1] at hb
    rw [add_zero]
    exact ht.mem_deg _ hb
  have hker : ∀ a, f a ∈ LinearMap.range T.d → a = 0 := fun a ⟨w, hw⟩ => by
    ext n
    have e := filter_apply hhom (2 * (m + n)) a
    have ha : a.filter (fun i : ℕ => 2 * (m + (i : ℤ)) = 2 * (m + n)) = Finsupp.single n (a n) :=
      Finsupp.ext fun i => by
        rcases eq_or_ne i n with rfl | hi
        · simp
        · rw [Finsupp.filter_apply_neg _ _ (by omega), Finsupp.single_eq_of_ne hi]
    rw [ha, add_zero] at e
    by_contra hne
    have h1 : a n = 1 := Fin.eq_one_of_ne_zero _ hne
    rw [h1, hf1] at e
    have := (ht.mem_range_iff (m + n)).1 ⟨w.filter (T.gr · = 2 * (m + n) + 1), ?_⟩
    · omega
    · rw [← e, ← hw]
      have := filter_apply T.d_hom (2 * (m + n) + 1) w
      rwa [add_neg_cancel_right, eq_comm] at this
  obtain ⟨E, hE⟩ := exists_lowering_equiv
  obtain ⟨E₀, hE₀⟩ := exists_equiv_of_zero (lowering below)
  obtain ⟨Ψ, hΨ⟩ := FloerAnalysis.PolynomialHomology.exists_map
    (Commute.zero_right (lowering below)) h f (fun a _ => hcyc a) (fun a => by simp)
    fun a _ => hfU a
  let g : Quot (ZMod 2) →ₗ[(ZMod 2)[X]] polynomialHomology T.U T.d :=
    Ψ ∘ₗ (E.symm.trans E₀.symm).toLinearMap
  have hg : ∀ v, g (E (Module.AEval'.of _ v)) = cycleClass h (f v) (hcyc v) := fun v => by
    rw [← hΨ v rfl, ← E₀.symm_apply_apply (cycleClass _ v rfl), hE₀]
    simp [g]
  have hgmk : ∀ n : ℤ, g (cls n) = cycleClass h (t (m - n)) (ht.d_eq _) := fun n => by
    rcases lt_or_ge 0 n with hn | hn
    · rw [cls_eq_zero hn, map_zero, eq_comm, cycleClass_eq_zero]
      exact (ht.mem_range_iff _).2 (by omega)
    · have e : E (Module.AEval'.of _ (Finsupp.single n.natAbs 1)) = cls n := by
        rw [hE, Finsupp.sum_single_index (by simp), one_smul, show -(n.natAbs : ℤ) = n by omega]
      rw [← e, hg]
      refine cycleClass_eq h ?_
      rw [hf1, show m + (n.natAbs : ℤ) = m - n by omega, sub_self]
      exact zero_mem _
  have hinj : Function.Injective g := fun a b hab => by
    obtain ⟨a, rfl⟩ := E.surjective a
    obtain ⟨b, rfl⟩ := E.surjective b
    obtain ⟨a, rfl⟩ := (Module.AEval'.of _).surjective a
    obtain ⟨b, rfl⟩ := (Module.AEval'.of _).surjective b
    have h0 : g (E (Module.AEval'.of _ (a - b))) = 0 := by
      rw [map_sub, map_sub, map_sub, hab, sub_self]
    rw [hg, cycleClass_eq_zero] at h0
    rw [sub_eq_zero.1 (hker _ h0)]
  have hrange : LinearMap.range g = (⨅ N : ℕ,
      LinearMap.range (LinearMap.lsmul (ZMod 2)[X] (polynomialHomology T.U T.d) (X ^ N)) :
        Submodule (ZMod 2)[X] (polynomialHomology T.U T.d)) := by
    refine le_antisymm ?_ fun x hx => ?_
    · rintro _ ⟨a, rfl⟩
      refine (Submodule.mem_iInf _).2 fun N => ?_
      obtain ⟨b, rfl⟩ := exists_pow_smul N a
      exact ⟨g b, (map_smul g _ _).symm⟩
    · obtain ⟨z, hz, rfl⟩ := exists_cycleClass_eq h x
      obtain ⟨K, hK⟩ := ht.span_high
      set S := z.support.image T.gr with hS
      set N := S.sup fun e => (K - e).toNat with hN
      obtain ⟨y, hy⟩ := (Submodule.mem_iInf _).1 hx N
      obtain ⟨w, hw, rfl⟩ := exists_cycleClass_eq h y
      obtain ⟨u, hu⟩ : z - (T.U ^ N) w ∈ LinearMap.range T.d := by
        refine FloerAnalysis.PolynomialHomology.sub_mem_range h (hv := hz)
          (hw := pow_apply_cycle h hw N) ?_
        rw [← pow_smul_cycleClass]
        exact hy.symm
      have key : ∀ e ∈ S, ∃ a, z.filter (T.gr · = e) - f a ∈ LinearMap.range T.d := by
        intro e he
        have hNe : K ≤ e + 2 * N := by
          have : (K - e).toNat ≤ N := Finset.le_sup (f := fun e => (K - e).toNat) he
          omega
        set y := w.filter (T.gr · = e + 2 * N) with hy
        have hyd : T.d y = 0 := by
          rw [hy, ← filter_apply T.d_hom, hw, Finsupp.filter_zero]
        have hyU : (T.U ^ N) y = ((T.U ^ N) w).filter (T.gr · = e) := by
          rw [hy, ← filter_apply (T.pow_U_hom N)]
          simp
        have hzy : z.filter (T.gr · = e) - (T.U ^ N) y ∈ LinearMap.range T.d := by
          refine ⟨u.filter (T.gr · = e + 1), ?_⟩
          rw [← filter_apply T.d_hom, hu, add_neg_cancel_right, Finsupp.filter_sub, hyU]
        have hmem : y ∈ T.deg (e + 2 * N) := fun q hq => by
          rw [Finset.mem_coe, Finsupp.support_filter] at hq
          exact (Finset.mem_filter.1 hq).2
        rcases hK _ hNe y hmem hyd with h0 | ⟨k, hk, h0⟩
        · refine ⟨0, ?_⟩
          rw [map_zero, sub_zero]
          simpa using add_mem hzy (T.pow_U_mem_range N h0)
        · have h1 := add_mem hzy (T.pow_U_mem_range N h0)
          rw [map_sub, hpow, sub_add_sub_cancel] at h1
          rcases lt_or_ge (k - N) m with hlt | hge
          · refine ⟨0, ?_⟩
            rw [map_zero, sub_zero]
            simpa using add_mem h1 ((ht.mem_range_iff _).2 hlt)
          · refine ⟨Finsupp.single (k - N - m).toNat 1, ?_⟩
            rwa [hf1, show m + ((k - N - m).toNat : ℤ) = k - N by omega]
      choose! a ha using key
      refine ⟨E (Module.AEval'.of _ (∑ e ∈ S, a e)), (hg _).trans (cycleClass_eq h ?_)⟩
      rw [← neg_mem_iff, neg_sub, map_sum]
      conv => enter [2, 1]; rw [← sum_filter_degree (gr := T.gr) z]
      rw [← Finset.sum_sub_distrib]
      exact sum_mem ha
  refine ⟨(LinearEquiv.ofInjective g hinj).trans (LinearEquiv.ofEq _ _ hrange), hgmk⟩

end Published3.LaurentTower
