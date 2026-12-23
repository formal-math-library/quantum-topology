/-
The integral form of the quantum group over formal power series is Lusztig's integral form.
-/
import Canon.Lemmas.Links2.Proofs.QuantumGroup.FormalRootVector
import Canon.Lemmas.QuantumGroup.OfUq.FieldChange
import Canon.Lemmas.QuantumGroup.OfUq.Injective
import Canon.Lemmas.QuantumGroup.UhBraid.Operator
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CartanElements
import Canon.QuantumGroup.IntegralForm

/-!
# The integral form over formal power series and Lusztig's integral form

The integral form of the quantum group over formal power series of the proofs,
`Canon.FormalQuantumGroup.integralForm`, is generated as a ring by the divided powers of the
generators, the elements `K γ` and the powers of `v = e^{h/2}`. The official integral form
`QuantumGroup.Uq.lusztigForm` lives in the quantum group over `ℚ(q)`. For a Cartan datum of finite
type the two rings are isomorphic by exactly one isomorphism that keeps the generators.

## Main statements

* `Published2.Links.FormalUh.existsUnique_lusztigForm_ringEquiv`: the integral forms agree.
-/

noncomputable section

open PowerSeries Canon.FormalQuantumGroup
open QuantumGroup (CartanDatum UhB Uq genericParameter laurentSubalgebra dividedPowerB)
open QuantumGroup.RootDatum (rootLattice)
open QuantumGroup.UhB (halfParameter qFrac)
open scoped TensorProduct

namespace Published2.Links.FormalUh

variable {I : Type*} {k : Type*} [Field k] [Algebra ℚ k] {d : I → kˣ} {C : CartanDatum I}

variable (k) in
/-- The homomorphism of fields from `ℚ(q)` to the Laurent series with `q ↦ e^{h/2}`. -/
def fieldHom : RatFunc ℚ →+* FractionRing k⟦X⟧ :=
  UhB.genericHom k (-halfParameter k) (by
    rw [map_neg, neg_ne_zero]
    exact constantCoeff_halfParameter_ne_zero k)

/-- The variable goes to `e^{h/2}`. -/
theorem fieldHom_X :
    fieldHom k RatFunc.X =
      algebraMap k⟦X⟧ (FractionRing k⟦X⟧) (UhB.q k (halfParameter k) : k⟦X⟧) := by
  rw [fieldHom, UhB.genericHom_X, neg_neg]
  rfl

/-- The generic parameter goes to `e^{h/2}`. -/
theorem map_fieldHom_genericParameter :
    Units.map (fieldHom k : RatFunc ℚ →* FractionRing k⟦X⟧) (genericParameter ℚ) =
      qFrac k (halfParameter k) :=
  Units.ext fieldHom_X

variable (k C) in
/-- The comparison of the quantum group over `ℚ(q)` with the `h`-adic quantum group at
`q = e^{h/2}`. -/
def comparison : Uq (RatFunc ℚ) (genericParameter ℚ) (rootLattice C) →+*
    FractionRing k⟦X⟧ ⊗[k⟦X⟧] UhB k C (halfParameter k) :=
  (UhB.ofUq k C (halfParameter k) (constantCoeff_halfParameter_ne_zero k)).toRingHom.comp
    (Uq.fieldChange (fieldHom k) (genericParameter ℚ) (qFrac k (halfParameter k))
      (rootLattice C) map_fieldHom_genericParameter)

/-- The comparison is semilinear. -/
theorem comparison_smul (c : RatFunc ℚ)
    (x : Uq (RatFunc ℚ) (genericParameter ℚ) (rootLattice C)) :
    comparison k C (c • x) = fieldHom k c • comparison k C x :=
  UhB.ofUq_comp_fieldChange_smul _ _ c x

variable (hd : ∀ i, (d i : k) = C.d i)

/-- The quantum group over formal power series in its extension of scalars. -/
def incl : Canon.FormalQuantumGroup C.toOther.a d →+*
    FractionRing k⟦X⟧ ⊗[k⟦X⟧] UhB k C (halfParameter k) :=
  ((Hadic.fracMk k (UhB k C (halfParameter k))).comp (equiv hd).toAlgHom).toRingHom

/-- Scalars in the extension of scalars. -/
theorem incl_smul (r : k⟦X⟧) (x : Canon.FormalQuantumGroup C.toOther.a d) :
    incl hd (r • x) = algebraMap k⟦X⟧ (FractionRing k⟦X⟧) r • incl hd x := by
  change Hadic.fracMk k _ (equiv hd (r • x)) = _ • Hadic.fracMk k _ (equiv hd x)
  rw [map_smul, Hadic.algebraMap_smul_fracMk]

/-- A divided power of the quantum group over `ℚ(q)` in the extension of scalars. -/
theorem comparison_dividedPower (i : I) (n : ℕ)
    {x : Uq (RatFunc ℚ) (genericParameter ℚ) (rootLattice C)}
    {y : Canon.FormalQuantumGroup C.toOther.a d} (h : comparison k C x = incl hd y) :
    comparison k C (dividedPowerB (genericParameter ℚ ^ C.d i) x n) =
      incl hd (invFactorial d i n • y ^ n) := by
  have hu : IsUnit (QuantumGroup.qFactorial (UhB.q k (halfParameter k) ^ C.d i) n) := by
    exact UhB.isUnit_qFactorial_q_pow k (halfParameter k) (C.d i) n
  have hq : Units.map (fieldHom k : RatFunc ℚ →* FractionRing k⟦X⟧)
      (genericParameter ℚ ^ C.d i) = Units.map (algebraMap k⟦X⟧ (FractionRing k⟦X⟧) :
        k⟦X⟧ →* FractionRing k⟦X⟧) (UhB.q k (halfParameter k) ^ C.d i) := by
    rw [map_pow, map_fieldHom_genericParameter, map_pow]
    rfl
  have hc : fieldHom k (Ring.inverse (QuantumGroup.qFactorial (genericParameter ℚ ^ C.d i) n)) =
      algebraMap k⟦X⟧ (FractionRing k⟦X⟧) (invFactorial d i n) := by
    rw [invFactorial_eq hd, ← QuantumGroup.ringInverse_map_of_isUnit _ hu,
      QuantumGroup.map_qFactorial, ← hq, ← QuantumGroup.map_qFactorial, Ring.inverse_eq_inv',
      map_inv₀, Ring.inverse_eq_inv']
  rw [dividedPowerB, comparison_smul, hc, map_pow, h, incl_smul, map_pow]

/-- The generators `E i` in the extension of scalars. -/
theorem comparison_E (i : I) :
    comparison k C (Uq.E (RatFunc ℚ) (genericParameter ℚ) (rootLattice C) i) =
      incl hd (E C.toOther.a d i) := by
  change _ = Hadic.fracMk k _ (equiv hd (E C.toOther.a d i))
  rw [equiv_E]
  exact UhB.ofUq_comp_fieldChange_E _ _ i

/-- The generators `F i` in the extension of scalars. -/
theorem comparison_F (i : I) :
    comparison k C (Uq.F (RatFunc ℚ) (genericParameter ℚ) (rootLattice C) i) =
      incl hd (F C.toOther.a d i) := by
  change _ = Hadic.fracMk k _ (equiv hd (F C.toOther.a d i))
  rw [equiv_F]
  exact UhB.ofUq_comp_fieldChange_F _ _ i

/-- The elements `K γ` in the extension of scalars. -/
theorem comparison_K [Fintype I] [DecidableEq I] (γ : I →₀ ℤ) :
    comparison k C (Uq.K (RatFunc ℚ) (genericParameter ℚ) (rootLattice C) γ) =
      incl hd (K C.toOther.a d γ) := by
  have hadd : ∀ γ δ : I →₀ ℤ,
      comparison k C (Uq.K _ _ (rootLattice C) γ) =
        incl hd (K C.toOther.a d γ) →
      comparison k C (Uq.K _ _ (rootLattice C) δ) =
        incl hd (K C.toOther.a d δ) →
      comparison k C (Uq.K _ _ (rootLattice C) (γ + δ)) =
        incl hd (K C.toOther.a d (γ + δ)) := fun γ δ h1 h2 => by
    rw [← Uq.K_mul_K, ← K_mul_K, map_mul, map_mul, h1, h2]
  have h0 : comparison k C (Uq.K _ _ (rootLattice C) 0) =
      incl hd (K C.toOther.a d (0 : I →₀ ℤ)) := by
    rw [Uq.K_zero, K_zero_eq_one, map_one, map_one]
  induction γ using Finsupp.induction_linear with
  | zero => exact h0
  | add γ δ h1 h2 => exact hadd γ δ h1 h2
  | single i z =>
    have h1 : comparison k C (Uq.K _ _ (rootLattice C)
        (Finsupp.single i 1)) = incl hd (K C.toOther.a d (Finsupp.single i (1 : ℤ))) := by
      change _ = Hadic.fracMk k _ (equiv hd _)
      rw [K_single_one, equiv_K]
      exact UhB.ofUq_comp_fieldChange_K_single _ _ i
    have h2 : comparison k C (Uq.K _ _ (rootLattice C)
        (Finsupp.single i (-1))) = incl hd (K C.toOther.a d (Finsupp.single i (-1 : ℤ))) := by
      change _ = Hadic.fracMk k _ (equiv hd _)
      rw [K_single_neg_one, equiv_K_inv]
      exact UhB.ofUq_comp_fieldChange_K_single_neg _ _ i
    induction z using Int.induction_on with
    | zero => rw [Finsupp.single_zero]; exact h0
    | succ n ih => rw [Finsupp.single_add]; exact hadd _ _ ih h1
    | pred n ih =>
      rw [sub_eq_add_neg, Finsupp.single_add]
      exact hadd _ _ ih h2

/-- The power `v` of the proofs is the official one. -/
theorem vParam_eq_q : vParam k = UhB.q k (halfParameter k) := by
  refine Units.ext ?_
  change rescale _ (exp k) = (exp k).subst (X * halfParameter k)
  rw [halfParameter, exp_subst_X_mul_C]

/-- The powers of the variable go to the powers of `v`. -/
theorem fieldHom_zpow (z : ℤ) :
    fieldHom k ((genericParameter ℚ ^ z : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
      algebraMap k⟦X⟧ (FractionRing k⟦X⟧) ((vParam k ^ z : k⟦X⟧ˣ) : k⟦X⟧) := by
  have h : Units.map (fieldHom k : RatFunc ℚ →* FractionRing k⟦X⟧) (genericParameter ℚ ^ z) =
      Units.map (algebraMap k⟦X⟧ (FractionRing k⟦X⟧) : k⟦X⟧ →* FractionRing k⟦X⟧)
        (vParam k ^ z) := by
    rw [map_zpow, map_zpow, map_fieldHom_genericParameter, vParam_eq_q]
    rfl
  exact congrArg Units.val h

/-- The powers of `v` in the extension of scalars. -/
theorem fieldHom_zpow_smul_one (z : ℤ) :
    fieldHom k ((genericParameter ℚ ^ z : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        (1 : FractionRing k⟦X⟧ ⊗[k⟦X⟧] UhB k C (halfParameter k)) =
      incl hd (((vParam k ^ z : k⟦X⟧ˣ) : k⟦X⟧) • 1) := by
  rw [incl_smul, map_one, fieldHom_zpow]

section Forms

variable [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
/-- The scalars of Lusztig's integral form lie in the integral form over formal power series. -/
theorem exists_mem_integralForm_of_laurent {c : RatFunc ℚ} (hc : c ∈ laurentSubalgebra ℤ ℚ) :
    ∃ y ∈ integralForm C.toOther.a d,
      fieldHom k c • (1 : FractionRing k⟦X⟧ ⊗[k⟦X⟧] UhB k C (halfParameter k)) = incl hd y := by
  induction hc using Algebra.adjoin_induction with
  | mem c hc =>
    rcases hc with rfl | rfl
    · refine ⟨_, vParam_zpow_smul_mem_integralForm 1 (one_mem _), ?_⟩
      rw [← fieldHom_zpow_smul_one, zpow_one]
    · refine ⟨_, vParam_zpow_smul_mem_integralForm (-1) (one_mem _), ?_⟩
      rw [← fieldHom_zpow_smul_one, zpow_neg_one]
  | algebraMap n =>
    exact ⟨(n : Canon.FormalQuantumGroup C.toOther.a d), intCast_mem _ n, by
      rw [map_intCast, eq_intCast, map_intCast, ← Algebra.algebraMap_eq_smul_one, map_intCast]⟩
  | add x y _ _ hx hy =>
    obtain ⟨x', hx', h1⟩ := hx
    obtain ⟨y', hy', h2⟩ := hy
    exact ⟨_, add_mem hx' hy', by rw [map_add, map_add, add_smul, h1, h2]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨x', hx', h1⟩ := hx
    obtain ⟨y', hy', h2⟩ := hy
    exact ⟨_, mul_mem hx' hy', by
      rw [map_mul, map_mul, ← h1, ← h2, smul_mul_smul_comm, one_mul]⟩

/-- Lusztig's integral form lies in the integral form over formal power series. -/
theorem exists_mem_integralForm
    {x : Uq (RatFunc ℚ) (genericParameter ℚ) (rootLattice C)}
    (hx : x ∈ Uq.lusztigForm ℤ ℚ (rootLattice C)) :
    ∃ y ∈ integralForm C.toOther.a d, comparison k C x = incl hd y := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain (⟨i, n, rfl⟩ | ⟨i, n, rfl⟩) | ⟨γ, rfl⟩ := hx
    · exact ⟨_, dividedE_mem_integralForm i n, comparison_dividedPower hd i n (comparison_E hd i)⟩
    · exact ⟨_, dividedF_mem_integralForm i n, comparison_dividedPower hd i n (comparison_F hd i)⟩
    · exact ⟨_, K_mem_integralForm γ, comparison_K hd γ⟩
  | algebraMap a =>
    obtain ⟨y, hy, h⟩ := exists_mem_integralForm_of_laurent hd a.2
    refine ⟨y, hy, ?_⟩
    rw [← h, Algebra.algebraMap_eq_smul_one, ← map_one (comparison k C), ← comparison_smul]
    rfl
  | add x y _ _ hx hy =>
    obtain ⟨x', hx', h1⟩ := hx
    obtain ⟨y', hy', h2⟩ := hy
    exact ⟨_, add_mem hx' hy', by rw [map_add, map_add, h1, h2]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨x', hx', h1⟩ := hx
    obtain ⟨y', hy', h2⟩ := hy
    exact ⟨_, mul_mem hx' hy', by rw [map_mul, map_mul, h1, h2]⟩

/-- The integral form over formal power series lies in Lusztig's integral form. -/
theorem exists_mem_lusztigForm {y : Canon.FormalQuantumGroup C.toOther.a d}
    (hy : y ∈ integralForm C.toOther.a d) :
    ∃ x ∈ Uq.lusztigForm ℤ ℚ (rootLattice C),
      comparison k C x = incl hd y := by
  induction hy using Subring.closure_induction with
  | mem y hy =>
    obtain ((⟨⟨i, n⟩, rfl⟩ | ⟨⟨i, n⟩, rfl⟩) | ⟨γ, rfl⟩) | ⟨z, rfl⟩ := hy
    · exact ⟨_, Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, n, rfl⟩)),
        comparison_dividedPower hd i n (comparison_E hd i)⟩
    · exact ⟨_, Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, n, rfl⟩)),
        comparison_dividedPower hd i n (comparison_F hd i)⟩
    · exact ⟨_, Algebra.subset_adjoin (Or.inr ⟨γ, rfl⟩), comparison_K hd γ⟩
    · have hz : ((genericParameter ℚ ^ z : (RatFunc ℚ)ˣ) : RatFunc ℚ) ∈ laurentSubalgebra ℤ ℚ := by
        obtain ⟨n, rfl | rfl⟩ := z.eq_nat_or_neg
        · rw [zpow_natCast, Units.val_pow_eq_pow_val]
          refine (laurentSubalgebra ℤ ℚ).pow_mem ?_ n
          exact Algebra.subset_adjoin (Or.inl rfl)
        · rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
          refine (laurentSubalgebra ℤ ℚ).pow_mem ?_ n
          exact Algebra.subset_adjoin (Or.inr rfl)
      refine ⟨_, (Uq.lusztigForm ℤ ℚ (rootLattice C)).smul_mem
        (one_mem _) ⟨_, hz⟩, ?_⟩
      change comparison k C (((genericParameter ℚ ^ z : (RatFunc ℚ)ˣ) : RatFunc ℚ) • 1) = _
      rw [comparison_smul, map_one, fieldHom_zpow_smul_one]
  | zero => exact ⟨0, zero_mem _, by rw [map_zero, map_zero]⟩
  | one => exact ⟨1, one_mem _, by rw [map_one, map_one]⟩
  | add x y _ _ hx hy =>
    obtain ⟨x', hx', h1⟩ := hx
    obtain ⟨y', hy', h2⟩ := hy
    exact ⟨_, add_mem hx' hy', by rw [map_add, map_add, h1, h2]⟩
  | neg x _ hx =>
    obtain ⟨x', hx', h1⟩ := hx
    exact ⟨_, neg_mem hx', by rw [map_neg, map_neg, h1]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨x', hx', h1⟩ := hx
    obtain ⟨y', hy', h2⟩ := hy
    exact ⟨_, mul_mem hx' hy', by rw [map_mul, map_mul, h1, h2]⟩

omit [Fintype I] [DecidableEq I] in
/-- A map out of Lusztig's integral form is known on the divided powers, the `K γ` and `q`. -/
theorem lusztigForm_hom_ext {B : Type*} [Ring B]
    {f g : Uq.lusztigForm ℤ ℚ (rootLattice C) →+* B}
    (h : ∀ x : Uq.lusztigForm ℤ ℚ (rootLattice C),
      ((∃ i n, x.1 = dividedPowerB (genericParameter ℚ ^ C.d i) (Uq.E _ _ _ i) n) ∨
        (∃ i n, x.1 = dividedPowerB (genericParameter ℚ ^ C.d i) (Uq.F _ _ _ i) n) ∨
        (∃ γ : I →₀ ℤ, x.1 = Uq.K _ _ _ γ) ∨ x.1 = (RatFunc.X : RatFunc ℚ) • 1) → f x = g x) :
    f = g := by
  have hX : (RatFunc.X : RatFunc ℚ) ∈ laurentSubalgebra ℤ ℚ :=
    Algebra.subset_adjoin (Or.inl rfl)
  let r := algebraMap (laurentSubalgebra ℤ ℚ)
    (Uq.lusztigForm ℤ ℚ (rootLattice C))
  have h1 : f (r ⟨_, hX⟩) = g (r ⟨_, hX⟩) :=
    h _ (Or.inr (Or.inr (Or.inr (Algebra.algebraMap_eq_smul_one _))))
  have hscal : ∀ c (hc : c ∈ laurentSubalgebra ℤ ℚ), f (r ⟨c, hc⟩) = g (r ⟨c, hc⟩) := by
    intro c hc
    induction hc using Algebra.adjoin_induction with
    | mem c hc =>
      rcases hc with rfl | rfl
      · exact h1
      · have e1 : ∀ φ : Uq.lusztigForm ℤ ℚ (rootLattice C) →+* B,
            φ (r ⟨_, hX⟩) * φ (r ⟨_, Algebra.subset_adjoin (Or.inr rfl)⟩) = 1 := fun φ => by
          rw [← map_mul, ← map_mul, ← map_one φ, ← map_one r]
          exact congrArg (fun u => φ (r u)) (Subtype.ext (genericParameter ℚ).mul_inv)
        have e2 : f (r ⟨_, Algebra.subset_adjoin (Or.inr rfl)⟩) * f (r ⟨_, hX⟩) = 1 := by
          rw [← map_mul, ← map_mul, ← map_one f, ← map_one r]
          exact congrArg (fun u => f (r u)) (Subtype.ext (genericParameter ℚ).inv_mul)
        exact left_inv_eq_right_inv e2 (h1 ▸ e1 g)
    | algebraMap n =>
      exact RingHom.congr_fun (RingHom.ext_int
        ((f.comp r).comp (algebraMap ℤ (laurentSubalgebra ℤ ℚ)))
        ((g.comp r).comp (algebraMap ℤ (laurentSubalgebra ℤ ℚ)))) n
    | add x y hx' hy' hx hy =>
      exact (map_add (f.comp r) ⟨x, hx'⟩ ⟨y, hy'⟩).trans
        ((congrArg₂ _ hx hy).trans (map_add (g.comp r) ⟨x, hx'⟩ ⟨y, hy'⟩).symm)
    | mul x y hx' hy' hx hy =>
      exact (map_mul (f.comp r) ⟨x, hx'⟩ ⟨y, hy'⟩).trans
        ((congrArg₂ _ hx hy).trans (map_mul (g.comp r) ⟨x, hx'⟩ ⟨y, hy'⟩).symm)
  refine RingHom.ext fun x => ?_
  obtain ⟨x, hx⟩ := x
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    refine h _ ?_
    obtain (⟨i, n, e⟩ | ⟨i, n, e⟩) | ⟨γ, e⟩ := hx
    exacts [Or.inl ⟨i, n, e⟩, Or.inr (Or.inl ⟨i, n, e⟩), Or.inr (Or.inr (Or.inl ⟨γ, e.symm⟩))]
  | algebraMap a => exact hscal a.1 a.2
  | add x y hx' hy' hx hy =>
    exact (map_add f ⟨x, hx'⟩ ⟨y, hy'⟩).trans
      ((congrArg₂ _ hx hy).trans (map_add g ⟨x, hx'⟩ ⟨y, hy'⟩).symm)
  | mul x y hx' hy' hx hy =>
    exact (map_mul f ⟨x, hx'⟩ ⟨y, hy'⟩).trans
      ((congrArg₂ _ hx hy).trans (map_mul g ⟨x, hx'⟩ ⟨y, hy'⟩).symm)

variable (hC : C.IsFiniteType)

include hC

/-- The comparison is injective. -/
theorem comparison_injective : Function.Injective (comparison k C) :=
  UhB.ofUq_comp_fieldChange_injective _ hC _

/-- The quantum group embeds in its extension of scalars. -/
theorem incl_injective : Function.Injective (incl hd) :=
  (UhB.fracMk_injective hC (constantCoeff_halfParameter_ne_zero k)).comp (equiv hd).injective

/-- Lusztig's integral form is the integral form over formal power series. -/
def lusztigFormEquiv : Uq.lusztigForm ℤ ℚ (rootLattice C) ≃+*
    integralForm C.toOther.a d :=
  let f := (comparison k C).comp
    (Uq.lusztigForm ℤ ℚ (rootLattice C)).toSubring.subtype
  let g := (incl hd).comp (integralForm C.toOther.a d).subtype
  have hf : Function.Injective f := (comparison_injective hC).comp Subtype.val_injective
  have hg : Function.Injective g := (incl_injective hd hC).comp Subtype.val_injective
  have h : f.range = g.range := le_antisymm
    (by
      rintro _ ⟨x, rfl⟩
      obtain ⟨y, hy, e⟩ := exists_mem_integralForm hd x.2
      exact ⟨⟨y, hy⟩, e.symm⟩)
    (by
      rintro _ ⟨y, rfl⟩
      obtain ⟨x, hx, e⟩ := exists_mem_lusztigForm hd y.2
      exact ⟨⟨x, hx⟩, e⟩)
  (RingEquiv.ofBijective f.rangeRestrict ⟨fun _ _ e => hf (congrArg Subtype.val e),
    f.rangeRestrict_surjective⟩).trans ((RingEquiv.subringCongr h).trans
    (RingEquiv.ofBijective g.rangeRestrict ⟨fun _ _ e => hg (congrArg Subtype.val e),
      g.rangeRestrict_surjective⟩).symm)

/-- The isomorphism of the integral forms respects the embeddings in the extension of scalars. -/
theorem incl_lusztigFormEquiv
    (x : Uq.lusztigForm ℤ ℚ (rootLattice C)) :
    incl hd (lusztigFormEquiv hd hC x) = comparison k C x := by
  have h := (RingEquiv.ofBijective
    ((incl hd).comp (integralForm C.toOther.a d).subtype).rangeRestrict
    ⟨fun _ _ e => ((incl_injective hd hC).comp Subtype.val_injective) (congrArg Subtype.val e),
      RingHom.rangeRestrict_surjective _⟩).apply_symm_apply
  exact congrArg Subtype.val (h _)

include hd in
/-- **The integral forms agree.** For a Cartan datum of finite type and a field `k` of
characteristic zero there is exactly one isomorphism of rings from Lusztig's integral form of the
quantum group over `ℚ(q)` to the integral form over formal power series of the proofs that sends
the divided powers of the generators to the divided powers of the generators, each `K γ` to `K γ`
and `q` to `v = e^{h/2}`. -/
theorem existsUnique_lusztigForm_ringEquiv :
    ∃! e : Uq.lusztigForm ℤ ℚ (rootLattice C) ≃+*
        integralForm C.toOther.a d,
      ∀ x : Uq.lusztigForm ℤ ℚ (rootLattice C),
        (∀ i n, x.1 = dividedPowerB (genericParameter ℚ ^ C.d i) (Uq.E _ _ _ i) n →
          (e x : Canon.FormalQuantumGroup C.toOther.a d) = dividedE C.toOther.a d i n) ∧
        (∀ i n, x.1 = dividedPowerB (genericParameter ℚ ^ C.d i) (Uq.F _ _ _ i) n →
          (e x : Canon.FormalQuantumGroup C.toOther.a d) = dividedF C.toOther.a d i n) ∧
        (∀ γ : I →₀ ℤ, x.1 = Uq.K _ _ _ γ →
          (e x : Canon.FormalQuantumGroup C.toOther.a d) = K C.toOther.a d γ) ∧
        (x.1 = (RatFunc.X : RatFunc ℚ) • 1 →
          (e x : Canon.FormalQuantumGroup C.toOther.a d) = (vParam k : k⟦X⟧) • 1) := by
  have key : ∀ (x : Uq.lusztigForm ℤ ℚ (rootLattice C))
      (y : Canon.FormalQuantumGroup C.toOther.a d), comparison k C x = incl hd y →
        (lusztigFormEquiv hd hC x : Canon.FormalQuantumGroup C.toOther.a d) = y := fun x y h =>
    incl_injective hd hC ((incl_lusztigFormEquiv hd hC x).trans h)
  have hE : ∀ (x : Uq.lusztigForm ℤ ℚ (rootLattice C)) i n,
      x.1 = dividedPowerB (genericParameter ℚ ^ C.d i) (Uq.E _ _ _ i) n →
        (lusztigFormEquiv hd hC x : Canon.FormalQuantumGroup C.toOther.a d) =
          dividedE C.toOther.a d i n := fun x i n h => key x _ (by
    rw [h]
    exact comparison_dividedPower hd i n (comparison_E hd i))
  have hF : ∀ (x : Uq.lusztigForm ℤ ℚ (rootLattice C)) i n,
      x.1 = dividedPowerB (genericParameter ℚ ^ C.d i) (Uq.F _ _ _ i) n →
        (lusztigFormEquiv hd hC x : Canon.FormalQuantumGroup C.toOther.a d) =
          dividedF C.toOther.a d i n := fun x i n h => key x _ (by
    rw [h]
    exact comparison_dividedPower hd i n (comparison_F hd i))
  have hK : ∀ (x : Uq.lusztigForm ℤ ℚ (rootLattice C)) (γ : I →₀ ℤ),
      x.1 = Uq.K _ _ _ γ →
        (lusztigFormEquiv hd hC x : Canon.FormalQuantumGroup C.toOther.a d) =
          K C.toOther.a d γ := fun x γ h => key x _ (by
    rw [h]
    exact comparison_K hd γ)
  have hq : ∀ x : Uq.lusztigForm ℤ ℚ (rootLattice C),
      x.1 = (RatFunc.X : RatFunc ℚ) • 1 →
        (lusztigFormEquiv hd hC x : Canon.FormalQuantumGroup C.toOther.a d) =
          (vParam k : k⟦X⟧) • 1 := fun x h => key x _ (by
    rw [h, comparison_smul, map_one]
    simpa using fieldHom_zpow_smul_one (C := C) hd 1)
  refine ⟨lusztigFormEquiv hd hC, fun x => ⟨hE x, hF x, hK x, hq x⟩, fun e he => ?_⟩
  refine RingEquiv.toRingHom_injective (lusztigForm_hom_ext fun x hx => Subtype.ext ?_)
  obtain ⟨h1, h2, h3, h4⟩ := he x
  rcases hx with ⟨i, n, h⟩ | ⟨i, n, h⟩ | ⟨γ, h⟩ | h
  exacts [(h1 i n h).trans (hE x i n h).symm, (h2 i n h).trans (hF x i n h).symm,
    (h3 γ h).trans (hK x γ h).symm, (h4 h).trans (hq x h).symm]

end Forms

end Published2.Links.FormalUh
