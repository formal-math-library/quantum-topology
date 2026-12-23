/-
The matrix coefficients of the representations of `SL₂` are polynomials in the entries.
-/
import Canon.Lemmas.FurtherNotions.SpecialLinearTwo.Translation
import Canon.Lemmas.FurtherNotions.SpecialLinearTwo.Triple
import Canon.Lemmas.ShortProofs.GoodLocus.ClassicalReducible
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The entries generate the functions on `SL₂`

A matrix coefficient of a highest weight vector is determined by its values at the powers of `f`, so
it is a polynomial in the first column of the entries.  The vectors all of whose coefficients are
polynomials in the entries are a stable subspace, and by complete reducibility they are everything.

## Main results

* `FurtherNotions.SpecialLinearTwo.repForm_mem`.
-/

noncomputable section

open TensorProduct WithConv QuantumGroup QuantumGroup.ReductiveDatum
  QuantumGroup.ReductiveDatum.envelopingAlgebra ChainFactorization

attribute [local instance] envelopingAlgebra_isCocomm

namespace FurtherNotions.SpecialLinearTwo

/-- The generator `e` of `𝔰𝔩₂` in its enveloping algebra. -/
abbrev ιe : sl2.envelopingAlgebra ℂ :=
  ι sl2 ℂ (lieAlgebra.e sl2 ℂ 0)

/-- The generator `f` of `𝔰𝔩₂` in its enveloping algebra. -/
abbrev ιf : sl2.envelopingAlgebra ℂ :=
  ι sl2 ℂ (lieAlgebra.f sl2 ℂ 0)

/-- The generator `h` of `𝔰𝔩₂` in its enveloping algebra. -/
abbrev ιh : sl2.envelopingAlgebra ℂ :=
  ι sl2 ℂ (lieAlgebra.h sl2 ℂ (AddMonoidHom.id ℤ))

theorem e_mul_f : ιe * ιf = ιf * ιe + ιh := by
  have h := ι_lie sl2 ℂ (lieAlgebra.e sl2 ℂ 0) (lieAlgebra.f sl2 ℂ 0)
  rw [lieAlgebra.lie_e_f] at h
  rw [← sub_eq_iff_eq_add', ← h]
  rfl

theorem h_mul_f : ιh * ιf = ιf * ιh + (-2 : ℂ) • ιf := by
  have h := ι_lie sl2 ℂ (lieAlgebra.h sl2 ℂ (AddMonoidHom.id ℤ)) (lieAlgebra.f sl2 ℂ 0)
  have h2 : ((AddMonoidHom.id ℤ (sl2.root 0) : ℤ) : ℂ) = 2 := by
    change ((2 : ℤ) : ℂ) = 2
    norm_num
  rw [lieAlgebra.lie_h_f, h2, ← neg_smul] at h
  rw [← sub_eq_iff_eq_add', ← h]
  exact map_smul (ιLinear sl2 ℂ) _ _

theorem h_mul_e : ιh * ιe = ιe * ιh + (2 : ℂ) • ιe := by
  have h := ι_lie sl2 ℂ (lieAlgebra.h sl2 ℂ (AddMonoidHom.id ℤ)) (lieAlgebra.e sl2 ℂ 0)
  have h2 : ((AddMonoidHom.id ℤ (sl2.root 0) : ℤ) : ℂ) = 2 := by
    change ((2 : ℤ) : ℂ) = 2
    norm_num
  rw [lieAlgebra.lie_h_e, h2] at h
  rw [← sub_eq_iff_eq_add', ← h]
  exact map_smul (ιLinear sl2 ℂ) _ _

/-- The values of the monomials in the first column at the powers of `f`. -/
theorem monomial_apply_pow (m i j : ℕ) :
    (stdForm 0 0 ^ m * stdForm 1 0 ^ i).ofConv (ιf ^ j) =
      if j = i then (i.factorial : ℂ) else 0 := by
  induction j generalizing m i with
  | zero =>
    have h0 : atOne ℂ _ (stdForm 0 0) = 1 := by
      refine (stdForm_apply 0 0 1).trans ?_
      rw [map_one]
      simp
    have h1 : atOne ℂ _ (stdForm 1 0) = 0 := by
      refine (stdForm_apply 1 0 1).trans ?_
      rw [map_one]
      simp
    rw [pow_zero]
    refine (map_mul (atOne ℂ _) (stdForm 0 0 ^ m) (stdForm 1 0 ^ i)).trans ?_
    rw [map_pow, map_pow, h0, h1]
    rcases i with _ | i <;> simp
  | succ j ih =>
    have h0 : leftD (lieAlgebra.f sl2 ℂ 0) (stdForm 0 0) = 0 := by
      rw [leftD_stdForm, lieAlgebra.sl2Rep_f]
      simp
    have h1 : leftD (lieAlgebra.f sl2 ℂ 0) (stdForm 1 0) = stdForm 0 0 := by
      rw [leftD_stdForm, lieAlgebra.sl2Rep_f]
      simp
    have h2 : leftD (lieAlgebra.f sl2 ℂ 0) (stdForm 0 0 ^ m * stdForm 1 0 ^ i) =
        (i : ℂ) • (stdForm 0 0 ^ (m + 1) * stdForm 1 0 ^ (i - 1)) := by
      rw [Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_pow, h0, h1]
      simp only [smul_eq_mul, nsmul_eq_mul, pow_succ, Algebra.smul_def, map_natCast]
      ring
    rw [pow_succ', ← leftD_apply, h2]
    rcases i with _ | i
    · simp
    · have h3 := ih (m + 1) i
      rw [Nat.add_sub_cancel, WithConv.ofConv_smul, LinearMap.smul_apply, h3]
      simp [Nat.factorial_succ]

/-- **A linear form of highest weight `n`** is determined by its values at the powers of `f`. -/
theorem eq_zero_of_highest {c : Forms} {n : ℂ} (he : rightD (lieAlgebra.e sl2 ℂ 0) c = 0)
    (hh : rightD (lieAlgebra.h sl2 ℂ (AddMonoidHom.id ℤ)) c = n • c)
    (hf : ∀ j, c.ofConv (ιf ^ j) = 0) : c = 0 := by
  let P (c : Forms) : Prop := (∀ x, c.ofConv (x * ιe) = 0) ∧
    (∀ x, c.ofConv (x * ιh) = n * c.ofConv x) ∧ ∀ j, c.ofConv (ιf ^ j) = 0
  -- the conditions are stable under translation on the left
  have hP {y : sl2.lieAlgebra ℂ} (h : ∀ c, P c → ∀ j, c.ofConv (ι sl2 ℂ y * ιf ^ j) = 0) {c : Forms}
      (hc : P c) : P (leftD y c) :=
    ⟨fun x => by rw [leftD_apply, ← mul_assoc, hc.1],
      fun x => by rw [leftD_apply, leftD_apply, ← mul_assoc, hc.2.1], fun j => h c hc j⟩
  let T : Subalgebra ℂ (sl2.envelopingAlgebra ℂ) :=
    { carrier := {a | ∀ x, (∀ c, P c → c.ofConv x = 0) → ∀ c, P c → c.ofConv (a * x) = 0}
      mul_mem' := fun {a b} ha hb x hx => by
        have h := ha _ (hb x hx)
        simpa only [mul_assoc] using h
      add_mem' := fun {a b} ha hb x hx c hc => by
        rw [add_mul, map_add, ha x hx c hc, hb x hx c hc, add_zero]
      algebraMap_mem' := fun r x hx c hc => by
        rw [← Algebra.smul_def, map_smul, hx c hc, smul_zero] }
  have hT {y : sl2.lieAlgebra ℂ} (h : ∀ c, P c → ∀ j, c.ofConv (ι sl2 ℂ y * ιf ^ j) = 0) :
      ι sl2 ℂ y ∈ T :=
    fun x hx c hc => hx _ (hP h hc)
  have hTe : ιe ∈ T := hT fun c hc j => by
    rcases j with _ | j
    · simpa using hc.1 1
    · rw [mul_pow_succ e_mul_f h_mul_f, map_sub, map_add, map_smul, map_smul, hc.1, hc.2.1, hc.2.2]
      simp
  have hTf : ιf ∈ T := hT fun c hc j => by rw [← pow_succ', hc.2.2]
  have hTh : ιh ∈ T := hT fun c hc j => by
    rw [mul_pow_shift h_mul_f, map_add, map_smul, hc.2.1, hc.2.2]
    simp
  have htop : (⊤ : Subalgebra ℂ (sl2.envelopingAlgebra ℂ)) ≤ T := by
    rw [← adjoin_range_ιLinear]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨y, rfl⟩
    obtain ⟨a, b, d, rfl⟩ := lieAlgebra.sl2_exists_eq ℂ y
    simp only [map_add, map_smul]
    exact T.add_mem (T.add_mem (T.smul_mem hTe _) (T.smul_mem hTf _)) (T.smul_mem hTh _)
  refine WithConv.ext (LinearMap.ext fun x => ?_)
  rw [← mul_one x]
  exact htop trivial 1 (fun c hc => by simpa using hc.2.2 0) c
    ⟨fun x => congrArg (fun c : Forms => c.ofConv x) he,
      fun x => congrArg (fun c : Forms => c.ofConv x) hh, hf⟩

/-- A derivation with two eigenvectors of the same eigenvalue multiplies their monomials by the
degree. -/
theorem derivation_monomial {k R : Type*} [Field k] [CommRing R] [Algebra k R]
    (D : Derivation k R R) {a c : R} {r : k} (ha : D a = r • a) (hc : D c = r • c) (m i : ℕ) :
    D (a ^ m * c ^ i) = ((m + i) * r) • (a ^ m * c ^ i) := by
  have h {b : R} (hb : D b = r • b) (m : ℕ) : D (b ^ m) = (m * r) • b ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Derivation.leibniz, ih, hb, smul_eq_mul, smul_eq_mul, Nat.cast_succ]
      simp only [Algebra.smul_def, map_mul, map_add, map_one, map_natCast]
      ring
  rw [Derivation.leibniz, h ha, h hc, smul_eq_mul, smul_eq_mul]
  simp only [Algebra.smul_def, map_mul, map_add, map_natCast]
  ring

/-- The linear forms that are polynomials in the entries. -/
def entryAlgebra : Subalgebra ℂ Forms :=
  Algebra.adjoin ℂ (Set.range fun p : Fin 2 × Fin 2 => stdForm p.1 p.2)

theorem stdForm_mem (i j : Fin 2) : stdForm i j ∈ entryAlgebra :=
  Algebra.subset_adjoin ⟨(i, j), rfl⟩

/-- The polynomials in the entries are stable under translation on the right. -/
theorem rightD_mem (y : sl2.lieAlgebra ℂ) {c : Forms} (hc : c ∈ entryAlgebra) :
    rightD y c ∈ entryAlgebra := by
  induction hc using Algebra.adjoin_induction with
  | mem c hc =>
    obtain ⟨⟨i, j⟩, rfl⟩ := hc
    rw [rightD_stdForm]
    exact sum_mem fun l _ => entryAlgebra.smul_mem (stdForm_mem i l) _
  | algebraMap r => rw [Derivation.map_algebraMap]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul a b ha' hb' ha hb =>
    rw [Derivation.leibniz]
    exact add_mem (mul_mem ha' hb) (mul_mem hb' ha)

section Representation

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (ρ : sl2.envelopingAlgebra ℂ →ₐ[ℂ] Module.End ℂ V)

/-- The matrix coefficient `x ↦ φ (x v)`. -/
def repForm (v : V) (φ : Module.Dual ℂ V) : Forms :=
  toConv (φ ∘ₗ ρ.toLinearMap.flip v)

omit [FiniteDimensional ℂ V] in
theorem repForm_apply (v : V) (φ : Module.Dual ℂ V) (x : sl2.envelopingAlgebra ℂ) :
    (repForm ρ v φ).ofConv x = φ (ρ x v) :=
  rfl

/-- The matrix coefficients of a highest weight vector are polynomials in the entries. -/
theorem repForm_mem_of_highest {v : V} {n : ℂ} (he : ρ ιe v = 0) (hh : ρ ιh v = n • v)
    (φ : Module.Dual ℂ V) : repForm ρ v φ ∈ entryAlgebra := by
  obtain rfl | hv := eq_or_ne v 0
  · convert entryAlgebra.zero_mem
    exact WithConv.ext (LinearMap.ext fun x => by simp [repForm_apply])
  obtain ⟨N, rfl, hN⟩ := exists_eq_natCast (e := ρ ιe) (f := ρ ιf) (h := ρ ιh)
    (by rw [← map_mul, e_mul_f, map_add, map_mul])
    (by rw [← map_mul, h_mul_f, map_add, map_mul, map_smul]) hv he hh
  let s : Forms := ∑ i ∈ Finset.range (N + 1),
    (φ (ρ (ιf ^ i) v) / i.factorial) • (stdForm 0 0 ^ (N - i) * stdForm 1 0 ^ i)
  suffices h : repForm ρ v φ - s = 0 by
    rw [sub_eq_zero.1 h]
    exact sum_mem fun i _ => entryAlgebra.smul_mem
      (mul_mem (pow_mem (stdForm_mem 0 0) _) (pow_mem (stdForm_mem 1 0) _)) _
  have he' (i : Fin 2) : rightD (lieAlgebra.e sl2 ℂ 0) (stdForm i 0) = (0 : ℂ) • stdForm i 0 := by
    rw [rightD_stdForm, lieAlgebra.sl2Rep_e]
    simp
  have hh' (i : Fin 2) : rightD (lieAlgebra.h sl2 ℂ (AddMonoidHom.id ℤ)) (stdForm i 0) =
      (1 : ℂ) • stdForm i 0 := by
    rw [rightD_stdForm, lieAlgebra.sl2Rep_h]
    simp
  refine eq_zero_of_highest (n := N) ?_ ?_ fun j => ?_
  · have h1 : rightD (lieAlgebra.e sl2 ℂ 0) (repForm ρ v φ) = 0 :=
      WithConv.ext (LinearMap.ext fun x => by
        rw [rightD_apply, repForm_apply, map_mul, Module.End.mul_apply, he, map_zero, map_zero]
        rfl)
    rw [map_sub, h1, map_sum, Finset.sum_eq_zero fun i _ => ?_, sub_zero]
    rw [Derivation.map_smul, derivation_monomial _ (he' 0) (he' 1), mul_zero, zero_smul, smul_zero]
  · have h1 : rightD (lieAlgebra.h sl2 ℂ (AddMonoidHom.id ℤ)) (repForm ρ v φ) =
        (N : ℂ) • repForm ρ v φ :=
      WithConv.ext (LinearMap.ext fun x => by
        rw [rightD_apply, repForm_apply, map_mul, Module.End.mul_apply, hh, map_smul, map_smul]
        rfl)
    rw [map_sub, h1, map_sum, smul_sub, Finset.smul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun i hi => ?_)
    rw [Derivation.map_smul, derivation_monomial _ (hh' 0) (hh' 1), smul_comm, mul_one,
      ← Nat.cast_add, Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
  · rw [WithConv.ofConv_sub, LinearMap.sub_apply, repForm_apply, sub_eq_zero]
    have h1 : s.ofConv (ιf ^ j) = ∑ i ∈ Finset.range (N + 1), (φ (ρ (ιf ^ i) v) / i.factorial) *
        (stdForm 0 0 ^ (N - i) * stdForm 1 0 ^ i).ofConv (ιf ^ j) := by
      rw [WithConv.ofConv_sum, LinearMap.sum_apply]
      rfl
    simp only [h1, monomial_apply_pow, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with hj
    · rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j))]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 hj)
      rw [map_pow, pow_add, Module.End.mul_apply, hN, map_zero, map_zero]

/-- **The matrix coefficients** of a representation of `SL₂` are polynomials in the entries. -/
theorem repForm_mem (htop : ⨆ x, weightSpace sl2 ℂ ρ x = ⊤) (v : V) (φ : Module.Dual ℂ V) :
    repForm ρ v φ ∈ entryAlgebra := by
  -- the vectors with this property are a stable subspace
  let S : Submodule ℂ V :=
    { carrier := {v | ∀ φ, repForm ρ v φ ∈ entryAlgebra}
      add_mem' := fun {v w} hv hw φ => by
        convert add_mem (hv φ) (hw φ)
        exact WithConv.ext (LinearMap.ext fun x => by simp [repForm_apply])
      zero_mem' := fun φ => by
        convert entryAlgebra.zero_mem
        exact WithConv.ext (LinearMap.ext fun x => by simp [repForm_apply])
      smul_mem' := fun r v hv φ => by
        convert entryAlgebra.smul_mem (hv φ) r
        exact WithConv.ext (LinearMap.ext fun x => by simp [repForm_apply]) }
  let T : Subalgebra ℂ (sl2.envelopingAlgebra ℂ) :=
    { carrier := {a | ∀ v ∈ S, ρ a v ∈ S}
      mul_mem' := fun {a b} ha hb v hv => by
        rw [map_mul]
        exact ha _ (hb v hv)
      add_mem' := fun {a b} ha hb v hv => by
        rw [map_add]
        exact S.add_mem (ha v hv) (hb v hv)
      algebraMap_mem' := fun r v hv => by
        rw [AlgHom.commutes]
        exact S.smul_mem r hv }
  have hT : (⊤ : Subalgebra ℂ (sl2.envelopingAlgebra ℂ)) ≤ T := by
    rw [← adjoin_range_ιLinear]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨y, rfl⟩ v hv φ
    convert rightD_mem y (hv φ)
    exact WithConv.ext (LinearMap.ext fun x => by
      rw [rightD_apply, repForm_apply, repForm_apply, map_mul]
      rfl)
  obtain ⟨S', hS', hc⟩ := ShortProofs.GoodLocus.exists_isCompl_stable ρ htop (W := S)
    fun a => hT (x := a) trivial
  -- a complement contains a highest weight vector unless it is zero
  suffices h : S' = ⊥ by
    have h1 : S = ⊤ := eq_top_of_isCompl_bot (h ▸ hc)
    exact (h1 ▸ Submodule.mem_top : v ∈ S) φ
  by_contra hne
  have : Nontrivial S' := Submodule.nontrivial_iff_ne_bot.2 hne
  obtain ⟨r, hr⟩ := Module.End.exists_eigenvalue ((ρ ιh).restrict (hS' ιh))
  obtain ⟨w, hw⟩ := hr.exists_hasEigenvector
  obtain ⟨m, h1, h2, h3⟩ := exists_pow_apply_eq_zero (f := ρ ιe) (h := ρ ιh) two_ne_zero
    (by rw [← map_mul, h_mul_e, map_add, map_mul, map_smul]) (v := (w : V)) (n := r)
    (fun h => hw.2 (Subtype.ext h)) (congrArg Subtype.val hw.apply_eq_smul)
  refine h1 ((Submodule.disjoint_def.1 hc.disjoint) _ (repForm_mem_of_highest ρ h2 h3) ?_)
  rw [← map_pow]
  exact hS' _ _ w.2

end Representation

end FurtherNotions.SpecialLinearTwo

end
