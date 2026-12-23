/-
Adams operations on formal characters and traces of exponentials.
-/
import Canon.Lemmas.Lie.TraceExp.Invariant
import Canon.RootSystem.AdamsOperation
import Mathlib.Algebra.Lie.Weights.Killing
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Adams operations and traces

Let `g` be complex semisimple with Cartan subalgebra `h` and let matrix representations `ρ μ` of
`g` be given, with formal characters `E μ`: `tr exp (ρ μ x) = ∑ ν, E μ ν exp (ν x)` on `h`.  For a
real subspace `K` with complex span `g`, the identity `ψ_m E₀ = ∑ c μ E μ` is equivalent to
`tr exp (m ρ₀ x) = ∑ c μ tr exp (ρ μ x)` on `K`.

* `LieAlgebra.IsKilling.adamsOperation_eq_sum_iff_trace_exp`: this equivalence.
-/

open LieModule Module
open scoped Matrix.Norms.Operator

namespace LieAlgebra.IsKilling

section Eval

variable {P : Type*} [AddCommGroup P] [Module ℂ P]

/-- The characters `ν ↦ exp (ν h)` of the dual space, as homomorphisms. -/
noncomputable def expPairing (h : P) : Multiplicative (Dual ℂ P) →* ℂ where
  toFun ν := Complex.exp (ν.toAdd h)
  map_one' := by simp
  map_mul' ν ν' := by simp [Complex.exp_add]

/-- The value at `h` of an element of the group ring of the dual space. -/
theorem lift_expPairing_apply (h : P) (E : AddMonoidAlgebra ℤ (Dual ℂ P)) :
    AddMonoidAlgebra.lift ℤ ℂ (Dual ℂ P) (expPairing h) E =
      E.coeff.sum fun ν a => (a : ℂ) * Complex.exp (ν h) := by
  rw [AddMonoidAlgebra.lift_apply]
  exact Finsupp.sum_congr fun ν _ => by rw [zsmul_eq_mul]; rfl

/-- An element of the group ring whose values all vanish is zero. -/
theorem eq_zero_of_forall_sum_exp_eq_zero (E : AddMonoidAlgebra ℤ (Dual ℂ P))
    (h : ∀ x : P, (E.coeff.sum fun ν a => (a : ℂ) * Complex.exp (ν x)) = 0) : E = 0 := by
  let f : Dual ℂ P → (Multiplicative P →* ℂ) := fun ν =>
    { toFun := fun x => Complex.exp (ν x.toAdd)
      map_one' := by simp
      map_mul' := fun x y => by simp [Complex.exp_add] }
  have hf : Function.Injective f := by
    intro ν ν' hνν'
    by_contra hne
    obtain ⟨x, hx⟩ : ∃ x, (ν - ν') x ≠ 0 := by
      by_contra hall
      exact hne (sub_eq_zero.1 (LinearMap.ext fun x => not_not.1 fun hx => hall ⟨x, hx⟩))
    have h1 : ∀ y, Complex.exp ((ν - ν') y) = 1 := fun y => by
      have hy : Complex.exp (ν y) = Complex.exp (ν' y) :=
        DFunLike.congr_fun hνν' (Multiplicative.ofAdd y)
      rw [LinearMap.sub_apply, Complex.exp_sub, hy, div_self (Complex.exp_ne_zero _)]
    have h2 := h1 (((ν - ν') x)⁻¹ • x)
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hx] at h2
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h2
    have := congrArg Complex.re hn
    simp at this
  have hli := (linearIndependent_monoidHom (Multiplicative P) ℂ).comp f hf
  refine AddMonoidAlgebra.ext (Finsupp.ext fun ν => ?_)
  by_contra hν
  have h0 := linearIndependent_iff'.1 hli E.coeff.support (fun ν => (E.coeff ν : ℂ)) (by
    funext x
    simpa [f, Finsupp.sum] using h x.toAdd) ν (Finsupp.mem_support_iff.2 hν)
  exact hν (by exact_mod_cast h0)

/-- The value of an Adams operation. -/
theorem lift_expPairing_adamsOperation (m : ℕ) (h : P) (E : AddMonoidAlgebra ℤ (Dual ℂ P)) :
    AddMonoidAlgebra.lift ℤ ℂ (Dual ℂ P) (expPairing h) (AddMonoidAlgebra.adamsOperation m E) =
      AddMonoidAlgebra.lift ℤ ℂ (Dual ℂ P) (expPairing ((m : ℂ) • h)) E := by
  induction E using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add]
  | single ν a =>
    rw [AddMonoidAlgebra.adamsOperation, AddMonoidAlgebra.mapDomainRingHom_apply,
      AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.lift_single, AddMonoidAlgebra.lift_single]
    congr 1
    show Complex.exp ((m • ν) h) = Complex.exp (ν ((m : ℂ) • h))
    rw [LinearMap.smul_apply, map_smul, smul_eq_mul, nsmul_eq_mul]

end Eval

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [IsKilling ℂ L] [FiniteDimensional ℂ L]
  (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra] [IsTriangularizable ℂ H L]

/-- A regular element: with `⁅g, h₀⁆` the Cartan subalgebra spans. -/
theorem exists_regular_forall_exists_lie_add :
    ∃ h₀ : H, ∀ v : L, ∃ y : L, ∃ h ∈ H, ⁅y, (h₀ : L)⁆ + h = v := by
  obtain ⟨h₀, hh₀⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (fun α : {α : Weight ℂ H L // α.IsNonZero} => (Weight.toLinear ℂ H L α.1 : Dual ℂ H))
    fun α => by
      have h := (Weight.coe_toLinear_ne_zero_iff (χ := α.1)).2 α.2
      by_contra hall
      exact h (LinearMap.ext fun x => not_not.1 fun hx => hall ⟨x, hx⟩)
  refine ⟨h₀, fun v => ?_⟩
  have hv : v ∈ (⨆ χ : Weight ℂ H L, genWeightSpace L χ : LieSubmodule ℂ H L) := by
    rw [iSup_genWeightSpace_eq_top']
    exact LieSubmodule.mem_top v
  induction hv using LieSubmodule.iSup_induction' with
  | mem χ x hx =>
    by_cases hχ : χ.IsZero
    · rw [hχ.eq] at hx
      have hx' : x ∈ H := by
        have h := (rootSpace_zero_eq ℂ L H).le hx
        exact h
      exact ⟨0, x, hx', by rw [zero_lie, zero_add]⟩
    · refine ⟨-((χ h₀)⁻¹ • x), 0, H.zero_mem, ?_⟩
      have h0 : χ h₀ ≠ 0 := hh₀ ⟨χ, hχ⟩
      have hlie : ⁅(h₀ : L), x⁆ = χ h₀ • x := lie_eq_smul_of_mem_rootSpace hx h₀
      rw [add_zero, neg_lie, smul_lie, ← lie_skew, smul_neg, neg_neg, hlie, smul_smul,
        inv_mul_cancel₀ h0, one_smul]
  | zero => exact ⟨0, 0, H.zero_mem, by rw [zero_lie, add_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, h, hh, rfl⟩ := hx
    obtain ⟨b, k, hk, rfl⟩ := hy
    exact ⟨a + b, h + k, H.add_mem hh hk, by rw [add_lie]; abel⟩

/-- **A combination of traces of exponentials vanishes on `g` when it does on `h`, or on a real
subspace with complex span `g`.** -/
theorem forall_sum_trace_exp_eq_zero_iff {ι : Type*} (S : Finset ι) (a : ι → ℂ) (k : ι → ℕ)
    (s : ι → ℂ) (ρ : ∀ i, L →ₗ[ℂ] Matrix (Fin (k i)) (Fin (k i)) ℂ)
    (hρ : ∀ i ∈ S, ∀ x y, ρ i ⁅x, y⁆ = ρ i x * ρ i y - ρ i y * ρ i x)
    (K : Submodule ℝ L) (hK : Submodule.span ℂ (K : Set L) = ⊤) :
    (∀ h : H, ∑ i ∈ S, a i * (NormedSpace.exp (s i • ρ i (h : L))).trace = 0) ↔
      ∀ x ∈ K, ∑ i ∈ S, a i * (NormedSpace.exp (s i • ρ i x)).trace = 0 := by
  let e : L ≃ₗ[ℂ] (Fin (finrank ℂ L) → ℂ) := (Module.finBasis ℂ L).equivFun
  let V := Fin (finrank ℂ L) → ℂ
  let Φ : ∀ i, V →L[ℂ] Matrix (Fin (k i)) (Fin (k i)) ℂ := fun i =>
    LinearMap.toContinuousLinearMap (s i • (ρ i ∘ₗ e.symm.toLinearMap))
  let br : V →L[ℂ] V →L[ℂ] V := LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := V) (F' := V)).toLinearMap ∘ₗ
      LinearMap.mk₂ ℂ (fun y z : V => e ⁅e.symm y, e.symm z⁆) (fun a b c => by simp)
        (fun r a b => by simp) (fun a b c => by simp) fun r a b => by simp)
  let f : V → ℂ := fun x => ∑ i ∈ S, a i * (NormedSpace.exp (Φ i x)).trace
  have hf : AnalyticOnNhd ℂ f Set.univ := fun x _ => Finset.analyticAt_fun_sum S fun i _ =>
    analyticAt_const.mul ((LinearMap.toContinuousLinearMap
      (Matrix.traceLinearMap (Fin (k i)) ℂ ℂ)).analyticAt _ |>.comp
        ((NormedSpace.exp_analytic _).comp ((Φ i).analyticAt x)))
  have hbr : ∀ y z, br y z = e ⁅e.symm y, e.symm z⁆ := fun y z => by
    simp [br]
  have hinv : ∀ y x, f (NormedSpace.exp (br y) x) = f x := by
    intro y x
    refine Finset.sum_congr rfl fun i hi => ?_
    congr 1
    refine TraceExp.trace_exp_map_exp (br y) (Φ i) (ρ i (e.symm y)) (fun z => ?_) x
    rw [hbr]
    simp [Φ, hρ i hi, smul_sub]
  have hfe : ∀ x : L, f (e x) = ∑ i ∈ S, a i * (NormedSpace.exp (s i • ρ i x)).trace := fun x => by
    simp [f, Φ]
  obtain ⟨h₀, hh₀⟩ := exists_regular_forall_exists_lie_add H
  have hzero : ∀ (P : Prop), (P → f = 0) → P → ∀ x : L,
      ∑ i ∈ S, a i * (NormedSpace.exp (s i • ρ i x)).trace = 0 := fun P hP p x => by
    rw [← hfe, hP p]
    rfl
  constructor
  · intro hH x _
    refine hzero _ (fun hH => ?_) hH x
    refine TraceExp.eq_zero_of_eq_zero_on_subspace br f hf hinv
      (H.toSubmodule.map e.toLinearMap) (h₀ := e h₀) ⟨_, h₀.2, rfl⟩ (fun v => ?_) ?_
    · obtain ⟨y, h, hh, hv⟩ := hh₀ (e.symm v)
      refine ⟨e y, e h, ⟨h, hh, rfl⟩, ?_⟩
      rw [hbr, e.symm_apply_apply, e.symm_apply_apply, ← map_add, hv, e.apply_symm_apply]
    · rintro _ ⟨h, hh, rfl⟩
      exact (hfe h).trans (hH ⟨h, hh⟩)
  · intro hK0 h
    refine hzero _ (fun hK0 => ?_) hK0 h
    refine TraceExp.eq_zero_of_eq_zero_on_real_span f hf (e '' K) ⟨0, K.zero_mem, map_zero e⟩
      ?_ ?_ ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact ⟨x + y, K.add_mem hx hy, map_add e x y⟩
    · rintro r _ ⟨x, hx, rfl⟩
      refine ⟨r • x, K.smul_mem r hx, ?_⟩
      rw [← map_smul]
      rfl
    · show Submodule.span ℂ ((e.toLinearMap : L →ₗ[ℂ] V) '' K) = ⊤
      rw [Submodule.span_image, hK, Submodule.map_top, LinearEquiv.range]
    · rintro _ ⟨x, hx, rfl⟩
      exact (hfe x).trans (hK0 x hx)

/-- **The formal identity of an Adams operation is the identity of traces.** -/
theorem adamsOperation_eq_sum_iff_trace_exp (m : ℕ) {k₀ : ℕ}
    (ρ₀ : L →ₗ[ℂ] Matrix (Fin k₀) (Fin k₀) ℂ)
    (hρ₀ : ∀ x y, ρ₀ ⁅x, y⁆ = ρ₀ x * ρ₀ y - ρ₀ y * ρ₀ x)
    (E₀ : AddMonoidAlgebra ℤ (Dual ℂ H))
    (hE₀ : ∀ h : H, (NormedSpace.exp (ρ₀ (h : L))).trace =
      E₀.coeff.sum fun ν a => (a : ℂ) * Complex.exp (ν h))
    (c : Dual ℂ H →₀ ℤ) (E : Dual ℂ H → AddMonoidAlgebra ℤ (Dual ℂ H)) (k : Dual ℂ H → ℕ)
    (ρ : ∀ μ, L →ₗ[ℂ] Matrix (Fin (k μ)) (Fin (k μ)) ℂ)
    (hρ : ∀ μ ∈ c.support, ∀ x y, ρ μ ⁅x, y⁆ = ρ μ x * ρ μ y - ρ μ y * ρ μ x)
    (hE : ∀ μ ∈ c.support, ∀ h : H, (NormedSpace.exp (ρ μ (h : L))).trace =
      (E μ).coeff.sum fun ν a => (a : ℂ) * Complex.exp (ν h))
    (K : Submodule ℝ L) (hK : Submodule.span ℂ (K : Set L) = ⊤) :
    AddMonoidAlgebra.adamsOperation m E₀ = (c.sum fun μ a => a • E μ) ↔
      ∀ x ∈ K, (NormedSpace.exp ((m : ℂ) • ρ₀ x)).trace =
        c.sum fun μ a => (a : ℂ) * (NormedSpace.exp (ρ μ x)).trace := by
  classical
  let k' : Option (Dual ℂ H) → ℕ := fun o => o.elim k₀ k
  let ρ' : ∀ o, L →ₗ[ℂ] Matrix (Fin (k' o)) (Fin (k' o)) ℂ := fun o =>
    match o with
    | none => ρ₀
    | some μ => ρ μ
  let a' : Option (Dual ℂ H) → ℂ := fun o => o.elim 1 fun μ => -(c μ : ℂ)
  let s' : Option (Dual ℂ H) → ℂ := fun o => o.elim (m : ℂ) fun _ => 1
  have hsum : ∀ x : L, ∑ o ∈ Finset.insertNone c.support,
      a' o * (NormedSpace.exp (s' o • ρ' o x)).trace =
        (NormedSpace.exp ((m : ℂ) • ρ₀ x)).trace -
          c.sum fun μ a => (a : ℂ) * (NormedSpace.exp (ρ μ x)).trace := by
    intro x
    rw [Finset.sum_insertNone, Finsupp.sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    simp [a', s', ρ', k']
    congr 2
    exact Finset.sum_congr rfl fun μ _ => congrArg
      (fun M => (c μ : ℂ) * (NormedSpace.exp M).trace) (one_smul ℂ (ρ μ x))
  have key := forall_sum_trace_exp_eq_zero_iff H (Finset.insertNone c.support) a' k' s' ρ'
    (fun o ho => by
      cases o with
      | none => exact hρ₀
      | some μ => exact hρ μ (by simpa using ho)) K hK
  simp only [hsum, sub_eq_zero] at key
  rw [← key]
  have hval : ∀ h : H,
      AddMonoidAlgebra.lift ℤ ℂ (Dual ℂ H) (expPairing h) (AddMonoidAlgebra.adamsOperation m E₀) =
        (NormedSpace.exp ((m : ℂ) • ρ₀ (h : L))).trace ∧
      AddMonoidAlgebra.lift ℤ ℂ (Dual ℂ H) (expPairing h) (c.sum fun μ a => a • E μ) =
        c.sum fun μ a => (a : ℂ) * (NormedSpace.exp (ρ μ (h : L))).trace := by
    refine fun h => ⟨?_, ?_⟩
    · rw [lift_expPairing_adamsOperation, lift_expPairing_apply, ← hE₀, ← map_smul]
      rfl
    · rw [map_finsuppSum]
      refine Finsupp.sum_congr fun μ hμ => ?_
      rw [map_zsmul, lift_expPairing_apply, zsmul_eq_mul, hE μ hμ h]
  refine ⟨fun h x => ?_, fun h => sub_eq_zero.1 (eq_zero_of_forall_sum_exp_eq_zero _ fun x => ?_)⟩
  · rw [← (hval x).1, h, (hval x).2]
  · rw [← lift_expPairing_apply, map_sub, (hval x).1, (hval x).2, h x, sub_self]

end LieAlgebra.IsKilling
