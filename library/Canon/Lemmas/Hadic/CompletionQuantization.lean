/-
The completion of a torsion-free algebra over `k⟦h⟧` as a deformation quantization.
-/
import Canon.Lemmas.Hadic.Completion
import Canon.Lemmas.Poisson.InducedBracket
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Completions as deformation quantizations

Let `S` be an algebra over `k⟦h⟧`, `k` a field, without `h`-torsion, and `π : S → A₀` a surjection
onto a commutative `k`-algebra whose kernel is `h S`.  Then the `h`-adic completion of `S` is
isomorphic to `A₀⟦h⟧` as a module and is a deformation quantization of `A₀`.

## Main results

* `Hadic.eq_zero_of_X_smul_eq_zero_completion`: the completion has no torsion.
* `Hadic.exists_deformationQuantization_completion`: the deformation quantization.
* `Hadic.exists_quantization_completion`: its bracket, from commutators in `S`.
-/

noncomputable section

open PowerSeries

namespace Hadic

/-- The completion has no `h`-torsion when the `h`-torsion of the algebra is divisible by every
power of `h`. -/
theorem eq_zero_of_X_smul_eq_zero_completion_of_mem {k : Type*} [CommRing k] {S : Type*} [Ring S]
    [Algebra k⟦X⟧ S] (htf : ∀ s : S, (X : k⟦X⟧) • s = 0 → ∀ n, s ∈ powIdeal k S n)
    {x : completion k S} (hx : (X : k⟦X⟧) • x = 0) : x = 0 := by
  refine completion_ext k S fun n => ?_
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (x.1 (n + 1))
  have h1 : (X : k⟦X⟧) • x.1 (n + 1) = 0 :=
    congrFun (congrArg Subtype.val hx) (n + 1)
  rw [← hs, ← Ideal.Quotient.mkₐ_eq_mk k⟦X⟧, ← map_smul, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem, mem_powIdeal] at h1
  obtain ⟨y, hy⟩ := h1
  have h2 : (X ^ n : k⟦X⟧) • y - s ∈ powIdeal k S n := htf _ (by
    rw [smul_sub, smul_smul, ← pow_succ', hy, sub_self]) n
  rw [← completion_factor k S x (Nat.le_succ n), ← hs, Ideal.Quotient.factor_mk]
  refine Ideal.Quotient.eq_zero_iff_mem.2 ?_
  have h3 := (powIdeal k S n).sub_mem ((mem_powIdeal k S).2 ⟨y, rfl⟩) h2
  rwa [sub_sub_cancel] at h3

/-- The completion of an algebra without `h`-torsion has no `h`-torsion. -/
theorem eq_zero_of_X_smul_eq_zero_completion {k : Type*} [CommRing k] {S : Type*} [Ring S]
    [Algebra k⟦X⟧ S] (htf : ∀ s : S, (X : k⟦X⟧) • s = 0 → s = 0) {x : completion k S}
    (hx : (X : k⟦X⟧) • x = 0) : x = 0 :=
  eq_zero_of_X_smul_eq_zero_completion_of_mem
    (fun s hs n => by rw [htf s hs]; exact (powIdeal k S n).zero_mem) hx

variable {k : Type*} [Field k] {S : Type*} [Ring S] [Algebra k⟦X⟧ S] {A₀ : Type*} [CommRing A₀]
  [Algebra k A₀]

/-- **The completion is a deformation quantization**, also when the torsion of `S` is only
divisible by every power of `h`. -/
theorem exists_deformationQuantization_completion_of_mem (π : S →+* A₀)
    (hπ : ∀ f : k⟦X⟧, π (algebraMap k⟦X⟧ S f) = algebraMap k A₀ (constantCoeff f))
    (hsurj : Function.Surjective π) (hker : ∀ s, π s = 0 ↔ ∃ t, (X : k⟦X⟧) • t = s)
    (htf : ∀ s : S, (X : k⟦X⟧) • s = 0 → ∀ n, s ∈ powIdeal k S n) :
    ∃ Q : DeformationQuantization k A₀ (completion k S),
      ∀ s, Q.reduction (toCompletion k S s) = π s := by
  have hπ1 : ∀ s ∈ powIdeal k S 1, π s = 0 := fun s hs => by
    rw [mem_powIdeal] at hs
    obtain ⟨t, rfl⟩ := hs
    exact (hker _).2 ⟨t, by rw [pow_one]⟩
  let red : completion k S →+* A₀ :=
    (Ideal.Quotient.lift (powIdeal k S 1) π hπ1).comp
      ((Pi.evalRingHom (fun n => S ⧸ powIdeal k S n) 1).comp (completion k S).val.toRingHom)
  have hred : ∀ s, red (toCompletion k S s) = π s := fun s => rfl
  have halg : ∀ f : k⟦X⟧, red (algebraMap k⟦X⟧ (completion k S) f) =
      algebraMap k A₀ (constantCoeff f) := fun f => hπ f
  have hsmul : ∀ (f : k⟦X⟧) x, red (f • x) = constantCoeff f • red x := fun f x => by
    rw [Algebra.smul_def, map_mul, halg, ← Algebra.smul_def]
  have hzero : ∀ x, red x = 0 ↔ ∃ y, x = (X : k⟦X⟧) • y := by
    intro x
    refine ⟨fun h => ?_, fun ⟨y, hy⟩ => by rw [hy, hsmul, constantCoeff_X, zero_smul]⟩
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (x.1 1)
    have hπs : π s = 0 := by
      rw [← h]
      show π s = Ideal.Quotient.lift (powIdeal k S 1) π hπ1 (x.1 1)
      rw [← hs, Ideal.Quotient.lift_mk]
    obtain ⟨t, ht⟩ := (hker s).1 hπs
    have hx1 : x.1 1 = 0 := by
      rw [← hs, Ideal.Quotient.eq_zero_iff_mem]
      exact (mem_powIdeal k S).2 ⟨t, by rw [pow_one, ht]⟩
    simpa using exists_eq_smul_of_apply_eq_zero k S hx1
  -- a linear section of the reduction
  let : Module k S := Module.compHom S (C : k →+* k⟦X⟧)
  have hC : ∀ (c : k) (s : S), c • s = (C c : k⟦X⟧) • s := fun _ _ => rfl
  let πl : S →ₗ[k] A₀ :=
    { toFun := π
      map_add' := map_add π
      map_smul' := fun c s => by
        rw [hC, Algebra.smul_def, map_mul, hπ, constantCoeff_C, RingHom.id_apply,
          ← Algebra.smul_def] }
  obtain ⟨σ₀, hσ₀⟩ := πl.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hsurj)
  let σ : A₀ → completion k S := fun a => toCompletion k S (σ₀ a)
  have hσ : ∀ a, red (σ a) = a := fun a => (hred _).trans (LinearMap.congr_fun hσ₀ a)
  have hσadd : ∀ a b, σ (a + b) = σ a + σ b := fun a b => by simp only [σ, map_add]
  have hσsmul : ∀ (c : k) a, σ (c • a) = (C c : k⟦X⟧) • σ a := fun c a => by
    simp only [σ, map_smul, hC]
  have hσzero : σ 0 = 0 := by simp only [σ, map_zero]
  let Φ : A₀⟦X⟧ → completion k S := fun f => seriesSum k S fun i => σ (coeff i f)
  have hΦadd : ∀ f g, Φ (f + g) = Φ f + Φ g := fun f g => completion_ext k S fun m => by
    show (∑ i ∈ Finset.range m, (X ^ i : k⟦X⟧) • (σ (coeff i (f + g))).1 m) =
      (∑ i ∈ Finset.range m, (X ^ i : k⟦X⟧) • (σ (coeff i f)).1 m) +
        ∑ i ∈ Finset.range m, (X ^ i : k⟦X⟧) • (σ (coeff i g)).1 m
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_add, hσadd, ← smul_add]
    rfl
  have hX : ∀ g : A₀⟦X⟧, (X : k⟦X⟧) • g = X * g := fun g => by
    rw [Algebra.smul_def, algebraMap_apply'', map_X]
  have hΦX : ∀ f, Φ ((X : k⟦X⟧) • f) = (X : k⟦X⟧) • Φ f := fun f => by
    show seriesSum k S _ = _
    rw [seriesSum_eq_add k S _ 1, Finset.sum_range_one, pow_zero, one_smul, pow_one, hX,
      coeff_zero_X_mul, hσzero, zero_add]
    congr 2
    funext j
    rw [add_comm 1 j, coeff_succ_X_mul]
  have hΦC : ∀ (c : k) f, Φ ((C c : k⟦X⟧) • f) = (C c : k⟦X⟧) • Φ f := fun c f =>
    completion_ext k S fun m => by
      show (∑ i ∈ Finset.range m, (X ^ i : k⟦X⟧) • (σ (coeff i ((C c : k⟦X⟧) • f))).1 m) =
        (C c : k⟦X⟧) • ∑ i ∈ Finset.range m, (X ^ i : k⟦X⟧) • (σ (coeff i f)).1 m
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_comm, Algebra.smul_def (C c : k⟦X⟧) f, algebraMap_apply'', map_C, coeff_C_mul,
        ← Algebra.smul_def, hσsmul]
      rfl
  -- linearity, modulo every power of `h`
  have hlin : ∀ (n : ℕ) (r : k⟦X⟧) f, ∃ y, Φ (r • f) - r • Φ f = (X ^ n : k⟦X⟧) • y := by
    intro n
    induction n with
    | zero => exact fun r f => ⟨_, by rw [pow_zero, one_smul]⟩
    | succ n ih =>
      intro r f
      obtain ⟨r', hr⟩ : ∃ r', r = X * r' + C (constantCoeff r) :=
        ⟨_, eq_X_mul_shift_add_const r⟩
      obtain ⟨y, hy⟩ := ih r' f
      refine ⟨y, ?_⟩
      rw [pow_succ', mul_smul, ← hy, hr, add_smul, add_smul, hΦadd, mul_smul, mul_smul, hΦX,
        hΦC, smul_sub]
      abel
  have hΦsmul : ∀ (r : k⟦X⟧) f, Φ (r • f) = r • Φ f := fun r f => sub_eq_zero.1
    ((isHausdorff_span_iff (X : k⟦X⟧)).1 (isHausdorff_completion k S) _ fun n => hlin n r f)
  let Φl : A₀⟦X⟧ →ₗ[k⟦X⟧] completion k S :=
    { toFun := Φ, map_add' := hΦadd, map_smul' := hΦsmul }
  have hΦred : ∀ f, red (Φ f) = constantCoeff f := fun f => by
    rw [show Φ f = seriesSum k S _ from rfl, seriesSum_eq_add k S _ 1, Finset.sum_range_one,
      pow_zero, one_smul, pow_one, map_add, hσ, hsmul, constantCoeff_X, zero_smul, add_zero,
      coeff_zero_eq_constantCoeff_apply]
  have hinj : Function.Injective Φl := (injective_iff_map_eq_zero Φl).2 fun f hf => by
    refine PowerSeries.ext fun n => ?_
    rw [map_zero]
    induction n generalizing f with
    | zero =>
      rw [coeff_zero_eq_constantCoeff_apply, ← hΦred, show Φ f = 0 from hf, map_zero]
    | succ n ih =>
      have h0 : constantCoeff f = 0 := by rw [← hΦred, show Φ f = 0 from hf, map_zero]
      obtain ⟨g, rfl⟩ := X_dvd_iff.2 h0
      rw [coeff_succ_X_mul]
      refine ih g (eq_zero_of_X_smul_eq_zero_completion_of_mem htf ?_)
      rw [← map_smul, hX, hf]
  have hsurjΦ : Function.Surjective Φl := by
    intro x
    have hstep : ∀ z, ∃ y, z - σ (red z) = (X : k⟦X⟧) • y := fun z =>
      (hzero _).1 (by rw [map_sub, hσ, sub_self])
    choose next hnext using hstep
    let z : ℕ → completion k S := fun n => next^[n] x
    refine ⟨PowerSeries.mk fun i => red (z i), sub_eq_zero.1
      ((isHausdorff_span_iff (X : k⟦X⟧)).1 (isHausdorff_completion k S) _ fun n => ?_)⟩
    have hz : x = ∑ i ∈ Finset.range n, (X ^ i : k⟦X⟧) • σ (red (z i)) +
        (X ^ n : k⟦X⟧) • z n := by
      induction n with
      | zero => simp [z]
      | succ n ih =>
        have hs : z n = σ (red (z n)) + (X : k⟦X⟧) • z (n + 1) := by
          show _ = _ + (X : k⟦X⟧) • next^[n + 1] x
          rw [Function.iterate_succ_apply', ← hnext, add_sub_cancel]
        rw [Finset.sum_range_succ, add_assoc, pow_succ, mul_smul, ← smul_add, ← hs]
        exact ih
    refine ⟨(seriesSum k S fun j => σ (coeff (n + j) (PowerSeries.mk fun i => red (z i)))) - z n,
      ?_⟩
    rw [show Φl (PowerSeries.mk fun i => red (z i)) = seriesSum k S _ from rfl,
      seriesSum_eq_add k S _ n, smul_sub]
    conv_lhs => rw [hz]
    simp only [coeff_mk]
    abel
  exact ⟨⟨red, halg, fun a => ⟨σ a, hσ a⟩, hzero,
    ⟨(LinearEquiv.ofBijective Φl ⟨hinj, hsurjΦ⟩).symm⟩⟩, hred⟩

/-- **The completion is a deformation quantization.** -/
theorem exists_deformationQuantization_completion (π : S →+* A₀)
    (hπ : ∀ f : k⟦X⟧, π (algebraMap k⟦X⟧ S f) = algebraMap k A₀ (constantCoeff f))
    (hsurj : Function.Surjective π) (hker : ∀ s, π s = 0 ↔ ∃ t, (X : k⟦X⟧) • t = s)
    (htf : ∀ s : S, (X : k⟦X⟧) • s = 0 → s = 0) :
    ∃ Q : DeformationQuantization k A₀ (completion k S),
      ∀ s, Q.reduction (toCompletion k S s) = π s :=
  exists_deformationQuantization_completion_of_mem π hπ hsurj hker
    fun s hs n => by rw [htf s hs]; exact (powIdeal k S n).zero_mem

/-- **The completion quantizes a Poisson bracket** also when the torsion of `S` is only divisible
by every power of `h`. -/
theorem exists_quantization_completion_of_mem (π : S →+* A₀)
    (hπ : ∀ f : k⟦X⟧, π (algebraMap k⟦X⟧ S f) = algebraMap k A₀ (constantCoeff f))
    (hsurj : Function.Surjective π) (hker : ∀ s, π s = 0 ↔ ∃ t, (X : k⟦X⟧) • t = s)
    (htf : ∀ s : S, (X : k⟦X⟧) • s = 0 → ∀ n, s ∈ powIdeal k S n) :
    ∃ (P : PoissonAlgebra k A₀) (Q : PoissonAlgebra.Quantization P (completion k S)),
      (∀ s, Q.reduction (toCompletion k S s) = π s) ∧
      ∀ a b c, a * b - b * a = (X : k⟦X⟧) • c → P.bracket (π a) (π b) = π c := by
  obtain ⟨Q, hQ⟩ := exists_deformationQuantization_completion_of_mem π hπ hsurj hker htf
  obtain ⟨P, hP⟩ := Q.exists_inducesBracket
  refine ⟨P, ⟨Q, hP⟩, hQ, fun a b c h => ?_⟩
  rw [← hQ, ← hQ, ← hQ]
  refine hP _ _ _ ?_
  rw [← map_mul, ← map_mul, ← map_sub, h, map_smul]

/-- **The completion quantizes a Poisson bracket**, which sends the reductions of two elements of
`S` to the reduction of their commutator divided by `h`. -/
theorem exists_quantization_completion (π : S →+* A₀)
    (hπ : ∀ f : k⟦X⟧, π (algebraMap k⟦X⟧ S f) = algebraMap k A₀ (constantCoeff f))
    (hsurj : Function.Surjective π) (hker : ∀ s, π s = 0 ↔ ∃ t, (X : k⟦X⟧) • t = s)
    (htf : ∀ s : S, (X : k⟦X⟧) • s = 0 → s = 0) :
    ∃ (P : PoissonAlgebra k A₀) (Q : PoissonAlgebra.Quantization P (completion k S)),
      (∀ s, Q.reduction (toCompletion k S s) = π s) ∧
      ∀ a b c, a * b - b * a = (X : k⟦X⟧) • c → P.bracket (π a) (π b) = π c :=
  exists_quantization_completion_of_mem π hπ hsurj hker
    fun s hs n => by rw [htf s hs]; exact (powIdeal k S n).zero_mem

end Hadic
