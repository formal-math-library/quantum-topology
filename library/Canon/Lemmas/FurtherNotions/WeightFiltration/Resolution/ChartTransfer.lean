/-
Local coordinates for rings that agree near a point.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Resolution.Chart
import Mathlib.RingTheory.FiniteType

/-!
# Local coordinates for rings that agree near a point

Let `B` be a subring of `S`, both algebras over `ℂ`, and let `f` be a function in `B` such that each
member of `S` becomes one of `B` when it is multiplied by a power of `f`.  At points where `f` does
not vanish, `B` and `S` have the same local coordinates.

## Main results

* `FurtherNotions.WeightFiltration.exists_comp_eq`: the points of `B` at which `f` does not vanish are
  points of `S`.
* `FurtherNotions.WeightFiltration.IsChart.exists_comp`: local coordinates for `S` give some for `B`.
-/

namespace FurtherNotions.WeightFiltration

variable {B S : Type*} [CommRing B] [Algebra ℂ B] [CommRing S] [Algebra ℂ S] {j : B →ₐ[ℂ] S} {f : B}

/-- A point of `B` at which `f` does not vanish is a point of `S`. -/
theorem exists_comp_eq (hj : Function.Injective j) (hf : ∀ s, ∃ (n : ℕ) (b : B), j b = j f ^ n * s)
    {φ : B →ₐ[ℂ] ℂ} (hφ : φ f ≠ 0) : ∃ ψ : S →ₐ[ℂ] ℂ, ψ.comp j = φ := by
  choose n b hb using hf
  have key : ∀ {s m c}, j c = j f ^ m * s → φ c = φ f ^ m * (φ (b s) / φ f ^ n s) := by
    intro s m c hc
    have h : f ^ n s * c = f ^ m * b s := hj (by simp [hc, hb]; ring)
    have h' := congrArg φ h
    simp only [map_mul, map_pow] at h'
    rw [mul_div_assoc', eq_div_iff (pow_ne_zero _ hφ), mul_comm, h']
  have hpow : ∀ m, φ f ^ m ≠ 0 := fun m => pow_ne_zero _ hφ
  refine ⟨{ toFun := fun s => φ (b s) / φ f ^ n s
            map_one' := ?_, map_mul' := fun s t => ?_, map_zero' := ?_, map_add' := fun s t => ?_
            commutes' := fun c => ?_ }, ?_⟩
  · simpa using (key (s := 1) (m := 0) (c := 1) (by simp)).symm
  · refine mul_left_cancel₀ (hpow (n s + n t)) ?_
    rw [← key (c := b s * b t) (by simp [hb]; ring), map_mul, pow_add]
    field_simp
  · simpa using (key (s := 0) (m := 0) (c := 0) (by simp)).symm
  · refine mul_left_cancel₀ (hpow (n s + n t)) ?_
    rw [← key (c := f ^ n t * b s + f ^ n s * b t) (by simp [hb]; ring), map_add, map_mul, map_mul,
      map_pow, map_pow, pow_add]
    field_simp
  · simpa using (key (s := algebraMap ℂ S c) (m := 0) (c := algebraMap ℂ B c) (by simp)).symm
  · ext c
    simpa using (key (s := j c) (m := 0) (c := c) (by simp)).symm

/-- A derivation of `S` gives one of `B` after multiplication by a power of `f`. -/
theorem exists_derivation_eq [Algebra.FiniteType ℂ B] (hj : Function.Injective j)
    (hf : ∀ s, ∃ (n : ℕ) (b : B), j b = j f ^ n * s) (D : Derivation ℂ S S) :
    ∃ (M : ℕ) (δ : Derivation ℂ B B), ∀ b, j (δ b) = j f ^ M * D (j b) := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := ℂ) (A := B)
  choose n b hb using hf
  have key : ∀ x, ∃ c, j c = j f ^ (∑ x ∈ s, n (D (j x))) * D (j x) := by
    intro x
    have hx : x ∈ Algebra.adjoin ℂ (s : Set B) := hs ▸ trivial
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le
        (Finset.single_le_sum (f := fun x => n (D (j x))) (fun _ _ => Nat.zero_le _) hx)
      refine ⟨f ^ m * b (D (j x)), ?_⟩
      rw [hm, map_mul, hb, map_pow]
      ring
    | algebraMap c => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨c, hc⟩ := hx
      obtain ⟨d, hd⟩ := hy
      exact ⟨c + d, by simp [hc, hd, mul_add]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨c, hc⟩ := hx
      obtain ⟨d, hd⟩ := hy
      exact ⟨x * d + y * c, by simp [hc, hd]; ring⟩
  choose δ hδ using key
  refine ⟨_, .mk' { toFun := δ, map_add' := fun x y => hj ?_, map_smul' := fun r x => hj ?_ }
    fun x y => hj ?_, hδ⟩
  · simp [hδ, mul_add]
  · simp [hδ]
  · simp [hδ]
    ring

/-- **Local coordinates for rings that agree near a point**: from local coordinates for `S` we get
some for `B`. -/
theorem IsChart.exists_comp [Algebra.FiniteType ℂ B] (hj : Function.Injective j)
    (hf : ∀ s, ∃ (n : ℕ) (b : B), j b = j f ^ n * s) {ψ : S →ₐ[ℂ] ℂ} (hψ : ψ (j f) ≠ 0)
    {κ : Type*} [Finite κ] {z : κ → S} (h : IsChart ψ z) : ∃ x : κ → B, IsChart (ψ.comp j) x := by
  classical
  have := Fintype.ofFinite κ
  obtain ⟨hz, ⟨u, D, hu, hD, hD'⟩, hgen⟩ := h
  choose M δ hδ using fun i => exists_derivation_eq hj hf (D i)
  choose n x hx using fun i => hf (z i)
  refine ⟨x, isChart_of_det_ne_zero (fun i => by simp [hx, hz]) δ ?_ fun a ha => ?_⟩
  · have : (Matrix.of fun i k => (ψ.comp j) (δ i (x k))) =
        Matrix.diagonal fun i => ψ (j f) ^ M i * (ψ (j f) ^ n i * ψ u) := by
      ext i k
      have h : (ψ.comp j) (δ i (x k)) = ψ (j f) ^ M i * (ψ (j f) ^ n k * ψ (D i (z k))) := by
        rw [AlgHom.comp_apply, hδ, hx, map_mul, eval_derivation_mul _ _ (hz k), map_pow, map_pow]
      rw [Matrix.of_apply, h]
      rcases eq_or_ne i k with rfl | hik
      · rw [Matrix.diagonal_apply_eq, hD]
      · rw [Matrix.diagonal_apply_ne _ hik, hD' i k hik, map_zero, mul_zero, mul_zero]
    rw [this, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun i _ =>
      mul_ne_zero (pow_ne_zero _ hψ) (mul_ne_zero (pow_ne_zero _ hψ) hu)
  · have key : ∀ s ∈ Ideal.span (Set.range z), ∃ (m : ℕ) (b : B),
        b ∈ Ideal.span (Set.range x) ∧ j b = j f ^ m * s := by
      intro s hs
      induction hs using Submodule.span_induction with
      | mem s hs =>
        obtain ⟨i, rfl⟩ := hs
        exact ⟨n i, x i, Ideal.subset_span ⟨i, rfl⟩, hx i⟩
      | zero => exact ⟨0, 0, zero_mem _, by simp⟩
      | add s t _ _ hs ht =>
        obtain ⟨m, b, hb, hbs⟩ := hs
        obtain ⟨m', b', hb', hbt⟩ := ht
        refine ⟨m + m', f ^ m' * b + f ^ m * b', add_mem (Ideal.mul_mem_left _ _ hb)
          (Ideal.mul_mem_left _ _ hb'), ?_⟩
        simp only [map_add, map_mul, map_pow, hbs, hbt]
        ring
      | smul c s _ hs =>
        obtain ⟨m, b, hb, hbs⟩ := hs
        obtain ⟨m', c', hc⟩ := hf c
        refine ⟨m + m', c' * b, Ideal.mul_mem_left _ _ hb, ?_⟩
        rw [map_mul, hc, hbs, smul_eq_mul]
        ring
    obtain ⟨v, hv, hva⟩ := hgen (j a) ha
    obtain ⟨m, b, hb, hbv⟩ := key _ hva
    obtain ⟨m', v', hv'⟩ := hf v
    refine ⟨f ^ m * v', ?_, ?_⟩
    · simp only [AlgHom.comp_apply, map_mul, map_pow, hv']
      exact mul_ne_zero (pow_ne_zero _ hψ) (mul_ne_zero (pow_ne_zero _ hψ) hv)
    · have : f ^ m * v' * a = f ^ m' * b := hj (by
        simp only [map_mul, map_pow, hv', hbv]
        ring)
      rw [this]
      exact Ideal.mul_mem_left _ _ hb

end FurtherNotions.WeightFiltration
