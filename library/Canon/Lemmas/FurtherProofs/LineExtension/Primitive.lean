/-
Vectors without common divisors over a commutative ring.
-/
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.Tactic.LinearCombination

/-!
# Primitive vectors

A vector over a ring is primitive if the vectors proportional to it are its multiples. Over a
factorial ring these are the vectors without common divisors.

## Main definitions

* `LineExtension.IsPrimitive`

## Main results

* `LineExtension.IsPrimitive.map`: flat changes of rings.
* `LineExtension.exists_isPrimitive`: existence near a point with a factorial local ring.
-/

open TensorProduct

namespace LineExtension

variable {R S ι : Type*} [CommRing R] [CommRing S]

/-- The vector `b` is **primitive** if the vectors proportional to it are its multiples, each by one
factor. -/
def IsPrimitive (b : ι → R) : Prop :=
  ∀ x : ι → R, (∀ i j, x i * b j = x j * b i) → ∃! c : R, ∀ i, c * b i = x i

/-- An entry of a primitive vector that divides all others is a unit. -/
theorem IsPrimitive.isUnit {b : ι → R} (hb : IsPrimitive b) {i : ι} {ρ : ι → R}
    (h : ∀ j, b j = b i * ρ j) : IsUnit (b i) := by
  obtain ⟨c, hc, -⟩ := hb ρ fun j l ↦ by rw [h j, h l]; ring
  refine .of_mul_eq_one c ((hb b fun j l ↦ mul_comm _ _).unique (fun j ↦ ?_) fun j ↦ one_mul _)
  rw [mul_assoc, hc, ← h]

/-- **Primitive vectors stay primitive along flat maps.** -/
theorem IsPrimitive.map [Finite ι] {b : ι → R} (hb : IsPrimitive b) [Algebra R S]
    [Module.Flat R S] : IsPrimitive fun i ↦ algebraMap R S (b i) := by
  classical
  have := Fintype.ofFinite ι
  let f : R →ₗ[R] ι → R := LinearMap.toSpanSingleton R _ b
  let g : (ι → R) →ₗ[R] ι × ι → R := LinearMap.pi fun p ↦
    b p.2 • LinearMap.proj p.1 - b p.1 • LinearMap.proj p.2
  have hg (x : ι → R) (p : ι × ι) : g x p = x p.1 * b p.2 - x p.2 * b p.1 := by
    simp [g, mul_comm]
  have hf : Function.Injective f := fun c c' h ↦
    (hb (f c) fun i j ↦ by simp [f]; ring).unique (fun _ ↦ rfl) fun i ↦ congrFun h.symm i
  have hfg : Function.Exact f g := fun x ↦ by
    refine ⟨fun h ↦ ?_, ?_⟩
    · obtain ⟨c, hc, -⟩ := hb x fun i j ↦ by simpa [hg, sub_eq_zero] using congrFun h (i, j)
      exact ⟨c, funext hc⟩
    · rintro ⟨c, rfl⟩
      ext p
      simp [hg, f]
      ring
  let e := TensorProduct.piScalarRight R S S ι
  let e' := TensorProduct.piScalarRight R S S (ι × ι)
  have he (c : S) : e (f.lTensor S (c ⊗ₜ 1)) = fun i ↦ c * algebraMap R S (b i) := by
    ext i
    simp [e, f, Algebra.smul_def, mul_comm]
  have he' (y : S ⊗[R] (ι → R)) (p : ι × ι) : e' (g.lTensor S y) p =
      e y p.1 * algebraMap R S (b p.2) - e y p.2 * algebraMap R S (b p.1) := by
    induction y with
    | zero => simp
    | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]; ring
    | tmul c x => simp [e, e', hg, Algebra.smul_def]; ring
  intro x hx
  obtain ⟨z, hz⟩ := (Module.Flat.lTensor_exact S hfg (e.symm x)).1 (e'.injective (by
    ext p
    simp [he', hx]))
  obtain ⟨c, rfl⟩ := (TensorProduct.rid R S).symm.surjective z
  have hc : e (f.lTensor S (c ⊗ₜ 1)) = x := by
    simpa using congrArg e hz
  refine ⟨c, fun i ↦ ?_, fun c' hc' ↦ ?_⟩
  · rw [← hc, he]
  · have h := Module.Flat.lTensor_preserves_injective_linearMap (M := S) f hf
      (e.injective ((funext fun i ↦ (congrFun (he c') i).trans (hc' i)).trans hc.symm))
    exact (TensorProduct.rid R S).symm.injective h

/-- Divisibility in a local ring, in terms of the ring. -/
theorem exists_dvd_mul [IsDomain R] {P : Ideal R} [P.IsPrime] {a b : R}
    (h : algebraMap R (Localization.AtPrime P) a ∣ algebraMap R _ b) : ∃ s ∉ P, a ∣ s * b := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨⟨d, s⟩, hd⟩ := IsLocalization.surj P.primeCompl c
  refine ⟨s, s.2, d, IsLocalization.injective (Localization.AtPrime P)
    P.primeCompl_le_nonZeroDivisors ?_⟩
  rw [map_mul, map_mul, hc, ← hd]
  ring

/-- **Primitive vectors near a point with a factorial local ring**: each vector that is not zero is
proportional to one. -/
theorem exists_isPrimitive [Finite ι] [IsDomain R] [IsNoetherianRing R] (P : Ideal R) [P.IsPrime]
    [UniqueFactorizationMonoid (Localization.AtPrime P)] {τ : ι → R} {k : ι} (hk : τ k ≠ 0) :
    ∃ b : ι → R, (∀ i j, τ i * b j = τ j * b i) ∧
      ∃ f ∉ P, IsPrimitive fun i ↦ algebraMap R (Localization.Away f) (b i) := by
  classical
  have := Fintype.ofFinite ι
  let O := Localization.AtPrime P
  have hφ : Function.Injective (algebraMap R O) :=
    IsLocalization.injective O P.primeCompl_le_nonZeroDivisors
  let M : Ideal R :=
    { carrier := {r | ∀ j, τ k ∣ r * τ j}
      add_mem' := fun ha hb j ↦ add_mul _ _ (τ j) ▸ dvd_add (ha j) (hb j)
      zero_mem' := fun j ↦ by simp
      smul_mem' := fun c r hr j ↦ by simpa [mul_assoc] using (hr j).mul_left c }
  obtain ⟨m, hm, hM⟩ : ∃ m ∈ M, ∀ r ∈ M, algebraMap R O m ∣ algebraMap R O r := by
    let := UniqueFactorizationMonoid.strongNormalizationMonoid (α := O)
    let := UniqueFactorizationMonoid.toNormalizedGCDMonoid O
    obtain ⟨g, hg'⟩ : ∃ g, g = Finset.univ.gcd fun j ↦ algebraMap R O (τ j) := ⟨_, rfl⟩
    have hgd (j : ι) : g ∣ algebraMap R O (τ j) := hg' ▸ Finset.gcd_dvd (Finset.mem_univ j)
    obtain ⟨β, hβ⟩ := hgd k
    have hg : g ≠ 0 := fun h ↦ hk (hφ (by rw [hβ, h, zero_mul, map_zero]))
    obtain ⟨⟨a, s⟩, ha⟩ := IsLocalization.surj P.primeCompl β
    have hd (j : ι) : ∃ s ∉ P, τ k ∣ s * (a * τ j) := exists_dvd_mul (by
      obtain ⟨γ, hγ⟩ := hgd j
      exact ⟨algebraMap R O s * γ, by rw [map_mul, ← ha, hγ, hβ]; ring⟩)
    choose u hu hd using hd
    have hu' : (∏ j, u j) ∉ P := fun h ↦ by
      obtain ⟨j, -, hj⟩ := (Ideal.IsPrime.prod_mem_iff).1 h
      exact hu j hj
    refine ⟨(∏ j, u j) * a, fun j ↦ ?_, fun r hr ↦ ?_⟩
    · obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem u (Finset.mem_univ j)
      exact ((hd j).mul_left c).trans (dvd_of_eq (by rw [hc]; ring))
    · have h1 : algebraMap R O (τ k) ∣ algebraMap R O r * g := by
        rw [hg']
        refine (Finset.dvd_gcd fun j _ ↦ ?_).trans (Finset.gcd_mul_left' _ _ _).dvd
        exact (map_mul (algebraMap R O) r (τ j)) ▸ map_dvd _ (hr j)
      have h2 : β ∣ algebraMap R O r := by
        rw [hβ, mul_comm] at h1
        exact (mul_dvd_mul_iff_right hg).1 h1
      rw [map_mul, ← ha]
      exact (IsLocalization.map_units O (⟨_, hu'⟩ : P.primeCompl)).mul_left_dvd.2
        ((IsLocalization.map_units O s).mul_right_dvd.2 h2)
  obtain ⟨f, hf, hfM⟩ : ∃ f ∉ P, ∀ r ∈ M, m ∣ f * r := by
    obtain ⟨T, hT⟩ := (inferInstance : IsNoetherian R R).noetherian M
    have hd (r : T) : ∃ s ∉ P, m ∣ s * r := exists_dvd_mul (hM r (hT ▸ Ideal.subset_span r.2))
    choose s hs hd using hd
    refine ⟨∏ r, s r, fun h ↦ ?_, fun r hr ↦ ?_⟩
    · obtain ⟨r, -, hr⟩ := (Ideal.IsPrime.prod_mem_iff).1 h
      exact hs r hr
    · rw [← hT] at hr
      induction hr using Submodule.span_induction with
      | mem r hr =>
        obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem s (Finset.mem_univ ⟨r, hr⟩)
        exact ((hd ⟨r, hr⟩).mul_left c).trans (dvd_of_eq (by rw [hc]; ring))
      | zero => simp
      | add x y _ _ hx hy => exact mul_add _ x y ▸ dvd_add hx hy
      | smul c x _ hx => exact (hx.mul_left c).trans (dvd_of_eq (by rw [smul_eq_mul]; ring))
  have hkM : τ k ∈ M := fun j ↦ dvd_mul_right _ _
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hk (hφ ((zero_dvd_iff.1 (map_zero (algebraMap R O) ▸ hM _ hkM)).trans (map_zero _).symm))
  choose b hb using hm
  have hbk : b k = m := mul_left_cancel₀ hk ((hb k).symm.trans (mul_comm _ _))
  refine ⟨b, fun i j ↦ mul_left_cancel₀ hk ?_, f, hf, fun x hx ↦ ?_⟩
  · linear_combination (-τ i) * hb j + τ j * hb i
  · have hf0 : f ≠ 0 := fun h ↦ hf (h ▸ P.zero_mem)
    have hf' : Submonoid.powers f ≤ nonZeroDivisors R :=
      powers_le_nonZeroDivisors_of_noZeroDivisors hf0
    have : IsDomain (Localization.Away f) := IsLocalization.isDomain_localization hf'
    have hψ := IsLocalization.injective (Localization.Away f) hf'
    obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples_of_finite (Submonoid.powers f) x
    choose y hy using hs
    have hs' : IsUnit (algebraMap R (Localization.Away f) s) := IsLocalization.map_units _ s
    have hfu : IsUnit (algebraMap R (Localization.Away f) f) :=
      IsLocalization.Away.algebraMap_isUnit f
    simp only [Algebra.smul_def] at hy
    have hyb (i j : ι) : y i * b j = y j * b i := hψ (by
      rw [map_mul, map_mul, hy, hy]
      linear_combination algebraMap R (Localization.Away f) s * hx i j)
    obtain ⟨c, hc⟩ := hfM (y k) fun j ↦ ⟨y j, mul_left_cancel₀ hm0 (by
      linear_combination y k * hb j - τ k * hyb j k + τ k * y j * hbk)⟩
    obtain ⟨u, hu⟩ := hfu.mul hs'
    have hψm : algebraMap R (Localization.Away f) m ≠ 0 := fun h ↦
      hm0 (hψ (h.trans (map_zero _).symm))
    have hc' : (↑u⁻¹ * algebraMap R (Localization.Away f) c) * algebraMap R _ m = x k := by
      have h := congrArg (algebraMap R (Localization.Away f)) hc
      rw [map_mul, map_mul, hy, ← mul_assoc, ← hu] at h
      rw [mul_assoc, mul_comm (algebraMap R _ c), ← h, Units.inv_mul_cancel_left]
    refine ⟨↑u⁻¹ * algebraMap R _ c, fun i ↦ mul_right_cancel₀ hψm ?_, fun d hd ↦
      mul_right_cancel₀ hψm ?_⟩
    · have h := hx i k
      dsimp only at h ⊢
      rw [hbk] at h
      rw [h, ← hc']
      ring
    · rw [hc', ← hbk]
      exact hd k

end LineExtension
