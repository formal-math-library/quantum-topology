import Canon.Lemmas.GeometricCanonicalBasis.AdicFiniteness.DerivedComplete
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Bases of complete modules over rings of functions

Let `R` be the ring of continuous functions from a profinite space to a complete discrete valuation
ring `O` with a uniformizer `p`, and let `M` be a complete `R`-module with values in a finitely
generated `O`-module `M₀`, such that the quotients `M / p ^ n` look like modules of locally constant
functions. Then finitely many elements of `M` are a basis of `M` after inversion of `p`.

## Main definitions

* `IsFunctionRing const ev p`: the properties of the ring `R` that we use.
* `IsAdicFamily const p ε`: the properties of the module `M`.
* `IsBasisUpTo a m v`: the family `v` is a basis up to multiplication with `a ^ m`.

## Main results

* `exists_isBasisUpTo`: some family in `M` is a basis up to a power of `p` at all points.
* `IsAdicFamily.isBasisUpTo`: such a family is a basis of `M` up to this power of `p`.
-/

namespace ComparisonTheorems.GeometricCanonicalBasis

section Basis

variable {O F ι : Type*} [CommRing O] [AddCommGroup F] [Module O F] [Fintype ι] {p : O}

/-- Let `F` be a derived complete module without `p`-torsion. A family `w` in `F` is a basis of `F`
if it is linearly independent modulo `p` and has as many members as a basis of `F / p F`. -/
theorem HasAdicSums.bijective_linearCombination (hO : HasAdicSums p O)
    (hF : HasAdicSums p F) (htf : ∀ z : F, p • z = 0 → z = 0)
    {Q : Type*} [AddCommGroup Q] [Finite Q] {π : F →+ Q} (hπ : ∀ z, π z = 0 → ∃ z', z = p • z')
    (hQ : Nat.card Q = Nat.card (O ⧸ Ideal.span {p}) ^ Fintype.card ι)
    {w : ι → F} (hw : ∀ c : ι → O, π (∑ i, c i • w i) = 0 → ∀ i, p ∣ c i) :
    Function.Bijective (Fintype.linearCombination O w) := by
  have h₁ (z : F) : ∃ (c : ι → O) (z' : F), z = Fintype.linearCombination O w c + p • z' := by
    let f (c : ι → O ⧸ Ideal.span {p}) : Q := π (∑ i, (c i).out • w i)
    have hf : Function.Injective f := fun c d h ↦ funext fun i ↦ by
      have := hw (fun i ↦ (c i).out - (d i).out) (by
        simp only [sub_smul, Finset.sum_sub_distrib, map_sub]
        exact sub_eq_zero.2 h) i
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq] at this
      simpa using this
    have hf' := (Nat.bijective_iff_injective_and_card f).2
      ⟨hf, by rw [hQ, Nat.card_fun, Nat.card_eq_fintype_card (α := ι)]⟩
    obtain ⟨c, hc⟩ := hf'.2 (π z)
    obtain ⟨z', hz'⟩ := hπ (z - ∑ i, (c i).out • w i) (by rw [map_sub, sub_eq_zero]; exact hc.symm)
    exact ⟨fun i ↦ (c i).out, z', eq_add_of_sub_eq' hz'⟩
  refine ⟨(injective_iff_map_eq_zero _).2 fun c hc ↦ ?_, (pi fun _ ↦ hO).surjective hF h₁⟩
  refine (pi fun _ ↦ hO).eq_zero_of_forall_exists (p := fun c ↦ Fintype.linearCombination O w c = 0)
    (fun c hc ↦ ?_) hc
  choose c' hc' using hw c ((congrArg π hc).trans (map_zero _))
  refine ⟨c', htf _ ?_, funext hc'⟩
  rw [← map_smul]
  exact (congrArg _ (funext hc').symm).trans hc

/-- A derived complete module is finitely generated if its reduction modulo `p` is finite. -/
theorem HasAdicSums.finite (hO : HasAdicSums p O) (hF : HasAdicSums p F)
    {Q : Type*} [AddCommGroup Q] [Finite Q] {π : F →+ Q} (hπ : ∀ z, π z = 0 → ∃ z', z = p • z') :
    Module.Finite O F := by
  classical
  have := Fintype.ofFinite Q
  refine .of_surjective (Fintype.linearCombination O (Function.invFun π))
    ((pi fun _ ↦ hO).surjective hF fun z ↦ ?_)
  obtain ⟨z', hz'⟩ := hπ (z - Function.invFun π (π z))
    (by rw [map_sub, Function.invFun_eq (f := π) ⟨z, rfl⟩, sub_self])
  exact ⟨Pi.single (π z) 1, z', by simpa using eq_add_of_sub_eq' hz'⟩

/-- The torsion of a noetherian module with respect to powers of `p` is killed by one of them. -/
theorem exists_torsion_exponent [IsNoetherian O F] (p : O) :
    ∃ m : ℕ, ∀ (n : ℕ) (y : F), p ^ n • y = 0 → p ^ m • y = 0 := by
  let f := algebraMap O (Module.End O F) p
  obtain ⟨m, hm⟩ := monotone_stabilizes_iff_noetherian.2 ‹_› f.iterateKer
  have h (n : ℕ) (y : F) : y ∈ f.iterateKer n ↔ p ^ n • y = 0 := by
    change (f ^ n) y = 0 ↔ _
    rw [← map_pow, Module.algebraMap_end_apply]
  refine ⟨m, fun n y hy ↦ ?_⟩
  rw [← h] at hy ⊢
  obtain hn | hn := le_total m n
  · rwa [hm n hn]
  · exact f.iterateKer.monotone hn hy

/-- A family `v` in a module is a basis up to multiplication with `a ^ m`: the multiples of its
linear combinations by `a ^ m` are those of all elements, and only the trivial one is zero. -/
structure IsBasisUpTo (a : O) (m : ℕ) (v : ι → F) : Prop where
  exists_eq (x : F) : ∃ c : ι → O, a ^ m • x = a ^ m • ∑ i, c i • v i
  eq_zero (c : ι → O) : a ^ m • ∑ i, c i • v i = 0 → c = 0

end Basis

section Idempotents

variable {O R Ψ : Type*} [CommRing O] [CommRing R] (ev : Ψ → R →+* O)

/-- The idempotents in a ring of functions that have the value `1` at a point. -/
def idempotentsAt (ψ : Ψ) : Submonoid R where
  carrier := {e | IsIdempotentElem e ∧ ev ψ e = 1}
  mul_mem' h h' := ⟨h.1.mul h'.1, by rw [map_mul, h.2, h'.2, one_mul]⟩
  one_mem' := ⟨.one, map_one _⟩

variable {ev}

/-- An idempotent has the value `1` wherever a multiple of it has the value `1`. -/
theorem eq_one_of_mul_eq_one {ψ : Ψ} {e e' : R} (he : IsIdempotentElem e)
    (h : ev ψ (e * e') = 1) : ev ψ e = 1 := by
  rw [map_mul] at h
  exact (IsIdempotentElem.iff_eq_one_of_isUnit (.of_mul_eq_one _ h)).1 (he.map (ev ψ))

/-- Finitely many properties that hold near a point hold together near this point. -/
theorem exists_idempotent_forall {ι : Type*} [Finite ι] {ψ : Ψ} {P : ι → Ψ → Prop}
    (h : ∀ i, ∃ e ∈ idempotentsAt ev ψ, ∀ ψ', ev ψ' e = 1 → P i ψ') :
    ∃ e ∈ idempotentsAt ev ψ, ∀ ψ', ev ψ' e = 1 → ∀ i, P i ψ' := by
  classical
  have := Fintype.ofFinite ι
  choose e he h using h
  refine ⟨∏ i, e i, prod_mem fun i _ ↦ he i, fun ψ' h' i ↦ h i ψ' ?_⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at h'
  exact eq_one_of_mul_eq_one (he i).1 h'

end Idempotents

variable {O R Ψ : Type*} [CommRing O] [CommRing R]

/-- The properties of the ring `R` of continuous functions on a profinite space with values in a
complete discrete valuation ring `O` with uniformizer `p` that we use. The homomorphism `const` is
the inclusion of the constant functions and `ev` is the evaluation at the points. -/
structure IsFunctionRing (const : O →+* R) (ev : Ψ → R →+* O) (p : O) : Prop where
  ev_const (ψ : Ψ) (c : O) : ev ψ (const c) = c
  eq_zero {f : R} (h : ∀ ψ, ev ψ f = 0) : f = 0
  eq_top {I : Ideal R} (h : ∀ ψ, ∃ e ∈ idempotentsAt ev ψ, e ∈ I) : I = ⊤
  hasAdicSums : HasAdicSums (const p) R

variable {M M₀ : Type*} [AddCommGroup M] [Module R M] [AddCommGroup M₀] [Module O M₀]
  {const : O →+* R} {ev : Ψ → R →+* O} {p : O} {ε : ∀ ψ, M →ₛₗ[ev ψ] M₀}

variable (const p ε) in
/-- A complete module over a ring of functions with values in a complete module `M₀`, such that an
element is divisible by `p` near every point where its value is so, and is not so near every point
where its value is not so. Moreover near every point all elements of `M₀` that are killed by `p` are
values of finitely many elements killed by `p`. -/
structure IsAdicFamily : Prop where
  hasAdicSums : HasAdicSums (const p) M
  hasAdicSums₀ : HasAdicSums p M₀
  exists_smul_eq' {ψ : Ψ} {t : M} {y : M₀} (h : ε ψ t = p • y) :
    ∃ e ∈ idempotentsAt ev ψ, ∃ s, e • t = const p • s
  exists_ne' {ψ : Ψ} {t : M} (h : ∀ y, ε ψ t ≠ p • y) :
    ∃ e ∈ idempotentsAt ev ψ, ∀ ψ', ev ψ' e = 1 → ∀ y, ε ψ' t ≠ p • y
  exists_torsion (ψ : Ψ) : ∃ e ∈ idempotentsAt ev ψ, ∃ (n : ℕ) (τ : Fin n → M),
    (∀ i, const p • τ i = 0) ∧ ∀ ψ', ev ψ' e = 1 → ∀ y : M₀, p • y = 0 → ∃ i, ε ψ' (τ i) = y

namespace IsAdicFamily

variable (hR : IsFunctionRing const ev p) (hM : IsAdicFamily const p ε)

include hR in
/-- The value of a multiple by a constant is the multiple of the value. -/
theorem map_const_smul (ψ : Ψ) (c : O) (t : M) : ε ψ (const c • t) = c • ε ψ t := by
  rw [map_smulₛₗ, hR.ev_const]

include hR hM

/-- An element is divisible by `p ^ n` near every point where its value is so. -/
theorem exists_smul_eq {n : ℕ} {ψ : Ψ} {t : M} {y : M₀} (h : ε ψ t = p ^ n • y) :
    ∃ e ∈ idempotentsAt ev ψ, ∃ s, e • t = const p ^ n • s := by
  induction n generalizing t y with
  | zero => exact ⟨1, one_mem _, t, by simp⟩
  | succ n ih =>
    obtain ⟨e, he, s, hs⟩ := hM.exists_smul_eq' (h.trans (by rw [pow_succ', mul_smul]))
    obtain ⟨e', he', l, τ, hτ, hτ'⟩ := hM.exists_torsion ψ
    obtain ⟨i, hi⟩ := hτ' ψ he'.2 (ε ψ s - p ^ n • y) (by
      rw [smul_sub, ← map_const_smul hR, ← hs, map_smulₛₗ, he.2, one_smul, h, pow_succ', mul_smul,
        sub_self])
    obtain ⟨e'', he'', s', hs'⟩ := ih (t := s - τ i) (y := y) (by rw [map_sub, hi, sub_sub_cancel])
    refine ⟨_, mul_mem he'' he, s', ?_⟩
    rw [mul_smul, hs, ← sub_zero (const p • s), ← hτ i, ← smul_sub, smul_comm, hs', pow_succ',
      mul_smul]

/-- An element is not divisible by `p ^ n` near every point where its value is not so. -/
theorem exists_ne {n : ℕ} {ψ : Ψ} {t : M} (h : ∀ y, ε ψ t ≠ p ^ n • y) :
    ∃ e ∈ idempotentsAt ev ψ, ∀ ψ', ev ψ' e = 1 → ∀ y, ε ψ' t ≠ p ^ n • y := by
  induction n generalizing t with
  | zero => exact absurd (by simp) (h (ε ψ t))
  | succ n ih =>
    by_cases! h' : ∃ y, ε ψ t = p • y
    · obtain ⟨y, hy⟩ := h'
      obtain ⟨e, he, s, hs⟩ := hM.exists_smul_eq' hy
      obtain ⟨e', he', l, τ, hτ, hτ'⟩ := hM.exists_torsion ψ
      have hs' {ψ' : Ψ} (h : ev ψ' e = 1) : ε ψ' t = p • ε ψ' s := by
        rw [← map_const_smul hR, ← hs, map_smulₛₗ, h, one_smul]
      obtain ⟨e'', he'', h''⟩ := exists_idempotent_forall (ev := ev) (ψ := ψ)
        (P := fun i ψ' ↦ ∀ y, ε ψ' (s - τ i) ≠ p ^ n • y) fun i ↦ ih fun y hy ↦ h y (by
          rw [hs' he.2, pow_succ', mul_smul, ← hy, map_sub, smul_sub, ← map_const_smul hR ψ p (τ i),
            hτ, map_zero, sub_zero])
      refine ⟨_, mul_mem he (mul_mem he' he''), fun ψ' hψ' y hy ↦ ?_⟩
      have h₁ := eq_one_of_mul_eq_one he.1 hψ'
      rw [map_mul, h₁, one_mul] at hψ'
      obtain ⟨i, hi⟩ := hτ' ψ' (eq_one_of_mul_eq_one he'.1 hψ') (ε ψ' s - p ^ n • y) (by
        rw [smul_sub, ← hs' h₁, hy, pow_succ', mul_smul, sub_self])
      rw [mul_comm] at hψ'
      exact h'' ψ' (eq_one_of_mul_eq_one he''.1 hψ') i y (by rw [map_sub, hi, sub_sub_cancel])
    · obtain ⟨e, he, h''⟩ := hM.exists_ne' h'
      exact ⟨e, he, fun ψ' hψ' y hy ↦ h'' ψ' hψ' (p ^ n • y) (by rw [hy, pow_succ', mul_smul])⟩

/-- An element is divisible by `p ^ n` if all its values are so. -/
theorem exists_eq {n : ℕ} {t : M} (h : ∀ ψ, ∃ y, ε ψ t = p ^ n • y) :
    ∃ s, t = const p ^ n • s := by
  let I : Ideal R := (LinearMap.range (LinearMap.lsmul R M (const p ^ n))).comap
    (LinearMap.toSpanSingleton R M t)
  obtain ⟨s, hs⟩ := (Ideal.eq_top_iff_one I).1 (hR.eq_top fun ψ ↦ by
    obtain ⟨y, hy⟩ := h ψ
    obtain ⟨e, he, s, hs⟩ := hM.exists_smul_eq hR hy
    exact ⟨e, he, s, hs.symm⟩)
  exact ⟨s, ((one_smul R t).symm.trans hs.symm)⟩

variable {m : ℕ}

section Torsion

variable (hm : ∀ (n : ℕ) (y : M₀), p ^ n • y = 0 → p ^ m • y = 0)

include hm

/-- An element is zero if all its values are zero. -/
theorem eq_zero {t : M} (h : ∀ ψ, ε ψ t = 0) : t = 0 := by
  refine hM.hasAdicSums.eq_zero_of_forall_exists (p := fun t ↦ ∀ ψ, ε ψ t = 0)
    (fun t ht ↦ ?_) h
  obtain ⟨s, hs⟩ := hM.exists_eq hR (n := m + 1) fun ψ ↦ ⟨0, by rw [ht, smul_zero]⟩
  refine ⟨const p ^ m • s, fun ψ ↦ ?_, by rw [hs, smul_smul, pow_succ']⟩
  rw [← map_pow, map_const_smul hR]
  refine hm (m + 1) _ ?_
  rw [← map_const_smul hR, map_pow, ← hs, ht]

/-- The exponent of the torsion of the values bounds the torsion. -/
theorem smul_eq_zero {n : ℕ} {t : M} (h : const p ^ n • t = 0) : const p ^ m • t = 0 := by
  refine hM.eq_zero hR hm fun ψ ↦ ?_
  rw [← map_pow, map_const_smul hR]
  refine hm n _ ?_
  rw [← map_const_smul hR, map_pow, h, map_zero]

/-- An element that is killed by `p` and vanishes at a point vanishes near this point. -/
theorem exists_smul_eq_zero {ψ : Ψ} {t : M} (h : ε ψ t = 0) (h' : const p • t = 0) :
    ∃ e ∈ idempotentsAt ev ψ, e • t = 0 := by
  obtain ⟨e, he, s, hs⟩ := hM.exists_smul_eq hR (n := m + 1) (ψ := ψ) (t := t) (y := 0)
    (by rw [h, smul_zero])
  refine ⟨e, he, ?_⟩
  rw [hs, pow_succ', mul_smul, hM.smul_eq_zero hR hm (n := m + 2) (t := s) (by
    rw [pow_succ', mul_smul, ← hs, smul_comm, h', smul_zero]), smul_zero]

end Torsion

/-- A family whose values are a basis up to `p ^ m` at all points is a basis up to `p ^ m`. -/
theorem isBasisUpTo {ι : Type*} [Fintype ι] {v : ι → M}
    (hv : ∀ ψ, IsBasisUpTo p m fun i ↦ ε ψ (v i)) : IsBasisUpTo (const p) m v := by
  have h₁ (ψ : Ψ) (c : ι → R) : ε ψ (const p ^ m • ∑ i, c i • v i) =
      p ^ m • ∑ i, ev ψ (c i) • ε ψ (v i) := by
    rw [← map_pow, map_const_smul hR, map_sum]
    simp only [map_smulₛₗ]
  refine ⟨fun x ↦ ?_, fun c hc ↦ funext fun i ↦ hR.eq_zero fun ψ ↦
    congrFun ((hv ψ).eq_zero (fun i ↦ ev ψ (c i)) ?_) i⟩
  · let P := LinearMap.range (LinearMap.lsmul R M (const p ^ m))
    let f : (ι → R) →ₗ[R] P := ((LinearMap.lsmul R M (const p ^ m)).rangeRestrict).comp
      (Fintype.linearCombination R v)
    have hP : HasAdicSums (const p) P := hM.hasAdicSums.range hM.hasAdicSums _
    have h₂ (x : M) : ∃ (c : ι → R) (s : M),
        const p ^ m • x = const p ^ m • ∑ i, c i • v i + const p • const p ^ m • s := by
      let g := (LinearMap.lsmul R M (const p ^ m)).comp (Fintype.linearCombination R v)
      let N := LinearMap.range g ⊔ LinearMap.range (LinearMap.lsmul R M (const p ^ (m + 1)))
      have h : (1 : R) ∈ N.comap (LinearMap.toSpanSingleton R M (const p ^ m • x)) := by
        refine (Ideal.eq_top_iff_one _).1 (hR.eq_top fun ψ ↦ ?_)
        obtain ⟨c, hc⟩ := (hv ψ).exists_eq (ε ψ x)
        obtain ⟨e, he, s, hs⟩ := hM.exists_smul_eq hR (n := m + 1) (ψ := ψ) (y := 0)
          (t := const p ^ m • x - g fun i ↦ const (c i)) (by
            rw [map_sub, ← map_pow, map_const_smul hR, hc, smul_zero, sub_eq_zero]
            refine ((h₁ ψ _).trans ?_).symm
            simp only [hR.ev_const])
        refine ⟨e, he, Submodule.mem_sup.2 ⟨_, ⟨e • fun i ↦ const (c i), rfl⟩, _, ⟨s, rfl⟩, ?_⟩⟩
        change g _ + const p ^ (m + 1) • s = e • const p ^ m • x
        rw [← hs, map_smul, smul_sub, add_sub_cancel]
      obtain ⟨_, ⟨c, rfl⟩, _, ⟨s, rfl⟩, h⟩ := Submodule.mem_sup.1 h
      refine ⟨c, s, ?_⟩
      rw [← one_smul R (const p ^ m • x), smul_smul (const p), ← pow_succ']
      exact h.symm
    obtain ⟨c, hc⟩ := (HasAdicSums.pi fun _ ↦ hR.hasAdicSums).surjective hP (f := f)
      (fun ⟨_, x, hx⟩ ↦ by
        obtain ⟨c, s, h⟩ := h₂ x
        exact ⟨c, ⟨_, s, rfl⟩, Subtype.ext (hx.symm.trans h)⟩) ⟨_, x, rfl⟩
    exact ⟨c, (congrArg Subtype.val hc).symm⟩
  · rw [← h₁, hc, map_zero]

end IsAdicFamily

section Glue

variable [IsDomain O] (hR : IsFunctionRing const ev p)

include hR

/-- Families that have a property of their values near each point give one that has it
everywhere. -/
theorem exists_forall_of_forall_exists {ι : Type*} {P : Ψ → (ι → M₀) → Prop}
    (h : ∀ ψ, ∃ e ∈ idempotentsAt ev ψ, ∃ v : ι → M, ∀ ψ', ev ψ' e = 1 → P ψ' fun i ↦ ε ψ' (v i)) :
    ∃ v : ι → M, ∀ ψ, P ψ fun i ↦ ε ψ (v i) := by
  let E : Set R := {e | IsIdempotentElem e ∧
    ∃ v : ι → M, ∀ ψ', ev ψ' e = 1 → P ψ' fun i ↦ ε ψ' (v i)}
  have hE {e f : R} (he : e ∈ E) (hf : f ∈ E) : e + f - e * f ∈ E := by
    obtain ⟨he, v, hv⟩ := he
    obtain ⟨hf, w, hw⟩ := hf
    refine ⟨?_, fun i ↦ e • v i + (1 - e) • w i, fun ψ hψ ↦ ?_⟩
    · exact he.add_sub_mul hf
    · simp only [map_add, map_smulₛₗ, map_sub, map_one]
      obtain h | h := (IsIdempotentElem.iff_eq_zero_or_one).1 (he.map (ev ψ))
      · simpa [h] using hw ψ (by simpa [h] using hψ)
      · simpa [h] using hv ψ h
  let J : Ideal R :=
    { carrier := {r | ∃ e ∈ E, e * r = r}
      zero_mem' := ⟨0, ⟨.zero, 0, fun ψ h ↦ absurd ((map_zero (ev ψ)).symm.trans h) zero_ne_one⟩,
        zero_mul _⟩
      add_mem' := fun {r s} ⟨e, he, h⟩ ⟨f, hf, h'⟩ ↦ ⟨_, hE he hf, by
        linear_combination (1 - f) * h + (1 - e) * h'⟩
      smul_mem' := fun a r ⟨e, he, h⟩ ↦ ⟨e, he, by
        rw [smul_eq_mul]
        linear_combination a * h⟩ }
  obtain ⟨e, he, h'⟩ := (Ideal.eq_top_iff_one J).1 (hR.eq_top fun ψ ↦ by
    obtain ⟨e, he, v, hv⟩ := h ψ
    exact ⟨e, he, e, ⟨he.1, v, hv⟩, he.1⟩)
  obtain ⟨-, v, hv⟩ := he
  exact ⟨v, fun ψ ↦ hv ψ (by rw [← mul_one e, h', map_one])⟩

/-- **Existence of bases.** If all elements of `M₀` are values modulo `p` and `M₀ / p` is finite,
then there is a family in `M` whose values are a basis of `M₀` up to a power of `p` at all
points. -/
theorem exists_isBasisUpTo [IsNoetherianRing O] [(Ideal.span {p}).IsMaximal]
    [Finite (O ⧸ Ideal.span {p})] (hO : HasAdicSums p O) (hM : IsAdicFamily const p ε)
    {Q : Type*} [AddCommGroup Q] [Finite Q] {π : M₀ →+ Q} (hπ : ∀ z, π z = 0 → ∃ z', z = p • z')
    (h : ∀ ψ y, ∃ t z, ε ψ t = y + p • z) :
    ∃ (m r : ℕ) (v : Fin r → M), ∀ ψ, IsBasisUpTo p m fun i ↦ ε ψ (v i) := by
  classical
  have := hO.finite hM.hasAdicSums₀ hπ
  obtain ⟨m, hm⟩ := exists_torsion_exponent (F := M₀) p
  let F := LinearMap.range (LinearMap.lsmul O M₀ (p ^ m))
  let I := Ideal.span {p}
  let : Field (O ⧸ I) := Ideal.Quotient.field _
  let mk : F →ₗ[O] F ⧸ (I • ⊤ : Submodule O F) := Submodule.mkQ _
  have hmk (z : F) : mk z = 0 ↔ ∃ z', z = p • z' := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨fun ⟨z', _, h⟩ ↦ ⟨z', h.symm⟩, fun ⟨z', h⟩ ↦ ⟨z', trivial, h.symm⟩⟩
  have : Module.Finite (O ⧸ I) (F ⧸ (I • ⊤ : Submodule O F)) := .of_restrictScalars_finite O _ _
  have : Finite (F ⧸ (I • ⊤ : Submodule O F)) := Module.finite_of_finite (O ⧸ I)
  let b := Module.finBasis (O ⧸ I) (F ⧸ (I • ⊤ : Submodule O F))
  let r := Module.finrank (O ⧸ I) (F ⧸ (I • ⊤ : Submodule O F))
  refine ⟨m, r, exists_forall_of_forall_exists hR (P := fun _ ↦ IsBasisUpTo p m) fun ψ ↦ ?_⟩
  have hb (i : Fin r) : ∃ y : M₀, mk ⟨p ^ m • y, y, rfl⟩ = b i := by
    obtain ⟨⟨_, y, rfl⟩, hy⟩ := Submodule.mkQ_surjective _ (b i)
    exact ⟨y, hy⟩
  choose y hy using hb
  choose t z ht using fun i ↦ h ψ (y i)
  let w (ψ : Ψ) (i : Fin r) : F := ⟨p ^ m • ε ψ (t i), ε ψ (t i), rfl⟩
  have hw (i : Fin r) : mk (w ψ i) = b i := by
    rw [← hy, ← sub_eq_zero, ← map_sub, hmk]
    exact ⟨⟨p ^ m • z i, z i, rfl⟩, Subtype.ext (by
      change p ^ m • ε ψ (t i) - p ^ m • y i = p • p ^ m • z i
      rw [ht, smul_add, add_sub_cancel_left, smul_comm])⟩
  have hw' (c : Fin r → O) (ψ : Ψ) : ((∑ i, c i • w ψ i : F) : M₀) =
      p ^ m • ∑ i, c i • ε ψ (t i) := by
    rw [Submodule.coe_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _
  let u (c : Fin r → O ⧸ I) : M := const p ^ m • ∑ i, const (c i).out • t i
  have hu (c : Fin r → O ⧸ I) (ψ : Ψ) : (∃ y, ε ψ (u c) = p ^ (m + 1) • y) ↔
      ∑ i, c i • mk (w ψ i) = 0 := by
    have h₁ : ∑ i, c i • mk (w ψ i) = mk (∑ i, (c i).out • w ψ i) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      conv_lhs => rw [← Ideal.Quotient.mk_out (c i)]
      rfl
    have h₂ : ε ψ (u c) = p ^ m • ∑ i, (c i).out • ε ψ (t i) := by
      simp only [u, ← map_pow, IsAdicFamily.map_const_smul hR, map_sum]
    rw [h₁, hmk, h₂, ← hw']
    refine ⟨fun ⟨y, hy⟩ ↦ ⟨⟨p ^ m • y, y, rfl⟩, Subtype.ext (hy.trans ?_)⟩, fun ⟨⟨_, y, hy⟩, h⟩ ↦
      ⟨y, (congrArg Subtype.val h).trans ?_⟩⟩
    · rw [pow_succ', mul_smul]
      rfl
    · rw [pow_succ', mul_smul]
      exact congrArg (p • ·) hy.symm
  obtain ⟨e, he, h'⟩ := exists_idempotent_forall (ev := ev) (ψ := ψ)
    (P := fun (c : {c : Fin r → O ⧸ I // c ≠ 0}) ψ ↦ ∀ y, ε ψ (u c) ≠ p ^ (m + 1) • y)
    fun c ↦ hM.exists_ne hR fun y hy ↦ c.2 (funext fun i ↦ by
      have := (hu c ψ).1 ⟨y, hy⟩
      simp only [hw] at this
      exact Fintype.linearIndependent_iff.1 b.linearIndependent c this i)
  refine ⟨e, he, t, fun ψ hψ ↦ ?_⟩
  have h₁ := hO.bijective_linearCombination (F := F) (π := mk.toAddMonoidHom) (w := w ψ)
    (hM.hasAdicSums₀.range hM.hasAdicSums₀ _) (fun ⟨_, y, hy⟩ h ↦ Subtype.ext (by
      refine hy.symm.trans (hm (m + 1) y ?_)
      rw [pow_succ', mul_smul]
      exact (congrArg (p • ·) hy).trans (congrArg Subtype.val h)))
    (fun z ↦ (hmk z).1) ((Module.natCard_eq_pow_finrank (K := O ⧸ I)).trans
      (congrArg _ (Fintype.card_fin r).symm)) fun c hc ↦ by
        by_contra! h₂
        obtain ⟨i, hi⟩ := h₂
        have h₃ := (hu (fun i ↦ Ideal.Quotient.mk I (c i)) ψ).2 (Eq.trans (by
          change _ = mk _
          rw [map_sum]
          rfl) hc)
        obtain ⟨y, hy⟩ := h₃
        refine h' ψ hψ ⟨_, fun h₄ ↦ hi ?_⟩ y hy
        rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
        exact congrFun h₄ i
  refine ⟨fun y ↦ ?_, fun c hc ↦ h₁.1 (Subtype.ext ?_)⟩
  · obtain ⟨c, hc⟩ := h₁.2 ⟨p ^ m • y, y, rfl⟩
    exact ⟨c, (congrArg Subtype.val hc).symm.trans (hw' c ψ)⟩
  · rw [map_zero]
    exact (hw' c ψ).trans hc

end Glue

end ComparisonTheorems.GeometricCanonicalBasis
