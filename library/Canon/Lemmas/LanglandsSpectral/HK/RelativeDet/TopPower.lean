import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-!
# The top exterior power of a projective module of constant rank

For a finite projective module of constant rank `n` some finitely many determinants pairing `n`
forms with `n` vectors sum to one, and two elements of the `n`th exterior power are proportional
by any linear form.

## Main results

* `LanglandsSpectral.exists_topFrame`: finitely many products of vectors and of forms with traces
  summing to one.
* `LanglandsSpectral.dual_smul_eq_dual_smul`: the rank one identity on the top exterior power.
-/

noncomputable section

universe u

open scoped ExteriorAlgebra
open exteriorPower

namespace LanglandsSpectral

variable {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M] {n : ℕ}

/-- At each prime some `n` forms and `n` vectors have determinant outside the prime, and every
form is, up to a scalar outside the prime, a combination of these forms. -/
theorem exists_local_frame [Module.Finite R M] [Module.Projective R M] (p : PrimeSpectrum R)
    (hM : Module.rankAtStalk (R := R) M p = n) :
    ∃ (v : Fin n → M) (φ : Fin n → Module.Dual R M),
      (Matrix.of fun i j => φ j (v i)).det ∉ p.asIdeal ∧
        ∀ ψ : Module.Dual R M, ∃ t, t ∉ p.asIdeal ∧ ∃ c : Fin n → R,
          ∀ x, t * ψ x = ∑ l, c l * φ l x := by
  classical
  let S := p.asIdeal.primeCompl
  let Rp := Localization.AtPrime p.asIdeal
  let Mp := LocalizedModule p.asIdeal.primeCompl M
  let ι := LocalizedModule.mkLinearMap p.asIdeal.primeCompl M
  have : Module.Free Rp Mp := Module.free_of_flat_of_isLocalRing
  let b : Module.Basis (Fin n) Rp Mp := Module.finBasisOfFinrankEq Rp Mp hM
  choose vs hvs using fun k => IsLocalizedModule.surj S ι (b k)
  let ξ : Fin n → M →ₗ[R] Rp := fun l => (b.coord l).restrictScalars R ∘ₗ ι
  have : Module.FinitePresentation R M := Module.finitePresentation_of_projective R M
  choose φ t hφ using fun l =>
    Module.FinitePresentation.exists_lift_of_isLocalizedModule S (Algebra.linearMap R Rp) (ξ l)
  have hφ' : ∀ l x, algebraMap R Rp (φ l x) = algebraMap R Rp (t l) * ξ l x := fun l x =>
    (LinearMap.congr_fun (hφ l) x).trans (by simp [Submonoid.smul_def, Algebra.smul_def])
  refine ⟨fun k => (vs k).1, φ, fun hmem => ?_, fun ψ => ?_⟩
  · have e : (algebraMap R Rp).mapMatrix (Matrix.of fun i j => φ j (vs i).1) =
        Matrix.diagonal fun i => algebraMap R Rp (t i * (vs i).2) := by
      ext i j
      have h' : ξ j (vs i).1 = algebraMap R Rp (vs i).2 * b.repr (b i) j := by
        change b.coord j (ι (vs i).1) = _
        rw [← hvs i, Submonoid.smul_def, ← IsScalarTower.algebraMap_smul Rp, map_smul]
        rfl
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, hφ', h',
        b.repr_self_apply]
      by_cases hij : i = j
      · subst hij; simp [map_mul]
      · simp [hij]
    have hu : IsUnit (algebraMap R Rp (Matrix.of fun i j => φ j (vs i).1).det) := by
      rw [RingHom.map_det, e, Matrix.det_diagonal]
      exact IsUnit.prod_iff.2 fun i _ =>
        IsLocalization.map_units Rp (t i * (vs i).2)
    exact ((IsLocalization.AtPrime.isUnit_to_map_iff Rp p.asIdeal _).1 hu) hmem
  · let Ψ := IsLocalizedModule.mapExtendScalars p.asIdeal.primeCompl ι (Algebra.linearMap R Rp)
      Rp ψ
    have key : ∀ x, algebraMap R Rp (ψ x) = ∑ l, ξ l x * Ψ (b l) := by
      intro x
      have h : Ψ (ι x) = algebraMap R Rp (ψ x) :=
        IsLocalizedModule.map_apply S ι (Algebra.linearMap R Rp) ψ x
      rw [← h]
      conv_lhs => rw [← b.sum_repr (ι x)]
      rw [map_sum]
      exact Finset.sum_congr rfl fun l _ => map_smul Ψ _ _
    obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples_of_finite S
      (fun l => Ψ (b l) * (IsLocalization.mk' Rp 1 (t l)))
    choose c hc using hs
    have hx : ∀ x, algebraMap R Rp (s * ψ x) = algebraMap R Rp (∑ l, c l * φ l x) := by
      intro x
      rw [map_mul, key, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      have ht : IsLocalization.mk' Rp (1 : R) (t l) * algebraMap R Rp (t l) = 1 := by
        rw [IsLocalization.mk'_spec, map_one]
      rw [map_mul, hc, hφ', Algebra.smul_def]
      linear_combination (-(algebraMap R Rp s * ξ l x * Ψ (b l))) * ht
    have : Module.Finite R M := inferInstance
    have hlin : (Algebra.linearMap R Rp) ∘ₗ ((s : R) • ψ) =
        (Algebra.linearMap R Rp) ∘ₗ ∑ l, c l • φ l :=
      LinearMap.ext fun x => by simpa using hx x
    obtain ⟨s', hs'⟩ := Module.Finite.exists_smul_of_comp_eq_of_isLocalizedModule S
      (Algebra.linearMap R Rp) _ _ hlin
    refine ⟨s' * s, (s' * s).2, fun l => s' * c l, fun x => ?_⟩
    have := LinearMap.congr_fun hs' x
    simp only [Submonoid.smul_def, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul,
      Finset.mul_sum] at this
    rw [mul_assoc, this]
    exact Finset.sum_congr rfl fun l _ => (mul_assoc _ _ _).symm

/-- The product of two determinants of forms on vectors does not change when the vectors are
exchanged, the rank being the number of vectors. -/
theorem det_mul_det_comm [Module.Finite R M] [Module.Projective R M]
    (hM : ∀ p, Module.rankAtStalk (R := R) M p = n) (φ ψ : Fin n → Module.Dual R M)
    (a v : Fin n → M) :
    (Matrix.of fun i j => φ j (v i)).det * (Matrix.of fun i j => ψ j (a i)).det =
      (Matrix.of fun i j => φ j (a i)).det * (Matrix.of fun i j => ψ j (v i)).det := by
  classical
  refine sub_eq_zero.1 (Module.eq_zero_of_localization_maximal
    (fun P _ => Localization.AtPrime P) (fun P _ => Algebra.linearMap R _) _ fun P hP => ?_)
  obtain ⟨w, ξ, -, hξ⟩ := exists_local_frame ⟨P, hP.isPrime⟩ (hM ⟨P, hP.isPrime⟩)
  choose t ht c hc using hξ
  let u : Module.Dual R M → R := t
  have hfac : ∀ (χ : Fin n → Module.Dual R M) (x : Fin n → M),
      (∏ j, u (χ j)) * (Matrix.of fun i j => χ j (x i)).det =
        (Matrix.of fun i l => ξ l (x i)).det * (Matrix.of fun l j => c (χ j) l).det := by
    intro χ x
    rw [← Matrix.det_mul, ← Matrix.det_mul_row]
    refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
    rw [Matrix.mul_apply]
    refine (hc (χ j) (x i)).trans (Finset.sum_congr rfl fun l _ => ?_)
    exact mul_comm _ _
  have e : ((∏ j, u (φ j)) * ∏ j, u (ψ j)) *
      ((Matrix.of fun i j => φ j (v i)).det * (Matrix.of fun i j => ψ j (a i)).det -
        (Matrix.of fun i j => φ j (a i)).det * (Matrix.of fun i j => ψ j (v i)).det) = 0 := by
    have h₁ := hfac φ v
    have h₂ := hfac ψ a
    have h₃ := hfac φ a
    have h₄ := hfac ψ v
    linear_combination
      ((∏ j, u (ψ j)) * (Matrix.of fun i j => ψ j (a i)).det) * h₁ +
      ((Matrix.of fun i l => ξ l (v i)).det * (Matrix.of fun l j => c (φ j) l).det) * h₂ -
      ((∏ j, u (ψ j)) * (Matrix.of fun i j => ψ j (v i)).det) * h₃ -
      ((Matrix.of fun i l => ξ l (a i)).det * (Matrix.of fun l j => c (φ j) l).det) * h₄
  have hu : (∏ j, u (φ j)) * ∏ j, u (ψ j) ∈ P.primeCompl :=
    mul_mem (prod_mem fun j _ => ht (φ j)) (prod_mem fun j _ => ht (ψ j))
  exact (IsLocalizedModule.eq_zero_iff P.primeCompl (Algebra.linearMap R _)).2 ⟨⟨_, hu⟩, e⟩

/-- Forms that are products of `n` forms separate the elements of the `n`th exterior power of a
finite projective module. -/
theorem eq_zero_of_pairingDual_eq_zero [Module.Finite R M] [Module.Projective R M]
    (z : ⋀[R]^n M) (h : ∀ ψ : Fin n → Module.Dual R M, pairingDual R M n (ιMulti R n ψ) z = 0) :
    z = 0 := by
  obtain ⟨N, π, i, -, -, hπi⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  refine exteriorPower.map_injective π hπi ((LinearEquiv.map_eq_zero_iff
    ((Pi.basisFun R (Fin N)).exteriorPower n).repr).1 (Finsupp.ext fun s => ?_) |>.trans
      (map_zero _).symm)
  rw [basis_repr_apply, Finsupp.zero_apply]
  let ψ : Fin n → Module.Dual R M := fun j =>
    (Pi.basisFun R (Fin N)).coord (Set.powersetCard.ofFinEmbEquiv.symm s j) ∘ₗ i
  refine Eq.trans ?_ (h ψ)
  clear h
  induction (ιMulti_span R n M).ge (Submodule.mem_top (x := z)) using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨v, rfl⟩ := hz
    rw [map_apply_ιMulti, ιMultiDual_apply_ιMulti, pairingDual_ιMulti_ιMulti]
    rfl
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul c x _ hx => simp [hx]

/-- The form of `n` forms exchanges two elements of the top exterior power. -/
theorem pairingDual_smul_eq [Module.Finite R M] [Module.Projective R M]
    (hM : ∀ p, Module.rankAtStalk (R := R) M p = n) (φ : Fin n → Module.Dual R M)
    (x y : ⋀[R]^n M) :
    pairingDual R M n (ιMulti R n φ) x • y = pairingDual R M n (ιMulti R n φ) y • x := by
  induction (ιMulti_span R n M).ge (Submodule.mem_top (x := x)) using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    induction (ιMulti_span R n M).ge (Submodule.mem_top (x := y))
      using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, rfl⟩ := hy
      refine sub_eq_zero.1 (eq_zero_of_pairingDual_eq_zero _ fun ψ => ?_)
      simp only [map_sub, map_smul, pairingDual_ιMulti_ιMulti, smul_eq_mul, sub_eq_zero]
      exact det_mul_det_comm hM φ ψ a v
    | zero => simp
    | add y y' _ _ hy hy' => rw [smul_add, map_add, add_smul, hy, hy']
    | smul c y _ hy => rw [map_smul, smul_comm, hy, smul_eq_mul, mul_smul]
  | zero => simp
  | add x x' _ _ hx hx' => rw [map_add, add_smul, smul_add, hx, hx']
  | smul c x _ hx => rw [map_smul, smul_eq_mul, mul_smul, hx, smul_comm]

/-- A module of constant rank `n` has finitely many products of `n` forms and of `n` vectors
whose pairings sum to one. -/
theorem exists_topFrame [Module.Finite R M] [Module.Projective R M]
    (hM : ∀ p, Module.rankAtStalk (R := R) M p = n) :
    ∃ (r : ℕ) (v : Fin r → Fin n → M) (φ : Fin r → Fin n → Module.Dual R M),
      ∑ s, pairingDual R M n (ιMulti R n (φ s)) (ιMulti R n (v s)) = 1 := by
  let D : Set R := Set.range fun q : (Fin n → M) × (Fin n → Module.Dual R M) =>
    (Matrix.of fun i j => q.2 j (q.1 i)).det
  have hD : Ideal.span D = ⊤ := by
    refine by_contra fun hne => ?_
    obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨v, φ, hdet, -⟩ := exists_local_frame ⟨P, hP.isPrime⟩ (hM ⟨P, hP.isPrime⟩)
    exact hdet (hle (Ideal.subset_span ⟨(v, φ), rfl⟩))
  obtain ⟨r, c, g, hc⟩ := Submodule.mem_span_set'.1
    (hD ▸ Submodule.mem_top : (1 : R) ∈ Ideal.span D)
  choose q hq using fun s => (g s).2
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, fun _ => Fin.elim0, fun _ => Fin.elim0, by simp⟩
  refine ⟨r, fun s => Function.update (q s).1 ⟨0, hn⟩ (c s • (q s).1 ⟨0, hn⟩),
    fun s => (q s).2, ?_⟩
  simp only [AlternatingMap.map_update_smul, Function.update_eq_self, map_smul,
    pairingDual_ιMulti_ιMulti]
  simpa only [hq] using hc

/-- An element of the top exterior power is the combination of the vectors of a frame by the
values of its forms. -/
theorem sum_pairingDual_smul [Module.Finite R M] [Module.Projective R M]
    (hM : ∀ p, Module.rankAtStalk (R := R) M p = n) {ι : Type*} [Fintype ι] (v : ι → Fin n → M)
    (φ : ι → Fin n → Module.Dual R M)
    (hvφ : ∑ s, pairingDual R M n (ιMulti R n (φ s)) (ιMulti R n (v s)) = 1) (x : ⋀[R]^n M) :
    ∑ s, pairingDual R M n (ιMulti R n (φ s)) x • ιMulti R n (v s) = x := by
  rw [Finset.sum_congr rfl fun s _ => (pairingDual_smul_eq hM (φ s) x (ιMulti R n (v s))),
    ← Finset.sum_smul, hvφ, one_smul]

/-- **Rank one.** On the top exterior power of a module of constant rank any linear form
exchanges two elements. -/
theorem dual_smul_eq_dual_smul [Module.Finite R M] [Module.Projective R M]
    (hM : ∀ p, Module.rankAtStalk (R := R) M p = n) (f : Module.Dual R (⋀[R]^n M))
    (x y : ⋀[R]^n M) : f x • y = f y • x := by
  obtain ⟨r, v, φ, hvφ⟩ := exists_topFrame hM
  conv_lhs => rw [← sum_pairingDual_smul hM v φ hvφ y, Finset.smul_sum]
  conv_rhs => rw [← sum_pairingDual_smul hM v φ hvφ x, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h := congrArg f (pairingDual_smul_eq hM (φ s) x y)
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
  rw [smul_smul, smul_smul, mul_comm (f x), mul_comm (f y), h]

end LanglandsSpectral
