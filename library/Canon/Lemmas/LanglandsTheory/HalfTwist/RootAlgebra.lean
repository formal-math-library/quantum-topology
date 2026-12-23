import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Mathlib.Tactic.LinearCombination

/-!
# The algebra of unit roots of a pairing of an invertible module

Let `σ` be a pairing of an invertible module with itself whose values span the scalars.  A linear
form `w` with values in an algebra has `w x * w y = σ x y` as soon as one number `q(w)` is one.
So such forms are the points of a finitely presented algebra.  When `2` is invertible it is étale,
and then, like a square root of a unit, it has points over every algebraically closed field.

## Main results

* `LanglandsTheory.RootAlgebra.mul_eq_iff`: the criterion.
* `LanglandsTheory.RootAlgebra.exists_rootAlgebra`: the algebra.
-/

universe u

open TensorProduct MvPolynomial

noncomputable section

namespace LanglandsTheory.RootAlgebra

variable {C M : Type u} [CommRing C] [AddCommGroup M] [Module C M]

/-- A form with values in an algebra squares to the pairing. -/
def IsRoot (σ : M →ₗ[C] M →ₗ[C] C) {S : Type u} [CommRing S] [Algebra C S] (w : M →ₗ[C] S) :
    Prop :=
  ∀ x y, w x * w y = algebraMap C S (σ x y)

variable {σ : M →ₗ[C] M →ₗ[C] C} (hσ : Function.Surjective (TensorProduct.lift σ))

include hσ in
/-- The unit is a finite sum of values of the pairing. -/
theorem exists_sum_eq_one :
    ∃ (n : ℕ) (a b : Fin n → M), ∑ i, σ (a i) (b i) = 1 := by
  obtain ⟨t, ht⟩ := hσ 1
  obtain ⟨s, rfl⟩ := TensorProduct.exists_finset t
  refine ⟨s.card, fun i => (s.equivFin.symm i).1.1, fun i => (s.equivFin.symm i).1.2, ?_⟩
  refine (Equiv.sum_comp s.equivFin.symm fun p => σ p.1.1 p.1.2).trans ?_
  refine (Finset.sum_coe_sort s fun p => σ p.1 p.2).trans (Eq.trans ?_ ht)
  simp

variable [Module.Invertible C M]

/-- The pairing is symmetric. -/
theorem pairing_comm (σ : M →ₗ[C] M →ₗ[C] C) (x y : M) : σ x y = σ y x :=
  congrArg (TensorProduct.lift σ) (Module.Invertible.tmul_comm (R := C) (m₁ := x) (m₂ := y))

/-- The two ways to contract three vectors with the pairing agree. -/
theorem pairing_smul (σ : M →ₗ[C] M →ₗ[C] C) (x y z : M) : σ x y • z = σ x z • y := by
  have h := congrArg (TensorProduct.lid C M) (congrArg ((σ x).rTensor M)
    (Module.Invertible.tmul_comm (R := C) (m₁ := y) (m₂ := z)))
  simpa using h

variable {n : ℕ} {a b : Fin n → M} (hab : ∑ i, σ (a i) (b i) = 1)

include hab in
/-- The coordinates of a vector. -/
theorem sum_pairing_smul (x : M) : ∑ i, σ (a i) x • b i = x :=
  (Finset.sum_congr rfl fun i _ => pairing_smul σ (a i) x (b i)).trans
    (by rw [← Finset.sum_smul, hab, one_smul])

variable {S : Type u} [CommRing S] [Algebra C S] (w : M →ₗ[C] S)

include hab in
/-- Products of values of any form are the pairing times one number. -/
theorem mul_eq_pairing_mul (x y : M) :
    w x * w y = algebraMap C S (σ x y) * ∑ i, w (a i) * w (b i) := by
  have hy : w y = ∑ i, algebraMap C S (σ y (a i)) * w (b i) := by
    conv_lhs => rw [← sum_pairing_smul hab y]
    simp only [map_sum, map_smul, Algebra.smul_def, pairing_comm σ (a _) y]
  rw [hy, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : σ x y • a i = σ y (a i) • x := by
    rw [pairing_comm σ x y, pairing_smul σ y x (a i)]
  have h' := congrArg w h
  rw [map_smul, map_smul, Algebra.smul_def, Algebra.smul_def] at h'
  linear_combination -w (b i) * h'

include hab in
/-- **A form is a root as soon as one number is one.** -/
theorem mul_eq_iff : IsRoot σ w ↔ ∑ i, w (a i) * w (b i) = 1 :=
  ⟨fun h => by rw [Finset.sum_congr rfl fun i _ => h (a i) (b i), ← map_sum, hab, map_one],
    fun h x y => by rw [mul_eq_pairing_mul hab w x y, h, mul_one]⟩

include hab in
/-- Congruent roots to a square-zero ideal are equal when `2` is invertible. -/
theorem eq_of_sub_mul_eq_zero (h2 : IsUnit (2 : S)) {w w' : M →ₗ[C] S} (hw : IsRoot σ w)
    (hw' : IsRoot σ w') (h : ∀ x y, (w' x - w x) * (w' y - w y) = 0) : w' = w := by
  let δ : M →ₗ[C] S := w' - w
  have hδ : ∀ x y, w x * δ y + δ x * w y = 0 := fun x y => by
    show w x * (w' y - w y) + (w' x - w x) * w y = 0
    linear_combination hw' x y - hw x y - h x y
  let t := ∑ i, δ (a i) * w (b i)
  have hsum : ∑ i, w (a i) * w (b i) = 1 := (mul_eq_iff hab w).1 hw
  have key : ∀ z, δ z = -(w z * t) := fun z => by
    calc δ z = (∑ i, w (a i) * w (b i)) * δ z := by rw [hsum, one_mul]
      _ = ∑ i, -(w z * (δ (a i) * w (b i))) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by linear_combination w (b i) * hδ (a i) z
      _ = _ := by rw [Finset.sum_neg_distrib, Finset.mul_sum]
  have ht : t = -t := by
    calc t = ∑ i, -(w (a i) * w (b i)) * t :=
          Finset.sum_congr rfl fun i _ => by rw [key (a i)]; ring
      _ = -t := by rw [← Finset.sum_mul, Finset.sum_neg_distrib, hsum, neg_one_mul]
  have ht0 : t = 0 := h2.mul_right_eq_zero.1 (by linear_combination ht)
  exact sub_eq_zero.1 (LinearMap.ext fun z => (key z).trans (by rw [ht0, mul_zero, neg_zero]; rfl))

include hσ in
/-- **The algebra of roots.**  It is étale, has points over every prime, and carries the root
through which every root factors. -/
theorem exists_rootAlgebra (h2 : IsUnit (2 : C)) :
    ∃ (E : Type u) (_ : CommRing E) (_ : Algebra C E) (w : M →ₗ[C] E), Algebra.Etale C E ∧
      Function.Surjective (PrimeSpectrum.comap (algebraMap C E)) ∧ IsRoot σ w ∧
      ∀ (T : Type u) [CommRing T] [Algebra C T] (v : M →ₗ[C] T), IsRoot σ v →
        ∃ f : E →ₐ[C] T, ∀ x, f (w x) = v x := by
  obtain ⟨n, a, b, hab⟩ := exists_sum_eq_one hσ
  let P := MvPolynomial (Fin n) C
  let W : M →ₗ[C] P := ∑ i, (σ (a i)).smulRight (X i)
  let rel : Option (Fin n) → P := fun o => o.elim (∑ i, W (a i) * W (b i) - 1) fun l => W (b l) - X l
  let E := P ⧸ Ideal.span (Set.range rel)
  let p : P →ₐ[C] E := Ideal.Quotient.mkₐ C _
  let w : M →ₗ[C] E := p.toLinearMap ∘ₗ W
  have hW : ∀ {T : Type u} [CommRing T] [Algebra C T] (g : P →ₐ[C] T) (x : M),
      g (W x) = ∑ i, σ (a i) x • g (X i) := fun g x => by
    simp [W, map_sum]
  have hrel : ∀ o, p (rel o) = 0 := fun o =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨o, rfl⟩)
  have hX : ∀ l, p (X l) = w (b l) := fun l => (sub_eq_zero.1 (by
    show p (W (b l)) - p (X l) = 0
    rw [← map_sub]; exact hrel (some l))).symm
  have hroot : IsRoot σ w := (mul_eq_iff hab w).2 <| sub_eq_zero.1 (by
    simpa [rel, w] using hrel none)
  have huniv : ∀ (T : Type u) [CommRing T] [Algebra C T] (v : M →ₗ[C] T), IsRoot σ v →
      ∃ f : E →ₐ[C] T, ∀ x, f (w x) = v x := fun T _ _ v hv => by
    let g : P →ₐ[C] T := aeval fun i => v (b i)
    have hgX : ∀ l, g (X l) = v (b l) := fun l => aeval_X _ l
    have hg : ∀ x, g (W x) = v x := fun x => by
      conv_rhs => rw [← sum_pairing_smul hab x]
      simp [hW, hgX, map_sum]
    refine ⟨Ideal.Quotient.liftₐ _ g fun z hz => ?_, hg⟩
    refine (Ideal.span_le.2 ?_ : Ideal.span (Set.range rel) ≤ RingHom.ker g) hz
    rintro _ ⟨_ | l, rfl⟩
    · simp [rel, hg, (mul_eq_iff hab v).1 hv]
    · simp [rel, hg, hgX]
  have hext : ∀ {T : Type u} [CommRing T] [Algebra C T] (f f' : E →ₐ[C] T),
      (∀ x, f (w x) = f' (w x)) → f = f' := fun f f' h =>
    Ideal.Quotient.algHom_ext C (MvPolynomial.algHom_ext fun l => by
      show f (p (X l)) = f' (p (X l))
      rw [hX, h])
  have hcomp : ∀ {T : Type u} [CommRing T] [Algebra C T] (f : E →ₐ[C] T),
      IsRoot σ (f.toLinearMap ∘ₗ w) := fun f x y => by
    show f (w x) * f (w y) = _
    rw [← map_mul, hroot, f.commutes]
  have : Algebra.FormallyEtale C E := Algebra.FormallyEtale.iff_comp_bijective.2 fun T _ _ I hI => by
    have h2T : IsUnit (2 : T) := map_ofNat (algebraMap C T) 2 ▸ h2.map (algebraMap C T)
    have hsq : ∀ {s t : T}, s ∈ I → t ∈ I → s * t = 0 := fun hs ht => by
      exact (Submodule.eq_bot_iff _).1 (by rwa [← sq]) _ (Ideal.mul_mem_mul hs ht)
    refine ⟨fun f f' h => hext f f' fun x => ?_, fun f => ?_⟩
    · have hI' : ∀ x, f (w x) - f' (w x) ∈ I := fun x =>
        Ideal.Quotient.eq.1 (DFunLike.congr_fun h (w x))
      exact LinearMap.congr_fun (eq_of_sub_mul_eq_zero hab h2T (hcomp f') (hcomp f)
        fun x y => hsq (hI' x) (hI' y)) x
    · choose c hc using fun l => Ideal.Quotient.mk_surjective (f (w (b l)))
      let v : M →ₗ[C] T := ∑ i, (σ (a i)).smulRight (c i)
      have hv : ∀ x, Ideal.Quotient.mkₐ C I (v x) = f (w x) := fun x => by
        conv_rhs => rw [← sum_pairing_smul hab x]
        simp [v, map_sum, hc]
      let q := ∑ i, v (a i) * v (b i)
      have hq : q - 1 ∈ I := Ideal.Quotient.eq.1 (by
        show Ideal.Quotient.mkₐ C I q = Ideal.Quotient.mkₐ C I 1
        simp only [q, map_sum, map_mul, hv]
        refine Eq.trans ?_ ((congrArg f ((mul_eq_iff hab w).1 hroot)).trans (map_one f))
        simp only [map_sum, map_mul])
      obtain ⟨h, hh⟩ := h2T.exists_right_inv
      let s := 1 - h * (q - 1)
      obtain ⟨g, hg⟩ := huniv T (s • v) ((mul_eq_iff hab _).2 (by
        have hs : ∑ i, (s • v) (a i) * (s • v) (b i) = s * s * q := by
          simp only [LinearMap.smul_apply, smul_eq_mul, q, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [hs]
        linear_combination (h * h * q - 2 * h) * hsq hq hq + (1 - q) * hh))
      refine ⟨g, hext _ _ fun x => ?_⟩
      show Ideal.Quotient.mkₐ C I (g (w x)) = f (w x)
      have hs : Ideal.Quotient.mk I s = 1 := by
        rw [map_sub, map_mul, map_one, Ideal.Quotient.eq_zero_iff_mem.2 hq, mul_zero, sub_zero]
      rw [hg, LinearMap.smul_apply, smul_eq_mul, map_mul, hv]
      exact (congrArg (· * _) hs).trans (one_mul _)
  have : Algebra.FinitePresentation C E :=
    Algebra.FinitePresentation.quotient (Submodule.fg_span (Set.finite_range rel))
  refine ⟨E, inferInstance, inferInstance, w, {}, fun P => ?_, hroot, huniv⟩
  let K := AlgebraicClosure P.asIdeal.ResidueField
  have h2K : (2 : K) ≠ 0 := (map_ofNat (algebraMap C K) 2 ▸ h2.map (algebraMap C K)).ne_zero
  obtain ⟨y, hy⟩ : ∃ y, algebraMap C K (σ y y) ≠ 0 := by
    by_contra! h0
    refine one_ne_zero (α := K) ?_
    rw [← map_one (algebraMap C K), ← hab, map_sum]
    refine Finset.sum_eq_zero fun i _ => (mul_eq_zero.1 ?_).resolve_left h2K
    have h := h0 (a i + b i)
    simp only [map_add, LinearMap.add_apply, pairing_comm σ (b i) (a i), h0] at h
    linear_combination h
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap C K (σ y y)) two_pos
  have hr0 : r ≠ 0 := fun h => hy (by simp [← hr, h])
  let v : M →ₗ[C] K := r⁻¹ • ((Algebra.linearMap C K) ∘ₗ σ y)
  have hv : v y = r := by
    show r⁻¹ * algebraMap C K (σ y y) = r
    rw [← hr, sq, inv_mul_cancel_left₀ hr0]
  obtain ⟨f, -⟩ := huniv K v ((mul_eq_iff hab v).2 (by
    have h := mul_eq_pairing_mul hab v y y
    rw [hv, ← sq, hr] at h
    exact (mul_eq_left₀ hy).1 h.symm))
  refine ⟨PrimeSpectrum.comap f.toRingHom ⟨⊥, Ideal.isPrime_bot⟩, PrimeSpectrum.ext ?_⟩
  ext c
  show f (algebraMap C E c) ∈ (⊥ : Ideal K) ↔ c ∈ P.asIdeal
  rw [AlgHom.commutes, Ideal.mem_bot, IsScalarTower.algebraMap_apply C P.asIdeal.ResidueField K,
    map_eq_zero_iff _ (algebraMap P.asIdeal.ResidueField K).injective,
    Ideal.algebraMap_residueField_eq_zero]

end LanglandsTheory.RootAlgebra
