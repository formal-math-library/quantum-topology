/-
Functions on the colourings of a web with symmetric closed values are polynomials in the dots.
-/
import Canon.Lemmas.FloerLinks.ClassCyclic.TwoPigments
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.LocalSteps
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.Values

/-!
# Functions on the colourings of a web

A function on the colourings of a web is put between a foam into the web and a foam out of it. If
all these values are symmetric in two opposite variables, the function is a polynomial in the dots
on the edges, provided that the lattice of the web is cyclic and has an integral splitting.

* `FoamCat.Sl2.symmetricValues`: the values of the symmetric polynomials.
* `FoamCat.Sl2.dotPolynomials`: the polynomials in the dots as functions on the colourings.
* `FoamCat.Sl2.valueThrough`: the value of two foams with a function in between.
* `FoamCat.Sl2.exists_mem_dotPolynomials`: the functions with symmetric values.
-/

open GlFoam GlFoam.FoamBetween FloerLinks.ClassCyclic
open MvPolynomial (X)

noncomputable section

namespace FoamCat.Sl2

set_option maxSynthPendingDepth 3

variable {K : Type*} [Field K] {φ : MvPolynomial (Fin 2) ℤ →+* K} {Γ : PlaneWeb}

/-- The values of the symmetric polynomials in two variables. -/
def symmetricValues (φ : MvPolynomial (Fin 2) ℤ →+* K) : Subring K :=
  (φ.comp (MvPolynomial.symmetricSubalgebra (Fin 2) ℤ).val.toRingHom).range

section Opposite

variable (h0 : φ (X 0) + φ (X 1) = 0)
include h0

/-- The value of a polynomial at two opposite variables through one variable. -/
theorem aeval_opposite (p : MvPolynomial (Fin 2) ℤ) : Polynomial.aeval (φ (X 0))
    (MvPolynomial.aeval ![(Polynomial.X : Polynomial ℤ), -Polynomial.X] p) = φ p := by
  suffices e : φ = (Polynomial.aeval (R := ℤ) (φ (X 0))).toRingHom.comp
      (MvPolynomial.aeval (R := ℤ) ![Polynomial.X, -Polynomial.X]).toRingHom from
    (DFunLike.congr_fun e p).symm
  refine MvPolynomial.ringHom_ext (fun r => by simp) fun i => ?_
  fin_cases i
  · simp
  · simp [eq_neg_of_add_eq_zero_right h0]

/-- The square of one of two opposite variables is symmetric. -/
theorem sq_mem_symmetricValues : φ (X 0) ^ 2 ∈ symmetricValues φ :=
  ⟨sphereValue, (aeval_opposite h0 sphereValue.1).symm.trans
    ((congrArg _ oppositeValue_sphereValue).trans (by rw [map_pow, Polynomial.aeval_X]))⟩

/-- At two opposite variables every polynomial has an even and an odd part. -/
theorem exists_parts (p : MvPolynomial (Fin 2) ℤ) :
    ∃ s ∈ symmetricValues φ, ∃ t ∈ symmetricValues φ, φ p = s + φ (X 0) * t := by
  have h1 : φ (X 1) = -φ (X 0) := eq_neg_of_add_eq_zero_right h0
  have h2 := sq_mem_symmetricValues h0
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨φ (MvPolynomial.C a), by simp, 0, zero_mem _, by simp⟩
  | add p q hp hq =>
    obtain ⟨s, hs, t, ht, hp⟩ := hp
    obtain ⟨s', hs', t', ht', hq⟩ := hq
    exact ⟨_, add_mem hs hs', _, add_mem ht ht', by rw [map_add, hp, hq]; ring⟩
  | mul_X p i hp =>
    obtain ⟨s, hs, t, ht, hp⟩ := hp
    fin_cases i
    · exact ⟨_, mul_mem h2 ht, _, hs, by
        rw [map_mul, hp]
        simp only [Fin.zero_eta]
        ring⟩
    · exact ⟨_, neg_mem (mul_mem h2 ht), _, neg_mem hs, by
        rw [map_mul, hp]
        simp only [Fin.mk_one, h1]
        ring⟩

/-- The even and the odd part are unique if the variable is transcendental. -/
theorem eq_zero_of_parts (hX : Transcendental ℤ (φ (X 0))) {s t : K} (hs : s ∈ symmetricValues φ)
    (ht : t ∈ symmetricValues φ) (h : s = φ (X 0) * t) : t = 0 := by
  obtain ⟨p, rfl⟩ := hs
  obtain ⟨q, rfl⟩ := ht
  obtain ⟨f, hf⟩ := exists_expand_eq p
  obtain ⟨g, hg⟩ := exists_expand_eq q
  have hp : Polynomial.aeval (φ (X 0)) (Polynomial.expand ℤ 2 f) = φ p.1 :=
    hf ▸ aeval_opposite h0 p.1
  have hq : Polynomial.aeval (φ (X 0)) (Polynomial.expand ℤ 2 g) = φ q.1 :=
    hg ▸ aeval_opposite h0 q.1
  have e : Polynomial.expand ℤ 2 f = Polynomial.X * Polynomial.expand ℤ 2 g :=
    transcendental_iff_injective.1 hX (by
      rw [map_mul, Polynomial.aeval_X, hp, hq]
      exact h)
  have h' : g = 0 := Polynomial.ext fun k => by
    have := congrArg (fun r => Polynomial.coeff r (2 * k + 1)) e
    simp only [Polynomial.coeff_X_mul] at this
    rw [Polynomial.coeff_expand two_pos, Polynomial.coeff_expand two_pos, if_neg (by omega),
      if_pos (by simp)] at this
    simpa using this.symm
  exact hq.symm.trans (by rw [h', map_zero, map_zero])

/-- Two opposite variables are different if they are transcendental. -/
theorem injective_of_transcendental (hX : Transcendental ℤ (φ (X 0))) :
    Function.Injective fun i : Fin 2 => φ (X i) :=
  injective_of_ne fun h => hX ⟨2 * Polynomial.X, by simp, by
    rw [map_mul, Polynomial.aeval_X, map_ofNat, two_mul]
    nth_rw 2 [h]
    exact h0⟩

end Opposite

/-- The value of a dot on an edge. -/
def edgeDot (φ : MvPolynomial (Fin 2) ℤ →+* K) (e : Fin Γ.numEdges)
    (γ : Fin Γ.numEdges → Finset (Fin 2)) : K :=
  ∑ i ∈ γ e, φ (X i)

/-- The polynomials in the dots on the edges over the values of the symmetric polynomials. -/
def dotPolynomials (φ : MvPolynomial (Fin 2) ℤ →+* K) (Γ : PlaneWeb) :
    Subalgebra (symmetricValues φ) ((Fin Γ.numEdges → Finset (Fin 2)) → K) :=
  Algebra.adjoin _ (Set.range (edgeDot φ))

/-- The value of a foam into a web and a foam out of it, with a function on the colourings in
between. -/
def valueThrough (φ : MvPolynomial (Fin 2) ℤ →+* K) (f : (Fin Γ.numEdges → Finset (Fin 2)) → K)
    (A : FoamBetween PlaneWeb.empty Γ) (B : FoamBetween Γ PlaneWeb.empty) : K :=
  ∑ γ, specialValue φ (colourVector 2 A γ) * f γ * specialValue φ (colourCovector 2 B γ)

/-- The values with a polynomial in the dots are symmetric. -/
theorem valueThrough_mem (hφ : Function.Injective fun i : Fin 2 => φ (X i))
    {f : (Fin Γ.numEdges → Finset (Fin 2)) → K} (hf : f ∈ dotPolynomials φ Γ)
    (A : FoamBetween PlaneWeb.empty Γ) (B : FoamBetween Γ PlaneWeb.empty) :
    valueThrough φ f A B ∈ symmetricValues φ := by
  suffices key : ∀ v, (∀ (A : FoamBetween PlaneWeb.empty Γ) (B : FoamBetween Γ PlaneWeb.empty),
      valueThrough φ v A B ∈ symmetricValues φ) →
      ∀ (A : FoamBetween PlaneWeb.empty Γ) (B : FoamBetween Γ PlaneWeb.empty),
        valueThrough φ (f * v) A B ∈ symmetricValues φ by
    rw [← mul_one f]
    refine key 1 (fun A B => ⟨(A.stack B).toDecoratedFoam.polynomialValue 2 ℤ, ?_⟩) A B
    refine (specialValue_algebraMap φ _).symm.trans
      ((congrArg (specialValue φ) (algebraMap_polynomialValue_int A B)).trans ?_)
    refine (specialValue_sum fun γ _ => mul_mem (colourVector_mem_specialisable hφ A γ)
      (colourCovector_mem_specialisable hφ B γ)).trans (Finset.sum_congr rfl fun γ _ => ?_)
    rw [specialValue_mul (colourVector_mem_specialisable hφ A γ)
      (colourCovector_mem_specialisable hφ B γ), Pi.one_apply, mul_one]
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨e, rfl⟩ := hf
    intro v hv A B
    convert hv (A.withTopDot e) B using 1
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [A.colourVector_withTopDot, specialValue_mul (colourVector_mem_specialisable hφ A γ)
      (algebraMap_mem_specialisable φ _), specialValue_algebraMap, map_sum, Pi.mul_apply, edgeDot]
    ring
  | algebraMap r =>
    intro v hv A B
    convert mul_mem r.2 (hv A B) using 1
    unfold valueThrough
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    show _ * (r.1 * v _) * _ = _
    ring
  | add f f' _ _ hf hf' =>
    intro v hv A B
    convert add_mem (hf v hv A B) (hf' v hv A B) using 1
    simp only [valueThrough, Pi.mul_apply, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
  | mul f f' _ _ hf hf' =>
    intro v hv A B
    rw [mul_assoc]
    exact hf _ (hf' v hv) A B

/-- A function is zero on the colourings if all values with it are. -/
theorem eq_zero_of_valueThrough (hs : HasIntegralSplitting 2 Γ)
    (hφ : Function.Injective fun i : Fin 2 => φ (X i)) {f : (Fin Γ.numEdges → Finset (Fin 2)) → K}
    (hf : ∀ A B, valueThrough φ f A B = 0) {γ : Fin Γ.numEdges → Finset (Fin 2)}
    (hγ : Γ.IsColouring γ) : f γ = 0 := by
  classical
  obtain ⟨h₁, h₂⟩ := hs.span_eq_top hφ
  let g : {γ // γ ∈ Γ.colourings 2} :=
    ⟨γ, (@Finset.mem_filter _ _ (_) _ _).2 ⟨Finset.mem_univ _, hγ⟩⟩
  have hA : ∀ A : FoamBetween PlaneWeb.empty Γ, specialValue φ (colourVector 2 A γ) * f γ = 0 :=
    fun A => by
    let T : ({γ // γ ∈ Γ.colourings 2} → K) →ₗ[K] K :=
      ∑ γ, (specialValue φ (colourVector 2 A γ.1) * f γ.1) • LinearMap.proj γ
    have hT : T = 0 := LinearMap.ext_on_range h₂ fun B => by
      refine Eq.trans ?_ (hf A B)
      unfold valueThrough
      rw [sum_labelling_eq_sum_colourings _ fun γ hγ => ?_]
      · simp [T]
      · rw [colourVector_eq_zero A fun h => hγ h.isColouring, specialValue_zero, zero_mul, zero_mul]
    simpa [T, Pi.single_apply] using DFunLike.congr_fun hT (Pi.single g 1)
  let T : ({γ // γ ∈ Γ.colourings 2} → K) →ₗ[K] K := f γ • LinearMap.proj g
  have hT : T = 0 := LinearMap.ext_on_range h₁ fun A => by
    simpa [T, g, mul_comm, or_comm] using hA A
  simpa [T] using DFunLike.congr_fun hT (Pi.single g 1)

/-- The polynomials in the coordinates of the segments have an even and an odd part. -/
theorem exists_dotPolynomials_parts (h0 : φ (X 0) + φ (X 1) = 0)
    {P : (Fin Γ.numEdges → Finset (Fin 2)) → K}
    (hP : P ∈ Algebra.adjoin φ.range (Set.range (segmentValue φ))) :
    ∃ P₀ ∈ dotPolynomials φ Γ, ∃ P₁ ∈ dotPolynomials φ Γ,
      ∀ γ, Γ.IsColouring γ → P γ = P₀ γ + φ (X 0) * P₁ γ := by
  have h1 : φ (X 1) = -φ (X 0) := eq_neg_of_add_eq_zero_right h0
  induction hP using Algebra.adjoin_induction with
  | mem P hP =>
    obtain ⟨e, rfl⟩ := hP
    refine ⟨_, Algebra.subset_adjoin ⟨e, rfl⟩, (Γ.thickness e : _), natCast_mem _ _, fun γ hγ => ?_⟩
    rw [← hγ.1 e, Pi.natCast_apply, segmentValue, edgeDot]
    generalize γ e = S
    fin_cases S <;> simp [h1, mul_two]
  | algebraMap r =>
    obtain ⟨_, p, rfl⟩ := r
    obtain ⟨s, hs, t, ht, e⟩ := exists_parts h0 p
    exact ⟨_, Subalgebra.algebraMap_mem _ (⟨s, hs⟩ : symmetricValues φ), _,
      Subalgebra.algebraMap_mem _ (⟨t, ht⟩ : symmetricValues φ), fun γ _ => e⟩
  | add P Q _ _ hP hQ =>
    obtain ⟨P₀, hP₀, P₁, hP₁, hP⟩ := hP
    obtain ⟨Q₀, hQ₀, Q₁, hQ₁, hQ⟩ := hQ
    refine ⟨_, add_mem hP₀ hQ₀, _, add_mem hP₁ hQ₁, fun γ hγ =>
      (congrArg₂ (· + ·) (hP γ hγ) (hQ γ hγ)).trans ?_⟩
    simp only [Pi.add_apply]
    ring
  | mul P Q _ _ hP hQ =>
    obtain ⟨P₀, hP₀, P₁, hP₁, hP⟩ := hP
    obtain ⟨Q₀, hQ₀, Q₁, hQ₁, hQ⟩ := hQ
    refine ⟨_, add_mem (mul_mem hP₀ hQ₀)
      (Subalgebra.smul_mem _ (mul_mem hP₁ hQ₁) ⟨_, sq_mem_symmetricValues h0⟩), _,
      add_mem (mul_mem hP₀ hQ₁) (mul_mem hP₁ hQ₀), fun γ hγ =>
        (congrArg₂ (· * ·) (hP γ hγ) (hQ γ hγ)).trans ?_⟩
    simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, Subring.smul_def, smul_eq_mul]
    ring

/-- **Functions with symmetric values are polynomials in the dots.** -/
theorem exists_mem_dotPolynomials (hs : HasIntegralSplitting 2 Γ)
    (hc : IsClassCyclicOver (N := 2) (fun _ _ => ⊥) Γ) (h0 : φ (X 0) + φ (X 1) = 0)
    (hX : Transcendental ℤ (φ (X 0))) {f : (Fin Γ.numEdges → Finset (Fin 2)) → K}
    (hf : ∀ A B, valueThrough φ f A B ∈ symmetricValues φ) :
    ∃ P ∈ dotPolynomials φ Γ, ∀ γ, Γ.IsColouring γ → f γ = P γ := by
  have hφ := injective_of_transcendental h0 hX
  obtain ⟨P, hP, h⟩ := exists_mem_adjoin_segmentValue hs hc hφ (R := φ.range) (fun p => ⟨p, rfl⟩)
    fun A B => by
      obtain ⟨s, hs⟩ := hf A B
      exact ⟨s.1, hs⟩
  obtain ⟨P₀, hP₀, P₁, hP₁, hPP⟩ := exists_dotPolynomials_parts h0 hP
  refine ⟨P₀, hP₀, fun γ hγ => ?_⟩
  rw [h γ hγ, hPP γ hγ, eq_zero_of_valueThrough hs hφ (f := P₁) (fun A B => ?_) hγ, mul_zero,
    add_zero]
  refine eq_zero_of_parts h0 hX (sub_mem (hf A B) (valueThrough_mem hφ hP₀ A B))
    (valueThrough_mem hφ hP₁ A B) ?_
  unfold valueThrough
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  by_cases hγ : Γ.IsColouring γ
  · rw [h γ hγ, hPP γ hγ]
    ring
  · rw [colourVector_eq_zero A fun h => hγ h.isColouring, specialValue_zero]
    ring

end FoamCat.Sl2
