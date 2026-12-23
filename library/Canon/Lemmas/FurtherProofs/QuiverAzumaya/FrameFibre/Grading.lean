/-
Homogeneous bases of the fibres of the quantised quiver algebra.
-/
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.FrameDegree

/-!
# Homogeneous bases of graded fibres

Let a fibre of the quantised quiver algebra over a ring of polynomials be graded, the matrices of
the arrows having the degrees `letterDegree`.  Then it is spanned by the homogeneous products of a
monomial of the polynomials and a sorted monomial in the entries of the matrices.  So its degrees
are bounded from below and its parts are finite-dimensional.

* `FurtherProofs.QuiverAzumaya.IsFibre.le_span`: the basis.
* `FurtherProofs.QuiverAzumaya.IsFibre.eq_bot_of_lt`: there are no elements of low degree.
* `FurtherProofs.QuiverAzumaya.IsFibre.finiteDimensional`: the parts are finite-dimensional.
-/

noncomputable section

open QuantumGroup SourceTargetQuiver FurtherTheory.QuiverAzumaya
open MvPolynomial (X C)

namespace FurtherProofs.QuiverAzumaya

variable {P : SourceTargetQuiver.{0, 0}} [DecidableEq P.I₀] [Fintype P.I₁] [LinearOrder P.I₁]
  {d : P.I₀ → ℕ} {q : ℂˣ} {ℓ : ℕ} {hℓ : Odd ℓ} {hℓ1 : 1 < ℓ} {hq : IsPrimitiveRoot (q : ℂ) ℓ}

/-- The complex scalars act on a fibre through the ring of the point. -/
theorem IsFibre.isScalarTower {T B : Type} [CommRing T] [Algebra ℂ T] [Ring B] [Algebra ℂ B]
    [Algebra T B] {y : FramedCoordinateRing ℂ P d →ₐ[ℂ] T}
    {j : DetLocalizedQuantumQuiverAlgebra q P d →ₐ[ℂ] B} (h : IsFibre hℓ hℓ1 hq y j) :
    IsScalarTower ℂ T B :=
  .of_algebraMap_eq fun r => by
    simpa using h.frobenius (algebraMap ℂ (FramedCoordinateRing ℂ P d) r)

variable {κ : Type} {f : κ → P.I₁}

omit [DecidableEq P.I₀] [LinearOrder P.I₁] in
/-- The degree at `c` of the sorted monomial with given exponents. -/
theorem sum_smul_letterDegree_apply (M : P.Entry d → ℕ) (c : κ) :
    (∑ e, M e • letterDegree f e.1) c =
      (∑ u, M ⟨.inl (f c), u⟩ : ℕ) - (∑ u, M ⟨.inr (f c), u⟩ : ℕ) := by
  classical
  have h : ∀ z : P.I₁ ⊕ P.I₁,
      ∑ e : P.Entry d, (M e : ℤ) * (if e.1 = z then 1 else 0) = (∑ u, M ⟨z, u⟩ : ℕ) := fun z => by
    rw [Fintype.sum_sigma, Finset.sum_eq_single_of_mem z (Finset.mem_univ z) fun x _ hx =>
      Finset.sum_eq_zero fun u _ => by rw [if_neg hx, mul_zero]]
    simp
  rw [← h, ← h, ← Finset.sum_sub_distrib, Finset.sum_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Pi.smul_apply, nsmul_eq_mul, ← mul_sub]
  congr

omit [DecidableEq P.I₀] [LinearOrder P.I₁] in
/-- The degrees of the sorted monomials with exponents below `ℓ` are bounded. -/
theorem abs_sum_smul_letterDegree_le (m : P.Entry d → Fin ℓ) (c : κ) :
    |(∑ e, (m e : ℕ) • letterDegree f e.1) c| ≤
      (d (P.s (f c)) * d (P.t (f c)) * (ℓ - 1 : ℕ) : ℤ) := by
  have h : ∀ x, ∑ u, (m ⟨x, u⟩ : ℕ) ≤ d (P.doubledSource x) * d (P.doubledTarget x) * (ℓ - 1) :=
    fun x => (Finset.sum_le_card_nsmul _ _ (ℓ - 1) fun u _ => by omega).trans_eq (by simp)
  have h₁ : _ ≤ d (P.s (f c)) * d (P.t (f c)) * (ℓ - 1) := h (.inl (f c))
  have h₂ : _ ≤ d (P.t (f c)) * d (P.s (f c)) * (ℓ - 1) := h (.inr (f c))
  rw [mul_comm (d (P.t (f c)))] at h₂
  rw [sum_smul_letterDegree_apply, abs_le, ← Nat.cast_mul, ← Nat.cast_mul]
  constructor <;> omega

variable [Fintype κ] [DecidableEq κ] {B : Type} [Ring B] [Algebra ℂ B]
  {j : DetLocalizedQuantumQuiverAlgebra q P d →ₐ[ℂ] B} {𝒜 : (κ → ℤ) → Submodule ℂ B}
  [GradedAlgebra 𝒜]

variable [Algebra (MvPolynomial (FramePlace d f) ℂ) B]
  {y : FramedCoordinateRing ℂ P d →ₐ[ℂ] MvPolynomial (FramePlace d f) ℂ}

omit [DecidableEq P.I₀] [Fintype P.I₁] [LinearOrder P.I₁] [GradedAlgebra 𝒜] in
/-- The monomials of the ring of polynomials are homogeneous. -/
theorem algebraMap_monomial_mem [SetLike.GradedMonoid 𝒜]
    (h₂ : ∀ u : FramePlace d f,
      algebraMap (MvPolynomial (FramePlace d f) ℂ) B (X u) ∈ 𝒜 (Pi.single u.1 (ℓ : ℤ)))
    (γ : FramePlace d f →₀ ℕ) :
    algebraMap (MvPolynomial (FramePlace d f) ℂ) B (MvPolynomial.monomial γ 1) ∈
      𝒜 (∑ u, γ u • Pi.single u.1 (ℓ : ℤ)) := by
  induction γ using Finsupp.induction_linear with
  | zero => simpa using SetLike.one_mem_graded 𝒜
  | add γ γ' h h' =>
    have := SetLike.mul_mem_graded h h'
    simpa [← map_mul, MvPolynomial.monomial_mul, add_smul, Finset.sum_add_distrib] using this
  | single u n =>
    have := SetLike.pow_mem_graded n (h₂ u)
    rw [← map_pow, MvPolynomial.X_pow_eq_monomial] at this
    convert this
    rw [Fintype.sum_eq_single u]
    · simp
    · intro u' hu
      simp [Finsupp.single_eq_of_ne hu]

/-- **The homogeneous basis**: the elements of degree `g` are combinations of products of this
degree of a monomial of the polynomials and a sorted monomial. -/
theorem IsFibre.le_span (h : IsFibre hℓ hℓ1 hq y j)
    (h₁ : ∀ x i k, j (DetLocalizedQuantumQuiverAlgebra.gen q P d x i k) ∈ 𝒜 (letterDegree f x))
    (h₂ : ∀ u : FramePlace d f,
      algebraMap (MvPolynomial (FramePlace d f) ℂ) B (X u) ∈ 𝒜 (Pi.single u.1 (ℓ : ℤ)))
    (g : κ → ℤ) :
    𝒜 g ≤ Submodule.span ℂ {w | ∃ (γ : FramePlace d f →₀ ℕ) (m : P.Entry d → Fin ℓ),
      w = algebraMap (MvPolynomial (FramePlace d f) ℂ) B (MvPolynomial.monomial γ 1) *
        j (monomial (DetLocalizedQuantumQuiverAlgebra.gen q P d) fun e => (m e : ℕ)) ∧
      g = ∑ u, γ u • Pi.single u.1 (ℓ : ℤ) + ∑ e, (m e : ℕ) • letterDegree f e.1} := by
  intro b hb
  have := h.isScalarTower
  suffices H : GradedAlgebra.proj 𝒜 g b ∈ Submodule.span ℂ
      {w | ∃ (γ : FramePlace d f →₀ ℕ) (m : P.Entry d → Fin ℓ),
        w = algebraMap (MvPolynomial (FramePlace d f) ℂ) B (MvPolynomial.monomial γ 1) *
          j (monomial (DetLocalizedQuantumQuiverAlgebra.gen q P d) fun e => (m e : ℕ)) ∧
        g = ∑ u, γ u • Pi.single u.1 (ℓ : ℤ) + ∑ e, (m e : ℕ) • letterDegree f e.1} by
    rwa [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_same 𝒜 hb] at H
  have hb' : b ∈ Submodule.span (MvPolynomial (FramePlace d f) ℂ) (Set.range fun
      m : P.Entry d → Fin ℓ => j (monomial (DetLocalizedQuantumQuiverAlgebra.gen q P d) fun e =>
        (m e : ℕ))) := h.span ▸ Submodule.mem_top
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hb'
  rw [map_sum]
  refine Submodule.sum_mem _ fun m _ => ?_
  induction c m using MvPolynomial.induction_on' with
  | add p p' hp hp' =>
    rw [add_smul, map_add]
    exact add_mem hp hp'
  | monomial γ a =>
    have hw := SetLike.mul_mem_graded (algebraMap_monomial_mem h₂ γ)
      (map_monomial_mem h₁ fun e => (m e : ℕ))
    rw [← mul_one a, ← smul_eq_mul, ← MvPolynomial.smul_monomial, smul_assoc, map_smul]
    refine Submodule.smul_mem _ a ?_
    rw [Algebra.smul_def]
    rcases eq_or_ne g (∑ u, γ u • Pi.single u.1 (ℓ : ℤ) + ∑ e, (m e : ℕ) • letterDegree f e.1)
      with rfl | hg
    · rw [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_same 𝒜 hw]
      exact Submodule.subset_span ⟨γ, m, rfl, rfl⟩
    · rw [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_ne 𝒜 hw hg.symm]
      exact zero_mem _

/-- There are no elements below the lowest degree. -/
theorem IsFibre.eq_bot_of_lt (h : IsFibre hℓ hℓ1 hq y j)
    (h₁ : ∀ x i k, j (DetLocalizedQuantumQuiverAlgebra.gen q P d x i k) ∈ 𝒜 (letterDegree f x))
    (h₂ : ∀ u : FramePlace d f,
      algebraMap (MvPolynomial (FramePlace d f) ℂ) B (X u) ∈ 𝒜 (Pi.single u.1 (ℓ : ℤ)))
    {g : κ → ℤ} {c : κ} (hg : g c < -(d (P.s (f c)) * d (P.t (f c)) * (ℓ - 1 : ℕ) : ℤ)) :
    𝒜 g = ⊥ := by
  refine eq_bot_iff.2 ((h.le_span h₁ h₂ g).trans (Submodule.span_le.2 ?_))
  rintro _ ⟨γ, m, -, rfl⟩
  have h₀ := (abs_le.1 (abs_sum_smul_letterDegree_le (f := f) m c)).1
  refine absurd hg (not_lt.2 (h₀.trans ?_))
  rw [Pi.add_apply, le_add_iff_nonneg_left, Finset.sum_apply]
  refine Finset.sum_nonneg fun u _ => ?_
  rw [Pi.smul_apply, Pi.single_apply]
  positivity

/-- The reverse of `f c` kills the elements of the lowest degree at `c`. -/
theorem IsFibre.gen_mul_eq_zero (h : IsFibre hℓ hℓ1 hq y j)
    (h₁ : ∀ x i k, j (DetLocalizedQuantumQuiverAlgebra.gen q P d x i k) ∈ 𝒜 (letterDegree f x))
    (h₂ : ∀ u : FramePlace d f,
      algebraMap (MvPolynomial (FramePlace d f) ℂ) B (X u) ∈ 𝒜 (Pi.single u.1 (ℓ : ℤ)))
    {g : κ → ℤ} {c : κ} (hg : g c = -(d (P.s (f c)) * d (P.t (f c)) * (ℓ - 1 : ℕ) : ℤ)) {w : B}
    (hw : w ∈ 𝒜 g) (i k) :
    j (DetLocalizedQuantumQuiverAlgebra.gen q P d (.inr (f c)) i k) * w = 0 := by
  have := SetLike.mul_mem_graded (h₁ (.inr (f c)) i k) hw
  rwa [h.eq_bot_of_lt h₁ h₂ (c := c), Submodule.mem_bot] at this
  simp [letterDegree, hg]

/-- The parts of given degrees are finite-dimensional. -/
theorem IsFibre.finiteDimensional (h : IsFibre hℓ hℓ1 hq y j)
    (h₁ : ∀ x i k, j (DetLocalizedQuantumQuiverAlgebra.gen q P d x i k) ∈ 𝒜 (letterDegree f x))
    (h₂ : ∀ u : FramePlace d f,
      algebraMap (MvPolynomial (FramePlace d f) ℂ) B (X u) ∈ 𝒜 (Pi.single u.1 (ℓ : ℤ)))
    (g : κ → ℤ) : FiniteDimensional ℂ (𝒜 g) := by
  let N : ℕ := ∑ c, (g c + d (P.s (f c)) * d (P.t (f c)) * (ℓ - 1 : ℕ)).toNat
  let S : Set ((FramePlace d f →₀ ℕ) × (P.Entry d → Fin ℓ)) :=
    Set.Iic (Finsupp.equivFunOnFinite.symm fun _ => N) ×ˢ Set.univ
  have hS : S.Finite := (Set.finite_Iic _).prod Set.finite_univ
  let w : (FramePlace d f →₀ ℕ) × (P.Entry d → Fin ℓ) → B := fun p =>
    algebraMap (MvPolynomial (FramePlace d f) ℂ) B (MvPolynomial.monomial p.1 1) *
      j (monomial (DetLocalizedQuantumQuiverAlgebra.gen q P d) fun e => (p.2 e : ℕ))
  have := FiniteDimensional.span_of_finite ℂ (hS.image w)
  refine Submodule.finiteDimensional_of_le
    ((h.le_span h₁ h₂ g).trans (Submodule.span_mono (t := w '' S) ?_))
  rintro _ ⟨γ, m, rfl, hg⟩
  refine ⟨(γ, m), ⟨fun u => ?_, Set.mem_univ _⟩, rfl⟩
  have h₃ := (abs_le.1 (abs_sum_smul_letterDegree_le (f := f) m u.1)).1
  have h₄ : (γ u : ℤ) ≤ (∑ u, γ u • Pi.single u.1 (ℓ : ℤ) : κ → ℤ) u.1 := by
    rw [Finset.sum_apply]
    refine le_trans ?_ (Finset.single_le_sum (fun u' _ => ?_) (Finset.mem_univ u))
    · rw [Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul]
      exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hℓ.pos)
    · rw [Pi.smul_apply, Pi.single_apply]
      positivity
  have h₅ : (g u.1 + d (P.s (f u.1)) * d (P.t (f u.1)) * (ℓ - 1 : ℕ)).toNat ≤ N :=
    Finset.single_le_sum (f := fun c => (g c + d (P.s (f c)) * d (P.t (f c)) * (ℓ - 1 : ℕ)).toNat)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ u.1)
  have h₆ := congrFun hg u.1
  rw [Pi.add_apply] at h₆
  change γ u ≤ N
  omega

end FurtherProofs.QuiverAzumaya

end
