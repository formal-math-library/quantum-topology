import Canon.Algebra.Lie.UniversalEnveloping.Symmetrization.Widening.FurtherChecks
import Canon.Other.Proofs.Lemmas.FiniteType.Weil.SymBijective
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis

/-!
# Symmetrisation in coordinates

Structure constants that are totally antisymmetric and satisfy the Jacobi identity are those of a
Lie algebra in a basis that is orthonormal for an invariant symmetric form.  Their enveloping
algebra is the enveloping algebra of the Lie algebra, polynomials in the basis vectors are the
symmetric algebra, and the symmetrisation of polynomials is the symmetrisation map of the Lie
algebra.

## Main results

* `Published2.Links.MetrisedConstants.exists_iff`
* `Published2.Links.MetrisedConstants.exists_lieAlgebra`
* `Published2.Links.MetrisedConstants.exists_algEquiv_sym`
-/

noncomputable section

open Canon.FiniteType.Weil

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Published2.Links.MetrisedConstants

universe u v

variable {R : Type u} {β : Type v} {L : Type*} [CommRing R] [Fintype β] [LieRing L]
  [LieAlgebra R L]

/-- Totally antisymmetric structure constants make the form with the given orthonormal basis
invariant. -/
theorem toDual_lie [DecidableEq β] (b : Module.Basis β R L) (g : MetrisedConstants R β)
    (hg : ∀ i j, ⁅b i, b j⁆ = ∑ c, g.f i j c • b c) (x y z : L) :
    b.toDual ⁅x, y⁆ z = b.toDual x ⁅y, z⁆ := by
  have h₁ : ∀ i j k, b.toDual ⁅b i, b j⁆ (b k) = b.toDual (b i) ⁅b j, b k⁆ := fun i j k => by
    rw [hg, hg]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      Module.Basis.toDual_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [g.swap_right i k j, g.swap_left k i j, neg_neg, g.swap_right k j i, g.swap_left j k i,
      neg_neg]
  have h₂ : ∀ i j, b.toDual ⁅b i, b j⁆ = b.toDual (b i) ∘ₗ (LieAlgebra.ad R L (b j)) :=
    fun i j => b.ext (h₁ i j)
  have h₃ : ∀ i, LinearMap.flip b.toDual z ∘ₗ (LieAlgebra.ad R L (b i)) =
      -(b.toDual (b i) ∘ₗ (LieAlgebra.ad R L z)) :=
    fun i => b.ext fun j => (LinearMap.congr_fun (h₂ i j) z).trans (by
      simp only [LinearMap.comp_apply, LinearMap.neg_apply, LieAlgebra.ad_apply]
      rw [← lie_skew, map_neg])
  have h₄ : -(LinearMap.flip b.toDual z ∘ₗ (LieAlgebra.ad R L y)) =
      LinearMap.flip b.toDual ⁅y, z⁆ :=
    b.ext fun i => by
      have h := LinearMap.congr_fun (h₃ i) y
      simp only [LinearMap.comp_apply, LinearMap.neg_apply, LieAlgebra.ad_apply,
        LinearMap.flip_apply] at h ⊢
      rw [← lie_skew, map_neg, LinearMap.neg_apply, neg_neg, h, ← lie_skew, map_neg, neg_neg]
  have h := LinearMap.congr_fun h₄ x
  simp only [LinearMap.comp_apply, LinearMap.neg_apply, LieAlgebra.ad_apply,
    LinearMap.flip_apply] at h
  rwa [← lie_skew, map_neg, LinearMap.neg_apply]

/-- The structure constants of a Lie algebra in a basis are totally antisymmetric exactly when the
basis is orthonormal for an invariant symmetric form. -/
theorem exists_iff [DecidableEq β] (b : Module.Basis β R L) :
    (∃ g : MetrisedConstants R β, ∀ i j, ⁅b i, b j⁆ = ∑ c, g.f i j c • b c) ↔
      ∃ B : LinearMap.BilinForm R L, B.IsSymm ∧ (∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆) ∧
        ∀ i j, B (b i) (b j) = if i = j then 1 else 0 := by
  constructor
  · rintro ⟨g, hg⟩
    have hB : ∀ i j, b.toDual (b i) (b j) = if i = j then (1 : R) else 0 := b.toDual_apply
    refine ⟨b.toDual, ⟨fun x y => ?_⟩, toDual_lie b g hg, hB⟩
    have h : b.toDual = (LinearMap.flip b.toDual : LinearMap.BilinForm R L) :=
      b.ext fun i => b.ext fun j => by
        rw [LinearMap.flip_apply, hB, hB]
        simp only [eq_comm]
    exact congrArg (fun F : LinearMap.BilinForm R L => F x y) h
  · rintro ⟨B, hs, hi, ho⟩
    have hc : ∀ x i, B x (b i) = b.repr x i := fun x i => by
      have h := congrArg (fun y => B y (b i)) (b.sum_repr x)
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, ho] at h
      simpa using h.symm
    have hf : ∀ x, ∑ k, B x (b k) • b k = x := fun x => by
      simp only [hc, b.sum_repr]
    refine ⟨⟨fun i j k => B ⁅b i, b j⁆ (b k), fun i j k => ?_, fun i j k => ?_,
      fun i j k l => ?_⟩, fun i j => (hf _).symm⟩
    · rw [← lie_skew, map_neg, LinearMap.neg_apply]
    · rw [hi, ← lie_skew, map_neg, ← hi]
    · have h : ∀ x i l, ∑ k, B x (b k) * B ⁅b k, b i⁆ (b l) = B ⁅x, b i⁆ (b l) := fun x i l => by
        conv_rhs => rw [← hf x]
        simp only [sum_lie, smul_lie, map_sum, map_smul, LinearMap.sum_apply,
          LinearMap.smul_apply, smul_eq_mul]
      have hJ : ⁅⁅b i, b j⁆, b k⁆ + ⁅⁅b j, b k⁆, b i⁆ + ⁅⁅b k, b i⁆, b j⁆ = 0 := by
        have hj := lie_jacobi (b i) (b j) (b k)
        rw [← lie_skew (b i) ⁅b j, b k⁆, ← lie_skew (b j) ⁅b k, b i⁆, ← lie_skew (b k) ⁅b i, b j⁆,
          ← neg_add, ← neg_add, neg_eq_zero] at hj
        rw [← hj]
        abel
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h, h, h, ← LinearMap.add_apply,
        ← LinearMap.add_apply, ← map_add, ← map_add, hJ, map_zero, LinearMap.zero_apply]

/-- A copy of the free module on the index set, for the bracket given by structure constants. -/
def Space (_ : MetrisedConstants R β) : Type max u v :=
  β → R
deriving AddCommGroup, Module R

namespace Space

variable (g : MetrisedConstants R β)

/-- The standard basis. -/
def basis : Module.Basis β R (Space g) :=
  Pi.basisFun R β

/-- The bracket given by structure constants, as a bilinear map. -/
def bracket : Space g →ₗ[R] Module.End R (Space g) :=
  (basis g).constr R fun i => (basis g).constr R fun j => ∑ c, g.f i j c • basis g c

/-- The bracket of two basis vectors. -/
theorem bracket_basis (i j : β) :
    bracket g (basis g i) (basis g j) = ∑ c, g.f i j c • basis g c := by
  rw [bracket, Module.Basis.constr_basis, Module.Basis.constr_basis]

/-- The bracket satisfies the Jacobi identity. -/
theorem bracket_bracket (x y : Space g) :
    bracket g x * bracket g y - bracket g y * bracket g x = bracket g (bracket g x y) := by
  let m := (LinearMap.mul R (Module.End R (Space g))).compl₁₂ (bracket g) (bracket g)
  suffices h : m - m.flip = (bracket g).compr₂ (bracket g) from
    congrArg (fun F : Space g →ₗ[R] Space g →ₗ[R] Module.End R (Space g) => F x y) h
  refine (basis g).ext fun i => (basis g).ext fun j => (basis g).ext fun k => ?_
  show bracket g (basis g i) (bracket g (basis g j) (basis g k)) -
    bracket g (basis g j) (bracket g (basis g i) (basis g k)) =
      bracket g (bracket g (basis g i) (basis g j)) (basis g k)
  simp only [bracket_basis, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun c d => (g.f i k c * g.f j c d) • basis g d),
    Finset.sum_comm (f := fun c d => (g.f i j c * g.f c k d) • basis g d),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← Finset.sum_smul, ← Finset.sum_smul, ← Finset.sum_smul, ← sub_smul]
  congr 1
  rw [← Finset.sum_sub_distrib, ← sub_eq_zero, ← Finset.sum_sub_distrib, ← neg_eq_zero,
    ← Finset.sum_neg_distrib, ← g.jacobi i j k d]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [g.swap_left i c d, g.swap_left i k c, g.swap_left j c d]
  ring

variable [Algebra ℚ R]

/-- The bracket of a vector with itself is zero. -/
theorem bracket_self (x : Space g) : bracket g x x = 0 := by
  have h : bracket g = -(bracket g).flip :=
    (basis g).ext fun i => (basis g).ext fun j => by
      rw [LinearMap.neg_apply, LinearMap.neg_apply, LinearMap.flip_apply, bracket_basis,
        bracket_basis, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun c _ => by rw [g.swap_left, neg_smul]
  have h' : bracket g x x = -bracket g x x :=
    congrArg (fun F : Space g →ₗ[R] Space g →ₗ[R] Space g => F x x) h
  have h2 : algebraMap ℚ R (1 / 2) * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]
    norm_num
  rw [← one_smul R (bracket g x x), ← h2, mul_smul, two_smul, eq_neg_iff_add_eq_zero.1 h',
    smul_zero]

instance : LieRing (Space g) where
  bracket x y := bracket g x y
  add_lie x y z := by rw [map_add, LinearMap.add_apply]
  lie_add x y z := map_add _ _ _
  lie_self := bracket_self g
  leibniz_lie x y z := sub_eq_iff_eq_add.1 (LinearMap.congr_fun (bracket_bracket g x y) z)

instance : LieAlgebra R (Space g) where
  lie_smul _ _ _ := map_smul _ _ _

end Space

/-- Totally antisymmetric structure constants with the Jacobi identity are those of a Lie algebra
in a basis. -/
theorem exists_lieAlgebra [Algebra ℚ R] (g : MetrisedConstants R β) :
    ∃ (L : Type max u v) (_ : LieRing L) (_ : LieAlgebra R L) (b : Module.Basis β R L),
      ∀ i j, ⁅b i, b j⁆ = ∑ c, g.f i j c • b c :=
  ⟨Space g, inferInstance, inferInstance, Space.basis g, Space.bracket_basis g⟩

variable (g : MetrisedConstants R β) (b : Module.Basis β R L)
  (hg : ∀ i j, ⁅b i, b j⁆ = ∑ c, g.f i j c • b c)

include hg in
/-- The enveloping algebra of structure constants is the enveloping algebra of the Lie algebra. -/
theorem exists_algEquiv : ∃ e : g.Env ≃ₐ[R] UniversalEnvelopingAlgebra R L,
    ∀ i, e (g.gen i) = UniversalEnvelopingAlgebra.ι R (b i) := by
  let F : g.Env →ₐ[R] UniversalEnvelopingAlgebra R L :=
    g.envLift (fun i => UniversalEnvelopingAlgebra.ι R (b i)) fun i j => by
      simp only [← map_smul, ← map_sum, ← hg, LieHom.map_lie, LieRing.of_associative_ring_bracket]
      abel
  have hF : ∀ i, F (g.gen i) = UniversalEnvelopingAlgebra.ι R (b i) := g.envLift_gen _ _
  have hφ : ∀ x y, b.constr R g.gen ⁅x, y⁆ = b.constr R g.gen x * b.constr R g.gen y -
      b.constr R g.gen y * b.constr R g.gen x := fun x y => by
    let m := (LinearMap.mul R g.Env).compl₁₂ (b.constr R g.gen) (b.constr R g.gen)
    suffices h : (LieAlgebra.ad R L : L →ₗ[R] Module.End R L).compr₂ (b.constr R g.gen) =
        m - m.flip from congrArg (fun F : L →ₗ[R] L →ₗ[R] g.Env => F x y) h
    refine b.ext fun i => b.ext fun j => ?_
    show b.constr R g.gen ⁅b i, b j⁆ = b.constr R g.gen (b i) * b.constr R g.gen (b j) -
      b.constr R g.gen (b j) * b.constr R g.gen (b i)
    rw [hg, b.constr_basis, b.constr_basis, g.gen_mul_gen, add_sub_cancel_left]
    simp only [map_sum, map_smul, b.constr_basis]
  let G : UniversalEnvelopingAlgebra R L →ₐ[R] g.Env :=
    UniversalEnvelopingAlgebra.lift R { b.constr R g.gen with map_lie' := hφ _ _ }
  have hG : ∀ i, G (UniversalEnvelopingAlgebra.ι R (b i)) = g.gen i := fun i =>
    (UniversalEnvelopingAlgebra.lift_ι_apply R _ _).trans (b.constr_basis R g.gen i)
  refine ⟨AlgEquiv.ofAlgHom F G ?_ ?_, hF⟩
  · refine UniversalEnvelopingAlgebra.hom_ext R (LieHom.ext fun x => ?_)
    have h : F.toLinearMap ∘ₗ G.toLinearMap ∘ₗ (UniversalEnvelopingAlgebra.ι R : L →ₗ⁅R⁆ _) =
        ((UniversalEnvelopingAlgebra.ι R : L →ₗ⁅R⁆ _) : L →ₗ[R] UniversalEnvelopingAlgebra R L) :=
      b.ext fun i => (congrArg F (hG i)).trans (hF i)
    exact LinearMap.congr_fun h x
  · refine RingQuot.ringQuot_ext' R _ _ (FreeAlgebra.hom_ext (funext fun i => ?_))
    exact (congrArg G (hF i)).trans (hG i)

omit [Fintype β] in
/-- An exponent is the sum of the exponents of the variables of a word. -/
theorem exists_eq_sum_single (m : β →₀ ℕ) :
    ∃ (k : ℕ) (a : Fin k → β), m = ∑ i, Finsupp.single (a i) 1 := by
  induction m using Finsupp.induction_linear with
  | zero => exact ⟨0, Fin.elim0, rfl⟩
  | add m n hm hn =>
    obtain ⟨k, a, rfl⟩ := hm
    obtain ⟨l, c, rfl⟩ := hn
    exact ⟨k + l, Fin.append a c, by simp [Fin.sum_univ_add]⟩
  | single i n => exact ⟨n, fun _ => i, by simp⟩

variable [Algebra ℚ R] [DecidableEq β]

include hg in
/-- Symmetrisation of polynomials in a basis is the symmetrisation map of the Lie algebra. -/
theorem exists_algEquiv_sym : ∃ e : g.Env ≃ₐ[R] UniversalEnvelopingAlgebra R L,
    (∀ i, e (g.gen i) = UniversalEnvelopingAlgebra.ι R (b i)) ∧
      ∀ p, e (g.sym p) = UniversalEnvelopingAlgebra.symmetrization R L
        ((SymmetricAlgebra.equivMvPolynomial b).symm p) := by
  obtain ⟨e, he⟩ := exists_algEquiv g b hg
  refine ⟨e, he, fun p => ?_⟩
  suffices h : e.toLinearMap ∘ₗ g.sym = UniversalEnvelopingAlgebra.symmetrization R L ∘ₗ
      (SymmetricAlgebra.equivMvPolynomial b).symm.toLinearMap from LinearMap.congr_fun h p
  refine (MvPolynomial.basisMonomials β R).ext fun m => ?_
  obtain ⟨k, a, ha⟩ : ∃ (k : ℕ) (a : Fin k → β),
      MvPolynomial.basisMonomials β R m = ∏ i, MvPolynomial.X (a i) := by
    obtain ⟨k, a, rfl⟩ := exists_eq_sum_single m
    exact ⟨k, a, (MetrisedConstants.prod_X_eq_monomial a).symm⟩
  rw [ha]
  have hk : algebraMap ℚ R (k.factorial : ℚ)⁻¹ * (k.factorial : R) = 1 := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul, inv_mul_cancel₀ (by positivity), map_one]
  have h₁ : e (g.sym (∏ i, MvPolynomial.X (a i))) = algebraMap ℚ R (k.factorial : ℚ)⁻¹ •
      ∑ σ : Equiv.Perm (Fin k),
        (List.ofFn fun i => UniversalEnvelopingAlgebra.ι R (b (a (σ i)))).prod := by
    rw [← one_smul R (g.sym _), ← hk, mul_smul, g.factorial_nsmul_sym_prod_X, map_smul, map_sum]
    simp only [map_list_prod, List.map_ofFn, Function.comp_def, he]
  refine h₁.trans (Eq.trans ?_ (congrArg (UniversalEnvelopingAlgebra.symmetrization R L)
    (map_prod (SymmetricAlgebra.equivMvPolynomial b).symm _ _).symm))
  simp only [SymmetricAlgebra.equivMvPolynomial_symm_X]
  exact (UniversalEnvelopingAlgebra.FurtherChecks.symmetrization_prod_ι R L k fun i => b (a i)).symm

end Published2.Links.MetrisedConstants
