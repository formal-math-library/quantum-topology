import Canon.Lemmas.Links2.LocalCoefficients.Subdivision
import Canon.Published2.LocalCoefficients.Trivial

/-!
# Subdivision with constant coefficients

The isomorphism `trivialIso` between the chains with coefficients in the constant system of the ring
and the singular chains commutes with barycentric subdivision and with its homotopy to the identity.

## Main definitions

* `Published2.LocalCoefficients.trivialEquiv R X n`: the isomorphism `trivialIso` in degree `n`.
-/

universe u v

open CategoryTheory Opposite Simplicial

noncomputable section

namespace Published2.LocalCoefficients

open LinearChain

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X] {n m : ℕ}

variable (R X) in
/-- The isomorphism from the chains with coefficients in the constant system of the ring to the
singular chains, in degree `n`. -/
def trivialEquiv (n : ℕ) : Chain (constant X (ModuleCat.of R R)) n ≃ₗ[R]
    ((TopCat.singularChainComplexOver R).obj (TopCat.of X)).X n :=
  constantEquiv (ModuleCat.of R R) n ≪≫ₗ TensorProduct.rid R _

/-- In each degree the isomorphism of chain complexes is `trivialEquiv`. -/
theorem trivialIso_hom_f (n : ℕ) (c : Chain (constant X (ModuleCat.of R R)) n) :
    (trivialIso R X).hom.f n c = trivialEquiv R X n c :=
  rfl

open scoped Classical in
/-- The isomorphism on a simplex with a coefficient. -/
theorem trivialEquiv_single (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) (a : R) :
    trivialEquiv R X n (DFinsupp.single σ a) =
      a • pushforward R (convex_stdSimplex ℝ _) σ n (identity n) := by
  have h' := SingularChain.pushforward_identity R (((TopCat.of X).toSSetObjEquiv (op ⦋n⦌)).symm σ)
  rw [Equiv.apply_symm_apply] at h'
  rw [trivialEquiv, LinearEquiv.trans_apply, constantEquiv_single, h']
  exact TensorProduct.rid_tmul _ _

open scoped Classical in
/-- The isomorphism on the image of a linear chain under a simplex with a coefficient. -/
theorem trivialEquiv_alongChain (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) (a : R)
    (c : LinearChain (stdSimplex ℝ (Fin (n + 1))) m) :
    trivialEquiv R X m (alongChain (constant X (ModuleCat.of R R)) c (DFinsupp.single σ a)) =
      a • pushforward R (convex_stdSimplex ℝ _) σ m c := by
  induction c using Finsupp.induction_linear with
  | zero => simp only [map_zero, LinearMap.zero_apply, smul_zero]
  | add c c' h h' => simp only [map_add, LinearMap.add_apply, h, h', smul_add]
  | single w k =>
    rw [← mul_one k, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul, LinearMap.smul_apply,
      map_zsmul, alongChain_single, smul_comm]
    refine congrArg (k • ·) ((congrArg (trivialEquiv R X m)
      (along_single (constant X (ModuleCat.of R R)) _ σ a)).trans
        ((trivialEquiv_single _ a).trans ?_))
    rw [pushforward_comp_simplex, map_simplex_identity]

/-- The isomorphism commutes with subdivision. -/
theorem trivialEquiv_subdivision (c : Chain (constant X (ModuleCat.of R R)) n) :
    trivialEquiv R X n (subdivision _ n c) =
      SingularChain.subdivision R X n (trivialEquiv R X n c) := by
  classical
  refine LinearMap.congr_fun (f := (trivialEquiv R X n).toLinearMap ∘ₗ subdivision _ n)
    (g := SingularChain.subdivision R X n ∘ₗ (trivialEquiv R X n).toLinearMap)
    (DFinsupp.lhom_ext fun σ (a : R) => ?_) c
  exact (trivialEquiv_alongChain σ a _).trans ((congrArg (a • ·)
    (SingularChain.subdivision_pushforward R _ σ _).symm).trans ((map_smul _ a _).symm.trans
      (congrArg (SingularChain.subdivision R X n) (trivialEquiv_single σ a).symm)))

/-- The isomorphism commutes with the homotopy `T`. -/
theorem trivialEquiv_subdivisionHomotopy (c : Chain (constant X (ModuleCat.of R R)) n) :
    trivialEquiv R X (n + 1) (subdivisionHomotopy _ n c) =
      SingularChain.subdivisionHomotopy R X n (trivialEquiv R X n c) := by
  classical
  refine LinearMap.congr_fun (f := (trivialEquiv R X (n + 1)).toLinearMap ∘ₗ subdivisionHomotopy _ n)
    (g := SingularChain.subdivisionHomotopy R X n ∘ₗ (trivialEquiv R X n).toLinearMap)
    (DFinsupp.lhom_ext fun σ (a : R) => ?_) c
  exact (trivialEquiv_alongChain σ a _).trans ((congrArg (a • ·)
    (SingularChain.subdivisionHomotopy_pushforward R _ σ _).symm).trans ((map_smul _ a _).symm.trans
      (congrArg (SingularChain.subdivisionHomotopy R X n) (trivialEquiv_single σ a).symm)))

end Published2.LocalCoefficients
