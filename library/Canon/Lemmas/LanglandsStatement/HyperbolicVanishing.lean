import Canon.Lemmas.LanglandsStatement.DualityVanishing
import Canon.Lemmas.LanglandsStatement.StandardEigen

/-!
# Hyperbolic localisation of monodromic modules on a vector space, in the form of vanishing

On affine space with a torus of dimension one acting by non-zero weights, let `M` be a monodromic
module with a resolution by finitely generated projectives of length `n` whose dual resolves a
right module `M'`, the dual of `M`. If `M'` has no `Ext` in degree `q` into the transposed standard
module of the repelling subspace, then `M` has no `Ext` in degree `n - q` into the standard module
of the attracting one. As these `Ext` groups are, up to duality and shift, the compactly supported
de Rham cohomologies on the two subspaces, an upper bound for the dual on the repelling side is a
lower bound on the attracting side.

## Main results

* `Monodromic.Weyl.subsingleton_ext_attracting`: the vanishing.
-/

noncomputable section

open MvPolynomial MulOpposite CategoryTheory Abelian Limits

universe u v

namespace Monodromic.Weyl

variable {k : Type u} [Field k] {ι : Type v} [Fintype ι] {a : ι → ℤ}

variable (k a) in
/-- The transposed standard module of the repelling subspace. -/
private abbrev Wrep : ModuleCat.{max u v} (WeylAlgebra k ι)ᵐᵒᵖ :=
  transposedModule (k := k) fun i => !attracting a i

/-- The vector space structure of the transposed standard module. -/
local instance : Module k (Wrep k a) := inferInstanceAs (Module k (MvPolynomial ι k))

/-- Scalars act on the transposed standard module through the algebra. -/
local instance : IsScalarTower k (WeylAlgebra k ι)ᵐᵒᵖ (Wrep k a) where
  smul_assoc c b x := by
    let f := (standardAction (k := k) (fun i => !attracting a i)).comp
      (WeylAlgebra.principalAntiautomorphism k ι).toAlgHom
    exact LinearMap.congr_fun (map_smul f c b) (show MvPolynomial ι k from x)

/-- A monodromic module has no `Ext` into the attracting standard module in the degree complementary
to one in which its dual has none into the repelling one. -/
theorem subsingleton_ext_attracting [CharZero k] [Nonempty ι] (ha : ∀ i, a i ≠ 0)
    {M : ModuleCat.{max u v} (WeylAlgebra k ι)}
    (hM : IsMonodromic k (euler fun i => (a i : k)) M) (R : ProjectiveResolution M)
    {M' : ModuleCat.{max u v} (WeylAlgebra k ι)ᵐᵒᵖ} (R' : ProjectiveResolution M') {n : ℕ}
    (θ : ∀ p q : ℕ, p + q = n →
      (R'.complex.X q ≃ₗ[(WeylAlgebra k ι)ᵐᵒᵖ] (R.complex.X p →ₗ[WeylAlgebra k ι] WeylAlgebra k ι)))
    (hθ : ∀ (p q : ℕ) (h : p + (q + 1) = n) (h' : p + 1 + q = n) (x : R'.complex.X (q + 1)),
      θ (p + 1) q h' ((R'.complex.d (q + 1) q).hom x) =
        dualPrecomp (R.complex.d (p + 1) p).hom (θ p (q + 1) h x))
    [∀ p, Module.Finite (WeylAlgebra k ι) (R.complex.X p)]
    (hzero : IsZero (R'.complex.X (n + 1))) {p q : ℕ} (hpq : p + q = n)
    [Subsingleton (Ext M' (Wrep k a) q)] :
    Subsingleton (Ext M (standardModule (k := k) (attracting a)) p) := by
  have : Subsingleton (Ext M (dualModule (k := k) fun i => !attracting a i) p) :=
    subsingleton_ext_of_dual (k := k) (W := Wrep k a) R R' θ hθ hzero (AddEquiv.refl _)
      (fun _ _ _ => rfl) hpq
  exact subsingleton_ext_standardModule a ha hM p

end Monodromic.Weyl
