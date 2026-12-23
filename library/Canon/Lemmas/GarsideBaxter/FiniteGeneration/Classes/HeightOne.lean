import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Classes.PowerClass
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Classes.RowAction
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.HeightOne.RegularQuotient

/-!
# The classes of the central family in the row complex of height one

Let `H` be a quotient of `U(gl)` by the central family, and let the first terms of a two step
extension of `H`-modules consist of polynomials in variables indexed by `m × τ` on which `gl` acts
by rows and whose differential is a derivation on the second index.  For a variable
`b = x (v, u₀)` the cocycle `(D b) ^ p` has, in the direction of `x (l, u₀) ^ p`, the class of the
member `(l, v)`.

## Main statements

* `GarsideBaxter.FiniteGeneration.glMemberClass_eq_spliced`: the comparison.
-/

noncomputable section

universe u

open MvPolynomial CategoryTheory Abelian Limits CentralRegular
open scoped ModuleCat

attribute [local instance 100] LieRing.ofAssociativeRing

namespace GarsideBaxter.FiniteGeneration

variable {k : Type u} [Field k] {m τ : Type} [Fintype m] [DecidableEq m] [Fintype τ]
  {H : Type u} [Ring H] [HopfAlgebra k H] {p : ℕ} [Fact p.Prime] [CharP k p]
  {π : UniversalEnvelopingAlgebra k (Matrix m m k) →ₐ[k] H}
  (hπ : IsQuotientBy (glCentralFamily k m p) π Finset.univ)
  (hι : ∀ A, Bialgebra.counitAlgHom k H (π (UniversalEnvelopingAlgebra.ι k A)) = 0)
  {W J₀ Z J₁ Y : ModuleCat.{u} H}
  {f₁ : W ⟶ J₀} {g₁ : J₀ ⟶ Z} {w₁ : f₁ ≫ g₁ = 0}
  {f₂ : Z ⟶ J₁} {g₂ : J₁ ⟶ Y} {w₂ : f₂ ≫ g₂ = 0}

include hι in
/-- An element of `U(gl)` that the counit kills is killed by the augmentation. -/
theorem lift_zero_apply_one (a : UniversalEnvelopingAlgebra k (Matrix m m k))
    (ha : counitHom (k := k) (π a) = 0) :
    UniversalEnvelopingAlgebra.lift k (0 : Matrix m m k →ₗ⁅k⁆ Module.End k k) a 1 = 0 := by
  have h : (Algebra.lsmul k k k).comp ((Bialgebra.counitAlgHom k H).comp π) =
      UniversalEnvelopingAlgebra.lift k (0 : Matrix m m k →ₗ⁅k⁆ Module.End k k) := by
    refine UniversalEnvelopingAlgebra.hom_ext k (LieHom.ext fun A => ?_)
    simpa using hι A
  rw [← h]
  show Bialgebra.counitAlgHom k H (π a) • (1 : k) = 0
  rw [show Bialgebra.counitAlgHom k H (π a) = 0 from
    (congrArg (Bialgebra.trivialModuleEquiv k H) ha).trans (map_zero _), zero_smul]

include hι in
/-- **The class of the member `(l, v)` in the row complex.** -/
theorem glMemberClass_eq_spliced
    (h₁ : (ShortComplex.mk f₁ g₁ w₁).ShortExact) (h₂ : (ShortComplex.mk f₂ g₂ w₂).ShortExact)
    (D : Derivation k (MvPolynomial (m × τ) k) (MvPolynomial (m × τ) k)) (N : Matrix τ τ k)
    (hDX : ∀ z : m × τ, D (X z) = ∑ w, N w z.2 • X (z.1, w))
    (i₀ : J₀ →ₗ[k] MvPolynomial (m × τ) k) (hi₀ : Function.Injective i₀)
    (hρ₀ : ∀ A x, i₀ (π (UniversalEnvelopingAlgebra.ι k A) • x) = rowAction k m τ A (i₀ x))
    (i₁ : J₁ →ₗ[k] MvPolynomial (m × τ) k) (hi₁ : Function.Injective i₁)
    (hρ₁ : ∀ A x, i₁ (π (UniversalEnvelopingAlgebra.ι k A) • x) = rowAction k m τ A (i₁ x))
    (hd : ∀ x, i₁ (f₂ (g₁ x)) = D (i₀ x)) (v : m) (u₀ : τ)
    (hmem : ∀ a : m, ∃ x, i₀ x = X (v, u₀) ^ (p - 1) * X (a, u₀))
    (j : J₁) (hj : i₁ j = X (v, u₀) ^ (p - 1) * D (X (v, u₀)))
    (c : m → W) (hc : ∀ a, i₀ (f₁ (c a)) = X (a, u₀) ^ p)
    (θ : W ⟶ Bialgebra.trivialModule k H) (l : m)
    (hθ : ∀ a, θ (c a) = if a = l then counitHom (k := k) (1 : H) else 0)
    (u : Bialgebra.trivialModule k H ⟶ Y) (hu : u (counitHom (k := k) (1 : H)) = -g₂ j) :
    (glMemberClass hπ (l, v)).cls =
      (Ext.mk₀ u).comp ((h₂.extClass.comp h₁.extClass (rfl : 1 + 1 = 2)).comp (Ext.mk₀ θ)
        (add_zero 2)) (zero_add 2) := by
  let e : m × m → Matrix m m k := fun w => Matrix.single w.1 w.2 1
  let c' : m × m → W := fun w => if w.2 = v then c w.1 else 0
  have hc' : ∀ w, i₀ (f₁ (c' w)) = rowAction k m τ (e w) (X (v, u₀)) ^ p := fun w => by
    rw [rowAction_single_X]
    show i₀ (f₁ (if w.2 = v then c w.1 else 0)) = (if w.2 = v then X (w.1, u₀) else 0) ^ p
    by_cases h : w.2 = v
    · rw [if_pos h, if_pos h, hc]
    · rw [if_neg h, if_neg h, map_zero, map_zero, zero_pow (Fact.out : p.Prime).ne_zero]
  have key := memberClass_comp_eq_spliced_pow (isRegularFamily_glCentralFamily p) hπ
    (counitHom (k := k) (H := H)) p h₁ h₂ (rowAction k m τ) D (X (v, u₀))
    (fun A => derivation_comm_rowAction_X D N hDX A _) e (fun w => e w ^ p) (fun w => rfl)
    (fun w => by rw [rowAction_pow_X, rowAction_X]) i₀ hi₀ hρ₀ i₁ hi₁ hρ₁ hd
    (fun A => ?_) (lift_zero_apply_one hι) j hj (-u) ?_ θ c' hc' (l, v)
    (fun w hw => ?_) (-𝟙 _) ?_
  · rw [Ext.mk₀_neg, Ext.mk₀_neg, Ext.comp_neg, Ext.neg_comp, Ext.comp_mk₀_id, neg_inj] at key
    exact key
  · have hsum : powCocycle (rowAction k m τ) p (X (v, u₀)) A =
        ∑ a, A a v • (X (v, u₀) ^ (p - 1) * X (a, u₀)) := by
      show X (v, u₀) ^ (p - 1) * rowAction k m τ A (X (v, u₀)) = _
      rw [rowAction_X, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => mul_smul_comm _ _ _
    rw [hsum]
    exact sum_mem fun a _ => Submodule.smul_mem _ _ (hmem a)
  · show g₂ j = -u (counitHom (k := k) (1 : H))
    rw [hu, neg_neg]
  · show θ (if w.2 = v then c w.1 else 0) = 0
    by_cases h : w.2 = v
    · rw [if_pos h, hθ, if_neg fun h' => hw (Prod.ext h' h)]
    · rw [if_neg h, map_zero]
  · show -counitHom (k := k) (1 : H) = -θ (if (l, v).2 = v then c (l, v).1 else 0)
    rw [if_pos rfl, hθ, if_pos rfl]

end GarsideBaxter.FiniteGeneration
