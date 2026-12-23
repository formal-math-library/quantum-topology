import Canon.Lemmas.Homology.ExtExternalProduct
import Canon.Lemmas.Homology.ExtInterchange

/-!
# Symmetry of the external product of extensions

The external product of an exact bifunctor `B` is, up to the sign `(-1)^{pq}`, that of `B.flip`.
Hence precomposition in the second variable commutes with it up to sign, the sum of two classes
of even degree acts on it as a derivation, and bijectivity statements about one variable give
those about the other.

* `ExtExternal.pairing_flip`, `ExtExternal.pairing_precomp_right`: the sign rules.
* `ExtExternal.pairing_derivation`: classes pulled back from the factors act as a derivation.
* `ExtExternal.bijective_product_flip`: passage between the two variables.
-/

universe w₁ w₂ w₃ t v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Limits Abelian
open scoped DirectSum TensorProduct

noncomputable section

namespace ExtExternal

variable {k : Type t} [Field k] {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [Linear k C₁]
  [HasExt.{w₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [Linear k C₂] [HasExt.{w₂} C₂]
  {D : Type u₃} [Category.{v₃} D] [Abelian D] [Linear k D] [HasExt.{w₃} D]
  (B : C₁ ⥤ C₂ ⥤ D) [∀ X, (B.obj X).Additive] [∀ X, (B.obj X).Linear k]
  [∀ X, PreservesFiniteLimits (B.obj X)] [∀ X, PreservesFiniteColimits (B.obj X)]
  [∀ Y, (B.flip.obj Y).Additive] [∀ Y, (B.flip.obj Y).Linear k]
  [∀ Y, PreservesFiniteLimits (B.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B.flip.obj Y)]

instance additive_flip_flip (X : C₁) : (B.flip.flip.obj X).Additive :=
  inferInstanceAs (B.obj X).Additive

instance linear_flip_flip (X : C₁) : (B.flip.flip.obj X).Linear k :=
  inferInstanceAs ((B.obj X).Linear k)

instance preservesFiniteLimits_flip_flip (X : C₁) : PreservesFiniteLimits (B.flip.flip.obj X) :=
  inferInstanceAs (PreservesFiniteLimits (B.obj X))

instance preservesFiniteColimits_flip_flip (X : C₁) :
    PreservesFiniteColimits (B.flip.flip.obj X) :=
  inferInstanceAs (PreservesFiniteColimits (B.obj X))

/-- A class in the first variable, on the values of `B` at an object. -/
def ofLeft {X X' : C₁} {j : ℕ} (e : Ext.{w₁} X X' j) (Y : C₂) :
    Ext.{w₃} ((B.obj X).obj Y) ((B.obj X').obj Y) j :=
  e.mapExactFunctor (B.flip.obj Y)

variable [EnoughInjectives C₁] [EnoughInjectives C₂]

/-- The external product for the flipped bifunctor differs by the sign of the degrees. -/
theorem pairing_flip {X X' : C₁} {Y Y' : C₂} {p q n : ℕ} (h : p + q = n) (h' : q + p = n)
    (a : Ext.{w₁} X X' p) (b : Ext.{w₂} Y Y' q) :
    pairing (k := k) B h a b = (-1 : ℤ) ^ (p * q) • pairing (k := k) B.flip h' b a :=
  interchange B h a b

/-- Precomposition in the second variable commutes with the product up to sign. -/
theorem pairing_precomp_right {X X' : C₁} {Y₁ Y Y' : C₂} {j p q q' n n' : ℕ} (hq : j + q = q')
    (h : p + q = n) (h' : p + q' = n') (a : Ext.{w₁} X X' p) (e : Ext.{w₂} Y₁ Y j)
    (b : Ext.{w₂} Y Y' q) :
    pairing (k := k) B h' a (e.comp b hq) =
      (-1 : ℤ) ^ (p * j) •
        (e.mapExactFunctor (B.obj X)).comp (pairing (k := k) B h a b) (by omega) := by
  simp only [pairing_apply, Ext.mapExactFunctor_comp]
  rw [← Ext.comp_assoc _ _ _ (add_comm p j) hq (by omega), interchange B (add_comm p j) a e,
    zsmul_comp, Ext.comp_assoc _ _ _ _ h (by omega)]

/-- A sum of classes of the same even degree in the two variables acts on the product by the
Leibniz rule. -/
theorem pairing_derivation {X X' : C₁} {Y Y' : C₂} {j p q n p' q' n' : ℕ} (hj : Even j)
    (hp : j + p = p') (hq : j + q = q') (h : p + q = n) (h₁ : p' + q = n') (h₂ : p + q' = n')
    (e₁ : Ext.{w₁} X X j) (e₂ : Ext.{w₂} Y Y j) (a : Ext.{w₁} X X' p) (b : Ext.{w₂} Y Y' q) :
    (ofLeft B e₁ Y + e₂.mapExactFunctor (B.obj X)).comp
        (pairing (k := k) B h a b) (by omega) =
      pairing (k := k) B h₁ (e₁.comp a hp) b + pairing (k := k) B h₂ a (e₂.comp b hq) := by
  rw [pairing_precomp B hp h h₁, pairing_precomp_right B hq h h₂, Even.neg_one_pow (hj.mul_left p),
    one_smul]
  exact Ext.add_comp _ _ _ _

/-- The exchange of the two degrees. -/
def swapIndex {n : ℕ} (pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n}) :
    {pq : ℕ × ℕ // pq.1 + pq.2 = n} :=
  ⟨(pq.1.2, pq.1.1), (add_comm _ _).trans pq.2⟩

/-- The signed exchange of the factors of the graded tensor product. -/
def swap (X X' : C₁) (Y Y' : C₂) (n : ℕ) :
    Total.{w₁, w₂} (k := k) X' Y Y' X n →ₗ[k] Total.{w₂, w₁} (k := k) Y' X X' Y n :=
  DirectSum.toModule k _ _ fun pq => (-1 : ℤ) ^ (pq.1.1 * pq.1.2) •
    (DirectSum.lof k _ (fun pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n} =>
      Ext.{w₂} Y Y' pq.1.1 ⊗[k] Ext.{w₁} X X' pq.1.2) (swapIndex pq) ∘ₗ
        (TensorProduct.comm k _ _).toLinearMap)

omit [EnoughInjectives C₁] [EnoughInjectives C₂] in
/-- The exchange on a pure tensor. -/
theorem swap_lof (X X' : C₁) (Y Y' : C₂) (n : ℕ) (pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n})
    (a : Ext.{w₁} X X' pq.1.1) (b : Ext.{w₂} Y Y' pq.1.2) :
    swap (k := k) X X' Y Y' n (DirectSum.lof k _ _ pq (a ⊗ₜ b)) =
      (-1 : ℤ) ^ (pq.1.1 * pq.1.2) • DirectSum.lof k _
        (fun pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n} =>
          Ext.{w₂} Y Y' pq.1.1 ⊗[k] Ext.{w₁} X X' pq.1.2) (swapIndex pq) (b ⊗ₜ a) :=
  DirectSum.toModule_lof _ _ _

omit [EnoughInjectives C₁] [EnoughInjectives C₂] in
/-- The exchange is an involution. -/
theorem swap_swap (X X' : C₁) (Y Y' : C₂) (n : ℕ) (x : Total.{w₁, w₂} (k := k) X' Y Y' X n) :
    swap (k := k) Y Y' X X' n (swap X X' Y Y' n x) = x := by
  suffices h : swap (k := k) Y Y' X X' n ∘ₗ swap X X' Y Y' n = LinearMap.id from
    LinearMap.congr_fun h x
  refine DirectSum.linearMap_ext k fun pq => TensorProduct.ext' fun a b => ?_
  change swap (k := k) Y Y' X X' n (swap X X' Y Y' n (DirectSum.lof k _ _ pq (a ⊗ₜ b))) = _
  rw [swap_lof, map_zsmul]
  refine (congrArg ((-1 : ℤ) ^ (pq.1.1 * pq.1.2) • ·)
    (swap_lof Y Y' X X' n (swapIndex pq) b a)).trans ?_
  rw [smul_smul]
  simp only [swapIndex, mul_comm pq.1.2, ← pow_add, Even.neg_one_pow (Even.add_self _), one_smul]
  rfl

/-- The product of `B` is the product of `B.flip` after the signed exchange. -/
theorem product_flip (X X' : C₁) (Y Y' : C₂) (n : ℕ)
    (x : Total.{w₁, w₂} (k := k) X' Y Y' X n) :
    product B.flip Y' X X' Y n (swap X X' Y Y' n x) = product B X' Y Y' X n x := by
  suffices h : product B.flip Y' X X' Y n ∘ₗ swap (k := k) X X' Y Y' n =
      product B X' Y Y' X n from
    LinearMap.congr_fun h x
  refine DirectSum.linearMap_ext k fun pq => TensorProduct.ext' fun a b => ?_
  change product B.flip Y' X X' Y n (swap X X' Y Y' n (DirectSum.lof k _ _ pq (a ⊗ₜ b))) =
    product B X' Y Y' X n (DirectSum.lof k _ _ pq (a ⊗ₜ b))
  rw [swap_lof, map_zsmul, product_lof B X n pq a b]
  refine (congrArg ((-1 : ℤ) ^ (pq.1.1 * pq.1.2) • ·)
    (product_lof B.flip Y n (swapIndex pq) b a)).trans ?_
  exact (pairing_flip B pq.2 (swapIndex pq).2 a b).symm

/-- Bijectivity of the product does not depend on the order of the variables. -/
theorem bijective_product_flip (X X' : C₁) (Y Y' : C₂) (n : ℕ) :
    Function.Bijective (product (k := k) B.flip Y' X X' Y n) ↔
      Function.Bijective (product (k := k) B X' Y Y' X n) := by
  have hs : Function.Bijective (swap (k := k) X X' Y Y' n) :=
    Function.bijective_iff_has_inverse.2
      ⟨swap Y Y' X X' n, swap_swap X X' Y Y' n, swap_swap Y Y' X X' n⟩
  rw [← funext (product_flip B X X' Y Y' n)]
  exact (Function.Bijective.of_comp_iff _ hs).symm

end ExtExternal

end
