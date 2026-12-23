import Canon.Lemmas.Homology.ExtExternalSymmetry

/-!
# The external product on total groups of extensions

The external product of an exact bifunctor gives a map from the tensor product of the direct sums
of `Ext^p(X, X')` and of `Ext^q(Y, Y')` to the direct sum of `Ext^n(B(X, Y), B(X', Y'))`. It is
bijective when the products in all degrees are, and composition with classes of even degree
pulled back from the two factors acts on it by the Leibniz rule.

* `ExtExternal.totalPairing`: the product.
* `ExtExternal.bijective_totalPairing`: the Künneth formula for total groups.
* `ExtExternal.totalPairing_derivation`: the Leibniz rule.
-/

universe w w₁ w₂ w₃ t v v₁ v₂ v₃ u u₁ u₂ u₃

open CategoryTheory Limits Abelian
open scoped DirectSum TensorProduct

noncomputable section

namespace ExtExternal

section Precomp

variable (k : Type t) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [HasExt.{w} C]

/-- Precomposition with a class of degree `j` on the total group of extensions. -/
def totalPrecomp {X₁ X : C} {j : ℕ} (e : Ext.{w} X₁ X j) (Y : C) :
    (⨁ p, Ext.{w} X Y p) →ₗ[k] ⨁ p, Ext.{w} X₁ Y p :=
  DirectSum.toModule k ℕ _ fun p =>
    DirectSum.lof k ℕ (fun p => Ext.{w} X₁ Y p) (j + p) ∘ₗ e.precompOfLinear k Y rfl

/-- The precomposition on one degree. -/
theorem totalPrecomp_lof {X₁ X : C} {j p p' : ℕ} (e : Ext.{w} X₁ X j) (Y : C)
    (a : Ext.{w} X Y p) (hp : j + p = p') :
    totalPrecomp k e Y (DirectSum.lof k ℕ (fun p => Ext.{w} X Y p) p a) =
      DirectSum.lof k ℕ (fun p => Ext.{w} X₁ Y p) p' (e.comp a hp) := by
  subst hp
  exact DirectSum.toModule_lof _ _ _

end Precomp

variable {k : Type t} [Field k] {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [Linear k C₁]
  [HasExt.{w₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [Linear k C₂] [HasExt.{w₂} C₂]
  {D : Type u₃} [Category.{v₃} D] [Abelian D] [Linear k D] [HasExt.{w₃} D]
  (B : C₁ ⥤ C₂ ⥤ D) [∀ X, (B.obj X).Additive] [∀ X, (B.obj X).Linear k]
  [∀ X, PreservesFiniteLimits (B.obj X)] [∀ X, PreservesFiniteColimits (B.obj X)]
  [∀ Y, (B.flip.obj Y).Additive] [∀ Y, (B.flip.obj Y).Linear k]
  [∀ Y, PreservesFiniteLimits (B.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B.flip.obj Y)]
  (X X' : C₁) (Y Y' : C₂)

variable (k) in
/-- The external product on total groups of extensions. -/
def totalPairing : (⨁ p, Ext.{w₁} X X' p) →ₗ[k] (⨁ q, Ext.{w₂} Y Y' q) →ₗ[k]
    ⨁ n, Ext.{w₃} ((B.obj X).obj Y) ((B.obj X').obj Y') n :=
  DirectSum.toModule k ℕ _ fun p => LinearMap.flip <| DirectSum.toModule k ℕ _ fun q =>
    LinearMap.flip <| (pairing B rfl).compr₂
      (DirectSum.lof k ℕ (fun n => Ext.{w₃} ((B.obj X).obj Y) ((B.obj X').obj Y') n) (p + q))

variable {X X' Y Y'}

/-- The product on one pair of degrees. -/
theorem totalPairing_lof {p q n : ℕ} (h : p + q = n) (a : Ext.{w₁} X X' p)
    (b : Ext.{w₂} Y Y' q) :
    totalPairing k B X X' Y Y' (DirectSum.lof k ℕ _ p a) (DirectSum.lof k ℕ _ q b) =
      DirectSum.lof k ℕ (fun n => Ext.{w₃} ((B.obj X).obj Y) ((B.obj X').obj Y') n) n
        (pairing (k := k) B h a b) := by
  subst h
  rw [totalPairing, DirectSum.toModule_lof, LinearMap.flip_apply, DirectSum.toModule_lof]
  rfl

variable (X X' Y Y')

/-- The pieces of total degree `n` inside the tensor product of the total groups. -/
def regroup : (⨁ n, Total (k := k) X' Y Y' X n) →ₗ[k]
    (⨁ p, Ext.{w₁} X X' p) ⊗[k] (⨁ q, Ext.{w₂} Y Y' q) :=
  DirectSum.toModule k ℕ _ fun _ => DirectSum.toModule k _ _ fun pq =>
    TensorProduct.map (DirectSum.lof k ℕ (fun p => Ext.{w₁} X X' p) pq.1.1)
      (DirectSum.lof k ℕ (fun q => Ext.{w₂} Y Y' q) pq.1.2)

omit [∀ X, (B.obj X).Linear k] in
/-- The pieces exhaust the tensor product. -/
theorem regroup_surjective : Function.Surjective (regroup (k := k) X X' Y Y') := by
  intro x
  change x ∈ LinearMap.range (regroup (k := k) X X' Y Y')
  induction x using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem hx hy
  | tmul a b =>
    induction a using DirectSum.induction_on with
    | zero => simp
    | add a a' ha ha' => rw [TensorProduct.add_tmul]; exact add_mem ha ha'
    | of p a =>
      induction b using DirectSum.induction_on with
      | zero => simp
      | add b b' hb hb' => rw [TensorProduct.tmul_add]; exact add_mem hb hb'
      | of q b =>
        refine ⟨DirectSum.lof k ℕ _ (p + q) (DirectSum.lof k _ (fun pq : {pq : ℕ × ℕ //
          pq.1 + pq.2 = p + q} => Ext.{w₁} X X' pq.1.1 ⊗[k] Ext.{w₂} Y Y' pq.1.2)
            ⟨(p, q), rfl⟩ (a ⊗ₜ b)), ?_⟩
        rw [regroup, DirectSum.toModule_lof, DirectSum.toModule_lof]
        rfl

/-- The total product is the product in each degree. -/
theorem lift_totalPairing_regroup (x : ⨁ n, Total (k := k) X' Y Y' X n) :
    TensorProduct.lift (totalPairing k B X X' Y Y') (regroup X X' Y Y' x) =
      DirectSum.lmap (product B X' Y Y' X) x := by
  suffices h : TensorProduct.lift (totalPairing k B X X' Y Y') ∘ₗ regroup X X' Y Y' =
      DirectSum.lmap (product B X' Y Y' X) from LinearMap.congr_fun h x
  refine DirectSum.linearMap_ext k fun n => DirectSum.linearMap_ext k fun pq =>
    TensorProduct.ext' fun a b => ?_
  change TensorProduct.lift (totalPairing k B X X' Y Y') (regroup X X' Y Y'
      (DirectSum.lof k ℕ _ n (DirectSum.lof k _ _ pq (a ⊗ₜ b)))) =
    DirectSum.lmap (product B X' Y Y' X) (DirectSum.lof k ℕ _ n
      (DirectSum.lof k _ _ pq (a ⊗ₜ b)))
  rw [regroup, DirectSum.toModule_lof, DirectSum.toModule_lof, TensorProduct.map_tmul,
    TensorProduct.lift.tmul, totalPairing_lof (k := k) B pq.2, DirectSum.lmap_lof]
  exact congrArg _ (product_lof B X n pq a b).symm

/-- The Künneth formula for the total groups of extensions. -/
theorem bijective_totalPairing (h : ∀ n, Function.Bijective (product (k := k) B X' Y Y' X n)) :
    Function.Bijective (TensorProduct.lift (totalPairing k B X X' Y Y')) := by
  have hp : Function.Bijective (DirectSum.lmap (product (k := k) B X' Y Y' X)) :=
    ⟨(DirectSum.lmap_injective _).2 fun n => (h n).1,
      (DirectSum.lmap_surjective _).2 fun n => (h n).2⟩
  rw [← funext (lift_totalPairing_regroup B X X' Y Y')] at hp
  exact ⟨hp.1.of_comp_right (regroup_surjective X X' Y Y'), hp.2.of_comp⟩

variable [EnoughInjectives C₁] [EnoughInjectives C₂]

/-- A sum of classes of even degree pulled back from the two factors acts on the total product by
the Leibniz rule. -/
theorem totalPairing_derivation {j : ℕ} (hj : Even j) (e₁ : Ext.{w₁} X X j)
    (e₂ : Ext.{w₂} Y Y j) (a : ⨁ p, Ext.{w₁} X X' p) (b : ⨁ q, Ext.{w₂} Y Y' q) :
    totalPrecomp k (ofLeft B e₁ Y + e₂.mapExactFunctor (B.obj X)) ((B.obj X').obj Y')
        (totalPairing k B X X' Y Y' a b) =
      totalPairing k B X X' Y Y' (totalPrecomp k e₁ X' a) b +
        totalPairing k B X X' Y Y' a (totalPrecomp k e₂ Y' b) := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | add a a' ha ha' => simp only [map_add, LinearMap.add_apply, ha, ha']; abel
  | of p a =>
    induction b using DirectSum.induction_on with
    | zero => simp
    | add b b' hb hb' => simp only [map_add, hb, hb']; abel
    | of q b =>
      simp only [← DirectSum.lof_eq_of k]
      rw [totalPairing_lof (k := k) B rfl, totalPrecomp_lof k _ _ _ rfl, totalPrecomp_lof k _ _ _ rfl,
        totalPrecomp_lof k _ _ _ rfl, totalPairing_lof (k := k) B (n := j + (p + q)) (by omega),
        totalPairing_lof (k := k) B (n := j + (p + q)) (by omega), ← map_add]
      exact congrArg _ (pairing_derivation B hj rfl rfl rfl _ _ e₁ e₂ a b)

end ExtExternal

end
