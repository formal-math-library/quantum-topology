import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Flat.Basic

/-!
# External products of extensions

An exact `k`-linear bifunctor `B`, `k` a field, multiplies `Ext^p(X, X')` and `Ext^q(Y, Y')` into
`Ext^{p+q}(B(X, Y), B(X', Y'))`. This product commutes with precomposition in the first variable,
so the class of `X` on which the product is bijective in every degree has two-out-of-three in
short exact sequences. With extensions by zero of the structure module on opens as `X`, this
gives the Künneth formula on a union of opens from the formula on the pieces.

* `ExtExternal.pairing`, `ExtExternal.product`: the product.
* `ExtExternal.pairing_precomp`: compatibility with precomposition.
* `ExtExternal.bijective_product₃`, `ExtExternal.bijective_product₂`: two out of three.
-/

universe w₁ w₂ w₃ t v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Limits Abelian
open scoped DirectSum TensorProduct

noncomputable section

namespace ExtExternal

section Sum

variable {R : Type*} [CommRing R] {ι : Type*} {M N P : ι → Type*}
  [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] [∀ i, AddCommGroup (N i)]
  [∀ i, Module R (N i)] [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
  (f : ∀ i, M i →ₗ[R] N i) (g : ∀ i, N i →ₗ[R] P i)

/-- An element is in the image of a direct sum of maps if its components are. -/
theorem mem_range_lmap {x : ⨁ i, N i} (h : ∀ i, x i ∈ LinearMap.range (f i)) :
    x ∈ LinearMap.range (DirectSum.lmap f) := by
  rw [DirectSum.range_lmap]
  exact fun i _ => h i

/-- A direct sum of exact sequences is exact. -/
theorem exact_lmap (h : ∀ i, Function.Exact (f i) (g i)) :
    Function.Exact (DirectSum.lmap f) (DirectSum.lmap g) := by
  refine fun x => ⟨fun hx => ?_, ?_⟩
  · refine mem_range_lmap f fun i => (h i (x i)).1 ?_
    rw [← DirectSum.lmap_apply, hx, DirectSum.zero_apply]
  · rintro ⟨y, rfl⟩
    refine DirectSum.ext_component R fun i => ?_
    rw [map_zero]
    change g i ((DirectSum.lmap f y) i) = 0
    rw [DirectSum.lmap_apply, (h i).apply_apply_eq_zero]

/-- Reindexing along an injection loses nothing. -/
theorem component_toModule_lof {κ : Type*} [DecidableEq ι] [DecidableEq κ] {Q : κ → Type*}
    [∀ j, AddCommGroup (Q j)] [∀ j, Module R (Q j)] (s : ι → κ) (hs : Function.Injective s)
    (φ : ∀ i, M i →ₗ[R] Q (s i)) (x : ⨁ i, M i) (i : ι) :
    DirectSum.toModule R ι _ (fun i => DirectSum.lof R κ Q (s i) ∘ₗ φ i) x (s i) = φ i (x i) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of a b =>
    rw [← DirectSum.lof_eq_of R, DirectSum.toModule_lof, LinearMap.comp_apply]
    by_cases ha : a = i
    · subst ha
      simp
    · rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (Ne.symm ha),
        DirectSum.of_eq_of_ne _ _ _ fun e => ha (hs e).symm, map_zero]
  | add a b ha hb => simp only [map_add, DirectSum.add_apply, ha, hb]

end Sum

variable {k : Type t} [Field k] {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [Linear k C₁]
  [HasExt.{w₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [Linear k C₂] [HasExt.{w₂} C₂]
  {D : Type u₃} [Category.{v₃} D] [Abelian D] [Linear k D] [HasExt.{w₃} D]
  (B : C₁ ⥤ C₂ ⥤ D) [∀ X, (B.obj X).Additive] [∀ X, (B.obj X).Linear k]
  [∀ X, PreservesFiniteLimits (B.obj X)] [∀ X, PreservesFiniteColimits (B.obj X)]
  [∀ Y, (B.flip.obj Y).Additive] [∀ Y, (B.flip.obj Y).Linear k]
  [∀ Y, PreservesFiniteLimits (B.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B.flip.obj Y)]

/-- The external product of two extensions: first `B(-, Y)` of the first, then `B(X', -)` of the
second. -/
def pairing {X X' : C₁} {Y Y' : C₂} {p q n : ℕ} (h : p + q = n) :
    Ext.{w₁} X X' p →ₗ[k] Ext.{w₂} Y Y' q →ₗ[k]
      Ext.{w₃} ((B.obj X).obj Y) ((B.obj X').obj Y') n :=
  (Ext.bilinearCompOfLinear k _ _ _ p q n h).compl₁₂ ((B.flip.obj Y).mapExtLinearMap k X X' p)
    ((B.obj X').mapExtLinearMap k Y Y' q)

/-- The external product in terms of the images of the two classes. -/
theorem pairing_apply {X X' : C₁} {Y Y' : C₂} {p q n : ℕ} (h : p + q = n) (a : Ext.{w₁} X X' p)
    (b : Ext.{w₂} Y Y' q) :
    pairing (k := k) B h a b =
      (a.mapExactFunctor (B.flip.obj Y)).comp (b.mapExactFunctor (B.obj X')) h :=
  rfl

/-- The external product commutes with precomposition in the first variable. -/
theorem pairing_precomp {X₁ X X' : C₁} {Y Y' : C₂} {j p p' q n n' : ℕ} (hp : j + p = p')
    (h : p + q = n) (h' : p' + q = n') (e : Ext.{w₁} X₁ X j) (a : Ext.{w₁} X X' p)
    (b : Ext.{w₂} Y Y' q) :
    pairing (k := k) B h' (e.comp a hp) b =
      (e.mapExactFunctor (B.flip.obj Y)).comp (pairing (k := k) B h a b) (by omega) := by
  simp only [pairing_apply, Ext.mapExactFunctor_comp]
  exact Ext.comp_assoc _ _ _ _ _ (by omega)

variable (X' : C₁) (Y Y' : C₂)

/-- The degree `n` part of the tensor product of the two graded spaces of extensions. -/
abbrev Total (X : C₁) (n : ℕ) : Type (max w₁ w₂) :=
  ⨁ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n}, Ext.{w₁} X X' pq.1.1 ⊗[k] Ext.{w₂} Y Y' pq.1.2

/-- The external product as a map on the tensor product of the graded spaces. -/
def product (X : C₁) (n : ℕ) :
    Total (k := k) X' Y Y' X n →ₗ[k] Ext.{w₃} ((B.obj X).obj Y) ((B.obj X').obj Y') n :=
  DirectSum.toModule k _ _ fun pq => TensorProduct.lift (pairing B pq.2)

variable {X' Y Y'}

/-- Precomposition by a morphism on the graded tensor product. -/
def pullback {X₁ X : C₁} (φ : X₁ ⟶ X) (n : ℕ) :
    Total (k := k) X' Y Y' X n →ₗ[k] Total (k := k) X' Y Y' X₁ n :=
  DirectSum.lmap fun pq =>
    ((Ext.mk₀ φ).precompOfLinear k X' (zero_add pq.1.1)).rTensor (Ext.{w₂} Y Y' pq.1.2)

/-- The external product commutes with precomposition by a morphism. -/
theorem product_pullback {X₁ X : C₁} (φ : X₁ ⟶ X) (n : ℕ) (x : Total (k := k) X' Y Y' X n) :
    product B X' Y Y' X₁ n (pullback φ n x) =
      (Ext.mk₀ ((B.map φ).app Y)).comp (product B X' Y Y' X n x) (zero_add n) := by
  suffices h : product B X' Y Y' X₁ n ∘ₗ pullback φ n =
      (Ext.mk₀ ((B.map φ).app Y)).precompOfLinear k _ (zero_add n) ∘ₗ product B X' Y Y' X n from
    LinearMap.congr_fun h x
  refine DirectSum.linearMap_ext k fun pq => TensorProduct.ext' fun a b => ?_
  simp only [LinearMap.comp_apply, pullback, product, DirectSum.lmap_lof, DirectSum.toModule_lof,
    LinearMap.rTensor_tmul, TensorProduct.lift.tmul, Ext.bilinearCompOfLinear_apply_apply]
  rw [pairing_precomp B (zero_add _) pq.2 pq.2, Ext.mapExactFunctor_mk₀]
  rfl

variable {S : ShortComplex C₁} (hS : S.ShortExact)

/-- The shift of the first degree by one. -/
def succIndex (n : ℕ) (pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n}) :
    {pq : ℕ × ℕ // pq.1 + pq.2 = n + 1} :=
  ⟨(pq.1.1 + 1, pq.1.2), by have := pq.2; omega⟩

/-- The shift of degrees is injective. -/
theorem succIndex_injective (n : ℕ) : Function.Injective (succIndex n) := by
  rintro ⟨⟨p, q⟩, _⟩ ⟨⟨p', q'⟩, _⟩ h
  simp only [succIndex, Subtype.mk.injEq, Prod.mk.injEq, add_left_inj] at h
  simp [h.1, h.2]

/-- Composition with the class of the extension, on one summand. -/
def shiftMap (n : ℕ) (pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n}) :
    Ext.{w₁} S.X₁ X' pq.1.1 ⊗[k] Ext.{w₂} Y Y' pq.1.2 →ₗ[k]
      Ext.{w₁} S.X₃ X' (succIndex n pq).1.1 ⊗[k] Ext.{w₂} Y Y' (succIndex n pq).1.2 :=
  (hS.extClass.precompOfLinear k X' (add_comm 1 pq.1.1)).rTensor (Ext.{w₂} Y Y' pq.1.2)

/-- The connecting map on the graded tensor product. -/
def connecting (n : ℕ) :
    Total (k := k) X' Y Y' S.X₁ n →ₗ[k] Total (k := k) X' Y Y' S.X₃ (n + 1) :=
  DirectSum.toModule k _ _ fun pq =>
    DirectSum.lof k _ (fun pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n + 1} =>
      Ext.{w₁} S.X₃ X' pq.1.1 ⊗[k] Ext.{w₂} Y Y' pq.1.2) (succIndex n pq) ∘ₗ shiftMap hS n pq

/-- The connecting map on one summand. -/
theorem connecting_lof_apply (n : ℕ) (pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n})
    (z : Ext.{w₁} S.X₁ X' pq.1.1 ⊗[k] Ext.{w₂} Y Y' pq.1.2) :
    connecting (k := k) hS n (DirectSum.lof k _ _ pq z) =
      DirectSum.lof k _ (fun pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n + 1} =>
        Ext.{w₁} S.X₃ X' pq.1.1 ⊗[k] Ext.{w₂} Y Y' pq.1.2) (succIndex n pq)
        (shiftMap hS n pq z) :=
  DirectSum.toModule_lof _ _ _

/-- The connecting map on a pure tensor. -/
theorem connecting_lof (n : ℕ) (pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n})
    (a : Ext.{w₁} S.X₁ X' pq.1.1) (b : Ext.{w₂} Y Y' pq.1.2) :
    connecting (k := k) hS n (DirectSum.lof k _ _ pq (a ⊗ₜ b)) =
      DirectSum.lof k _ (fun pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n + 1} =>
        Ext.{w₁} S.X₃ X' pq.1.1 ⊗[k] Ext.{w₂} Y Y' pq.1.2) (succIndex n pq)
        ((hS.extClass.comp a (add_comm 1 pq.1.1)) ⊗ₜ b) :=
  DirectSum.toModule_lof _ _ _

/-- The external product on a pure tensor. -/
theorem product_lof (X : C₁) (n : ℕ) (pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n})
    (a : Ext.{w₁} X X' pq.1.1) (b : Ext.{w₂} Y Y' pq.1.2) :
    product (k := k) B X' Y Y' X n (DirectSum.lof k _ _ pq (a ⊗ₜ b)) =
      pairing (k := k) B pq.2 a b :=
  DirectSum.toModule_lof _ _ _

/-- The external product commutes with the connecting maps. -/
theorem product_connecting (n : ℕ) (x : Total (k := k) X' Y Y' S.X₁ n) :
    product B X' Y Y' S.X₃ (n + 1) (connecting hS n x) =
      (hS.map_of_exact (B.flip.obj Y)).extClass.comp (product B X' Y Y' S.X₁ n x)
        (add_comm 1 n) := by
  suffices h : product B X' Y Y' S.X₃ (n + 1) ∘ₗ connecting hS n =
      (hS.map_of_exact (B.flip.obj Y)).extClass.precompOfLinear k _ (add_comm 1 n) ∘ₗ
        product B X' Y Y' S.X₁ n from
    LinearMap.congr_fun h x
  refine DirectSum.linearMap_ext k fun pq => TensorProduct.ext' fun a b => ?_
  change product B X' Y Y' S.X₃ (n + 1) (connecting hS n (DirectSum.lof k _ _ pq (a ⊗ₜ b))) =
    (hS.map_of_exact (B.flip.obj Y)).extClass.comp
      (product B X' Y Y' S.X₁ n (DirectSum.lof k _ _ pq (a ⊗ₜ b))) (add_comm 1 n)
  rw [connecting_lof, product_lof B S.X₁ n pq a b]
  refine (product_lof B S.X₃ (n + 1) (succIndex n pq) _ b).trans ?_
  refine (pairing_precomp B (add_comm 1 _) pq.2 (succIndex n pq).2 hS.extClass a b).trans ?_
  rw [Ext.mapExactFunctor_extClass]
  rfl

variable (X' Y Y')

include hS in
/-- Exactness of the graded tensor product at the middle term. -/
theorem exact_pullback (n : ℕ) : Function.Exact
    (pullback (k := k) (X' := X') (Y := Y) (Y' := Y') S.g n) (pullback S.f n) :=
  exact_lmap _ _ fun pq => Module.Flat.rTensor_exact _ fun x =>
    ⟨fun hx => Ext.contravariant_sequence_exact₂ hS X' x hx, by
      rintro ⟨y, rfl⟩
      simp⟩

/-- Exactness of the graded tensor product at the first term. -/
theorem exists_pullback_of_connecting_eq_zero (n : ℕ) (x : Total (k := k) X' Y Y' S.X₁ n)
    (hx : connecting hS n x = 0) : ∃ y, pullback S.f n y = x := by
  classical
  refine mem_range_lmap _ fun pq => ?_
  have hex : Function.Exact ((Ext.mk₀ S.f).precompOfLinear k X' (zero_add pq.1.1))
      (hS.extClass.precompOfLinear k X' (add_comm 1 pq.1.1)) := fun z =>
    ⟨fun hz => Ext.contravariant_sequence_exact₁ hS X' z (add_comm 1 _) hz, by
      rintro ⟨y, rfl⟩
      simp⟩
  refine (Module.Flat.rTensor_exact (M := Ext.{w₂} Y Y' pq.1.2) hex (x pq)).1 ?_
  have h := component_toModule_lof (succIndex n) (succIndex_injective n)
    (Q := fun pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n + 1} =>
      Ext.{w₁} S.X₃ X' pq.1.1 ⊗[k] Ext.{w₂} Y Y' pq.1.2) (shiftMap hS n) x pq
  exact h.symm.trans (DFunLike.congr_fun hx (succIndex n pq))

include hS in
/-- In degree zero the graded tensor product is left exact. -/
theorem pullback_zero_injective :
    Function.Injective (pullback (k := k) (X' := X') (Y := Y) (Y' := Y') S.g 0) := by
  have := hS.epi_g
  rw [injective_iff_map_eq_zero]
  refine fun x hx => DirectSum.ext_component k fun pq => ?_
  have hp : pq.1.1 = 0 := Nat.eq_zero_of_add_eq_zero_right pq.2
  have hinj : Function.Injective ((Ext.mk₀ S.g).precompOfLinear k X' (zero_add pq.1.1)) := by
    generalize pq.1.1 = p at hp ⊢
    subst hp
    exact Ext.precomp_mk₀_injective_of_epi X' S.g
  refine Module.Flat.rTensor_preserves_injective_linearMap _ hinj ?_
  rw [map_zero, map_zero]
  exact DFunLike.congr_fun hx pq

/-- Exactness of the graded tensor product at the last term. -/
theorem exists_connecting_of_pullback_eq_zero (n : ℕ)
    (x : Total (k := k) X' Y Y' S.X₃ (n + 1)) (hx : pullback S.g (n + 1) x = 0) :
    ∃ y, connecting hS n y = x := by
  let : ∀ (pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n + 1})
      (z : Ext.{w₁} S.X₃ X' pq.1.1 ⊗[k] Ext.{w₂} Y Y' pq.1.2), Decidable (z ≠ 0) :=
    fun _ _ => Classical.dec _
  have := hS.epi_g
  suffices h : x ∈ LinearMap.range
      (connecting (k := k) (X' := X') (Y := Y) (Y' := Y') hS n) from h
  rw [← DirectSum.sum_support_of x]
  refine sum_mem fun pq _ => ?_
  have h0 : ((Ext.mk₀ S.g).precompOfLinear k X' (zero_add pq.1.1)).rTensor
      (Ext.{w₂} Y Y' pq.1.2) (x pq) = 0 := DFunLike.congr_fun hx pq
  generalize x pq = z at h0 ⊢
  obtain ⟨⟨_ | p, q⟩, hpq⟩ := pq
  · have hz : z = 0 := Module.Flat.rTensor_preserves_injective_linearMap
      ((Ext.mk₀ S.g).precompOfLinear k X' (zero_add 0))
      (Ext.precomp_mk₀_injective_of_epi X' S.g) (h0.trans (map_zero _).symm)
    rw [hz, map_zero]
    exact zero_mem _
  · have hex : Function.Exact (hS.extClass.precompOfLinear k X' (add_comm 1 p))
        ((Ext.mk₀ S.g).precompOfLinear k X' (zero_add (p + 1))) := fun u =>
      ⟨fun hu => Ext.contravariant_sequence_exact₃ hS X' u hu (add_comm 1 p), by
        rintro ⟨y, rfl⟩
        simp⟩
    obtain ⟨y, hy⟩ := (Module.Flat.rTensor_exact (M := Ext.{w₂} Y Y' q) hex z).1 h0
    have hpq' : p + q = n := by simp only at hpq; omega
    rw [← DirectSum.lof_eq_of k]
    refine ⟨DirectSum.lof k _ (fun pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n} =>
      Ext.{w₁} S.X₁ X' pq.1.1 ⊗[k] Ext.{w₂} Y Y' pq.1.2) ⟨(p, q), hpq'⟩ y, ?_⟩
    exact ((connecting_lof_apply hS n ⟨(p, q), hpq'⟩ y).trans (congrArg (DirectSum.lof k _
        (fun pq : {pq : ℕ × ℕ // pq.1 + pq.2 = n + 1} =>
          Ext.{w₁} S.X₃ X' pq.1.1 ⊗[k] Ext.{w₂} Y Y' pq.1.2)
        (succIndex n ⟨(p, q), hpq'⟩)) hy))

/-- The connecting map kills restrictions from the middle term. -/
theorem connecting_pullback_eq_zero (n : ℕ) (x : Total (k := k) X' Y Y' S.X₂ n) :
    connecting hS n (pullback S.f n x) = 0 := by
  suffices h : connecting hS n ∘ₗ pullback (k := k) (X' := X') (Y := Y) (Y' := Y') S.f n = 0 from
    LinearMap.congr_fun h x
  refine DirectSum.linearMap_ext k fun pq => TensorProduct.ext' fun a b => ?_
  change connecting hS n (pullback S.f n (DirectSum.lof k _ _ pq (a ⊗ₜ b))) = 0
  rw [pullback, DirectSum.lmap_lof, LinearMap.rTensor_tmul]
  refine (connecting_lof hS n pq _ b).trans ?_
  exact (congrArg _ ((congrArg (· ⊗ₜ[k] b) (hS.extClass_comp_assoc a)).trans
    (TensorProduct.zero_tmul _ _))).trans (map_zero _)

/-- Pullback to the middle term kills the image of the connecting map. -/
theorem pullback_connecting_eq_zero (n : ℕ) (x : Total (k := k) X' Y Y' S.X₁ n) :
    pullback S.g (n + 1) (connecting hS n x) = 0 := by
  suffices h : pullback S.g (n + 1) ∘ₗ
      connecting (k := k) (X' := X') (Y := Y) (Y' := Y') hS n = 0 from
    LinearMap.congr_fun h x
  refine DirectSum.linearMap_ext k fun pq => TensorProduct.ext' fun a b => ?_
  change pullback S.g (n + 1) (connecting hS n (DirectSum.lof k _ _ pq (a ⊗ₜ b))) = 0
  rw [connecting_lof]
  refine (DirectSum.lmap_lof _ _ _).trans ?_
  exact (congrArg _ ((congrArg (· ⊗ₜ[k] b) (hS.comp_extClass_assoc a (add_comm 1 _))).trans
    (TensorProduct.zero_tmul _ _))).trans (map_zero _)

variable {X' Y Y'}

include hS in
/-- If the product is bijective on the first two terms of a short exact sequence, it is on the
third. -/
theorem bijective_product₃ (h₁ : ∀ n, Function.Bijective (product (k := k) B X' Y Y' S.X₁ n))
    (h₂ : ∀ n, Function.Bijective (product (k := k) B X' Y Y' S.X₂ n)) (n : ℕ) :
    Function.Bijective (product (k := k) B X' Y Y' S.X₃ n) := by
  have hB := hS.map_of_exact (B.flip.obj Y)
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have hg : pullback S.g n x = 0 := (h₂ n).1 (by rw [product_pullback, hx, Ext.comp_zero,
      map_zero])
    cases n with
    | zero => exact pullback_zero_injective X' Y Y' hS (hg.trans (map_zero _).symm)
    | succ n =>
      obtain ⟨y, rfl⟩ := exists_connecting_of_pullback_eq_zero X' Y Y' hS n x hg
      rw [product_connecting] at hx
      obtain ⟨z, hz⟩ := Ext.contravariant_sequence_exact₁ hB _ _ (add_comm 1 n) hx
      obtain ⟨w, rfl⟩ := (h₂ n).2 z
      have hy : pullback S.f n w = y := (h₁ n).1 ((product_pullback B S.f n w).trans hz)
      rw [← hy, connecting_pullback_eq_zero]
  · intro z
    obtain ⟨w, hw⟩ := (h₂ n).2 ((Ext.mk₀ ((B.map S.g).app Y)).comp z (zero_add n))
    have hf : pullback S.f n w = 0 := (h₁ n).1 (by
      rw [product_pullback, hw, map_zero]
      exact ((Ext.mk₀_comp_mk₀_assoc _ _ _).trans (by
        rw [← NatTrans.comp_app, ← B.map_comp]
        have h0 : (B.map (S.f ≫ S.g)).app Y = 0 := by
          rw [S.zero]
          exact (B.flip.obj Y).map_zero _ _
        rw [h0, Ext.mk₀_zero, Ext.zero_comp])))
    obtain ⟨v, rfl⟩ := (exact_pullback X' Y Y' hS n w).1 hf
    rw [product_pullback] at hw
    have hd : (Ext.mk₀ ((B.map S.g).app Y)).comp
        (z - product (k := k) B X' Y Y' S.X₃ n v) (zero_add n) = 0 := by
      rw [sub_eq_add_neg, Ext.comp_add, Ext.comp_neg, hw, add_neg_cancel]
    cases n with
    | zero =>
      have : Epi ((B.map S.g).app Y) := hB.epi_g
      refine ⟨v, (sub_eq_zero.1 ?_).symm⟩
      exact Ext.precomp_mk₀_injective_of_epi _ ((B.map S.g).app Y) (hd.trans (map_zero _).symm)
    | succ n =>
      obtain ⟨u, hu⟩ := Ext.contravariant_sequence_exact₃ hB _ _ hd (add_comm 1 n)
      obtain ⟨y, rfl⟩ := (h₁ n).2 u
      exact ⟨v + connecting hS n y, by rw [map_add, product_connecting, hu, add_sub_cancel]⟩

include hS in
/-- If the product is bijective on the outer terms of a short exact sequence, it is on the
middle one. -/
theorem bijective_product₂ (h₁ : ∀ n, Function.Bijective (product (k := k) B X' Y Y' S.X₁ n))
    (h₃ : ∀ n, Function.Bijective (product (k := k) B X' Y Y' S.X₃ n)) (n : ℕ) :
    Function.Bijective (product (k := k) B X' Y Y' S.X₂ n) := by
  have hB := hS.map_of_exact (B.flip.obj Y)
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have hf : pullback S.f n x = 0 := (h₁ n).1 (by rw [product_pullback, hx, Ext.comp_zero,
      map_zero])
    obtain ⟨y, rfl⟩ := (exact_pullback X' Y Y' hS n x).1 hf
    rw [product_pullback] at hx
    cases n with
    | zero =>
      have : Epi ((B.map S.g).app Y) := hB.epi_g
      have hy : product (k := k) B X' Y Y' S.X₃ 0 y = 0 :=
        Ext.precomp_mk₀_injective_of_epi _ ((B.map S.g).app Y) (hx.trans (map_zero _).symm)
      rw [(h₃ 0).1 (hy.trans (map_zero _).symm), map_zero]
    | succ n =>
      obtain ⟨u, hu⟩ := Ext.contravariant_sequence_exact₃ hB _ _ hx (add_comm 1 n)
      obtain ⟨w, rfl⟩ := (h₁ n).2 u
      rw [← product_connecting] at hu
      rw [← (h₃ _).1 hu]
      exact pullback_connecting_eq_zero X' Y Y' hS n w
  · intro z
    obtain ⟨w, hw⟩ := (h₁ n).2 ((Ext.mk₀ ((B.map S.f).app Y)).comp z (zero_add n))
    have hc : connecting hS n w = 0 := (h₃ (n + 1)).1 (by
      rw [product_connecting, hw, map_zero]
      exact hB.extClass_comp_assoc _)
    obtain ⟨v, rfl⟩ := exists_pullback_of_connecting_eq_zero X' Y Y' hS n w hc
    rw [product_pullback] at hw
    have hd : (Ext.mk₀ ((B.map S.f).app Y)).comp
        (z - product (k := k) B X' Y Y' S.X₂ n v) (zero_add n) = 0 := by
      rw [sub_eq_add_neg, Ext.comp_add, Ext.comp_neg, hw, add_neg_cancel]
    obtain ⟨u, hu⟩ : ∃ u, (Ext.mk₀ ((B.map S.g).app Y)).comp u (zero_add n) =
        z - product (k := k) B X' Y Y' S.X₂ n v :=
      Ext.contravariant_sequence_exact₂ hB _ _ hd
    obtain ⟨y, rfl⟩ := (h₃ n).2 u
    exact ⟨v + pullback S.g n y, by rw [map_add, product_pullback, hu, add_sub_cancel]⟩

end ExtExternal

end
