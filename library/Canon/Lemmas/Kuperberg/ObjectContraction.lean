/-
The contraction of Kuperberg's rule for the Hopf object of a finite-dimensional Hopf algebra is
the contraction of the rule for the Hopf algebra, for every code.
-/
import Canon.Kuperberg.HopfObject
import Canon.Lemmas.Hopf.FGObject
import Canon.Lemmas.Kuperberg.SwapWord
import Canon.Lemmas.Kuperberg.Contraction

/-!
# The contraction for the Hopf object of a Hopf algebra, for every code

Let `A` be a finite-dimensional Hopf algebra over a field `k` and `H` its Hopf object in the
category of finite-dimensional vector spaces. The tensor power of `H` with `n` factors is the
vector space `A ⊗ (A ⊗ (⋯ ⊗ k))`. A list `l` of crossings and vectors `v x` of `A` give the pure
tensor `v x₁ ⊗ v x₂ ⊗ ⋯ ⊗ 1` of this power (`Kuperberg.pureTensor`), and linear forms `ψ x` on
`A` give the linear form `ψ x₁ ⊗ ψ x₂ ⊗ ⋯` on it (`Kuperberg.pairList`).

The morphisms from which the contraction `Kuperberg.Integrals.IsDiagramValue.contraction` is
composed are followed on pure tensors: the symmetries permute the factors, the morphism of the
upper circles multiplies the factors of every circle and applies its form. The morphism of the
lower circles is followed under the forms `ψ x₁ ⊗ ψ x₂ ⊗ ⋯`: it gives the convolution products
of the forms of every circle, at the vector of the circle. When no crossing stands twice in a
list, the pure tensors span the tensor power (`Kuperberg.ext_pureTensor`).

## Main result

* `Kuperberg.contraction_fg_eq_smul`: for a code in which every crossing stands exactly once
  on the lower and exactly once on the upper circles, the contraction of the Hopf object is the
  scalar `Kuperberg.contraction` of the Hopf algebra, with the vectors, forms and linear maps
  of the twisted cointegrals, twisted integrals and crossings, times the identity of the unit
  object.
-/

universe u w

namespace Kuperberg

open CategoryTheory MonoidalCategory Hopf WithConv
open scoped MonObj ComonObj TensorProduct

variable {k : Type u} [Field k] {A : Type u} [Ring A] [HopfAlgebra k A] [Module.Finite k A]
variable {X : Type w}

section Counts

variable {Z : Type*}

/-- A crossing stands on the circles of two codes side by side as often as on the circles of
the first and of the second together. -/
theorem count_flatMap_append [DecidableEq Z] (l l' : List (ℤ × List Z)) (z : Z) :
    ((l ++ l').flatMap Prod.snd).count z =
      (l.flatMap Prod.snd).count z + (l'.flatMap Prod.snd).count z := by
  rw [List.flatMap_append, List.count_append]

/-- Renaming the crossings by an injective map keeps the number of times a crossing stands on
the circles. -/
theorem count_flatMap_map_of_injective [DecidableEq X] [DecidableEq Z] {e : X → Z}
    (he : Function.Injective e) (l : List (ℤ × List X)) (x : X) :
    ((l.map fun c : ℤ × List X => (c.1, c.2.map e)).flatMap Prod.snd).count (e x) =
      (l.flatMap Prod.snd).count x := by
  induction l with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, List.count_append,
      List.count_append, ih, List.count_map_of_injective _ _ he]

/-- A name which is not the new name of a crossing stands on no circle of a renamed code. -/
theorem count_flatMap_map_of_forall_ne [DecidableEq Z] {e : X → Z} {z : Z}
    (hz : ∀ x, e x ≠ z) (l : List (ℤ × List X)) :
    ((l.map fun c : ℤ × List X => (c.1, c.2.map e)).flatMap Prod.snd).count z = 0 := by
  refine List.count_eq_zero.2 fun h => ?_
  obtain ⟨c, hc, hzc⟩ := List.mem_flatMap.1 h
  obtain ⟨c', -, rfl⟩ := List.mem_map.1 hc
  obtain ⟨x, -, hx⟩ := List.mem_map.1 hzc
  exact hz x hx

end Counts

section PureTensors

/-- The pure tensor `v x₁ ⊗ (v x₂ ⊗ (⋯ ⊗ 1))` of the tensor power with `n` factors of the Hopf
object of `A`, for the first `n` entries `x₁, x₂, …` of the list `l`; it is `0` when the list
has fewer than `n` entries. -/
noncomputable def pureTensor (v : X → A) :
    (n : ℕ) → List X → (tensorPow (fgObject k A).X n : FGModuleCat.{u} k)
  | 0, _ => (1 : k)
  | _ + 1, [] => (0 : A ⊗[k] _)
  | n + 1, x :: l => v x ⊗ₜ[k] pureTensor v n l

/-- The pure tensor of the power without factors is the scalar `1`. -/
theorem pureTensor_zero (v : X → A) (l : List X) : pureTensor (k := k) v 0 l = (1 : k) := by
  cases l <;> rfl

/-- The pure tensor of a list begins with the vector of its first entry. -/
theorem pureTensor_succ_cons (v : X → A) (n : ℕ) (x : X) (l : List X) :
    pureTensor (k := k) v (n + 1) (x :: l) = v x ⊗ₜ[k] pureTensor v n l :=
  rfl

/-- The pure tensor of a list depends only on the vectors of its entries. -/
theorem pureTensor_congr {v v' : X → A} : ∀ (n : ℕ) (l : List X), (∀ x ∈ l, v x = v' x) →
    pureTensor (k := k) v n l = pureTensor v' n l
  | 0, l, _ => by rw [pureTensor_zero, pureTensor_zero]
  | _ + 1, [], _ => rfl
  | n + 1, x :: l, h => by
    rw [pureTensor_succ_cons, pureTensor_succ_cons, h x List.mem_cons_self,
      pureTensor_congr n l fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-- A pure tensor seen in a tensor power with an equal number of factors. -/
theorem eqToHom_pureTensor (v : X → A) {m n : ℕ} (h : m = n) (l : List X) :
    (eqToHom (congrArg (tensorPow (fgObject k A).X) h)).hom.hom (pureTensor v m l) =
      pureTensor v n l := by
  subst h
  rfl

/-- The symmetry on two neighbouring factors exchanges the two entries of the list. -/
theorem swap_pureTensor (v : X → A) : ∀ (n i : ℕ) (l : List X), l.length = n →
    (swap (fgObject k A).X n i).hom.hom (pureTensor v n l) = pureTensor v n (swapAt l i)
  | 0, i, [], _ => by cases i <;> rfl
  | 1, 0, [x], _ => rfl
  | n + 2, 0, x :: y :: l, _ => rfl
  | n + 1, i + 1, x :: l, h => by
    rw [swapAt_cons_succ, pureTensor_succ_cons, pureTensor_succ_cons,
      ← swap_pureTensor v n i l (Nat.succ.inj h)]
    cases n <;> rfl

/-- An exchange of two neighbours keeps the length of a list. -/
theorem length_swapAt : ∀ (l : List X) (i : ℕ), (swapAt l i).length = l.length
  | [], 0 => rfl
  | [], _ + 1 => rfl
  | [_], 0 => rfl
  | _ :: _ :: _, 0 => rfl
  | x :: l, i + 1 => by
    rw [swapAt_cons_succ, List.length_cons, List.length_cons, length_swapAt l i]

/-- A word of symmetries rearranges the entries of the list as the word of exchanges does. -/
theorem swapWord_pureTensor (v : X → A) (n : ℕ) (w : List ℕ) (l : List X) (h : l.length = n) :
    (swapWord (fgObject k A).X n w).hom.hom (pureTensor v n l) =
      pureTensor v n (applyWord w l) := by
  induction w generalizing l with
  | nil => rfl
  | cons i w ih =>
    rw [applyWord_cons, ← ih (swapAt l i) ((length_swapAt l i).trans h),
      ← swap_pureTensor v n i l h]
    rfl

/-- Two pure tensors side by side join to the pure tensor of the joined lists. -/
theorem tensorPowAppend_hom_pureTensor (v : X → A) (l₁ l₂ : List X) :
    (tensorPowAppend (fgObject k A).X l₁ l₂).hom.hom.hom
        (pureTensor v l₁.length l₁ ⊗ₜ[k] pureTensor v l₂.length l₂) =
      pureTensor v (l₁ ++ l₂).length (l₁ ++ l₂) := by
  induction l₁ with
  | nil =>
    change (1 : k) • pureTensor (k := k) v l₂.length l₂ = _
    rw [one_smul]
    rfl
  | cons x l₁ ih =>
    change v x ⊗ₜ[k] (tensorPowAppend (fgObject k A).X l₁ l₂).hom.hom.hom
        (pureTensor v l₁.length l₁ ⊗ₜ[k] pureTensor v l₂.length l₂) = _
    rw [ih]
    rfl

/-- The pure tensor of two joined lists splits into the pure tensors of the lists. -/
theorem tensorPowAppend_inv_pureTensor (v : X → A) (l₁ l₂ : List X) :
    (tensorPowAppend (fgObject k A).X l₁ l₂).inv.hom.hom
        (pureTensor v (l₁ ++ l₂).length (l₁ ++ l₂)) =
      pureTensor v l₁.length l₁ ⊗ₜ[k] pureTensor v l₂.length l₂ := by
  rw [← tensorPowAppend_hom_pureTensor]
  have h := (tensorPowAppend (fgObject k A).X l₁ l₂).hom_inv_id
  exact congrArg
    (fun f => f.hom.hom (pureTensor v l₁.length l₁ ⊗ₜ[k] pureTensor v l₂.length l₂)) h

/-- Linear endomorphisms on the factors act on the vectors of a pure tensor. -/
theorem tensorMap_pureTensor (g : X → A →ₗ[k] A) (v : X → A) (l : List X) :
    (tensorMap (fgObject k A).X (fun x => fgEnd (g x)) l).hom.hom (pureTensor v l.length l) =
      pureTensor (fun x => g x (v x)) l.length l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change g x (v x) ⊗ₜ[k] (tensorMap (fgObject k A).X (fun x => fgEnd (g x)) l).hom.hom
      (pureTensor v l.length l) = _
    rw [ih]
    rfl

/-- The iterated product of a pure tensor is the product of its vectors, in order. -/
theorem mulPow_pureTensor (v : X → A) (l : List X) :
    (mulPow (fgObject k A).X l.length).hom.hom (pureTensor v l.length l) = (l.map v).prod := by
  induction l with
  | nil =>
    change algebraMap k A 1 = _
    simp
  | cons x l ih =>
    change v x * (show A from (mulPow (fgObject k A).X l.length).hom.hom
      (pureTensor v l.length l)) = _
    rw [ih, List.map_cons, List.prod_cons]

/-- The morphism of the upper circles on a pure tensor: for every circle its form at the
product of the vectors of its crossings, all multiplied. -/
theorem upperHom_pureTensor (Q : Integrals (fgObject k A).X) (φ : ℤ → A →ₗ[k] k)
    (hφ : ∀ m, Q.twistedIntegral m = fgForm (φ m)) (v : X → A) (upper : List (ℤ × List X)) :
    (Q.upperHom upper).hom.hom (pureTensor v _ (upper.flatMap Prod.snd)) =
      (upper.map fun c => φ c.1 (c.2.map v).prod).prod := by
  induction upper with
  | nil => rfl
  | cons c cs ih =>
    change (λ_ (𝟙_ (FGModuleCat.{u} k))).hom.hom.hom
      (((mulPow (fgObject k A).X c.2.length ≫ Q.twistedIntegral c.1) ⊗ₘ Q.upperHom cs).hom.hom
        ((tensorPowAppend (fgObject k A).X c.2 (cs.flatMap Prod.snd)).inv.hom.hom
          (pureTensor v (c.2 ++ cs.flatMap Prod.snd).length (c.2 ++ cs.flatMap Prod.snd)))) = _
    rw [tensorPowAppend_inv_pureTensor, hφ]
    change φ c.1 ((mulPow (fgObject k A).X c.2.length).hom.hom (pureTensor v c.2.length c.2)) •
      (Q.upperHom cs).hom.hom (pureTensor v _ (cs.flatMap Prod.snd)) = _
    rw [mulPow_pureTensor, ih, List.map_cons, List.prod_cons, smul_eq_mul]

/-- Two linear maps on the tensor power with one factor for each entry of a list without
repetitions agree when they agree on the pure tensors. -/
theorem ext_pureTensor [DecidableEq X] {M : Type*} [AddCommMonoid M] [Module k M] :
    ∀ (l : List X), l.Nodup →
      ∀ (Φ Ψ : (tensorPow (fgObject k A).X l.length : FGModuleCat.{u} k) →ₗ[k] M),
        (∀ v : X → A, Φ (pureTensor v l.length l) = Ψ (pureTensor v l.length l)) → Φ = Ψ
  | [], _, Φ, Ψ, h => by
    refine LinearMap.ext_ring ?_
    exact h fun _ => 0
  | x :: l, hl, Φ, Ψ, h => by
    refine TensorProduct.ext' fun (a : A) T => ?_
    have hx : x ∉ l := (List.nodup_cons.1 hl).1
    have key := ext_pureTensor l (List.nodup_cons.1 hl).2
      (Φ ∘ₗ TensorProduct.mk k A _ a) (Ψ ∘ₗ TensorProduct.mk k A _ a) (fun v => by
        have h1 : Φ (Function.update v x a x ⊗ₜ[k]
              pureTensor (Function.update v x a) l.length l) =
            Ψ (Function.update v x a x ⊗ₜ[k] pureTensor (Function.update v x a) l.length l) :=
          h (Function.update v x a)
        have h2 : pureTensor (k := k) (Function.update v x a) l.length l =
            pureTensor v l.length l :=
          pureTensor_congr _ _ fun y hy =>
            Function.update_of_ne (fun hyx : y = x => hx (hyx ▸ hy)) _ _
        rw [h2, Function.update_self] at h1
        exact h1)
    exact LinearMap.congr_fun key T

end PureTensors

section Forms

/-- The linear form `ψ x₁ ⊗ ψ x₂ ⊗ ⋯` on the tensor power with `n` factors of the Hopf object
of `A`, for the first `n` entries `x₁, x₂, …` of the list `l`: on a pure tensor it is the
product of the values of the forms on the vectors. It is `0` when the list has fewer than `n`
entries. -/
noncomputable def pairList (ψ : X → A →ₗ[k] k) :
    (n : ℕ) → List X → ((tensorPow (fgObject k A).X n : FGModuleCat.{u} k) →ₗ[k] k)
  | 0, _ => (LinearMap.id : k →ₗ[k] k)
  | _ + 1, [] => (0 : A ⊗[k] _ →ₗ[k] k)
  | n + 1, x :: l => LinearMap.mul' k k ∘ₗ TensorProduct.map (ψ x) (pairList ψ n l)

/-- The form of a list on a pure tensor is the product of the values on its vectors. -/
theorem pairList_pureTensor (ψ : X → A →ₗ[k] k) (v : X → A) (l : List X) :
    pairList ψ l.length l (pureTensor v l.length l) = (l.map fun x => ψ x (v x)).prod := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change ψ x (v x) * pairList ψ l.length l (pureTensor v l.length l) = _
    rw [ih, List.map_cons, List.prod_cons]

/-- The form of two joined lists is the product of the forms of the lists. -/
theorem pairList_comp_tensorPowAppend (ψ : X → A →ₗ[k] k) (l₁ l₂ : List X) :
    pairList ψ (l₁ ++ l₂).length (l₁ ++ l₂) ∘ₗ
        (tensorPowAppend (fgObject k A).X l₁ l₂).hom.hom.hom =
      LinearMap.mul' k k ∘ₗ
        TensorProduct.map (pairList ψ l₁.length l₁) (pairList ψ l₂.length l₂) := by
  induction l₁ with
  | nil =>
    refine TensorProduct.ext' fun (c : k) T => ?_
    change pairList ψ l₂.length l₂ (c • T) = c * pairList ψ l₂.length l₂ T
    rw [map_smul, smul_eq_mul]
  | cons x l₁ ih =>
    refine TensorProduct.ext_threefold fun (a : A) T T₂ => ?_
    change ψ x a * (pairList ψ (l₁ ++ l₂).length (l₁ ++ l₂) ∘ₗ
        (tensorPowAppend (fgObject k A).X l₁ l₂).hom.hom.hom) (T ⊗ₜ[k] T₂) =
      (ψ x a * pairList ψ l₁.length l₁ T) * pairList ψ l₂.length l₂ T₂
    rw [ih, mul_assoc]
    rfl

/-- The form of two joined lists on two tensors side by side. -/
theorem pairList_tensorPowAppend (ψ : X → A →ₗ[k] k) (l₁ l₂ : List X)
    (T₁ : (tensorPow (fgObject k A).X l₁.length : FGModuleCat.{u} k))
    (T₂ : (tensorPow (fgObject k A).X l₂.length : FGModuleCat.{u} k)) :
    pairList ψ (l₁ ++ l₂).length (l₁ ++ l₂)
        ((tensorPowAppend (fgObject k A).X l₁ l₂).hom.hom.hom (T₁ ⊗ₜ[k] T₂)) =
      pairList ψ l₁.length l₁ T₁ * pairList ψ l₂.length l₂ T₂ :=
  LinearMap.congr_fun (pairList_comp_tensorPowAppend ψ l₁ l₂) (T₁ ⊗ₜ[k] T₂)

/-- The form of a list on the iterated coproduct of a vector is the convolution product of the
forms at the vector. -/
theorem pairList_comulPow (ψ : X → A →ₗ[k] k) (l : List X) (e : A) :
    pairList ψ l.length l ((comulPow (fgObject k A).X l.length).hom.hom e) =
      (l.map fun x => toConv (ψ x)).prod e := by
  induction l generalizing e with
  | nil =>
    change Coalgebra.counit e = (1 : WithConv (A →ₗ[k] k)) e
    simp [LinearMap.convOne_def]
  | cons x l ih =>
    rw [List.map_cons, List.prod_cons]
    change LinearMap.mul' k k ((TensorProduct.map (ψ x) (pairList ψ l.length l) ∘ₗ
      ((comulPow (fgObject k A).X l.length).hom.hom).lTensor A) (Coalgebra.comul e)) = _
    have h : pairList ψ l.length l ∘ₗ (comulPow (fgObject k A).X l.length).hom.hom =
        ((l.map fun x => toConv (ψ x)).prod).ofConv := LinearMap.ext ih
    rw [LinearMap.map_comp_lTensor, h]
    rfl

/-- Linear endomorphisms on the factors pass to the forms of a list. -/
theorem pairList_comp_tensorMap (ψ : X → A →ₗ[k] k) (g : X → A →ₗ[k] A) (l : List X) :
    pairList ψ l.length l ∘ₗ (tensorMap (fgObject k A).X (fun x => fgEnd (g x)) l).hom.hom =
      pairList (fun x => ψ x ∘ₗ g x) l.length l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    refine TensorProduct.ext' fun (a : A) T => ?_
    change ψ x (g x a) * (pairList ψ l.length l ∘ₗ
      (tensorMap (fgObject k A).X (fun x => fgEnd (g x)) l).hom.hom) T = _
    rw [ih]
    rfl

/-- The form of the crossings on the morphism of the lower circles: for every circle the
convolution product of the forms of its crossings, each after the linear map of its crossing,
at the vector of the circle; all multiplied. -/
theorem pairList_lowerHom (Q : Integrals (fgObject k A).X) (e : ℤ → A)
    (he : ∀ m, Q.twistedCointegral m = fgVector (e m)) (ψ : X → A →ₗ[k] k)
    (g : X → A →ₗ[k] A) (lower : List (ℤ × List X)) :
    pairList ψ _ (lower.flatMap Prod.snd)
        ((Q.lowerHom (fun x => fgEnd (g x)) lower).hom.hom (1 : k)) =
      (lower.map fun c => (c.2.map fun x => toConv (ψ x ∘ₗ g x)).prod (e c.1)).prod := by
  induction lower with
  | nil => rfl
  | cons c cs ih =>
    change pairList ψ (c.2 ++ cs.flatMap Prod.snd).length (c.2 ++ cs.flatMap Prod.snd)
      ((tensorPowAppend (fgObject k A).X c.2 (cs.flatMap Prod.snd)).hom.hom.hom
        (((Q.twistedCointegral c.1 ≫ comulPow (fgObject k A).X c.2.length ≫
            tensorMap (fgObject k A).X (fun x => fgEnd (g x)) c.2).hom.hom (1 : k)) ⊗ₜ[k]
          ((Q.lowerHom (fun x => fgEnd (g x)) cs).hom.hom (1 : k)))) = _
    rw [pairList_tensorPowAppend, ih, he]
    change (pairList ψ c.2.length c.2 ∘ₗ
        (tensorMap (fgObject k A).X (fun x => fgEnd (g x)) c.2).hom.hom)
      ((comulPow (fgObject k A).X c.2.length).hom.hom ((1 : k) • e c.1)) * _ = _
    rw [pairList_comp_tensorMap, one_smul, pairList_comulPow, List.map_cons, List.prod_cons]

end Forms

section Main

open Module

/-- For a code in which every crossing stands exactly once on the lower circles and exactly
once on the upper circles, the contraction of the Hopf object of a finite-dimensional Hopf
algebra `A` is a scalar times the identity of the unit object: the contraction
`Kuperberg.contraction` of the Hopf algebra in a basis `b`, in which a lower circle `(m, l)`
carries the vector `e m` of its twisted cointegral and the list `l`, an upper circle `(m, l)`
the linear form `φ m` of its twisted integral and the list `l`, and the crossing `x` the linear
map `g (n x) (t x)` of its endomorphism. -/
theorem contraction_fg_eq_smul [Fintype X] [DecidableEq X] {ι : Type*} [Fintype ι]
    (b : Basis ι k A) (Q : Integrals (fgObject k A).X) (e : ℤ → A) (φ : ℤ → A →ₗ[k] k)
    (g : ℤ → ℤ → A →ₗ[k] A) (he : ∀ m, Q.twistedCointegral m = fgVector (e m))
    (hφ : ∀ m, Q.twistedIntegral m = fgForm (φ m))
    (hg : ∀ n t, Q.crossing n t = fgEnd (g n t))
    (lower upper : List (ℤ × List X)) (n t : X → ℤ)
    (hl : ∀ x, (lower.flatMap Prod.snd).count x = 1)
    (hu : ∀ x, (upper.flatMap Prod.snd).count x = 1) :
    Integrals.IsDiagramValue.contraction Q lower upper n t =
      contraction b (lower.map fun c => (e c.1, c.2)) (upper.map fun c => (φ c.1, c.2))
          (fun x => g (n x) (t x)) • 𝟙 (𝟙_ (FGModuleCat.{u} k)) := by
  classical
  have hperm : (lower.flatMap Prod.snd).Perm (upper.flatMap Prod.snd) :=
    List.perm_iff_count.2 fun x => by rw [hl, hu]
  have hnd : (lower.flatMap Prod.snd).Nodup :=
    List.nodup_iff_count_le_one.2 fun x => (hl x).le
  have hmem : ∀ x, x ∈ lower.flatMap Prod.snd := fun x =>
    List.count_pos_iff.1 (by rw [hl]; exact Nat.one_pos)
  have hl' : ∀ x, ((lower.map fun c => (e c.1, c.2)).map Prod.snd).flatten.count x = 1 := by
    intro x
    rw [List.map_map]
    exact hl x
  have hu' : ∀ x, ((upper.map fun c => (φ c.1, c.2)).map Prod.snd).flatten.count x = 1 := by
    intro x
    rw [List.map_map]
    exact hu x
  rw [Integrals.IsDiagramValue.contraction, dif_pos hperm,
    show (fun x => Q.crossing (n x) (t x)) = fun x => fgEnd (g (n x) (t x)) from
      funext fun x => hg _ _]
  refine FGModuleCat.hom_ext (LinearMap.ext_ring ?_)
  let G := upperForm (upper.map fun c => (φ c.1, c.2)) hu' (fun _ => LinearMap.id)
  let Φ : (tensorPow (fgObject k A).X (lower.flatMap Prod.snd).length : FGModuleCat.{u} k)
      →ₗ[k] k :=
    (Q.upperHom upper).hom.hom ∘ₗ
      (eqToHom (congrArg (tensorPow (fgObject k A).X) hperm.length_eq)).hom.hom ∘ₗ
      (swapWord (fgObject k A).X _
        (sortWord (lower.flatMap Prod.snd) (upper.flatMap Prod.snd) 0)).hom.hom
  let Ψ : (tensorPow (fgObject k A).X (lower.flatMap Prod.snd).length : FGModuleCat.{u} k)
      →ₗ[k] k :=
    ∑ a : X → ι, G (fun x => b (a x)) •
      pairList (fun x => b.coord (a x)) _ (lower.flatMap Prod.snd)
  have hΦΨ : Φ = Ψ := by
    refine ext_pureTensor _ hnd Φ Ψ fun v => ?_
    have h1 : Φ (pureTensor v _ (lower.flatMap Prod.snd)) = G v := by
      change (Q.upperHom upper).hom.hom
        ((eqToHom (congrArg (tensorPow (fgObject k A).X) hperm.length_eq)).hom.hom
          ((swapWord (fgObject k A).X _
            (sortWord (lower.flatMap Prod.snd) (upper.flatMap Prod.snd) 0)).hom.hom
              (pureTensor v _ (lower.flatMap Prod.snd)))) = _
      rw [swapWord_pureTensor v _ _ _ rfl,
        show applyWord (sortWord (lower.flatMap Prod.snd) (upper.flatMap Prod.snd) 0)
          (lower.flatMap Prod.snd) = upper.flatMap Prod.snd from applyWord_sortWord hperm [],
        eqToHom_pureTensor v hperm.length_eq, upperHom_pureTensor Q φ hφ]
      simp [G, upperForm, List.map_map, Function.comp_def]
    have h2 : Ψ (pureTensor v _ (lower.flatMap Prod.snd)) = G v := by
      rw [multilinear_eq_sum_coord b G v]
      simp only [Ψ, LinearMap.sum_apply, LinearMap.smul_apply, pairList_pureTensor, smul_eq_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_comm, ← List.prod_toFinset _ hnd]
      congr 2
      ext x
      simp [hmem x]
    rw [h1, h2]
  change Φ ((Q.lowerHom (fun x => fgEnd (g (n x) (t x))) lower).hom.hom (1 : k)) =
    contraction b (lower.map fun c => (e c.1, c.2)) (upper.map fun c => (φ c.1, c.2))
      (fun x => g (n x) (t x)) • (1 : k)
  rw [hΦΨ]
  simp only [Ψ, LinearMap.sum_apply, LinearMap.smul_apply, pairList_lowerHom Q e he, smul_eq_mul,
    mul_one]
  rw [contraction_eq_basisContraction b _ _ _ hl' hu']
  have key := basisContraction_comp b (lowerForm (lower.map fun c => (e c.1, c.2)) hl') G
    (fun x => g (n x) (t x))
  have h3 : basisContraction b (⇑(lowerForm (lower.map fun c => (e c.1, c.2)) hl'))
      (⇑(upperForm (upper.map fun c => (φ c.1, c.2)) hu' fun x => g (n x) (t x))) =
      basisContraction b (⇑(lowerForm (lower.map fun c => (e c.1, c.2)) hl'))
        (fun h => G fun x => g (n x) (t x) (h x)) := rfl
  rw [h3, ← key]
  unfold basisContraction
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_comm]
  congr 1
  simp [lowerForm, List.map_map, Function.comp_def]

end Main

end Kuperberg
