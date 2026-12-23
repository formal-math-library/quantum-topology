/-
Linear maps between function spaces defined by spans of finite types (pull back along one leg,
sum along the fibres of the other).
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# The linear map of a span of finite types

A span `A ←p– S –q→ B` with `S` finite defines a linear map
`LinearMap.spanMap k p q : (A → k) →ₗ[k] (B → k)`: a function `f` on `A` goes to the function
`b ↦ ∑ s with q s = b, f (p s)` on `B`.  Composition of such maps is computed by the fibre
product of the spans (`LinearMap.spanMap_comp`), and products of spans correspond to tensor
products of the maps (`LinearMap.funTensor_comp_map_spanMap`).

## Main definitions

* `LinearMap.spanMap k p q`: pull back along `p`, then sum along the fibres of `q`.
* `LinearMap.funTensor k A A'`: the map `(A → k) ⊗ (A' → k) → (A × A' → k)` sending `f ⊗ g` to
  `(a, a') ↦ f a * g a'`; a bijection when `A'` is finite.
-/

open scoped TensorProduct

namespace LinearMap

variable (k : Type*) [CommSemiring k] {A B C S T P A' B' S' : Type*}

open Classical in
/-- The linear map `(A → k) → (B → k)` defined by a span `A ←p– S –q→ B` with `S` finite:
the value at `b` of the image of `f` is the sum of `f (p s)` over the `s` with `q s = b`. -/
noncomputable def spanMap [Finite S] (p : S → A) (q : S → B) : (A → k) →ₗ[k] (B → k) :=
  let _ : Fintype S := Fintype.ofFinite S
  { toFun := fun f b => ∑ s : S, if q s = b then f (p s) else 0
    map_add' := fun f g => by
      funext b
      simp only [Pi.add_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      split_ifs <;> simp
    map_smul' := fun r f => by
      funext b
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      split_ifs <;> simp }

variable {k}

/-- The formula for `spanMap`, for any choice of the instances that make the sum computable. -/
theorem spanMap_apply [Fintype S] [DecidableEq B] (p : S → A) (q : S → B) (f : A → k) (b : B) :
    spanMap k p q f b = ∑ s : S, if q s = b then f (p s) else 0 := by
  unfold spanMap
  simp only [coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr (by ext; simp) fun s _ => ?_
  congr

/-- Spans which correspond under a bijection of their middle terms define the same map. -/
theorem spanMap_congr [Finite S] [Finite T] (e : S ≃ T) {p : S → A} {q : S → B} {p' : T → A}
    {q' : T → B} (hp : ∀ s, p' (e s) = p s) (hq : ∀ s, q' (e s) = q s) :
    spanMap k p q = spanMap k p' q' := by
  classical
  let _ := Fintype.ofFinite S
  let _ := Fintype.ofFinite T
  ext f b
  rw [spanMap_apply, spanMap_apply]
  exact Fintype.sum_equiv e _ _ fun s => by rw [hp, hq]

/-- The composite of the maps of two spans `A ← S → B` and `B ← T → C` is the map of the span
`A ← P → C`, for every `P` which is a fibre product of `S` and `T` over `B`. -/
theorem spanMap_comp [Finite S] [Finite T] [Finite P] (p : S → A) (q : S → B) (p' : T → B)
    (q' : T → C) (π₁ : P → S) (π₂ : P → T) (hπ : ∀ x, q (π₁ x) = p' (π₂ x))
    (hinj : ∀ x y, π₁ x = π₁ y → π₂ x = π₂ y → x = y)
    (hsurj : ∀ s t, q s = p' t → ∃ x, π₁ x = s ∧ π₂ x = t) :
    spanMap k p' q' ∘ₗ spanMap k p q = spanMap k (p ∘ π₁) (q' ∘ π₂) := by
  classical
  let _ := Fintype.ofFinite S
  let _ := Fintype.ofFinite T
  let _ := Fintype.ofFinite P
  ext f c
  rw [comp_apply, spanMap_apply, spanMap_apply]
  simp_rw [spanMap_apply, ← Finset.sum_filter]
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_bij (fun x _ => ⟨π₂ x, π₁ x⟩) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hx
    simp [hx, hπ]
  · intro x _ y _ hxy
    simp only [Sigma.mk.injEq, heq_eq_eq] at hxy
    exact hinj x y hxy.2 hxy.1
  · rintro ⟨t, s⟩ hts
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hts
    obtain ⟨x, rfl, rfl⟩ := hsurj s t hts.2
    exact ⟨x, by simp [hts.1], rfl⟩
  · intro x _
    rfl

/-- When the second leg `q` of a span is a bijection and the first leg factors as `h ∘ q`, the
map of the span is composition with `h`. -/
theorem spanMap_eq_funLeft [Finite S] {p : S → A} {q : S → B} (h : B → A)
    (hq : Function.Bijective q) (hp : ∀ s, h (q s) = p s) :
    spanMap k p q = funLeft k k h := by
  classical
  let _ := Fintype.ofFinite S
  ext f b
  rw [spanMap_apply, funLeft_apply]
  obtain ⟨s₀, rfl⟩ := hq.2 b
  rw [Finset.sum_eq_single s₀]
  · simp [hp]
  · intro s _ hs
    rw [if_neg (fun h' => hs (hq.1 h'))]
  · intro h'
    exact absurd (Finset.mem_univ _) h'

/-- Composing the first leg of a span with a map `g` precomposes the map of the span with
composition by `g`. -/
theorem spanMap_comp_left [Finite S] (p : S → A) (q : S → B) (g : A → A') :
    spanMap k (g ∘ p) q = spanMap k p q ∘ₗ funLeft k k g := by
  classical
  let _ := Fintype.ofFinite S
  ext f b
  simp only [comp_apply, spanMap_apply, funLeft_apply, Function.comp_apply]

/-- Composing the second leg of a span with the inverse of a bijection `e` composes the map of
the span with composition by `e`. -/
theorem spanMap_comp_right [Finite S] (p : S → A) (q : S → B) (e : B' ≃ B) :
    spanMap k p (e.symm ∘ q) = funLeft k k e ∘ₗ spanMap k p q := by
  classical
  let _ := Fintype.ofFinite S
  ext f b
  simp only [comp_apply, spanMap_apply, funLeft_apply, Function.comp_apply,
    Equiv.symm_apply_eq]

/-- The map of the identity span is the identity. -/
theorem spanMap_id [Finite A] : spanMap k (_root_.id : A → A) _root_.id = LinearMap.id := by
  rw [spanMap_eq_funLeft (p := _root_.id) (q := _root_.id) _root_.id Function.bijective_id
    fun _ => rfl]
  rfl

variable (k A A')

/-- The linear map `(A → k) ⊗ (A' → k) → (A × A' → k)` which sends `f ⊗ g` to the function
`(a, a') ↦ f a * g a'`. -/
def funTensor : (A → k) ⊗[k] (A' → k) →ₗ[k] (A × A' → k) :=
  TensorProduct.lift
    (LinearMap.mk₂ k (fun (f : A → k) (g : A' → k) (x : A × A') => f x.1 * g x.2)
      (fun f f' g => by funext x; simp [add_mul])
      (fun r f g => by funext x; simp [mul_assoc])
      (fun f g g' => by funext x; simp [mul_add])
      (fun r f g => by funext x; simp [mul_left_comm]))

variable {k A A'}

@[simp]
theorem funTensor_tmul (f : A → k) (g : A' → k) (x : A × A') :
    funTensor k A A' (f ⊗ₜ g) x = f x.1 * g x.2 :=
  rfl

/-- For a finite type `A'`, the map `(A → k) ⊗ (A' → k) → (A × A' → k)` is a bijection. -/
theorem funTensor_bijective [Finite A'] : Function.Bijective (funTensor k A A') := by
  classical
  let _ := Fintype.ofFinite A'
  let e : (A' → A → k) ≃ₗ[k] (A × A' → k) :=
    { toFun := fun h x => h x.2 x.1
      invFun := fun u a' a => u (a, a')
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have : funTensor k A A' = (e.toLinearMap ∘ₗ
      (TensorProduct.piScalarRight k k (A → k) A').toLinearMap) := by
    refine TensorProduct.ext' fun f g => ?_
    funext x
    simp [e, mul_comm]
  rw [this]
  exact (e.bijective.comp (TensorProduct.piScalarRight k k (A → k) A').bijective)

/-- The map of a product of two spans is the tensor product of their maps, under the
identification of functions on a product with tensors of functions. -/
theorem funTensor_comp_map_spanMap [Finite S] [Finite S'] (p : S → A) (q : S → B)
    (p' : S' → A') (q' : S' → B') :
    funTensor k B B' ∘ₗ TensorProduct.map (spanMap k p q) (spanMap k p' q') =
      spanMap k (Prod.map p p') (Prod.map q q') ∘ₗ funTensor k A A' := by
  classical
  let _ := Fintype.ofFinite S
  let _ := Fintype.ofFinite S'
  refine TensorProduct.ext' fun f g => ?_
  funext x
  simp only [comp_apply, TensorProduct.map_tmul, funTensor_tmul, spanMap_apply,
    Fintype.sum_prod_type, Finset.sum_mul_sum, Prod.map_apply]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
  by_cases h1 : q s = x.1 <;> by_cases h2 : q' s' = x.2 <;> simp [h1, h2, Prod.ext_iff]

end LinearMap
