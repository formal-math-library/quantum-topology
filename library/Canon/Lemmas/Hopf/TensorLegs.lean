/-
Maps between tensor powers of an algebra that are used to write the laws of
quasi-bialgebras: the comultiplication on the last leg, and multiplication with inserted
elements.
-/
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Tactic.Group

/-!
# Leg maps on tensor powers

Tensor powers are bracketed to the left, `(H ⊗ H) ⊗ H`. For an algebra map
`Δ : H → H ⊗ H` the map `id ⊗ Δ` lands in `A ⊗ (H ⊗ H)`; `Hopf.comulLast` follows it by
the reassociation, so that it lands in `(A ⊗ H) ⊗ H`.

`Hopf.mulInsertTwo`, `Hopf.mulInsertThree` and `Hopf.mulInsertFour` multiply the legs of a
tensor together after applying linear maps to them and inserting fixed elements between them.

`Hopf.conjHom F u` is the conjugate `x ↦ u⁻¹ * F x * u` of an algebra map by a unit. The
last part of the file conjugates an algebra map `Δ : H → H ⊗ H` by a unit `J` of `H ⊗ H`,
and passes from an invertible `Φ` in the triple tensor power to the twisted element `Φ'`,
the product of the inverses of `1 ⊗ J` and of `Δ` applied to the second leg of `J`, of `Φ`,
of `Δ` applied to the first leg of `J`, and of `J ⊗ 1`. Quasi-coassociativity, the pentagon
identity and the counit laws pass to the conjugated data (`Hopf.twist_comul_associator`,
`Hopf.twist_pentagon`, `Hopf.twist_counit_comul`, `Hopf.twist_comul_counit`,
`Hopf.twist_counit_associator`); conjugating twice is conjugating by the product
(`Hopf.twist_twist`), the construction is natural (`Hopf.map_twist`), and replacing `J` by
`Δ(v) * J * (v ⊗ v)⁻¹` for a unit `v` conjugates `Φ'` by `v ⊗ v ⊗ v` (`Hopf.twist_gauge`).

For an antimultiplicative linear map `S` and elements `α`, `β` satisfying the laws of an
antipode for `Δ`, `ε` and `Φ`, the same map with `∑ S Jᵢ * α * J'ᵢ` and
`∑ J̄ᵢ * β * S J̄'ᵢ`, where `J = ∑ Jᵢ ⊗ J'ᵢ` and `J⁻¹ = ∑ J̄ᵢ ⊗ J̄'ᵢ`, satisfies them for the
conjugated data (`Hopf.twist_antipode_left`, `Hopf.twist_antipode_right`,
`Hopf.twist_antipode_mid`, `Hopf.twist_antipode_outer`).

The pentagon identity and the counit laws give `1` when `ε` is applied to the first or to the
last leg of `Φ` (`Hopf.counit_first_associator`, `Hopf.counit_last_associator`). For two
triples `(S, α, β)` and `(S', α', β')` satisfying the laws of an antipode, the element
`v = ∑ S x * α * y * β' * S' z`, where `Φ⁻¹ = ∑ x ⊗ y ⊗ z`, satisfies `S a * v = v * S' a`,
`v * α' = α` and `β * v = β'` (`Hopf.mulInsertThree_outer_intertwine`,
`Hopf.antipode_unique_left`, `Hopf.antipode_unique_right`); the last two contract the
pentagon identity with `Hopf.mulInsertFour`.
-/

open TensorProduct

namespace Hopf

universe u v w

variable {k : Type u} {H : Type v} [CommRing k] [Ring H] [Algebra k H]

/-- The map `id ⊗ Δ` on `A ⊗ H`, read in the left bracketing: it sends `a ⊗ h` to
`∑ (a ⊗ h₁) ⊗ h₂`, where `Δ h = ∑ h₁ ⊗ h₂`. -/
def comulLast (A : Type w) [Ring A] [Algebra k A] (Δ : H →ₐ[k] H ⊗[k] H) :
    A ⊗[k] H →ₐ[k] (A ⊗[k] H) ⊗[k] H :=
  (Algebra.TensorProduct.assoc k k k A H H).symm.toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id k A) Δ)

/-- On a pure tensor, `comulLast` applies `Δ` to the right factor and reassociates. -/
theorem comulLast_tmul (A : Type w) [Ring A] [Algebra k A] (Δ : H →ₐ[k] H ⊗[k] H)
    (a : A) (h : H) :
    comulLast A Δ (a ⊗ₜ[k] h) =
      (Algebra.TensorProduct.assoc k k k A H H).symm (a ⊗ₜ[k] Δ h) := by
  simp [comulLast]

/-- The linear map `H ⊗ H → H` sending `a ⊗ b` to `f a * x * g b`. -/
def mulInsertTwo (f : H →ₗ[k] H) (x : H) (g : H →ₗ[k] H) : H ⊗[k] H →ₗ[k] H :=
  LinearMap.mul' k H ∘ₗ TensorProduct.map (LinearMap.mulRight k x ∘ₗ f) g

/-- The value of `mulInsertTwo` on a pure tensor. -/
@[simp]
theorem mulInsertTwo_tmul (f : H →ₗ[k] H) (x : H) (g : H →ₗ[k] H) (a b : H) :
    mulInsertTwo f x g (a ⊗ₜ[k] b) = f a * x * g b := by
  simp [mulInsertTwo]

/-- The linear map `(H ⊗ H) ⊗ H → H` sending `(a ⊗ b) ⊗ c` to
`f a * x * g b * y * h c`. -/
def mulInsertThree (f : H →ₗ[k] H) (x : H) (g : H →ₗ[k] H) (y : H) (h : H →ₗ[k] H) :
    (H ⊗[k] H) ⊗[k] H →ₗ[k] H :=
  LinearMap.mul' k H ∘ₗ TensorProduct.map (LinearMap.mulRight k y ∘ₗ mulInsertTwo f x g) h

/-- The value of `mulInsertThree` on a pure tensor. -/
@[simp]
theorem mulInsertThree_tmul (f : H →ₗ[k] H) (x : H) (g : H →ₗ[k] H) (y : H)
    (h : H →ₗ[k] H) (a b c : H) :
    mulInsertThree f x g y h ((a ⊗ₜ[k] b) ⊗ₜ[k] c) = f a * x * g b * y * h c := by
  simp [mulInsertThree]

/-- The value of `mulInsertThree` on `z ⊗ c` for an arbitrary `z`. -/
theorem mulInsertThree_tmul_right (f : H →ₗ[k] H) (x : H) (g : H →ₗ[k] H) (y : H)
    (h : H →ₗ[k] H) (z : H ⊗[k] H) (c : H) :
    mulInsertThree f x g y h (z ⊗ₜ[k] c) = mulInsertTwo f x g z * y * h c := by
  simp [mulInsertThree]

/-- The linear map `((H ⊗ H) ⊗ H) ⊗ H → H` sending `((a ⊗ b) ⊗ c) ⊗ d` to
`f a * x * g b * y * h c * z * i d`. -/
def mulInsertFour (f : H →ₗ[k] H) (x : H) (g : H →ₗ[k] H) (y : H) (h : H →ₗ[k] H) (z : H)
    (i : H →ₗ[k] H) : ((H ⊗[k] H) ⊗[k] H) ⊗[k] H →ₗ[k] H :=
  LinearMap.mul' k H ∘ₗ TensorProduct.map (LinearMap.mulRight k z ∘ₗ mulInsertThree f x g y h) i

/-- The value of `mulInsertFour` on `t ⊗ d`. -/
theorem mulInsertFour_tmul (f : H →ₗ[k] H) (x : H) (g : H →ₗ[k] H) (y : H) (h : H →ₗ[k] H)
    (z : H) (i : H →ₗ[k] H) (t : (H ⊗[k] H) ⊗[k] H) (d : H) :
    mulInsertFour f x g y h z i (t ⊗ₜ[k] d) = mulInsertThree f x g y h t * z * i d := by
  simp [mulInsertFour]

section Conj

variable {A : Type*} {B : Type*} {C : Type*} [Ring A] [Algebra k A]
  [Ring B] [Algebra k B] [Ring C] [Algebra k C]

/-- The conjugate `x ↦ u⁻¹ * F x * u` of an algebra map `F` by a unit `u`. -/
def conjHom (F : A →ₐ[k] B) (u : Bˣ) : A →ₐ[k] B where
  toFun x := ↑u⁻¹ * F x * ↑u
  map_one' := by simp
  map_mul' x y := by simp [mul_assoc]
  map_zero' := by simp
  map_add' x y := by simp [mul_add, add_mul]
  commutes' r := by
    rw [AlgHom.commutes, ← Algebra.commutes, mul_assoc, Units.inv_mul, mul_one]

/-- The value of a conjugated algebra map. -/
@[simp]
theorem conjHom_apply (F : A →ₐ[k] B) (u : Bˣ) (x : A) : conjHom F u x = ↑u⁻¹ * F x * ↑u :=
  rfl

/-- The conjugate of an algebra map by `u` sends a unit `x` to `u⁻¹ * F x * u`. -/
theorem units_map_conjHom (F : A →ₐ[k] B) (u : Bˣ) (x : Aˣ) :
    Units.map (conjHom F u).toMonoidHom x = u⁻¹ * Units.map F.toMonoidHom x * u :=
  Units.ext rfl

/-- Two composites of algebra maps that agree pointwise agree on units. -/
theorem units_map_map_congr {B' : Type*} [Ring B'] [Algebra k B'] {F : B →ₐ[k] C}
    {G : A →ₐ[k] B} {F' : B' →ₐ[k] C} {G' : A →ₐ[k] B'} (h : ∀ x, F (G x) = F' (G' x))
    (u : Aˣ) :
    Units.map F.toMonoidHom (Units.map G.toMonoidHom u) =
      Units.map F'.toMonoidHom (Units.map G'.toMonoidHom u) :=
  Units.ext (h u)

/-- A composite of algebra maps that agrees pointwise with an algebra map agrees with it on
units. -/
theorem units_map_map_eq {F : B →ₐ[k] C} {G : A →ₐ[k] B} {F' : A →ₐ[k] C}
    (h : ∀ x, F (G x) = F' x) (u : Aˣ) :
    Units.map F.toMonoidHom (Units.map G.toMonoidHom u) = Units.map F'.toMonoidHom u :=
  Units.ext (h u)

/-- An algebra map that sends a unit to `1` sends its inverse to `1`. -/
theorem map_units_inv_eq_one (F : A →ₐ[k] B) (u : Aˣ) (h : F u.val = 1) : F (u⁻¹).val = 1 := by
  have := congrArg F u.inv_mul
  rwa [map_mul, h, mul_one, map_one] at this

/-- Composing a conjugated algebra map with `G` conjugates the composite by the image of the
unit. -/
theorem comp_conjHom (G : B →ₐ[k] C) (F : A →ₐ[k] B) (u : Bˣ) :
    G.comp (conjHom F u) = conjHom (G.comp F) (Units.map G.toMonoidHom u) :=
  AlgHom.ext fun x => by simp

/-- Tensoring a conjugated algebra map with the identity on the right conjugates by
`u ⊗ 1`. -/
theorem map_conjHom_id (F : A →ₐ[k] B) (u : Bˣ) :
    Algebra.TensorProduct.map (conjHom F u) (AlgHom.id k C) =
      conjHom (Algebra.TensorProduct.map F (AlgHom.id k C))
        (Units.map (Algebra.TensorProduct.includeLeft : B →ₐ[k] B ⊗[k] C).toMonoidHom u) := by
  ext x
  · simp [Algebra.TensorProduct.tmul_mul_tmul]
  · simp [Algebra.TensorProduct.tmul_mul_tmul]

/-- Tensoring a conjugated algebra map with the identity on the left conjugates by
`1 ⊗ u`. -/
theorem map_id_conjHom (F : A →ₐ[k] B) (u : Bˣ) :
    Algebra.TensorProduct.map (AlgHom.id k C) (conjHom F u) =
      conjHom (Algebra.TensorProduct.map (AlgHom.id k C) F)
        (Units.map (Algebra.TensorProduct.includeRight : B →ₐ[k] C ⊗[k] B).toMonoidHom u) := by
  ext x
  · simp [Algebra.TensorProduct.tmul_mul_tmul]
  · simp [Algebra.TensorProduct.tmul_mul_tmul]

end Conj

section Coface

/-- The reassociation `A ⊗ (B ⊗ C) → (A ⊗ B) ⊗ C` is natural in the three factors. -/
theorem map_map_assoc_symm {A A' B B' C C' : Type*} [Ring A] [Algebra k A] [Ring A']
    [Algebra k A'] [Ring B] [Algebra k B] [Ring B'] [Algebra k B'] [Ring C] [Algebra k C]
    [Ring C'] [Algebra k C'] (f : A →ₐ[k] A') (g : B →ₐ[k] B') (h : C →ₐ[k] C')
    (x : A ⊗[k] (B ⊗[k] C)) :
    Algebra.TensorProduct.map (Algebra.TensorProduct.map f g) h
        ((Algebra.TensorProduct.assoc k k k A B C).symm x) =
      (Algebra.TensorProduct.assoc k k k A' B' C').symm
        (Algebra.TensorProduct.map f (Algebra.TensorProduct.map g h) x) :=
  TensorProduct.map_map_assoc_symm f.toLinearMap g.toLinearMap h.toLinearMap x

/-- The algebra map `H ⊗ H → (A ⊗ H) ⊗ H` sending `x` to `1 ⊗ x`, read in the left
bracketing. -/
def inclLast (A : Type w) [Ring A] [Algebra k A] : H ⊗[k] H →ₐ[k] (A ⊗[k] H) ⊗[k] H :=
  (Algebra.TensorProduct.assoc k k k A H H).symm.toAlgHom.comp
    Algebra.TensorProduct.includeRight

/-- The value of `inclLast`. -/
theorem inclLast_apply (A : Type w) [Ring A] [Algebra k A] (x : H ⊗[k] H) :
    inclLast A x = (Algebra.TensorProduct.assoc k k k A H H).symm (1 ⊗ₜ[k] x) :=
  rfl

/-- For `A = H` the map `inclLast` is `x ↦ 1 ⊗ x` on the first leg, tensored with the
identity. -/
theorem inclLast_self : inclLast (k := k) H =
    Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H)
      (AlgHom.id k H) := by
  ext x <;> simp [inclLast, Algebra.TensorProduct.one_def]

/-- `comulLast` of the conjugate of `Δ` by `J` is the conjugate of `comulLast` of `Δ` by
`1 ⊗ J`. -/
theorem comulLast_conjHom (A : Type w) [Ring A] [Algebra k A] (Δ : H →ₐ[k] H ⊗[k] H)
    (J : (H ⊗[k] H)ˣ) :
    comulLast A (conjHom Δ J) =
      conjHom (comulLast A Δ) (Units.map (inclLast (k := k) (H := H) A).toMonoidHom J) := by
  rw [comulLast, map_id_conjHom, comp_conjHom]
  rfl

variable (Δ : H →ₐ[k] H ⊗[k] H)

/-- `comulLast` is natural in the first factor. -/
theorem map_map_comulLast {A : Type w} {B : Type*} [Ring A] [Algebra k A] [Ring B]
    [Algebra k B] (f : A →ₐ[k] B) (x : A ⊗[k] H) :
    Algebra.TensorProduct.map (Algebra.TensorProduct.map f (AlgHom.id k H))
      (AlgHom.id k H) (comulLast A Δ x) =
    comulLast B Δ (Algebra.TensorProduct.map f (AlgHom.id k H) x) := by
  induction x with
  | zero => simp
  | tmul a h => simp [comulLast, map_map_assoc_symm]
  | add x y hx hy => simp [hx, hy]

end Coface

section Twist

set_option maxSynthPendingDepth 2

variable (Δ : H →ₐ[k] H ⊗[k] H)

/-- Applying `Δ` to the first leg of `1 ⊗ x` gives `1 ⊗ 1 ⊗ x`. -/
theorem coface_one_zero (x : H ⊗[k] H) : (Algebra.TensorProduct.map (Algebra.TensorProduct.map Δ
    (AlgHom.id k H)) (AlgHom.id k H)) ((Algebra.TensorProduct.map
    (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H)) x) = inclLast
    (H ⊗[k] H) x := by
  induction x with
  | zero => simp
  | tmul p q => simp [inclLast, Algebra.TensorProduct.one_def]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Putting `1` in front of `1 ⊗ x` gives `1 ⊗ 1 ⊗ x`. -/
theorem coface_zero_zero (x : H ⊗[k] H) : (Algebra.TensorProduct.map (Algebra.TensorProduct.map
    (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H)) (AlgHom.id k H))
    ((Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H)
    (AlgHom.id k H)) x) = inclLast (H ⊗[k] H) x := by
  induction x with
  | zero => simp
  | tmul p q => simp [inclLast, Algebra.TensorProduct.one_def]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Applying `Δ` to the last leg commutes with putting `1` in front. -/
theorem coface_three_zero (x : H ⊗[k] H) : (comulLast (H ⊗[k] H) Δ) ((Algebra.TensorProduct.map
    (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H)) x) =
    (Algebra.TensorProduct.map (Algebra.TensorProduct.map
    (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H)) (AlgHom.id k H))
    ((comulLast H Δ) x) :=
  (map_map_comulLast Δ (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) x).symm

/-- Applying `Δ` to the middle leg of `1 ⊗ x` is putting `1` in front of `Δ` applied to the
first leg of `x`. -/
theorem coface_two_zero (x : H ⊗[k] H) : (Algebra.TensorProduct.map (comulLast H Δ) (AlgHom.id k H))
    ((Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H)
    (AlgHom.id k H)) x) = (Algebra.TensorProduct.map (Algebra.TensorProduct.map
    (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H)) (AlgHom.id k H))
    ((Algebra.TensorProduct.map Δ (AlgHom.id k H)) x) := by
  induction x with
  | zero => simp
  | tmul p q => simp [comulLast_tmul, ← inclLast_apply, inclLast_self]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Appending `1` commutes with putting `1` in front. -/
theorem coface_four_zero (x : H ⊗[k] H) : (Algebra.TensorProduct.includeLeft :
    (H ⊗[k] H) ⊗[k] H →ₐ[k] ((H ⊗[k] H) ⊗[k] H) ⊗[k] H) ((Algebra.TensorProduct.map
    (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H)) x) =
    (Algebra.TensorProduct.map (Algebra.TensorProduct.map
    (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H)) (AlgHom.id k H))
    ((Algebra.TensorProduct.includeLeft : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H) x) := by
  simp

/-- Applying `Δ` to the first leg and then to the last leg gives the same as the other
order: both are `Δ ⊗ Δ`. -/
theorem coface_three_one (x : H ⊗[k] H) : (comulLast (H ⊗[k] H) Δ) ((Algebra.TensorProduct.map Δ
    (AlgHom.id k H)) x) = (Algebra.TensorProduct.map (Algebra.TensorProduct.map Δ (AlgHom.id k H))
    (AlgHom.id k H)) ((comulLast H Δ) x) :=
  (map_map_comulLast Δ Δ x).symm

/-- Appending `1` commutes with applying `Δ` to the first leg. -/
theorem coface_four_one (x : H ⊗[k] H) : (Algebra.TensorProduct.includeLeft :
    (H ⊗[k] H) ⊗[k] H →ₐ[k] ((H ⊗[k] H) ⊗[k] H) ⊗[k] H) ((Algebra.TensorProduct.map Δ
    (AlgHom.id k H)) x) = (Algebra.TensorProduct.map (Algebra.TensorProduct.map Δ (AlgHom.id k H))
    (AlgHom.id k H)) ((Algebra.TensorProduct.includeLeft : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H) x) :=
    by
  simp

/-- Appending `1` commutes with applying `Δ` to the second leg. -/
theorem coface_four_two (x : H ⊗[k] H) : (Algebra.TensorProduct.includeLeft :
    (H ⊗[k] H) ⊗[k] H →ₐ[k] ((H ⊗[k] H) ⊗[k] H) ⊗[k] H) ((comulLast H Δ) x) =
    (Algebra.TensorProduct.map (comulLast H Δ) (AlgHom.id k H))
    ((Algebra.TensorProduct.includeLeft : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H) x) := by
  simp

/-- Applying `Δ` to the last leg of `x ⊗ 1` gives `x ⊗ 1 ⊗ 1`. -/
theorem coface_three_three (x : H ⊗[k] H) : (comulLast (H ⊗[k] H) Δ)
    ((Algebra.TensorProduct.includeLeft : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H) x) =
    (Algebra.TensorProduct.includeLeft : (H ⊗[k] H) ⊗[k] H →ₐ[k] ((H ⊗[k] H) ⊗[k] H) ⊗[k] H)
    ((Algebra.TensorProduct.includeLeft : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H) x) := by
  simp [comulLast, Algebra.TensorProduct.one_def]

/-- `1 ⊗ 1 ⊗ x` commutes with `y ⊗ 1 ⊗ 1`. -/
theorem inclLast_mul_comm (x y : H ⊗[k] H) :
    inclLast (H ⊗[k] H) x * (Algebra.TensorProduct.includeLeft : (H ⊗[k] H) ⊗[k] H →ₐ[k]
        ((H ⊗[k] H) ⊗[k] H) ⊗[k] H) ((Algebra.TensorProduct.includeLeft : H ⊗[k] H →ₐ[k]
        (H ⊗[k] H) ⊗[k] H) y) = (Algebra.TensorProduct.includeLeft : (H ⊗[k] H) ⊗[k] H →ₐ[k]
        ((H ⊗[k] H) ⊗[k] H) ⊗[k] H) ((Algebra.TensorProduct.includeLeft : H ⊗[k] H →ₐ[k]
        (H ⊗[k] H) ⊗[k] H) y) * inclLast (H ⊗[k] H) x := by
  induction x with
  | zero => simp
  | tmul p q => simp [inclLast, Algebra.TensorProduct.tmul_mul_tmul]
  | add x x' hx hx' => simp only [map_add, add_mul, mul_add, hx, hx']

variable {Δ}

/-- Quasi-coassociativity with a further leg on the right: the two ways of applying `Δ`
twice to the first leg of `x` differ by conjugation with `Φ ⊗ 1`. -/
theorem coface_two_one_mul {Φ : (H ⊗[k] H) ⊗[k] H}
    (hqc : ∀ h : H, (comulLast H Δ) (Δ h) * Φ = Φ * (Algebra.TensorProduct.map Δ (AlgHom.id k H))
        (Δ h)) (x : H ⊗[k] H) :
    (Algebra.TensorProduct.map (comulLast H Δ) (AlgHom.id k H)) ((Algebra.TensorProduct.map Δ
        (AlgHom.id k H)) x) * (Algebra.TensorProduct.includeLeft : (H ⊗[k] H) ⊗[k] H →ₐ[k]
        ((H ⊗[k] H) ⊗[k] H) ⊗[k] H) Φ = (Algebra.TensorProduct.includeLeft : (H ⊗[k] H) ⊗[k] H →ₐ[k]
        ((H ⊗[k] H) ⊗[k] H) ⊗[k] H) Φ * (Algebra.TensorProduct.map (Algebra.TensorProduct.map Δ
        (AlgHom.id k H)) (AlgHom.id k H)) ((Algebra.TensorProduct.map Δ (AlgHom.id k H)) x) := by
  induction x with
  | zero => simp
  | tmul p q => simp [Algebra.TensorProduct.tmul_mul_tmul, hqc]
  | add x y hx hy => simp only [map_add, add_mul, mul_add, hx, hy]

/-- Quasi-coassociativity with a further leg on the left: the two ways of applying `Δ`
twice to the last leg of `x` differ by conjugation with `1 ⊗ Φ`. -/
theorem coface_three_two_mul {Φ : (H ⊗[k] H) ⊗[k] H}
    (hqc : ∀ h : H, (comulLast H Δ) (Δ h) * Φ = Φ * (Algebra.TensorProduct.map Δ (AlgHom.id k H))
        (Δ h)) (x : H ⊗[k] H) :
    (comulLast (H ⊗[k] H) Δ) ((comulLast H Δ) x) * (Algebra.TensorProduct.map
        (Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H)
        (AlgHom.id k H)) (AlgHom.id k H)) Φ = (Algebra.TensorProduct.map (Algebra.TensorProduct.map
        (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H))
        (AlgHom.id k H)) Φ * (Algebra.TensorProduct.map (comulLast H Δ) (AlgHom.id k H))
        ((comulLast H Δ) x) := by
  induction x with
  | zero => simp
  | tmul p q =>
    have hp₃ : (comulLast (H ⊗[k] H) Δ) ((comulLast H Δ) (p ⊗ₜ[k] (1 : H))) =
        (((p ⊗ₜ[k] (1 : H)) ⊗ₜ[k] (1 : H)) ⊗ₜ[k] (1 : H)) := by
      simp [comulLast, Algebra.TensorProduct.one_def]
    have hp₂ : (Algebra.TensorProduct.map (comulLast H Δ) (AlgHom.id k H)) ((comulLast H Δ) (p ⊗ₜ[k]
        (1 : H))) = (((p ⊗ₜ[k] (1 : H)) ⊗ₜ[k] (1 : H)) ⊗ₜ[k] (1 : H)) := by
      simp [comulLast, Algebra.TensorProduct.one_def]
    have hq₃ : (comulLast (H ⊗[k] H) Δ) ((comulLast H Δ) ((1 : H) ⊗ₜ[k] q)) =
        (Algebra.TensorProduct.map (Algebra.TensorProduct.map
        (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H)) (AlgHom.id k H))
        ((comulLast H Δ) (Δ q)) := by
      rw [comulLast_tmul, ← inclLast_apply, inclLast_self, coface_three_zero]
    have hq₂ : (Algebra.TensorProduct.map (comulLast H Δ) (AlgHom.id k H)) ((comulLast H Δ)
        ((1 : H) ⊗ₜ[k] q)) = (Algebra.TensorProduct.map (Algebra.TensorProduct.map
        (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H)) (AlgHom.id k H))
        ((Algebra.TensorProduct.map Δ (AlgHom.id k H)) (Δ q)) := by
      rw [comulLast_tmul, ← inclLast_apply, inclLast_self, coface_two_zero]
    have hc : ∀ z : (H ⊗[k] H) ⊗[k] H, (Algebra.TensorProduct.map (Algebra.TensorProduct.map
        (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H))
        (AlgHom.id k H)) z * (((p ⊗ₜ[k] (1 : H)) ⊗ₜ[k] (1 : H)) ⊗ₜ[k] (1 : H)) = (((p ⊗ₜ[k]
        (1 : H)) ⊗ₜ[k] (1 : H)) ⊗ₜ[k] (1 : H)) * (Algebra.TensorProduct.map
        (Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H)
        (AlgHom.id k H)) (AlgHom.id k H)) z := by
      intro z
      induction z with
      | zero => simp
      | tmul y c =>
        induction y with
        | zero => simp
        | tmul a b => simp [Algebra.TensorProduct.tmul_mul_tmul]
        | add y y' hy hy' => simp only [add_tmul, map_add, add_mul, mul_add, hy, hy']
      | add z z' hz hz' => simp only [map_add, add_mul, mul_add, hz, hz']
    have hpq : p ⊗ₜ[k] q = (p ⊗ₜ[k] (1 : H)) * ((1 : H) ⊗ₜ[k] q) := by
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    calc (comulLast (H ⊗[k] H) Δ) ((comulLast H Δ) (p ⊗ₜ[k] q)) * (Algebra.TensorProduct.map
        (Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H)
        (AlgHom.id k H)) (AlgHom.id k H)) Φ
        = (((p ⊗ₜ[k] (1 : H)) ⊗ₜ[k] (1 : H)) ⊗ₜ[k] (1 : H)) * ((Algebra.TensorProduct.map
            (Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H)
            (AlgHom.id k H)) (AlgHom.id k H)) ((comulLast H Δ) (Δ q)) * (Algebra.TensorProduct.map
            (Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H)
            (AlgHom.id k H)) (AlgHom.id k H)) Φ) := by
          rw [hpq, map_mul, map_mul, hp₃, hq₃, mul_assoc]
      _ = (((p ⊗ₜ[k] (1 : H)) ⊗ₜ[k] (1 : H)) ⊗ₜ[k] (1 : H)) * ((Algebra.TensorProduct.map
          (Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H)
          (AlgHom.id k H)) (AlgHom.id k H)) Φ * (Algebra.TensorProduct.map
          (Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H)
          (AlgHom.id k H)) (AlgHom.id k H)) ((Algebra.TensorProduct.map Δ (AlgHom.id k H))
          (Δ q))) := by
          rw [← map_mul, hqc, map_mul]
      _ = (Algebra.TensorProduct.map (Algebra.TensorProduct.map
          (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H))
          (AlgHom.id k H)) Φ * ((((p ⊗ₜ[k] (1 : H)) ⊗ₜ[k] (1 : H)) ⊗ₜ[k] (1 : H)) *
          (Algebra.TensorProduct.map (Algebra.TensorProduct.map
          (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H)) (AlgHom.id k H))
          ((Algebra.TensorProduct.map Δ (AlgHom.id k H)) (Δ q))) := by
          rw [← mul_assoc, ← hc, mul_assoc]
      _ = (Algebra.TensorProduct.map (Algebra.TensorProduct.map
          (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H))
          (AlgHom.id k H)) Φ * (Algebra.TensorProduct.map (comulLast H Δ) (AlgHom.id k H))
          ((comulLast H Δ) (p ⊗ₜ[k] q)) := by
          rw [hpq, map_mul, map_mul, hp₂, hq₂]
  | add x y hx hy => simp only [map_add, add_mul, mul_add, hx, hy]

/-- The group computation behind the pentagon identity of a twisted associator. -/
theorem twist_pentagon_aux {G : Type*} [Group G]
    {a b c f r₂ r₃ q₁ q₂ g m n e φ₀ φ₁ φ₂ φ₃ φ₄ : G}
    (hab : a * b = b * a) (pent : φ₃ * φ₁ = φ₀ * φ₂ * φ₄) (hq : q₂ * φ₄ = φ₄ * q₁)
    (hr : r₃ * φ₀ = φ₀ * r₂) :
    (a⁻¹ * (f⁻¹ * r₃⁻¹ * φ₃ * m * b) * a) * (b⁻¹ * (a⁻¹ * m⁻¹ * φ₁ * q₁ * g) * b) =
      (a⁻¹ * f⁻¹ * φ₀ * n * c) * (c⁻¹ * (n⁻¹ * r₂⁻¹ * φ₂ * q₂ * e) * c) *
        (c⁻¹ * e⁻¹ * φ₄ * g * b) := by
  obtain rfl : φ₃ = φ₀ * φ₂ * φ₄ * φ₁⁻¹ := by rw [← pent]; group
  obtain rfl : q₂ = φ₄ * q₁ * φ₄⁻¹ := by rw [← hq]; group
  obtain rfl : r₃ = φ₀ * r₂ * φ₀⁻¹ := by rw [← hr]; group
  have h : b * a * b⁻¹ * a⁻¹ = 1 := by rw [← hab]; group
  calc (a⁻¹ * (f⁻¹ * (φ₀ * r₂ * φ₀⁻¹)⁻¹ * (φ₀ * φ₂ * φ₄ * φ₁⁻¹) * m * b) * a) *
        (b⁻¹ * (a⁻¹ * m⁻¹ * φ₁ * q₁ * g) * b)
      = a⁻¹ * f⁻¹ * (φ₀ * r₂ * φ₀⁻¹)⁻¹ * (φ₀ * φ₂ * φ₄ * φ₁⁻¹) * m * (b * a * b⁻¹ * a⁻¹) *
          m⁻¹ * φ₁ * q₁ * g * b := by group
    _ = _ := by rw [h]; group

/-- The computation behind quasi-coassociativity of a twisted comultiplication. -/
theorem twist_comul_associator_aux {M : Type*} [Monoid M] (u₀ u₁ u₂ u₃ φ : Mˣ) {X Y : M}
    (h : X * φ = φ * Y) :
    (↑u₀⁻¹ * (↑u₂⁻¹ * X * ↑u₂) * ↑u₀) * ↑(u₀⁻¹ * u₂⁻¹ * φ * u₁ * u₃) =
      ↑(u₀⁻¹ * u₂⁻¹ * φ * u₁ * u₃) * (↑u₃⁻¹ * (↑u₁⁻¹ * Y * ↑u₁) * ↑u₃) := by
  simp only [Units.val_mul, mul_assoc, Units.mul_inv_cancel_left]
  rw [← mul_assoc X, h, mul_assoc]

variable (Δ) (Φ : ((H ⊗[k] H) ⊗[k] H)ˣ) (J : (H ⊗[k] H)ˣ)

/-- Quasi-coassociativity of the twisted comultiplication `J⁻¹ * Δ * J` with the twisted
associator `Φ'`. -/
theorem twist_comul_associator
    (hqc : ∀ h : H, (comulLast H Δ) (Δ h) * Φ.val = Φ.val * (Algebra.TensorProduct.map Δ
        (AlgHom.id k H)) (Δ h))
    {Φ' : ((H ⊗[k] H) ⊗[k] H)ˣ}
    (hΦ' : Φ' = (Units.map (Algebra.TensorProduct.map
        (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H)).toMonoidHom J)⁻¹ *
        (Units.map (comulLast H Δ).toMonoidHom J)⁻¹ * Φ * Units.map (Algebra.TensorProduct.map Δ
        (AlgHom.id k H)).toMonoidHom J * Units.map
        (Algebra.TensorProduct.includeLeft : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H).toMonoidHom J)
        (h : H) :
    comulLast H (conjHom Δ J) (conjHom Δ J h) * Φ'.val =
      Φ'.val * Algebra.TensorProduct.map (conjHom Δ J) (AlgHom.id k H) (conjHom Δ J h) := by
  subst hΦ'
  rw [comulLast_conjHom, map_conjHom_id, inclLast_self]
  simp only [conjHom_apply]
  rw [map_mul, map_mul, map_mul, map_mul]
  exact twist_comul_associator_aux (Units.map
      ((Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H)
      (AlgHom.id k H))).toMonoidHom J)
    (Units.map ((Algebra.TensorProduct.map Δ (AlgHom.id k H))).toMonoidHom J) (Units.map
        ((comulLast H Δ)).toMonoidHom J)
    (Units.map ((Algebra.TensorProduct.includeLeft : H ⊗[k] H →ₐ[k]
        (H ⊗[k] H) ⊗[k] H)).toMonoidHom J) Φ (hqc h)

/-- The pentagon identity for the twisted associator `Φ'` and the twisted comultiplication
`J⁻¹ * Δ * J`, as an identity of units. -/
theorem twist_pentagon
    (hqc : ∀ h : H, (comulLast H Δ) (Δ h) * Φ.val = Φ.val * (Algebra.TensorProduct.map Δ
        (AlgHom.id k H)) (Δ h))
    (hpent : (comulLast (H ⊗[k] H) Δ) Φ.val * (Algebra.TensorProduct.map
        (Algebra.TensorProduct.map Δ (AlgHom.id k H)) (AlgHom.id k H)) Φ.val =
        (Algebra.TensorProduct.map (Algebra.TensorProduct.map
        (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H))
        (AlgHom.id k H)) Φ.val * (Algebra.TensorProduct.map (comulLast H Δ) (AlgHom.id k H)) Φ.val *
        (Algebra.TensorProduct.includeLeft : (H ⊗[k] H) ⊗[k] H →ₐ[k]
        ((H ⊗[k] H) ⊗[k] H) ⊗[k] H) Φ.val)
    {Φ' : ((H ⊗[k] H) ⊗[k] H)ˣ}
    (hΦ' : Φ' = (Units.map (Algebra.TensorProduct.map
        (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H)).toMonoidHom J)⁻¹ *
        (Units.map (comulLast H Δ).toMonoidHom J)⁻¹ * Φ * Units.map (Algebra.TensorProduct.map Δ
        (AlgHom.id k H)).toMonoidHom J * Units.map
        (Algebra.TensorProduct.includeLeft : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H).toMonoidHom J) :
    Units.map (comulLast (H ⊗[k] H) (conjHom Δ J)).toMonoidHom Φ' *
        Units.map (Algebra.TensorProduct.map
          (Algebra.TensorProduct.map (conjHom Δ J) (AlgHom.id k H))
          (AlgHom.id k H)).toMonoidHom Φ' =
      Units.map ((Algebra.TensorProduct.map
          (Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H)
          (AlgHom.id k H)) (AlgHom.id k H))).toMonoidHom Φ' *
        Units.map (Algebra.TensorProduct.map (comulLast H (conjHom Δ J))
          (AlgHom.id k H)).toMonoidHom Φ' *
        Units.map ((Algebra.TensorProduct.includeLeft : (H ⊗[k] H) ⊗[k] H →ₐ[k]
            ((H ⊗[k] H) ⊗[k] H) ⊗[k] H)).toMonoidHom Φ' := by
  subst hΦ'
  rw [comulLast_conjHom, comulLast_conjHom, map_conjHom_id, map_conjHom_id, map_conjHom_id,
    inclLast_self]
  simp only [units_map_conjHom]
  simp only [map_mul, map_inv, units_map_map_eq (coface_one_zero Δ) J,
    units_map_map_eq (coface_zero_zero (k := k) (H := H)) J,
    units_map_map_congr (coface_three_zero Δ) J, units_map_map_congr (coface_two_zero Δ) J,
    ← units_map_map_congr (coface_four_zero (k := k) (H := H)) J,
    units_map_map_congr (coface_three_one Δ) J, units_map_map_congr (coface_four_one Δ) J,
    units_map_map_congr (coface_four_two Δ) J, units_map_map_congr (coface_three_three Δ) J]
  exact twist_pentagon_aux (Units.ext (inclLast_mul_comm J.val J.val)) (Units.ext hpent)
    (Units.ext (coface_two_one_mul hqc J.val)) (Units.ext (coface_three_two_mul hqc J.val))

/-- Twisting twice is twisting by the product: the twisted associator of the data twisted
by `J`, for `K`, is the twisted associator of the original data for `J * K`. -/
theorem twist_twist (K : (H ⊗[k] H)ˣ) {Φ₁ Φ₂ : ((H ⊗[k] H) ⊗[k] H)ˣ}
    (h₁ : Φ₁ = (Units.map (Algebra.TensorProduct.map
        (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H)).toMonoidHom J)⁻¹ *
        (Units.map (comulLast H Δ).toMonoidHom J)⁻¹ * Φ * Units.map (Algebra.TensorProduct.map Δ
        (AlgHom.id k H)).toMonoidHom J * Units.map
        (Algebra.TensorProduct.includeLeft : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H).toMonoidHom J)
    (h₂ : Φ₂ = (Units.map (Algebra.TensorProduct.map
        (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H)).toMonoidHom K)⁻¹ *
        (Units.map (comulLast H (conjHom Δ J)).toMonoidHom K)⁻¹ * Φ₁ * Units.map
        (Algebra.TensorProduct.map (conjHom Δ J) (AlgHom.id k H)).toMonoidHom K * Units.map
        (Algebra.TensorProduct.includeLeft : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H).toMonoidHom K) :
    Φ₂ = (Units.map (Algebra.TensorProduct.map
        (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H)).toMonoidHom (J *
        K))⁻¹ * (Units.map (comulLast H Δ).toMonoidHom (J * K))⁻¹ * Φ * Units.map
        (Algebra.TensorProduct.map Δ (AlgHom.id k H)).toMonoidHom (J * K) * Units.map
        (Algebra.TensorProduct.includeLeft : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H).toMonoidHom (J *
        K) := by
  subst h₁ h₂
  rw [comulLast_conjHom, map_conjHom_id, inclLast_self]
  simp only [units_map_conjHom]
  simp only [map_mul]
  group

variable {H' : Type w} [Ring H'] [Algebra k H'] (f : H →ₐ[k] H')
  (Δ' : H' →ₐ[k] H' ⊗[k] H')

/-- The twisted associator is natural: an algebra map `f` that intertwines the
comultiplications sends the twisted associator for `J` to the twisted associator of the
image data for `(f ⊗ f)(J)`. -/
theorem map_twist (hΔ : ∀ x : H, Δ' (f x) = Algebra.TensorProduct.map f f (Δ x))
    {Φ₁ : ((H ⊗[k] H) ⊗[k] H)ˣ} (h₁ : Φ₁ = (Units.map
        (Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H)
        (AlgHom.id k H)).toMonoidHom J)⁻¹ * (Units.map (comulLast H Δ).toMonoidHom J)⁻¹ * Φ *
        Units.map (Algebra.TensorProduct.map Δ (AlgHom.id k H)).toMonoidHom J * Units.map
        (Algebra.TensorProduct.includeLeft : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H).toMonoidHom J) :
    Units.map ((Algebra.TensorProduct.map (Algebra.TensorProduct.map f f) f)).toMonoidHom Φ₁ =
      (Units.map (Algebra.TensorProduct.map
          (Algebra.TensorProduct.includeRight : H' →ₐ[k] H' ⊗[k] H') (AlgHom.id k H')).toMonoidHom
          (Units.map ((Algebra.TensorProduct.map f f)).toMonoidHom J))⁻¹ * (Units.map
          (comulLast H' Δ').toMonoidHom (Units.map
          ((Algebra.TensorProduct.map f f)).toMonoidHom J))⁻¹ * (Units.map
          ((Algebra.TensorProduct.map (Algebra.TensorProduct.map f f) f)).toMonoidHom Φ) * Units.map
          (Algebra.TensorProduct.map Δ' (AlgHom.id k H')).toMonoidHom (Units.map
          ((Algebra.TensorProduct.map f f)).toMonoidHom J) * Units.map
          (Algebra.TensorProduct.includeLeft : H' ⊗[k] H' →ₐ[k] (H' ⊗[k] H') ⊗[k] H').toMonoidHom
          (Units.map ((Algebra.TensorProduct.map f f)).toMonoidHom J) := by
  subst h₁
  have h₀ : ∀ x : H ⊗[k] H, (Algebra.TensorProduct.map (Algebra.TensorProduct.map f f) f)
      ((Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H)
      (AlgHom.id k H)) x) = (Algebra.TensorProduct.map
      (Algebra.TensorProduct.includeRight : H' →ₐ[k] H' ⊗[k] H') (AlgHom.id k H'))
      ((Algebra.TensorProduct.map f f) x) := by
    intro x
    induction x with
    | zero => simp
    | tmul p q => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  have h₁ : ∀ x : H ⊗[k] H, (Algebra.TensorProduct.map (Algebra.TensorProduct.map f f) f)
      ((Algebra.TensorProduct.map Δ (AlgHom.id k H)) x) =
      Algebra.TensorProduct.map Δ' (AlgHom.id k H') ((Algebra.TensorProduct.map f f) x) := by
    intro x
    induction x with
    | zero => simp
    | tmul p q => simp [hΔ]
    | add x y hx hy => simp only [map_add, hx, hy]
  have h₂ : ∀ x : H ⊗[k] H, (Algebra.TensorProduct.map (Algebra.TensorProduct.map f f) f)
      ((comulLast H Δ) x) = comulLast H' Δ' ((Algebra.TensorProduct.map f f) x) := by
    intro x
    induction x with
    | zero => simp
    | tmul p q => simp [comulLast_tmul, map_map_assoc_symm, hΔ]
    | add x y hx hy => simp only [map_add, hx, hy]
  have h₃ : ∀ x : H ⊗[k] H, (Algebra.TensorProduct.map (Algebra.TensorProduct.map f f) f)
      ((Algebra.TensorProduct.includeLeft : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H) x) =
      (Algebra.TensorProduct.includeLeft : H' ⊗[k] H' →ₐ[k] (H' ⊗[k] H') ⊗[k] H')
      ((Algebra.TensorProduct.map f f) x) := by
    intro x
    simp
  simp only [map_mul, map_inv, units_map_map_congr h₀ J, units_map_map_congr h₁ J,
    units_map_map_congr h₂ J, units_map_map_congr h₃ J]

variable (ε : H →ₐ[k] k)

/-- The left counit law for the twisted comultiplication. -/
theorem twist_counit_comul (hl : ∀ h : H, ((Algebra.TensorProduct.lid k H).toAlgHom.comp
    (Algebra.TensorProduct.map ε (AlgHom.id k H))) (Δ h) = h) (hJ :
    ((Algebra.TensorProduct.lid k H).toAlgHom.comp (Algebra.TensorProduct.map ε
    (AlgHom.id k H))) J.val = 1) (h : H) :
    ((Algebra.TensorProduct.lid k H).toAlgHom.comp (Algebra.TensorProduct.map ε (AlgHom.id k H)))
        (conjHom Δ J h) = h := by
  rw [conjHom_apply, map_mul, map_mul, hl, hJ, map_units_inv_eq_one _ J hJ, one_mul, mul_one]

/-- The right counit law for the twisted comultiplication. -/
theorem twist_comul_counit (hr : ∀ h : H, ((Algebra.TensorProduct.rid k k H).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id k H) ε)) (Δ h) = h) (hJ :
    ((Algebra.TensorProduct.rid k k H).toAlgHom.comp (Algebra.TensorProduct.map
    (AlgHom.id k H) ε)) J.val = 1) (h : H) :
    ((Algebra.TensorProduct.rid k k H).toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id k H) ε))
        (conjHom Δ J h) = h := by
  rw [conjHom_apply, map_mul, map_mul, hr, hJ, map_units_inv_eq_one _ J hJ, one_mul, mul_one]

/-- Applying `ε` to the middle leg of `1 ⊗ x` gives `1 ⊗ y`, where `y` is `ε` applied to
the first leg of `x`. -/
theorem counitMid_coface_zero (x : H ⊗[k] H) :
    (Algebra.TensorProduct.map ((Algebra.TensorProduct.rid k k H).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id k H) ε)) (AlgHom.id k H)) ((Algebra.TensorProduct.map
        (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H)) x) = (1 : H) ⊗ₜ[k]
        ((Algebra.TensorProduct.lid k H).toAlgHom.comp (Algebra.TensorProduct.map ε
        (AlgHom.id k H))) x := by
  induction x with
  | zero => simp
  | tmul p q => simp [TensorProduct.smul_tmul]
  | add x y hx hy => simp only [map_add, tmul_add, hx, hy]

/-- Applying `ε` to the middle leg of `x ⊗ 1` gives `y ⊗ 1`, where `y` is `ε` applied to
the second leg of `x`. -/
theorem counitMid_coface_three (x : H ⊗[k] H) :
    (Algebra.TensorProduct.map ((Algebra.TensorProduct.rid k k H).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id k H) ε)) (AlgHom.id k H))
        ((Algebra.TensorProduct.includeLeft : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H) x) =
        ((Algebra.TensorProduct.rid k k H).toAlgHom.comp (Algebra.TensorProduct.map
        (AlgHom.id k H) ε)) x ⊗ₜ[k] (1 : H) := by
  simp

variable {Δ} {ε}

/-- If `ε` is a right counit for `Δ`, applying `Δ` to the first leg and then `ε` to the
middle leg does nothing. -/
theorem counitMid_coface_one (hr : ∀ h : H, ((Algebra.TensorProduct.rid k k H).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id k H) ε)) (Δ h) = h) (x : H ⊗[k] H) :
    (Algebra.TensorProduct.map ((Algebra.TensorProduct.rid k k H).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id k H) ε)) (AlgHom.id k H))
        ((Algebra.TensorProduct.map Δ (AlgHom.id k H)) x) = x := by
  induction x with
  | zero => simp
  | tmul p q => exact congrArg (· ⊗ₜ[k] q) (hr p)
  | add x y hx hy => simp only [map_add, hx, hy]

/-- If `ε` is a left counit for `Δ`, applying `Δ` to the second leg and then `ε` to the
middle leg does nothing. -/
theorem counitMid_coface_two (hl : ∀ h : H, ((Algebra.TensorProduct.lid k H).toAlgHom.comp
    (Algebra.TensorProduct.map ε (AlgHom.id k H))) (Δ h) = h) (x : H ⊗[k] H) :
    (Algebra.TensorProduct.map ((Algebra.TensorProduct.rid k k H).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id k H) ε)) (AlgHom.id k H)) ((comulLast H Δ) x) = x :=
        by
  have key : ∀ (p : H) (y : H ⊗[k] H),
      (Algebra.TensorProduct.map ((Algebra.TensorProduct.rid k k H).toAlgHom.comp
          (Algebra.TensorProduct.map (AlgHom.id k H) ε)) (AlgHom.id k H))
          ((Algebra.TensorProduct.assoc k k k H H H).symm (p ⊗ₜ[k] y)) = p ⊗ₜ[k]
          ((Algebra.TensorProduct.lid k H).toAlgHom.comp (Algebra.TensorProduct.map ε
          (AlgHom.id k H))) y := by
    intro p y
    induction y with
    | zero => simp
    | tmul a b => simp [TensorProduct.smul_tmul]
    | add y y' hy hy' => simp only [map_add, tmul_add, hy, hy']
  induction x with
  | zero => simp
  | tmul p q => rw [comulLast_tmul, key, hl]
  | add x y hx hy => simp only [map_add, hx, hy]

variable (Δ) (ε)

/-- The twisted associator is normalised: applying `ε` to its middle leg gives `1`. -/
theorem twist_counit_associator (hl : ∀ h : H, ((Algebra.TensorProduct.lid k H).toAlgHom.comp
    (Algebra.TensorProduct.map ε (AlgHom.id k H))) (Δ h) = h) (hr : ∀ h : H,
    ((Algebra.TensorProduct.rid k k H).toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id k H) ε))
    (Δ h) = h)
    (hΦ : (Algebra.TensorProduct.map
        ((Algebra.TensorProduct.rid k k H).toAlgHom.comp (Algebra.TensorProduct.map
        (AlgHom.id k H) ε)) (AlgHom.id k H)) Φ.val = 1) (hJl :
        ((Algebra.TensorProduct.lid k H).toAlgHom.comp (Algebra.TensorProduct.map ε
        (AlgHom.id k H))) J.val = 1) (hJr : ((Algebra.TensorProduct.rid k k H).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id k H) ε)) J.val = 1)
    {Φ' : ((H ⊗[k] H) ⊗[k] H)ˣ}
    (hΦ' : Φ' = (Units.map (Algebra.TensorProduct.map
        (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H)).toMonoidHom J)⁻¹ *
        (Units.map (comulLast H Δ).toMonoidHom J)⁻¹ * Φ * Units.map (Algebra.TensorProduct.map Δ
        (AlgHom.id k H)).toMonoidHom J * Units.map
        (Algebra.TensorProduct.includeLeft : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H).toMonoidHom J) :
    (Algebra.TensorProduct.map ((Algebra.TensorProduct.rid k k H).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id k H) ε)) (AlgHom.id k H)) Φ'.val = 1 := by
  subst hΦ'
  have h₀ : (Algebra.TensorProduct.map ((Algebra.TensorProduct.rid k k H).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id k H) ε)) (AlgHom.id k H)) (Units.map
      ((Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H)
      (AlgHom.id k H))).toMonoidHom J).val = 1 := by
    rw [Units.coe_map]
    exact (counitMid_coface_zero ε J.val).trans (by rw [hJl]; rfl)
  have h₃ : (Algebra.TensorProduct.map ((Algebra.TensorProduct.rid k k H).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id k H) ε)) (AlgHom.id k H)) (Units.map
      ((Algebra.TensorProduct.includeLeft : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H)).toMonoidHom J).val =
      1 := by
    rw [Units.coe_map]
    exact (counitMid_coface_three ε J.val).trans (by rw [hJr]; rfl)
  simp only [Units.val_mul, map_mul]
  rw [map_units_inv_eq_one _ _ h₀, h₃, hΦ, Units.coe_map_inv, Units.coe_map]
  erw [counitMid_coface_two hl, counitMid_coface_one hr]
  simp

end Twist

section Gauge

variable {A : Type*} {B : Type*} {C : Type*} {D : Type*} [Ring A] [Algebra k A]
  [Ring B] [Algebra k B] [Ring C] [Algebra k C] [Ring D] [Algebra k D]

/-- The unit `u ⊗ v` of a tensor product of algebras. -/
def tmulUnits (u : Aˣ) (v : Bˣ) : (A ⊗[k] B)ˣ where
  val := u.val ⊗ₜ[k] v.val
  inv := (u⁻¹).val ⊗ₜ[k] (v⁻¹).val
  val_inv := by simp [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.one_def]
  inv_val := by simp [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.one_def]

/-- The tensor product of two conjugated algebra maps is the conjugate of the tensor product
by the tensor product of the units. -/
theorem map_conjHom_conjHom (F : A →ₐ[k] B) (G : C →ₐ[k] D) (u : Bˣ) (v : Dˣ) :
    Algebra.TensorProduct.map (conjHom F u) (conjHom G v) =
      conjHom (Algebra.TensorProduct.map F G) (tmulUnits u v) := by
  ext x
  · simp [tmulUnits, Algebra.TensorProduct.tmul_mul_tmul]
  · simp [tmulUnits, Algebra.TensorProduct.tmul_mul_tmul]

end Gauge

section GaugeTwist

set_option maxSynthPendingDepth 2

variable (Δ : H →ₐ[k] H ⊗[k] H) (Φ : ((H ⊗[k] H) ⊗[k] H)ˣ) (J : (H ⊗[k] H)ˣ)

/-- The group computation behind the behaviour of a twisted associator under a gauge
transformation. -/
theorem twist_gauge_aux {G : Type*} [Group G]
    {A₀ A₁ A₂ A₃ j₀ j₁ j₂ j₃ w₀ w₃ t₁ t₃ W φ : G} (qc : A₂ * φ = φ * A₁)
    (c₁ : t₃ * j₃ = j₃ * t₃) (c₂ : t₁ * j₀ = j₀ * t₁) (hW₃ : W = w₃ * t₃)
    (hW₀ : W = w₀ * t₁) :
    (A₀ * j₀ * w₀⁻¹)⁻¹ * (A₂ * j₂ * (A₀ * t₁)⁻¹)⁻¹ * φ * (A₁ * j₁ * (A₃ * t₃)⁻¹) *
        (A₃ * j₃ * w₃⁻¹) =
      W * (j₀⁻¹ * j₂⁻¹ * φ * j₁ * j₃) * W⁻¹ := by
  obtain rfl : A₂ = φ * A₁ * φ⁻¹ := by rw [← qc]; group
  obtain rfl : w₃ = W * t₃⁻¹ := by rw [hW₃]; group
  obtain rfl : w₀ = W * t₁⁻¹ := by rw [hW₀]; group
  have k₁ : j₀⁻¹ * t₁ = t₁ * j₀⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← c₂, mul_assoc, mul_inv_cancel, mul_one]
  have k₃ : t₃⁻¹ * j₃ = j₃ * t₃⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, c₁, mul_assoc, mul_inv_cancel, mul_one]
  calc (A₀ * j₀ * (W * t₁⁻¹)⁻¹)⁻¹ * (φ * A₁ * φ⁻¹ * j₂ * (A₀ * t₁)⁻¹)⁻¹ * φ *
          (A₁ * j₁ * (A₃ * t₃)⁻¹) * (A₃ * j₃ * (W * t₃⁻¹)⁻¹)
      = W * t₁⁻¹ * (j₀⁻¹ * t₁) * j₂⁻¹ * φ * j₁ * (t₃⁻¹ * j₃) * t₃ * W⁻¹ := by group
    _ = _ := by rw [k₁, k₃]; group

/-- The computation behind the comultiplication of a gauge transformed twist. -/
theorem twist_gauge_comul_aux {M : Type*} [Monoid M] (u j w : Mˣ) (X : M) :
    ↑(u * j * w⁻¹)⁻¹ * (↑u * X * ↑u⁻¹) * ↑(u * j * w⁻¹) = ↑w * (↑j⁻¹ * X * ↑j) * ↑w⁻¹ := by
  simp [mul_assoc]

/-- Left multiplication by `p ⊗ 1 ⊗ 1` commutes with putting `1` in front. -/
theorem tmul_one_one_mul_comm (p : H) (y : H ⊗[k] H) :
    ((p ⊗ₜ[k] (1 : H)) ⊗ₜ[k] (1 : H)) * (Algebra.TensorProduct.map
        (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H)) y =
        (Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H)
        (AlgHom.id k H)) y * ((p ⊗ₜ[k] (1 : H)) ⊗ₜ[k] (1 : H)) := by
  induction y with
  | zero => simp
  | tmul a b => simp [Algebra.TensorProduct.tmul_mul_tmul]
  | add y y' hy hy' => simp only [map_add, add_mul, mul_add, hy, hy']

/-- The reassociation of `p ⊗ y` is `1 ⊗ y` times `p ⊗ 1 ⊗ 1`. -/
theorem assoc_symm_tmul_eq (p : H) (y : H ⊗[k] H) :
    (Algebra.TensorProduct.assoc k k k H H H).symm (p ⊗ₜ[k] y) =
      (Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H)
          (AlgHom.id k H)) y * ((p ⊗ₜ[k] (1 : H)) ⊗ₜ[k] (1 : H)) := by
  induction y with
  | zero => simp
  | tmul a b => simp [Algebra.TensorProduct.tmul_mul_tmul]
  | add y y' hy hy' => simp only [map_add, tmul_add, add_mul, hy, hy']

/-- Gauge transformations: for a unit `v` of `H`, the twisted associator for
`Δ(v) * J * (v ⊗ v)⁻¹` is the conjugate of the twisted associator for `J` by
`v ⊗ v ⊗ v`. -/
theorem twist_gauge (v : Hˣ)
    (hqc : (comulLast H Δ) (Δ v) * Φ.val = Φ.val * (Algebra.TensorProduct.map Δ (AlgHom.id k H))
        (Δ v)) {J₂ : (H ⊗[k] H)ˣ}
    (hJ₂ : J₂ = Units.map Δ.toMonoidHom v * J * (tmulUnits v v)⁻¹) :
    (Units.map (Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H)
        (AlgHom.id k H)).toMonoidHom J₂)⁻¹ * (Units.map (comulLast H Δ).toMonoidHom J₂)⁻¹ * Φ *
        Units.map (Algebra.TensorProduct.map Δ (AlgHom.id k H)).toMonoidHom J₂ * Units.map
        (Algebra.TensorProduct.includeLeft : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H).toMonoidHom J₂ =
        tmulUnits (tmulUnits v v) v * ((Units.map
        (Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H)
        (AlgHom.id k H)).toMonoidHom J)⁻¹ * (Units.map (comulLast H Δ).toMonoidHom J)⁻¹ * Φ *
        Units.map (Algebra.TensorProduct.map Δ (AlgHom.id k H)).toMonoidHom J * Units.map
        (Algebra.TensorProduct.includeLeft : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H).toMonoidHom J) *
      (tmulUnits (tmulUnits v v) v)⁻¹ := by
  subst hJ₂
  have g₁ : Units.map ((Algebra.TensorProduct.map Δ (AlgHom.id k H))).toMonoidHom (tmulUnits v v) =
      Units.map ((Algebra.TensorProduct.includeLeft : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H)).toMonoidHom
          (Units.map Δ.toMonoidHom v) *
        tmulUnits (1 : (H ⊗[k] H)ˣ) v :=
    Units.ext (by simp [tmulUnits, Algebra.TensorProduct.tmul_mul_tmul])
  have g₂ : Units.map ((comulLast H Δ)).toMonoidHom (tmulUnits v v) =
      Units.map ((Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H)
          (AlgHom.id k H))).toMonoidHom (Units.map Δ.toMonoidHom v) *
        tmulUnits (tmulUnits v (1 : Hˣ)) (1 : Hˣ) :=
    Units.ext ((comulLast_tmul H Δ v.val v.val).trans (assoc_symm_tmul_eq v.val (Δ v.val)))
  have c₁ : tmulUnits (1 : (H ⊗[k] H)ˣ) v * Units.map
      ((Algebra.TensorProduct.includeLeft : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H)).toMonoidHom J =
      Units.map ((Algebra.TensorProduct.includeLeft : H ⊗[k] H →ₐ[k]
          (H ⊗[k] H) ⊗[k] H)).toMonoidHom J * tmulUnits (1 : (H ⊗[k] H)ˣ) v :=
    Units.ext (by simp [tmulUnits, Algebra.TensorProduct.tmul_mul_tmul])
  have c₂ : tmulUnits (tmulUnits v (1 : Hˣ)) (1 : Hˣ) * Units.map ((Algebra.TensorProduct.map
      (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H))).toMonoidHom J =
      Units.map ((Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H)
          (AlgHom.id k H))).toMonoidHom J * tmulUnits (tmulUnits v (1 : Hˣ)) (1 : Hˣ) :=
    Units.ext (tmul_one_one_mul_comm v.val J.val)
  have hW₃ : tmulUnits (tmulUnits v v) v =
      Units.map ((Algebra.TensorProduct.includeLeft : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H)).toMonoidHom
          (tmulUnits v v) * tmulUnits (1 : (H ⊗[k] H)ˣ) v :=
    Units.ext (by simp [tmulUnits, Algebra.TensorProduct.tmul_mul_tmul])
  have hW₀ : tmulUnits (tmulUnits v v) v =
      Units.map ((Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H)
          (AlgHom.id k H))).toMonoidHom (tmulUnits v v) * tmulUnits (tmulUnits v (1 : Hˣ))
          (1 : Hˣ) :=
    Units.ext (by simp [tmulUnits, Algebra.TensorProduct.tmul_mul_tmul])
  simp only [map_mul, map_inv, g₁, g₂]
  exact twist_gauge_aux (Units.ext hqc) c₁ c₂ hW₃ hW₀

end GaugeTwist

section Antipode

set_option maxSynthPendingDepth 2

variable (S S' : H →ₗ[k] H) (α β : H)

/-- For an antimultiplicative `S`, the map `a ⊗ b ↦ S a * α * b` turns right
multiplication by `p ⊗ q` into multiplication by `S p` on the left and `q` on the right. -/
theorem mulInsertTwo_left_mul_tmul (hS : ∀ a b : H, S (a * b) = S b * S a) (z : H ⊗[k] H)
    (p q : H) :
    mulInsertTwo S α LinearMap.id (z * (p ⊗ₜ[k] q)) =
      S p * mulInsertTwo S α LinearMap.id z * q := by
  induction z with
  | zero => simp
  | tmul s t => simp [Algebra.TensorProduct.tmul_mul_tmul, hS, mul_assoc]
  | add z z' hz hz' => simp only [add_mul, map_add, mul_add, hz, hz']

/-- Inserting `∑ S Kᵢ * α * K'ᵢ` in place of `α` is multiplying by `K` on the left first. -/
theorem mulInsertTwo_left_mulInsertTwo (hS : ∀ a b : H, S (a * b) = S b * S a)
    (K y : H ⊗[k] H) :
    mulInsertTwo S (mulInsertTwo S α LinearMap.id K) LinearMap.id y =
      mulInsertTwo S α LinearMap.id (K * y) := by
  induction y with
  | zero => simp
  | tmul p q => rw [mulInsertTwo_tmul, mulInsertTwo_left_mul_tmul S α hS, LinearMap.id_apply]
  | add y y' hy hy' => simp only [map_add, mul_add, hy, hy']

/-- If `a ⊗ b ↦ S a * α * b` sends `z` to a multiple of `α`, it sends `z * y` to the same
multiple of the image of `y`. -/
theorem mulInsertTwo_left_mul_of_eq_smul (hS : ∀ a b : H, S (a * b) = S b * S a)
    {z : H ⊗[k] H} {c : k} (hz : mulInsertTwo S α LinearMap.id z = c • α) (y : H ⊗[k] H) :
    mulInsertTwo S α LinearMap.id (z * y) = c • mulInsertTwo S α LinearMap.id y := by
  induction y with
  | zero => simp
  | tmul p q =>
    rw [mulInsertTwo_left_mul_tmul S α hS, hz, mulInsertTwo_tmul, LinearMap.id_apply,
      mul_smul_comm, smul_mul_assoc]
  | add y y' hy hy' => simp only [mul_add, map_add, smul_add, hy, hy']

/-- For an antimultiplicative `S`, the map `a ⊗ b ↦ a * β * S b` turns left
multiplication by `p ⊗ q` into multiplication by `p` on the left and `S q` on the right. -/
theorem mulInsertTwo_right_tmul_mul (hS : ∀ a b : H, S (a * b) = S b * S a) (z : H ⊗[k] H)
    (p q : H) :
    mulInsertTwo LinearMap.id β S ((p ⊗ₜ[k] q) * z) =
      p * mulInsertTwo LinearMap.id β S z * S q := by
  induction z with
  | zero => simp
  | tmul s t => simp [Algebra.TensorProduct.tmul_mul_tmul, hS, mul_assoc]
  | add z z' hz hz' => simp only [mul_add, map_add, add_mul, hz, hz']

/-- Inserting `∑ Kᵢ * β * S K'ᵢ` in place of `β` is multiplying by `K` on the right first. -/
theorem mulInsertTwo_right_mulInsertTwo (hS : ∀ a b : H, S (a * b) = S b * S a)
    (K y : H ⊗[k] H) :
    mulInsertTwo LinearMap.id (mulInsertTwo LinearMap.id β S K) S y =
      mulInsertTwo LinearMap.id β S (y * K) := by
  induction y with
  | zero => simp
  | tmul p q => rw [mulInsertTwo_tmul, mulInsertTwo_right_tmul_mul S β hS, LinearMap.id_apply]
  | add y y' hy hy' => simp only [map_add, add_mul, hy, hy']

/-- If `a ⊗ b ↦ a * β * S b` sends `z` to a multiple of `β`, it sends `y * z` to the same
multiple of the image of `y`. -/
theorem mulInsertTwo_right_mul_of_eq_smul (hS : ∀ a b : H, S (a * b) = S b * S a)
    {z : H ⊗[k] H} {c : k} (hz : mulInsertTwo LinearMap.id β S z = c • β) (y : H ⊗[k] H) :
    mulInsertTwo LinearMap.id β S (y * z) = c • mulInsertTwo LinearMap.id β S y := by
  induction y with
  | zero => simp
  | tmul p q =>
    rw [mulInsertTwo_right_tmul_mul S β hS, hz, mulInsertTwo_tmul, LinearMap.id_apply,
      mul_smul_comm, smul_mul_assoc]
  | add y y' hy hy' => simp only [add_mul, map_add, smul_add, hy, hy']


/-- In `(a ⊗ b) ⊗ c ↦ a * x * S b * y * c`, inserting `∑ S Lᵢ * α * L'ᵢ` for `y` is
multiplying by `1 ⊗ L` on the left first. -/
theorem mulInsertThree_mid_mulInsertTwo_left (hS : ∀ a b : H, S (a * b) = S b * S a)
    (x : H) (L : H ⊗[k] H) (z : (H ⊗[k] H) ⊗[k] H) :
    mulInsertThree LinearMap.id x S (mulInsertTwo S α LinearMap.id L) LinearMap.id z =
      mulInsertThree LinearMap.id x S α LinearMap.id ((Algebra.TensorProduct.map
          (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H)) L * z) := by
  induction z with
  | zero => simp
  | tmul y r =>
    induction y with
    | zero => simp
    | tmul p q =>
      induction L with
      | zero => simp
      | tmul s t => simp [Algebra.TensorProduct.tmul_mul_tmul, hS, mul_assoc]
      | add L L' hL hL' =>
        rw [mulInsertThree_tmul] at hL hL' ⊢
        simp only [map_add, add_mul, mul_add, hL, hL']
    | add y y' hy hy' => simp only [add_tmul, map_add, mul_add, hy, hy']
  | add z z' hz hz' => simp only [map_add, mul_add, hz, hz']

/-- In `(a ⊗ b) ⊗ c ↦ a * x * S b * y * c`, inserting `∑ Kᵢ * β * S K'ᵢ` for `x` is
multiplying by `K ⊗ 1` on the right first. -/
theorem mulInsertThree_mid_mulInsertTwo_right (hS : ∀ a b : H, S (a * b) = S b * S a)
    (y : H) (K : H ⊗[k] H) (z : (H ⊗[k] H) ⊗[k] H) :
    mulInsertThree LinearMap.id (mulInsertTwo LinearMap.id β S K) S y LinearMap.id z =
      mulInsertThree LinearMap.id β S y LinearMap.id (z *
          (Algebra.TensorProduct.includeLeft : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H) K) := by
  induction z with
  | zero => simp
  | tmul w r =>
    induction w with
    | zero => simp
    | tmul p q =>
      induction K with
      | zero => simp
      | tmul s t => simp [Algebra.TensorProduct.tmul_mul_tmul, hS, mul_assoc]
      | add K K' hK hK' =>
        rw [mulInsertThree_tmul] at hK hK' ⊢
        simp only [map_add, add_mul, mul_add, hK, hK']
    | add w w' hw hw' => simp only [add_tmul, map_add, add_mul, hw, hw']
  | add z z' hz hz' => simp only [map_add, add_mul, hz, hz']

/-- In `(a ⊗ b) ⊗ c ↦ S a * x * b * y * S c`, inserting `∑ S Lᵢ * α * L'ᵢ` for `x` is
multiplying by `L ⊗ 1` on the left first. -/
theorem mulInsertThree_outer_mulInsertTwo_left (hS : ∀ a b : H, S (a * b) = S b * S a)
    (y : H) (L : H ⊗[k] H) (z : (H ⊗[k] H) ⊗[k] H) :
    mulInsertThree S (mulInsertTwo S α LinearMap.id L) LinearMap.id y S z =
      mulInsertThree S α LinearMap.id y S ((Algebra.TensorProduct.includeLeft : H ⊗[k] H →ₐ[k]
          (H ⊗[k] H) ⊗[k] H) L * z) := by
  induction z with
  | zero => simp
  | tmul w r =>
    induction w with
    | zero => simp
    | tmul p q =>
      induction L with
      | zero => simp
      | tmul s t => simp [Algebra.TensorProduct.tmul_mul_tmul, hS, mul_assoc]
      | add L L' hL hL' =>
        rw [mulInsertThree_tmul] at hL hL' ⊢
        simp only [map_add, add_mul, mul_add, hL, hL']
    | add w w' hw hw' => simp only [add_tmul, map_add, mul_add, hw, hw']
  | add z z' hz hz' => simp only [map_add, mul_add, hz, hz']

/-- In `(a ⊗ b) ⊗ c ↦ S a * x * b * y * S c`, inserting `∑ Kᵢ * β * S K'ᵢ` for `y` is
multiplying by `1 ⊗ K` on the right first. -/
theorem mulInsertThree_outer_mulInsertTwo_right (hS : ∀ a b : H, S (a * b) = S b * S a)
    (x : H) (K : H ⊗[k] H) (z : (H ⊗[k] H) ⊗[k] H) :
    mulInsertThree S x LinearMap.id (mulInsertTwo LinearMap.id β S K) S z =
      mulInsertThree S x LinearMap.id β S (z * (Algebra.TensorProduct.map
          (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H)) K) := by
  induction z with
  | zero => simp
  | tmul w r =>
    induction w with
    | zero => simp
    | tmul p q =>
      induction K with
      | zero => simp
      | tmul s t => simp [Algebra.TensorProduct.tmul_mul_tmul, hS, mul_assoc]
      | add K K' hK hK' =>
        rw [mulInsertThree_tmul] at hK hK' ⊢
        simp only [map_add, add_mul, mul_add, hK, hK']
    | add w w' hw hw' => simp only [add_tmul, map_add, add_mul, hw, hw']
  | add z z' hz hz' => simp only [map_add, add_mul, hz, hz']

variable (Δ : H →ₐ[k] H ⊗[k] H) (ε : H →ₐ[k] k)

/-- If `∑ S a₁ * α * a₂ = ε a • α` for all `a`, the map `(a ⊗ b) ⊗ c ↦ a * β * S b * α * c`
turns left multiplication by `Δ` applied to the second leg of `y` into left multiplication
by `ε` applied to the second leg of `y`. -/
theorem mulInsertThree_mid_comulLast_mul (hS : ∀ a b : H, S (a * b) = S b * S a)
    (hα : ∀ a : H, mulInsertTwo S α LinearMap.id (Δ a) = ε a • α) (y : H ⊗[k] H)
    (z : (H ⊗[k] H) ⊗[k] H) :
    mulInsertThree LinearMap.id β S α LinearMap.id ((comulLast H Δ) y * z) =
      ((Algebra.TensorProduct.rid k k H).toAlgHom.comp (Algebra.TensorProduct.map
          (AlgHom.id k H) ε)) y * mulInsertThree LinearMap.id β S α LinearMap.id z := by
  have key : ∀ (p : H) (w : H ⊗[k] H) (a b c : H),
      mulInsertThree LinearMap.id β S α LinearMap.id
        ((Algebra.TensorProduct.assoc k k k H H H).symm (p ⊗ₜ[k] w) *
          ((a ⊗ₜ[k] b) ⊗ₜ[k] c)) =
      p * a * β * S b * mulInsertTwo S α LinearMap.id w * c := by
    intro p w a b c
    induction w with
    | zero => simp
    | tmul s t => simp [Algebra.TensorProduct.tmul_mul_tmul, hS, mul_assoc]
    | add w w' hw hw' => simp only [tmul_add, map_add, add_mul, mul_add, hw, hw']
  induction y with
  | zero => simp
  | tmul p q =>
    induction z with
    | zero => simp
    | tmul w c =>
      induction w with
      | zero => simp
      | tmul a b =>
        rw [comulLast_tmul, key, hα]
        simp [mul_assoc]
      | add w w' hw hw' => simp only [add_tmul, mul_add, map_add, hw, hw']
    | add z z' hz hz' => simp only [mul_add, map_add, hz, hz']
  | add y y' hy hy' => simp only [map_add, add_mul, hy, hy']

/-- If `∑ a₁ * β * S a₂ = ε a • β` for all `a`, the map `(a ⊗ b) ⊗ c ↦ a * β * S b * α * c`
turns right multiplication by `Δ` applied to the first leg of `y` into right multiplication
by `ε` applied to the first leg of `y`. -/
theorem mulInsertThree_mid_mul_map_comul (hS : ∀ a b : H, S (a * b) = S b * S a)
    (hβ : ∀ a : H, mulInsertTwo LinearMap.id β S (Δ a) = ε a • β) (y : H ⊗[k] H)
    (z : (H ⊗[k] H) ⊗[k] H) :
    mulInsertThree LinearMap.id β S α LinearMap.id (z * (Algebra.TensorProduct.map Δ
        (AlgHom.id k H)) y) =
      mulInsertThree LinearMap.id β S α LinearMap.id z *
          ((Algebra.TensorProduct.lid k H).toAlgHom.comp (Algebra.TensorProduct.map ε
          (AlgHom.id k H))) y := by
  have key : ∀ (w : H ⊗[k] H) (q a b c : H),
      mulInsertThree LinearMap.id β S α LinearMap.id
        (((a ⊗ₜ[k] b) ⊗ₜ[k] c) * (w ⊗ₜ[k] q)) =
      a * mulInsertTwo LinearMap.id β S w * S b * α * c * q := by
    intro w q a b c
    induction w with
    | zero => simp
    | tmul s t => simp [Algebra.TensorProduct.tmul_mul_tmul, hS, mul_assoc]
    | add w w' hw hw' => simp only [add_tmul, map_add, add_mul, mul_add, hw, hw']
  induction y with
  | zero => simp
  | tmul p q =>
    induction z with
    | zero => simp
    | tmul w c =>
      induction w with
      | zero => simp
      | tmul a b =>
        rw [Algebra.TensorProduct.map_tmul, key, hβ]
        simp [mul_assoc]
      | add w w' hw hw' => simp only [add_tmul, add_mul, map_add, hw, hw']
    | add z z' hz hz' => simp only [add_mul, map_add, hz, hz']
  | add y y' hy hy' => simp only [map_add, mul_add, hy, hy']

/-- If `∑ S a₁ * α * a₂ = ε a • α` for all `a`, the map `(a ⊗ b) ⊗ c ↦ S a * α * b * β * S' c`
turns left multiplication by `Δ` applied to the first leg of `y` into right multiplication
by `S'` of `ε` applied to the first leg of `y`. -/
theorem mulInsertThree_outer_map_comul_mul (hS : ∀ a b : H, S (a * b) = S b * S a)
    (hS' : ∀ a b : H, S' (a * b) = S' b * S' a)
    (hα : ∀ a : H, mulInsertTwo S α LinearMap.id (Δ a) = ε a • α) (y : H ⊗[k] H)
    (z : (H ⊗[k] H) ⊗[k] H) :
    mulInsertThree S α LinearMap.id β S' ((Algebra.TensorProduct.map Δ (AlgHom.id k H)) y * z) =
      mulInsertThree S α LinearMap.id β S' z * S' (((Algebra.TensorProduct.lid k H).toAlgHom.comp
          (Algebra.TensorProduct.map ε (AlgHom.id k H))) y) := by
  induction y with
  | zero => simp
  | tmul p q =>
    induction z with
    | zero => simp
    | tmul w c =>
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        mulInsertThree_tmul_right, mulInsertThree_tmul_right,
        mulInsertTwo_left_mul_of_eq_smul S α hS (hα p)]
      simp [hS', mul_assoc]
    | add z z' hz hz' => simp only [mul_add, map_add, add_mul, hz, hz']
  | add y y' hy hy' => simp only [map_add, add_mul, mul_add, hy, hy']

/-- If `∑ a₁ * β * S' a₂ = ε a • β` for all `a`, the map `(a ⊗ b) ⊗ c ↦ S a * α * b * β * S' c`
turns right multiplication by `Δ` applied to the second leg of `y` into left multiplication
by `S` of `ε` applied to the second leg of `y`. -/
theorem mulInsertThree_outer_mul_comulLast (hS : ∀ a b : H, S (a * b) = S b * S a)
    (hS' : ∀ a b : H, S' (a * b) = S' b * S' a)
    (hβ : ∀ a : H, mulInsertTwo LinearMap.id β S' (Δ a) = ε a • β) (y : H ⊗[k] H)
    (z : (H ⊗[k] H) ⊗[k] H) :
    mulInsertThree S α LinearMap.id β S' (z * (comulLast H Δ) y) =
      S (((Algebra.TensorProduct.rid k k H).toAlgHom.comp
          (Algebra.TensorProduct.map (AlgHom.id k H) ε)) y) *
          mulInsertThree S α LinearMap.id β S' z := by
  have key : ∀ (p : H) (t : H ⊗[k] H) (w : H ⊗[k] H) (c : H),
      mulInsertThree S α LinearMap.id β S' ((w ⊗ₜ[k] c) *
        (Algebra.TensorProduct.assoc k k k H H H).symm (p ⊗ₜ[k] t)) =
      S p * mulInsertTwo S α LinearMap.id w * mulInsertTwo LinearMap.id β S' t * S' c := by
    intro p t w c
    induction t with
    | zero => simp
    | tmul s t =>
      rw [Algebra.TensorProduct.assoc_symm_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        mulInsertThree_tmul_right, mulInsertTwo_left_mul_tmul S α hS]
      simp [hS', mul_assoc]
    | add t t' ht ht' => simp only [tmul_add, map_add, add_mul, mul_add, ht, ht']
  induction y with
  | zero => simp
  | tmul p q =>
    induction z with
    | zero => simp
    | tmul w c =>
      rw [comulLast_tmul, key, hβ, mulInsertThree_tmul_right]
      simp [mul_assoc]
    | add z z' hz hz' => simp only [add_mul, map_add, mul_add, hz, hz']
  | add y y' hy hy' => simp only [map_add, mul_add, add_mul, hy, hy']

variable (Φ : ((H ⊗[k] H) ⊗[k] H)ˣ) (J : (H ⊗[k] H)ˣ)

/-- The first antipode law for the twisted comultiplication `J⁻¹ * Δ * J` and the element
`∑ S Jᵢ * α * J'ᵢ`. -/
theorem twist_antipode_left (hS : ∀ a b : H, S (a * b) = S b * S a)
    (hα : ∀ a : H, mulInsertTwo S α LinearMap.id (Δ a) = ε a • α) (a : H) :
    mulInsertTwo S (mulInsertTwo S α LinearMap.id J.val) LinearMap.id (conjHom Δ J a) =
      ε a • mulInsertTwo S α LinearMap.id J.val := by
  rw [mulInsertTwo_left_mulInsertTwo S α hS, conjHom_apply, ← mul_assoc, ← mul_assoc,
    Units.mul_inv, one_mul]
  exact mulInsertTwo_left_mul_of_eq_smul S α hS (hα a) J.val

/-- The second antipode law for the twisted comultiplication `J⁻¹ * Δ * J` and the element
`∑ J̄ᵢ * β * S J̄'ᵢ`, where `J⁻¹ = ∑ J̄ᵢ ⊗ J̄'ᵢ`. -/
theorem twist_antipode_right (hS : ∀ a b : H, S (a * b) = S b * S a)
    (hβ : ∀ a : H, mulInsertTwo LinearMap.id β S (Δ a) = ε a • β) (a : H) :
    mulInsertTwo LinearMap.id (mulInsertTwo LinearMap.id β S (J⁻¹).val) S (conjHom Δ J a) =
      ε a • mulInsertTwo LinearMap.id β S (J⁻¹).val := by
  rw [mulInsertTwo_right_mulInsertTwo S β hS, conjHom_apply, mul_assoc, Units.mul_inv,
    mul_one]
  exact mulInsertTwo_right_mul_of_eq_smul S β hS (hβ a) (J⁻¹).val

/-- The third antipode law for the twisted associator `Φ'` and the twisted elements. -/
theorem twist_antipode_mid (hS : ∀ a b : H, S (a * b) = S b * S a)
    (hα : ∀ a : H, mulInsertTwo S α LinearMap.id (Δ a) = ε a • α)
    (hβ : ∀ a : H, mulInsertTwo LinearMap.id β S (Δ a) = ε a • β)
    (hJl : ((Algebra.TensorProduct.lid k H).toAlgHom.comp
        (Algebra.TensorProduct.map ε (AlgHom.id k H))) J.val = 1) (hJr :
        ((Algebra.TensorProduct.rid k k H).toAlgHom.comp (Algebra.TensorProduct.map
        (AlgHom.id k H) ε)) J.val = 1)
    (hΦ : mulInsertThree LinearMap.id β S α LinearMap.id Φ.val = 1)
    {Φ' : ((H ⊗[k] H) ⊗[k] H)ˣ}
    (hΦ' : Φ' = (Units.map (Algebra.TensorProduct.map
        (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H)).toMonoidHom J)⁻¹ *
        (Units.map (comulLast H Δ).toMonoidHom J)⁻¹ * Φ * Units.map (Algebra.TensorProduct.map Δ
        (AlgHom.id k H)).toMonoidHom J * Units.map
        (Algebra.TensorProduct.includeLeft : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H).toMonoidHom J) :
    mulInsertThree LinearMap.id (mulInsertTwo LinearMap.id β S (J⁻¹).val) S
      (mulInsertTwo S α LinearMap.id J.val) LinearMap.id Φ'.val = 1 := by
  have e : Units.map ((Algebra.TensorProduct.map
      (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H))).toMonoidHom J * Φ' *
      (Units.map ((Algebra.TensorProduct.includeLeft : H ⊗[k] H →ₐ[k]
      (H ⊗[k] H) ⊗[k] H)).toMonoidHom J)⁻¹ =
      (Units.map ((comulLast H Δ)).toMonoidHom J)⁻¹ * (Φ * Units.map
          ((Algebra.TensorProduct.map Δ (AlgHom.id k H))).toMonoidHom J) := by
    rw [hΦ']
    group
  rw [mulInsertThree_mid_mulInsertTwo_left S α hS,
    mulInsertThree_mid_mulInsertTwo_right S β hS]
  refine (congrArg (mulInsertThree LinearMap.id β S α LinearMap.id)
    (congrArg Units.val e)).trans ?_
  refine (mulInsertThree_mid_comulLast_mul S α β Δ ε hS hα (J⁻¹).val _).trans ?_
  refine (congrArg (((Algebra.TensorProduct.rid k k H).toAlgHom.comp (Algebra.TensorProduct.map
      (AlgHom.id k H) ε)) (J⁻¹).val * ·)
    (mulInsertThree_mid_mul_map_comul S α β Δ ε hS hβ J.val Φ.val)).trans ?_
  rw [hΦ, hJl, map_units_inv_eq_one _ J hJr, one_mul, mul_one]

/-- The fourth antipode law for the inverse of the twisted associator `Φ'` and the twisted
elements. -/
theorem twist_antipode_outer (hS : ∀ a b : H, S (a * b) = S b * S a) (hS₁ : S 1 = 1)
    (hα : ∀ a : H, mulInsertTwo S α LinearMap.id (Δ a) = ε a • α)
    (hβ : ∀ a : H, mulInsertTwo LinearMap.id β S (Δ a) = ε a • β)
    (hJl : ((Algebra.TensorProduct.lid k H).toAlgHom.comp
        (Algebra.TensorProduct.map ε (AlgHom.id k H))) J.val = 1) (hJr :
        ((Algebra.TensorProduct.rid k k H).toAlgHom.comp (Algebra.TensorProduct.map
        (AlgHom.id k H) ε)) J.val = 1)
    (hΦ : mulInsertThree S α LinearMap.id β S (Φ⁻¹).val = 1)
    {Φ' : ((H ⊗[k] H) ⊗[k] H)ˣ}
    (hΦ' : Φ' = (Units.map (Algebra.TensorProduct.map
        (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H)).toMonoidHom J)⁻¹ *
        (Units.map (comulLast H Δ).toMonoidHom J)⁻¹ * Φ * Units.map (Algebra.TensorProduct.map Δ
        (AlgHom.id k H)).toMonoidHom J * Units.map
        (Algebra.TensorProduct.includeLeft : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H).toMonoidHom J) :
    mulInsertThree S (mulInsertTwo S α LinearMap.id J.val) LinearMap.id
      (mulInsertTwo LinearMap.id β S (J⁻¹).val) S (Φ'⁻¹).val = 1 := by
  have e : Units.map ((Algebra.TensorProduct.includeLeft : H ⊗[k] H →ₐ[k]
      (H ⊗[k] H) ⊗[k] H)).toMonoidHom J * Φ'⁻¹ * (Units.map ((Algebra.TensorProduct.map
      (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H))).toMonoidHom J)⁻¹ =
      (Units.map ((Algebra.TensorProduct.map Δ (AlgHom.id k H))).toMonoidHom J)⁻¹ * (Φ⁻¹ * Units.map
          ((comulLast H Δ)).toMonoidHom J) := by
    rw [hΦ']
    group
  rw [mulInsertThree_outer_mulInsertTwo_left S α hS,
    mulInsertThree_outer_mulInsertTwo_right S β hS]
  refine (congrArg (mulInsertThree S α LinearMap.id β S) (congrArg Units.val e)).trans ?_
  refine (mulInsertThree_outer_map_comul_mul S S α β Δ ε hS hS hα (J⁻¹).val _).trans ?_
  refine (congrArg (· * S (((Algebra.TensorProduct.lid k H).toAlgHom.comp
      (Algebra.TensorProduct.map ε (AlgHom.id k H))) (J⁻¹).val))
    (mulInsertThree_outer_mul_comulLast S S α β Δ ε hS hS hβ J.val (Φ⁻¹).val)).trans ?_
  rw [hΦ, hJr, map_units_inv_eq_one _ J hJl, hS₁, one_mul, mul_one]

end Antipode

section CounitAssociator

set_option maxSynthPendingDepth 2

variable (Δ : H →ₐ[k] H ⊗[k] H) (ε : H →ₐ[k] k) (Φ : ((H ⊗[k] H) ⊗[k] H)ˣ)

/-- In a quasi-bialgebra, applying `ε` to the first leg of the associator gives `1`: this
follows from the pentagon identity, the counit laws and the normalisation of the middle
leg. -/
theorem counit_first_associator
    (hl : ∀ h : H, ((Algebra.TensorProduct.lid k H).toAlgHom.comp
      (Algebra.TensorProduct.map ε (AlgHom.id k H))) (Δ h) = h)
    (hr : ∀ h : H, ((Algebra.TensorProduct.rid k k H).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id k H) ε)) (Δ h) = h)
    (hpent : comulLast (H ⊗[k] H) Δ Φ.val *
        Algebra.TensorProduct.map (Algebra.TensorProduct.map Δ (AlgHom.id k H))
          (AlgHom.id k H) Φ.val =
      Algebra.TensorProduct.map (Algebra.TensorProduct.map
          (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H))
          (AlgHom.id k H) Φ.val *
        Algebra.TensorProduct.map (comulLast H Δ) (AlgHom.id k H) Φ.val *
        Φ.val ⊗ₜ[k] (1 : H))
    (hΦ : (Algebra.TensorProduct.map ((Algebra.TensorProduct.rid k k H).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id k H) ε)) (AlgHom.id k H)) Φ.val = 1) :
    (Algebra.TensorProduct.map ((Algebra.TensorProduct.lid k H).toAlgHom.comp
        (Algebra.TensorProduct.map ε (AlgHom.id k H))) (AlgHom.id k H)) Φ.val = 1 := by
  have e1 : ∀ x : (H ⊗[k] H) ⊗[k] H,
      (Algebra.TensorProduct.map (Algebra.TensorProduct.map
        ((Algebra.TensorProduct.rid k k H).toAlgHom.comp
          (Algebra.TensorProduct.map (AlgHom.id k H) ε)) (AlgHom.id k H)) (AlgHom.id k H))
        ((Algebra.TensorProduct.map (Algebra.TensorProduct.map Δ (AlgHom.id k H))
          (AlgHom.id k H)) x) = x := by
    intro x
    induction x with
    | zero => simp
    | tmul Y r =>
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
        counitMid_coface_one hr]
      rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  have e2 : ∀ x : (H ⊗[k] H) ⊗[k] H,
      (Algebra.TensorProduct.map (Algebra.TensorProduct.map
        ((Algebra.TensorProduct.rid k k H).toAlgHom.comp
          (Algebra.TensorProduct.map (AlgHom.id k H) ε)) (AlgHom.id k H)) (AlgHom.id k H))
        ((Algebra.TensorProduct.map (comulLast H Δ) (AlgHom.id k H)) x) = x := by
    intro x
    induction x with
    | zero => simp
    | tmul Y r =>
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
        counitMid_coface_two hl]
      rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  have e0 : ∀ x : (H ⊗[k] H) ⊗[k] H,
      (Algebra.TensorProduct.map (Algebra.TensorProduct.map
        ((Algebra.TensorProduct.rid k k H).toAlgHom.comp
          (Algebra.TensorProduct.map (AlgHom.id k H) ε)) (AlgHom.id k H)) (AlgHom.id k H))
        ((Algebra.TensorProduct.map (Algebra.TensorProduct.map
          (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H))
          (AlgHom.id k H)) x) =
      (Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H)
        (AlgHom.id k H))
        ((Algebra.TensorProduct.map ((Algebra.TensorProduct.lid k H).toAlgHom.comp
          (Algebra.TensorProduct.map ε (AlgHom.id k H))) (AlgHom.id k H)) x) := by
    intro x
    induction x with
    | zero => simp
    | tmul Y r =>
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
        counitMid_coface_zero ε]
      simp
    | add x y hx hy => simp only [map_add, hx, hy]
  have e00 : ∀ x : H ⊗[k] H,
      (Algebra.TensorProduct.map ((Algebra.TensorProduct.lid k H).toAlgHom.comp
        (Algebra.TensorProduct.map ε (AlgHom.id k H))) (AlgHom.id k H))
        ((Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H)
          (AlgHom.id k H)) x) = x := by
    intro x
    induction x with
    | zero => simp
    | tmul p q => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  have h := congrArg (Algebra.TensorProduct.map (Algebra.TensorProduct.map
      ((Algebra.TensorProduct.rid k k H).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id k H) ε)) (AlgHom.id k H)) (AlgHom.id k H)) hpent
  rw [map_mul, map_mul, map_mul, map_map_comulLast, hΦ, map_one, one_mul, e1, e0, e2,
    Algebra.TensorProduct.map_tmul, hΦ, map_one, ← Algebra.TensorProduct.one_def, mul_one] at h
  have h' := Units.eq_mul_inv_iff_mul_eq Φ |>.mpr h.symm
  rw [Units.mul_inv] at h'
  have h'' := congrArg (Algebra.TensorProduct.map ((Algebra.TensorProduct.lid k H).toAlgHom.comp
      (Algebra.TensorProduct.map ε (AlgHom.id k H))) (AlgHom.id k H)) h'
  rw [e00, map_one] at h''
  exact h''

/-- In a quasi-bialgebra, applying `ε` to the last leg of the associator gives `1`: this
follows from the pentagon identity, the counit laws and the normalisation of the middle
leg. -/
theorem counit_last_associator
    (hl : ∀ h : H, ((Algebra.TensorProduct.lid k H).toAlgHom.comp
      (Algebra.TensorProduct.map ε (AlgHom.id k H))) (Δ h) = h)
    (hr : ∀ h : H, ((Algebra.TensorProduct.rid k k H).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id k H) ε)) (Δ h) = h)
    (hpent : comulLast (H ⊗[k] H) Δ Φ.val *
        Algebra.TensorProduct.map (Algebra.TensorProduct.map Δ (AlgHom.id k H))
          (AlgHom.id k H) Φ.val =
      Algebra.TensorProduct.map (Algebra.TensorProduct.map
          (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H))
          (AlgHom.id k H) Φ.val *
        Algebra.TensorProduct.map (comulLast H Δ) (AlgHom.id k H) Φ.val *
        Φ.val ⊗ₜ[k] (1 : H))
    (hΦ : (Algebra.TensorProduct.map ((Algebra.TensorProduct.rid k k H).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id k H) ε)) (AlgHom.id k H)) Φ.val = 1) :
    ((Algebra.TensorProduct.rid k k (H ⊗[k] H)).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id k (H ⊗[k] H)) ε)) Φ.val = 1 := by
  have e3 : ∀ x : (H ⊗[k] H) ⊗[k] H,
      (Algebra.TensorProduct.map ((Algebra.TensorProduct.rid k k (H ⊗[k] H)).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id k (H ⊗[k] H)) ε)) (AlgHom.id k H))
        (comulLast (H ⊗[k] H) Δ x) = x := by
    have key : ∀ (P : H ⊗[k] H) (w : H ⊗[k] H),
        (Algebra.TensorProduct.map ((Algebra.TensorProduct.rid k k (H ⊗[k] H)).toAlgHom.comp
          (Algebra.TensorProduct.map (AlgHom.id k (H ⊗[k] H)) ε)) (AlgHom.id k H))
          ((Algebra.TensorProduct.assoc k k k (H ⊗[k] H) H H).symm (P ⊗ₜ[k] w)) =
        P ⊗ₜ[k] ((Algebra.TensorProduct.lid k H).toAlgHom.comp
          (Algebra.TensorProduct.map ε (AlgHom.id k H))) w := by
      intro P w
      induction w with
      | zero => simp
      | tmul a b => simp [TensorProduct.smul_tmul]
      | add y y' hy hy' => simp only [map_add, tmul_add, hy, hy']
    intro x
    induction x with
    | zero => simp
    | tmul P r => rw [comulLast_tmul, key, hl]
    | add x y hx hy => simp only [map_add, hx, hy]
  have e1 : ∀ x : (H ⊗[k] H) ⊗[k] H,
      (Algebra.TensorProduct.map ((Algebra.TensorProduct.rid k k (H ⊗[k] H)).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id k (H ⊗[k] H)) ε)) (AlgHom.id k H))
        ((Algebra.TensorProduct.map (Algebra.TensorProduct.map Δ (AlgHom.id k H))
          (AlgHom.id k H)) x) =
      (Algebra.TensorProduct.map Δ (AlgHom.id k H))
        ((Algebra.TensorProduct.map ((Algebra.TensorProduct.rid k k H).toAlgHom.comp
          (Algebra.TensorProduct.map (AlgHom.id k H) ε)) (AlgHom.id k H)) x) := by
    intro x
    induction x with
    | zero => simp
    | tmul Y r =>
      induction Y with
      | zero => simp
      | tmul p q => simp
      | add Y Y' hY hY' => simp only [add_tmul, map_add, hY, hY']
    | add x y hx hy => simp only [map_add, hx, hy]
  have e0 : ∀ x : (H ⊗[k] H) ⊗[k] H,
      (Algebra.TensorProduct.map ((Algebra.TensorProduct.rid k k (H ⊗[k] H)).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id k (H ⊗[k] H)) ε)) (AlgHom.id k H))
        ((Algebra.TensorProduct.map (Algebra.TensorProduct.map
          (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H))
          (AlgHom.id k H)) x) =
      (Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H)
        (AlgHom.id k H))
        ((Algebra.TensorProduct.map ((Algebra.TensorProduct.rid k k H).toAlgHom.comp
          (Algebra.TensorProduct.map (AlgHom.id k H) ε)) (AlgHom.id k H)) x) := by
    intro x
    induction x with
    | zero => simp
    | tmul Y r =>
      induction Y with
      | zero => simp
      | tmul p q => simp
      | add Y Y' hY hY' => simp only [add_tmul, map_add, hY, hY']
    | add x y hx hy => simp only [map_add, hx, hy]
  have e2 : ∀ x : (H ⊗[k] H) ⊗[k] H,
      (Algebra.TensorProduct.map ((Algebra.TensorProduct.rid k k (H ⊗[k] H)).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id k (H ⊗[k] H)) ε)) (AlgHom.id k H))
        ((Algebra.TensorProduct.map (comulLast H Δ) (AlgHom.id k H)) x) = x := by
    have key : ∀ (p : H) (w : H ⊗[k] H),
        ((Algebra.TensorProduct.rid k k (H ⊗[k] H)).toAlgHom.comp
          (Algebra.TensorProduct.map (AlgHom.id k (H ⊗[k] H)) ε))
          ((Algebra.TensorProduct.assoc k k k H H H).symm (p ⊗ₜ[k] w)) =
        p ⊗ₜ[k] ((Algebra.TensorProduct.rid k k H).toAlgHom.comp
          (Algebra.TensorProduct.map (AlgHom.id k H) ε)) w := by
      intro p w
      induction w with
      | zero => simp
      | tmul a b => simp
      | add y y' hy hy' => simp only [map_add, tmul_add, hy, hy']
    intro x
    induction x with
    | zero => simp
    | tmul Y r =>
      induction Y with
      | zero => simp
      | tmul p q =>
        rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, comulLast_tmul,
          key, hr]
        rfl
      | add Y Y' hY hY' => simp only [add_tmul, map_add, hY, hY']
    | add x y hx hy => simp only [map_add, hx, hy]
  have h := congrArg (Algebra.TensorProduct.map
      ((Algebra.TensorProduct.rid k k (H ⊗[k] H)).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id k (H ⊗[k] H)) ε)) (AlgHom.id k H)) hpent
  rw [map_mul, map_mul, map_mul, e3, e1, e0, e2, hΦ, map_one, map_one, mul_one, one_mul,
    Algebra.TensorProduct.map_tmul, map_one] at h
  have h' := (Units.inv_mul_eq_iff_eq_mul Φ).mpr h
  rw [Units.inv_mul] at h'
  have h'' := congrArg ((Algebra.TensorProduct.rid k k (H ⊗[k] H)).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id k (H ⊗[k] H)) ε)) h'
  rw [map_one] at h''
  rw [h'']
  simp

end CounitAssociator

section AntipodeUnique

set_option maxSynthPendingDepth 2

variable (S S' : H →ₗ[k] H) (α β : H)

variable (Δ : H →ₐ[k] H ⊗[k] H) (ε : H →ₐ[k] k)

variable (Φ : ((H ⊗[k] H) ⊗[k] H)ˣ)

/-- Intertwining: for two antipode-like triples, the element `∑ S x * α * y * β' * S' z`,
where `Φ⁻¹ = ∑ x ⊗ y ⊗ z`, intertwines `S` and `S'`. -/
theorem mulInsertThree_outer_intertwine (hS : ∀ a b : H, S (a * b) = S b * S a)
    (hS' : ∀ a b : H, S' (a * b) = S' b * S' a)
    (hα : ∀ a : H, mulInsertTwo S α LinearMap.id (Δ a) = ε a • α)
    (hβ : ∀ a : H, mulInsertTwo LinearMap.id β S' (Δ a) = ε a • β)
    (hl : ∀ h : H, ((Algebra.TensorProduct.lid k H).toAlgHom.comp
      (Algebra.TensorProduct.map ε (AlgHom.id k H))) (Δ h) = h)
    (hr : ∀ h : H, ((Algebra.TensorProduct.rid k k H).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id k H) ε)) (Δ h) = h)
    (hΦ : ∀ h : H, (comulLast H Δ) (Δ h) * Φ.val =
      Φ.val * (Algebra.TensorProduct.map Δ (AlgHom.id k H)) (Δ h)) (a : H) :
    S a * mulInsertThree S α LinearMap.id β S' (Φ⁻¹).val =
      mulInsertThree S α LinearMap.id β S' (Φ⁻¹).val * S' a := by
  have e : (Φ⁻¹).val * (comulLast H Δ) (Δ a) =
      (Algebra.TensorProduct.map Δ (AlgHom.id k H)) (Δ a) * (Φ⁻¹).val := by
    rw [Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, Units.eq_mul_inv_iff_mul_eq, hΦ]
  have h1 := mulInsertThree_outer_mul_comulLast S S' α β Δ ε hS hS' hβ (Δ a) (Φ⁻¹).val
  have h2 := mulInsertThree_outer_map_comul_mul S S' α β Δ ε hS hS' hα (Δ a) (Φ⁻¹).val
  rw [hr] at h1
  rw [hl] at h2
  rw [← h1, e, h2]

/-- In `a ⊗ b ⊗ c ⊗ d ↦ S a * α * b * ⋯`, left multiplication by `Δ` applied to the first
leg of `t` is left multiplication by `1 ⊗ 1 ⊗ t'`, with `t'` the result of applying `ε` to
the first leg of `t`. -/
theorem mulInsertFour_coface_one_mul (hS : ∀ a b : H, S (a * b) = S b * S a)
    (hα : ∀ a : H, mulInsertTwo S α LinearMap.id (Δ a) = ε a • α)
    (y : H) (h : H →ₗ[k] H) (z : H) (i : H →ₗ[k] H)
    (t : (H ⊗[k] H) ⊗[k] H) (W : ((H ⊗[k] H) ⊗[k] H) ⊗[k] H) :
    mulInsertFour S α LinearMap.id y h z i
      ((Algebra.TensorProduct.map (Algebra.TensorProduct.map Δ (AlgHom.id k H)) (AlgHom.id k H)) t *
        W) =
    mulInsertFour S α LinearMap.id y h z i
      (inclLast (H ⊗[k] H) ((Algebra.TensorProduct.map
        ((Algebra.TensorProduct.lid k H).toAlgHom.comp
          (Algebra.TensorProduct.map ε (AlgHom.id k H))) (AlgHom.id k H)) t) * W) := by
  induction W with
  | zero => simp
  | tmul W d =>
    induction t with
    | zero => simp
    | tmul Y r =>
      induction Y with
      | zero => simp
      | tmul p q =>
        induction W with
        | zero => simp
        | tmul A c =>
          simp only [Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, AlgHom.coe_comp,
            Function.comp_apply, inclLast_apply,
            Algebra.TensorProduct.assoc_symm_tmul, Algebra.TensorProduct.tmul_mul_tmul,
            mulInsertFour_tmul, mulInsertThree_tmul_right, one_mul,
            mulInsertTwo_left_mul_of_eq_smul S α hS (hα p)]
          simp [mul_assoc]
        | add W W' hW hW' => simp only [add_tmul, mul_add, map_add, hW, hW']
      | add Y Y' hY hY' => simp only [add_tmul, map_add, add_mul, hY, hY']
    | add t t' ht ht' => simp only [map_add, add_mul, ht, ht']
  | add W W' hW hW' => simp only [mul_add, map_add, hW, hW']

/-- In `a ⊗ b ⊗ c ⊗ d ↦ ⋯ * S c * α * d`, left multiplication by `Δ` applied to the last
leg of `t` is left multiplication by `t' ⊗ 1 ⊗ 1`, with `t'` the result of applying `ε` to
the last leg of `t`. -/
theorem mulInsertFour_coface_three_mul (hS : ∀ a b : H, S (a * b) = S b * S a)
    (hα : ∀ a : H, mulInsertTwo S α LinearMap.id (Δ a) = ε a • α)
    (f : H →ₗ[k] H) (x : H) (g : H →ₗ[k] H) (y : H)
    (t : (H ⊗[k] H) ⊗[k] H) (W : ((H ⊗[k] H) ⊗[k] H) ⊗[k] H) :
    mulInsertFour f x g y S α LinearMap.id (comulLast (H ⊗[k] H) Δ t * W) =
    mulInsertFour f x g y S α LinearMap.id
      ((Algebra.TensorProduct.includeLeft : (H ⊗[k] H) ⊗[k] H →ₐ[k] ((H ⊗[k] H) ⊗[k] H) ⊗[k] H)
        ((Algebra.TensorProduct.includeLeft : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H)
          (((Algebra.TensorProduct.rid k k (H ⊗[k] H)).toAlgHom.comp
            (Algebra.TensorProduct.map (AlgHom.id k (H ⊗[k] H)) ε)) t)) * W) := by
  have key : ∀ (P A : H ⊗[k] H) (w : H ⊗[k] H) (c d : H),
      mulInsertFour f x g y S α LinearMap.id
        ((Algebra.TensorProduct.assoc k k k (H ⊗[k] H) H H).symm (P ⊗ₜ[k] w) *
          ((A ⊗ₜ[k] c) ⊗ₜ[k] d)) =
      mulInsertTwo f x g (P * A) * y * S c * mulInsertTwo S α LinearMap.id w * d := by
    intro P A w c d
    induction w with
    | zero => simp
    | tmul s t =>
      rw [Algebra.TensorProduct.assoc_symm_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, mulInsertFour_tmul, mulInsertThree_tmul_right]
      simp [hS, mul_assoc]
    | add w w' hw hw' => simp only [tmul_add, map_add, add_mul, mul_add, hw, hw']
  induction W with
  | zero => simp
  | tmul W d =>
    induction W with
    | zero => simp
    | tmul A c =>
      induction t with
      | zero => simp
      | tmul P r =>
        rw [comulLast_tmul, key, hα]
        simp [mulInsertFour_tmul, mulInsertThree_tmul_right, Algebra.TensorProduct.tmul_mul_tmul,
          mul_assoc]
      | add t t' ht ht' => simp only [map_add, add_mul, ht, ht']
    | add W W' hW hW' => simp only [add_tmul, mul_add, map_add, hW, hW']
  | add W W' hW hW' => simp only [mul_add, map_add, hW, hW']

/-- In `a ⊗ b ⊗ c ↦ S a * α * b * β * S' c`, right multiplication by `p ⊗ 1 ⊗ 1` is left
multiplication by `S p`. -/
theorem mulInsertThree_outer_mul_tmul_one (hS : ∀ a b : H, S (a * b) = S b * S a)
    (g h : H →ₗ[k] H) (y : H) (p : H) (t : (H ⊗[k] H) ⊗[k] H) :
    mulInsertThree S α g y h (t * ((p ⊗ₜ[k] (1 : H)) ⊗ₜ[k] (1 : H))) =
      S p * mulInsertThree S α g y h t := by
  induction t with
  | zero => simp
  | tmul w c =>
    induction w with
    | zero => simp
    | tmul a b => simp [Algebra.TensorProduct.tmul_mul_tmul, hS, mul_assoc]
    | add w w' hw hw' => simp only [add_tmul, add_mul, map_add, mul_add, hw, hw']
  | add t t' ht ht' => simp only [add_mul, map_add, mul_add, ht, ht']

/-- In `a ⊗ b ⊗ c ⊗ d ↦ S a * α * b * β * S' c * z * d`, right multiplication by `Δ` applied
to the second leg of `t` is right multiplication by `t' ⊗ 1 ⊗ 1 ⊗ t''`, with `t' ⊗ t''` the
result of applying `ε` to the second leg of `t`. -/
theorem mulInsertFour_mul_coface_two (hS : ∀ a b : H, S (a * b) = S b * S a)
    (hS' : ∀ a b : H, S' (a * b) = S' b * S' a)
    (hβ : ∀ a : H, mulInsertTwo LinearMap.id β S' (Δ a) = ε a • β) (z : H)
    (t : (H ⊗[k] H) ⊗[k] H) (W : ((H ⊗[k] H) ⊗[k] H) ⊗[k] H) :
    mulInsertFour S α LinearMap.id β S' z LinearMap.id
      (W * (Algebra.TensorProduct.map (comulLast H Δ) (AlgHom.id k H)) t) =
    mulInsertFour S α LinearMap.id β S' z LinearMap.id
      (W * (Algebra.TensorProduct.map
        ((Algebra.TensorProduct.includeLeft : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H).comp
          (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H)) (AlgHom.id k H))
        ((Algebra.TensorProduct.map ((Algebra.TensorProduct.rid k k H).toAlgHom.comp
          (Algebra.TensorProduct.map (AlgHom.id k H) ε)) (AlgHom.id k H)) t)) := by
  induction W with
  | zero => simp
  | tmul W d =>
    induction t with
    | zero => simp
    | tmul Y r =>
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq,
        Algebra.TensorProduct.tmul_mul_tmul, mulInsertFour_tmul,
        mulInsertThree_outer_mul_comulLast S S' α β Δ ε hS hS' hβ, AlgHom.coe_comp,
        Function.comp_apply, Algebra.TensorProduct.includeLeft_apply,
        mulInsertThree_outer_mul_tmul_one S α hS]
    | add t t' ht ht' => simp only [map_add, mul_add, ht, ht']
  | add W W' hW hW' => simp only [add_mul, map_add, hW, hW']

/-- In `a ⊗ b ⊗ c ⊗ d ↦ ⋯ * c * β * S d`, right multiplication by `Δ` applied to the last
leg of `t` is right multiplication by `t' ⊗ 1 ⊗ 1`, with `t'` the result of applying `ε` to
the last leg of `t`. -/
theorem mulInsertFour_mul_coface_three (hS : ∀ a b : H, S (a * b) = S b * S a)
    (hβ : ∀ a : H, mulInsertTwo LinearMap.id β S (Δ a) = ε a • β)
    (f : H →ₗ[k] H) (x : H) (g : H →ₗ[k] H) (y : H)
    (t : (H ⊗[k] H) ⊗[k] H) (W : ((H ⊗[k] H) ⊗[k] H) ⊗[k] H) :
    mulInsertFour f x g y LinearMap.id β S (W * comulLast (H ⊗[k] H) Δ t) =
    mulInsertFour f x g y LinearMap.id β S
      (W * (Algebra.TensorProduct.includeLeft : (H ⊗[k] H) ⊗[k] H →ₐ[k]
          ((H ⊗[k] H) ⊗[k] H) ⊗[k] H)
        ((Algebra.TensorProduct.includeLeft : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H)
          (((Algebra.TensorProduct.rid k k (H ⊗[k] H)).toAlgHom.comp
            (Algebra.TensorProduct.map (AlgHom.id k (H ⊗[k] H)) ε)) t))) := by
  have key : ∀ (P A : H ⊗[k] H) (w : H ⊗[k] H) (c d : H),
      mulInsertFour f x g y LinearMap.id β S
        (((A ⊗ₜ[k] c) ⊗ₜ[k] d) *
          (Algebra.TensorProduct.assoc k k k (H ⊗[k] H) H H).symm (P ⊗ₜ[k] w)) =
      mulInsertTwo f x g (A * P) * y * c * mulInsertTwo LinearMap.id β S w * S d := by
    intro P A w c d
    induction w with
    | zero => simp
    | tmul s t =>
      rw [Algebra.TensorProduct.assoc_symm_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, mulInsertFour_tmul, mulInsertThree_tmul_right]
      simp [hS, mul_assoc]
    | add w w' hw hw' => simp only [tmul_add, map_add, add_mul, mul_add, hw, hw']
  induction W with
  | zero => simp
  | tmul W d =>
    induction W with
    | zero => simp
    | tmul A c =>
      induction t with
      | zero => simp
      | tmul P r =>
        rw [comulLast_tmul, key, hβ]
        simp only [AlgHom.coe_comp, Function.comp_apply, Algebra.TensorProduct.map_tmul,
          AlgHom.coe_id, id_eq, Algebra.TensorProduct.includeLeft_apply,
          Algebra.TensorProduct.tmul_mul_tmul, mulInsertFour_tmul, mulInsertThree_tmul_right,
          mul_one, LinearMap.id_apply, mul_assoc]
        simp
      | add t t' ht ht' => simp only [map_add, mul_add, ht, ht']
    | add W W' hW hW' => simp only [add_tmul, add_mul, map_add, hW, hW']
  | add W W' hW hW' => simp only [add_mul, map_add, hW, hW']

/-- In `a ⊗ b ⊗ c ↦ a * x * g b * y * h c`, left multiplication by `p ⊗ 1 ⊗ 1` is left
multiplication by `p`. -/
theorem mulInsertThree_tmul_one_mul (x : H) (g h : H →ₗ[k] H) (y : H) (p : H)
    (t : (H ⊗[k] H) ⊗[k] H) :
    mulInsertThree LinearMap.id x g y h (((p ⊗ₜ[k] (1 : H)) ⊗ₜ[k] (1 : H)) * t) =
      p * mulInsertThree LinearMap.id x g y h t := by
  induction t with
  | zero => simp
  | tmul w c =>
    induction w with
    | zero => simp
    | tmul a b => simp [Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]
    | add w w' hw hw' => simp only [add_tmul, mul_add, map_add, hw, hw']
  | add t t' ht ht' => simp only [mul_add, map_add, ht, ht']

/-- In `a ⊗ b ⊗ c ⊗ d ↦ a * β * S b * α * c * z * i d`, left multiplication by `Δ` applied
to the second leg of `t` is left multiplication by `t' ⊗ 1 ⊗ 1 ⊗ t''`, with `t' ⊗ t''` the
result of applying `ε` to the second leg of `t`. -/
theorem mulInsertFour_coface_two_mul (hS : ∀ a b : H, S (a * b) = S b * S a)
    (hα : ∀ a : H, mulInsertTwo S α LinearMap.id (Δ a) = ε a • α) (z : H) (i : H →ₗ[k] H)
    (t : (H ⊗[k] H) ⊗[k] H) (W : ((H ⊗[k] H) ⊗[k] H) ⊗[k] H) :
    mulInsertFour LinearMap.id β S α LinearMap.id z i
      ((Algebra.TensorProduct.map (comulLast H Δ) (AlgHom.id k H)) t * W) =
    mulInsertFour LinearMap.id β S α LinearMap.id z i
      ((Algebra.TensorProduct.map
        ((Algebra.TensorProduct.includeLeft : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H).comp
          (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H)) (AlgHom.id k H))
        ((Algebra.TensorProduct.map ((Algebra.TensorProduct.rid k k H).toAlgHom.comp
          (Algebra.TensorProduct.map (AlgHom.id k H) ε)) (AlgHom.id k H)) t) * W) := by
  induction W with
  | zero => simp
  | tmul W d =>
    induction t with
    | zero => simp
    | tmul Y r =>
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq,
        Algebra.TensorProduct.tmul_mul_tmul, mulInsertFour_tmul,
        mulInsertThree_mid_comulLast_mul S α β Δ ε hS hα, AlgHom.coe_comp,
        Function.comp_apply, Algebra.TensorProduct.includeLeft_apply,
        mulInsertThree_tmul_one_mul]
    | add t t' ht ht' => simp only [map_add, add_mul, ht, ht']
  | add W W' hW hW' => simp only [mul_add, map_add, hW, hW']

/-- In `a ⊗ b ⊗ c ⊗ d ↦ a * β * S b * ⋯`, right multiplication by `Δ` applied to the first
leg of `t` is right multiplication by `1 ⊗ 1 ⊗ t'`, with `t'` the result of applying `ε` to
the first leg of `t`. -/
theorem mulInsertFour_mul_coface_one (hS : ∀ a b : H, S (a * b) = S b * S a)
    (hβ : ∀ a : H, mulInsertTwo LinearMap.id β S (Δ a) = ε a • β)
    (y : H) (h : H →ₗ[k] H) (z : H) (i : H →ₗ[k] H)
    (t : (H ⊗[k] H) ⊗[k] H) (W : ((H ⊗[k] H) ⊗[k] H) ⊗[k] H) :
    mulInsertFour LinearMap.id β S y h z i
      (W * (Algebra.TensorProduct.map (Algebra.TensorProduct.map Δ (AlgHom.id k H))
        (AlgHom.id k H)) t) =
    mulInsertFour LinearMap.id β S y h z i
      (W * inclLast (H ⊗[k] H) ((Algebra.TensorProduct.map
        ((Algebra.TensorProduct.lid k H).toAlgHom.comp
          (Algebra.TensorProduct.map ε (AlgHom.id k H))) (AlgHom.id k H)) t)) := by
  induction W with
  | zero => simp
  | tmul W d =>
    induction t with
    | zero => simp
    | tmul Y r =>
      induction Y with
      | zero => simp
      | tmul p q =>
        induction W with
        | zero => simp
        | tmul A c =>
          simp only [Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, AlgHom.coe_comp,
            Function.comp_apply, inclLast_apply,
            Algebra.TensorProduct.assoc_symm_tmul, Algebra.TensorProduct.tmul_mul_tmul,
            mulInsertFour_tmul, mulInsertThree_tmul_right, mul_one,
            mulInsertTwo_right_mul_of_eq_smul S β hS (hβ p)]
          simp [mul_assoc]
        | add W W' hW hW' => simp only [add_tmul, add_mul, map_add, hW, hW']
      | add Y Y' hY hY' => simp only [add_tmul, map_add, mul_add, hY, hY']
    | add t t' ht ht' => simp only [map_add, mul_add, ht, ht']
  | add W W' hW hW' => simp only [add_mul, map_add, hW, hW']

/-- The value of `mulInsertFour` on `1 ⊗ t`. -/
theorem mulInsertFour_coface_zero (f : H →ₗ[k] H) (x : H) (g : H →ₗ[k] H) (y : H)
    (h : H →ₗ[k] H) (z : H) (i : H →ₗ[k] H) (t : (H ⊗[k] H) ⊗[k] H) :
    mulInsertFour f x g y h z i ((Algebra.TensorProduct.map (Algebra.TensorProduct.map
      (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H)) (AlgHom.id k H))
        t) = f 1 * x * mulInsertThree g y h z i t := by
  induction t with
  | zero => simp
  | tmul w c =>
    induction w with
    | zero => simp
    | tmul a b => simp [mulInsertFour_tmul, mul_assoc]
    | add w w' hw hw' => simp only [add_tmul, map_add, mul_add, hw, hw']
  | add t t' ht ht' => simp only [map_add, mul_add, ht, ht']

/-- For two antipodes `(S, α, β)` and `(S', α', β')` of a quasi-bialgebra, the element
`v = ∑ S x * α * y * β' * S' z`, where `Φ⁻¹ = ∑ x ⊗ y ⊗ z`, satisfies `v * α' = α`. -/
theorem antipode_unique_left {α' β' : H} (hS : ∀ a b : H, S (a * b) = S b * S a) (hS₁ : S 1 = 1)
    (hS' : ∀ a b : H, S' (a * b) = S' b * S' a)
    (hα : ∀ a : H, mulInsertTwo S α LinearMap.id (Δ a) = ε a • α)
    (hα' : ∀ a : H, mulInsertTwo S' α' LinearMap.id (Δ a) = ε a • α')
    (hβ' : ∀ a : H, mulInsertTwo LinearMap.id β' S' (Δ a) = ε a • β')
    (hl : ∀ h : H, ((Algebra.TensorProduct.lid k H).toAlgHom.comp
      (Algebra.TensorProduct.map ε (AlgHom.id k H))) (Δ h) = h)
    (hr : ∀ h : H, ((Algebra.TensorProduct.rid k k H).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id k H) ε)) (Δ h) = h)
    (hpent : comulLast (H ⊗[k] H) Δ Φ.val *
        Algebra.TensorProduct.map (Algebra.TensorProduct.map Δ (AlgHom.id k H))
          (AlgHom.id k H) Φ.val =
      Algebra.TensorProduct.map (Algebra.TensorProduct.map
          (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H))
          (AlgHom.id k H) Φ.val *
        Algebra.TensorProduct.map (comulLast H Δ) (AlgHom.id k H) Φ.val *
        Φ.val ⊗ₜ[k] (1 : H))
    (hΦ : (Algebra.TensorProduct.map ((Algebra.TensorProduct.rid k k H).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id k H) ε)) (AlgHom.id k H)) Φ.val = 1)
    (hmid : mulInsertThree LinearMap.id β' S' α' LinearMap.id Φ.val = 1) :
    mulInsertThree S α LinearMap.id β' S' (Φ⁻¹).val * α' = α := by
  have hΦl := counit_first_associator Δ ε Φ hl hr hpent hΦ
  have hΦr := counit_last_associator Δ ε Φ hl hr hpent hΦ
  have e : comulLast (H ⊗[k] H) Δ Φ.val *
      (Algebra.TensorProduct.map (Algebra.TensorProduct.map Δ (AlgHom.id k H))
        (AlgHom.id k H) Φ.val * (Φ⁻¹).val ⊗ₜ[k] (1 : H)) =
      Algebra.TensorProduct.map (Algebra.TensorProduct.map
        (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H))
        (AlgHom.id k H) Φ.val *
      Algebra.TensorProduct.map (comulLast H Δ) (AlgHom.id k H) Φ.val := by
    rw [← mul_assoc, hpent, mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, Units.mul_inv,
      mul_one, ← Algebra.TensorProduct.one_def, mul_one]
  have h := congrArg (mulInsertFour S α LinearMap.id β' S' α' LinearMap.id) e
  rw [mulInsertFour_coface_three_mul S' α' Δ ε hS' hα', hΦr] at h
  simp only [map_one, one_mul] at h
  rw [mulInsertFour_coface_one_mul S α Δ ε hS hα, hΦl] at h
  simp only [map_one, one_mul] at h
  rw [mulInsertFour_tmul, mulInsertFour_mul_coface_two S S' α β' Δ ε hS hS' hβ', hΦ] at h
  simp only [map_one, mul_one, LinearMap.id_apply] at h
  rw [mulInsertFour_coface_zero, hS₁, hmid, one_mul, mul_one] at h
  exact h

/-- For two antipodes `(S, α, β)` and `(S', α', β')` of a quasi-bialgebra, the element
`v = ∑ S x * α * y * β' * S' z`, where `Φ⁻¹ = ∑ x ⊗ y ⊗ z`, satisfies `β * v = β'`. -/
theorem antipode_unique_right {β' : H} (hS : ∀ a b : H, S (a * b) = S b * S a)
    (hS' : ∀ a b : H, S' (a * b) = S' b * S' a) (hS'₁ : S' 1 = 1)
    (hα : ∀ a : H, mulInsertTwo S α LinearMap.id (Δ a) = ε a • α)
    (hβ : ∀ a : H, mulInsertTwo LinearMap.id β S (Δ a) = ε a • β)
    (hβ' : ∀ a : H, mulInsertTwo LinearMap.id β' S' (Δ a) = ε a • β')
    (hl : ∀ h : H, ((Algebra.TensorProduct.lid k H).toAlgHom.comp
      (Algebra.TensorProduct.map ε (AlgHom.id k H))) (Δ h) = h)
    (hr : ∀ h : H, ((Algebra.TensorProduct.rid k k H).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id k H) ε)) (Δ h) = h)
    (hpent : comulLast (H ⊗[k] H) Δ Φ.val *
        Algebra.TensorProduct.map (Algebra.TensorProduct.map Δ (AlgHom.id k H))
          (AlgHom.id k H) Φ.val =
      Algebra.TensorProduct.map (Algebra.TensorProduct.map
          (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H))
          (AlgHom.id k H) Φ.val *
        Algebra.TensorProduct.map (comulLast H Δ) (AlgHom.id k H) Φ.val *
        Φ.val ⊗ₜ[k] (1 : H))
    (hΦ : (Algebra.TensorProduct.map ((Algebra.TensorProduct.rid k k H).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id k H) ε)) (AlgHom.id k H)) Φ.val = 1)
    (hmid : mulInsertThree LinearMap.id β S α LinearMap.id Φ.val = 1) :
    β * mulInsertThree S α LinearMap.id β' S' (Φ⁻¹).val = β' := by
  have hΦl := counit_first_associator Δ ε Φ hl hr hpent hΦ
  have hΦr := counit_last_associator Δ ε Φ hl hr hpent hΦ
  have hΦl' := map_units_inv_eq_one _ Φ hΦl
  have e : Algebra.TensorProduct.map (Algebra.TensorProduct.map
        (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H))
        (AlgHom.id k H) (Φ⁻¹).val * comulLast (H ⊗[k] H) Δ Φ.val =
      Algebra.TensorProduct.map (comulLast H Δ) (AlgHom.id k H) Φ.val *
        (Φ.val ⊗ₜ[k] (1 : H) *
          Algebra.TensorProduct.map (Algebra.TensorProduct.map Δ (AlgHom.id k H))
            (AlgHom.id k H) (Φ⁻¹).val) := by
    have h1 : Algebra.TensorProduct.map (Algebra.TensorProduct.map
        (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H))
        (AlgHom.id k H) (Φ⁻¹).val *
        Algebra.TensorProduct.map (Algebra.TensorProduct.map
        (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H))
        (AlgHom.id k H) Φ.val = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    have h2 : Algebra.TensorProduct.map (Algebra.TensorProduct.map Δ (AlgHom.id k H))
        (AlgHom.id k H) Φ.val *
        Algebra.TensorProduct.map (Algebra.TensorProduct.map Δ (AlgHom.id k H))
        (AlgHom.id k H) (Φ⁻¹).val = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    calc _ = Algebra.TensorProduct.map (Algebra.TensorProduct.map
          (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H))
          (AlgHom.id k H) (Φ⁻¹).val * (comulLast (H ⊗[k] H) Δ Φ.val *
          Algebra.TensorProduct.map (Algebra.TensorProduct.map Δ (AlgHom.id k H))
            (AlgHom.id k H) Φ.val) *
          Algebra.TensorProduct.map (Algebra.TensorProduct.map Δ (AlgHom.id k H))
            (AlgHom.id k H) (Φ⁻¹).val := by
          rw [mul_assoc, mul_assoc, h2, mul_one]
      _ = _ := by
          rw [hpent, ← mul_assoc, ← mul_assoc, h1, one_mul, mul_assoc]
  have h := congrArg (mulInsertFour LinearMap.id β S α LinearMap.id β' S') e
  rw [mulInsertFour_mul_coface_three S' β' Δ ε hS' hβ', hΦr] at h
  simp only [map_one, mul_one] at h
  rw [mulInsertFour_coface_zero, mulInsertFour_coface_two_mul S α β Δ ε hS hα, hΦ] at h
  simp only [map_one, one_mul] at h
  rw [mulInsertFour_mul_coface_one S β Δ ε hS hβ, hΦl'] at h
  simp only [map_one, mul_one] at h
  rw [mulInsertFour_tmul, hmid, hS'₁, LinearMap.id_apply, one_mul, one_mul, mul_one] at h
  exact h

/-- Moving an element `w` that intertwines `f` and `f'` into `a ⊗ b ⊗ c ↦ f a * x * ⋯`. -/
theorem mul_mulInsertThree (f f' : H →ₗ[k] H) (x : H) (g : H →ₗ[k] H) (y : H) (h : H →ₗ[k] H)
    (w : H) (hw : ∀ a : H, w * f a = f' a * w) (t : (H ⊗[k] H) ⊗[k] H) :
    w * mulInsertThree f x g y h t = mulInsertThree f' (w * x) g y h t := by
  induction t with
  | zero => simp
  | tmul z c =>
    induction z with
    | zero => simp
    | tmul a b => simp only [mulInsertThree_tmul, ← mul_assoc, hw]
    | add z z' hz hz' => simp only [add_tmul, map_add, mul_add, hz, hz']
  | add t t' ht ht' => simp only [map_add, mul_add, ht, ht']

end AntipodeUnique

end Hopf
