/-
Completed tensor products of algebra maps: values on tensors and the algebraic case.
-/
import Canon.Hopf.AdicTensor
import Canon.Lemmas.Hopf.TensorLegs

/-!
# Completed tensor products of algebra maps

For an ideal `I` of a commutative ring `k`, this file computes the completed tensor product
`AdicAlgebra.tensorMap I f g` of two algebra maps on the images of pure tensors and shows that,
when `f` and `g` come from algebra maps `f₀` and `g₀` between the algebras themselves, it is the
map of completions induced by `f₀ ⊗ g₀`. The same is done for the maps `Δ ⊗̂ id` and `id ⊗̂ Δ`
of an algebra map `Δ` from an algebra to its completed tensor square.
-/

open TensorProduct

namespace AdicAlgebra

variable {k : Type*} [CommRing k] (I : Ideal k)

section Units

variable {S T : Type*} [Ring S] [Algebra k S] [Ring T] [Algebra k T]

/-- The underlying element of the image of a unit `u` of `S` in the completion is the image of
`u`. -/
theorem coe_units_map_of (u : Sˣ) :
    (Units.map (of I S).toMonoidHom u).val = of I S u.val :=
  rfl

/-- The map of completions induced by `f` sends the image of a unit `u` of `S` to the image of
the unit `f u` of `T`. -/
theorem units_map_map_of (f : S →ₐ[k] T) (u : Sˣ) :
    Units.map (map I f).toMonoidHom (Units.map (of I S).toMonoidHom u) =
      Units.map (of I T).toMonoidHom (Units.map f.toMonoidHom u) :=
  Units.ext (map_of I f u.val)

/-- The image of an element `t` of `T` in the completion commutes with the image of the
completion of `S` under the map induced by `f`, when `t` commutes with the image of `f`. -/
theorem commute_of_map (f : S →ₐ[k] T) (t : T) (h : ∀ s : S, Commute t (f s))
    (y : completion I S) : Commute (of I T t) (map I f y) := by
  refine completion_ext I T fun n => ?_
  obtain ⟨s, hs⟩ := exists_apply_eq_mk I S y n
  change (of I T t).1 n * (map I f y).1 n = (map I f y).1 n * (of I T t).1 n
  rw [map_apply_mk I f y n s hs, of_apply, ← map_mul, ← map_mul, (h s).eq]

/-- Conjugation by a unit of the completion respects the filtration. -/
theorem conj_apply_eq_zero (u : (completion I S)ˣ) (x : completion I S) (n : ℕ)
    (h : x.1 n = 0) : (u⁻¹.val * x * u.val).1 n = 0 := by
  change u⁻¹.val.1 n * x.1 n * u.val.1 n = 0
  rw [h, mul_zero, zero_mul]

end Units

section TensorMap

variable {A B A' B' : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B] [Ring A']
  [Algebra k A'] [Ring B'] [Algebra k B']

/-- The value of `f ⊗̂ g` on the image of a pure tensor `a ⊗ b` is `(f a ⊗̂ 1) * (1 ⊗̂ g b)`. -/
theorem tensorMap_of_tmul (f : A →ₐ[k] completion I A') (g : B →ₐ[k] completion I B') (a : A)
    (b : B) :
    tensorMap I f g (of I (A ⊗[k] B) (a ⊗ₜ[k] b)) =
      map I Algebra.TensorProduct.includeLeft (f a) *
        map I Algebra.TensorProduct.includeRight (g b) :=
  (extend_of I _ (a ⊗ₜ[k] b)).trans (Algebra.TensorProduct.lift_tmul _ _ _ a b)

/-- The completed tensor product of two maps that come from algebra maps `f₀` and `g₀` is the
map of completions induced by `f₀ ⊗ g₀`. -/
theorem tensorMap_of_comp (f₀ : A →ₐ[k] A') (g₀ : B →ₐ[k] B') :
    tensorMap I ((of I A').comp f₀) ((of I B').comp g₀) =
      map I (Algebra.TensorProduct.map f₀ g₀) := by
  refine (eq_extend I _ (map I (Algebra.TensorProduct.map f₀ g₀))
    (fun x n h => map_apply_eq_zero I _ x n h) fun s => ?_).symm
  rw [map_of]
  induction s using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | tmul a b =>
    rw [Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply, AlgHom.comp_apply,
      AlgHom.comp_apply, AlgHom.comp_apply, map_of, map_of, ← map_mul,
      Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      one_mul]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- The map `F ⊗̂ id`, for the restriction to `A` of the map of completions induced by an
algebra map `f₀`, is the map of completions induced by `f₀ ⊗ id`. -/
theorem tensorMap_map_comp_of (f₀ : A →ₐ[k] A') :
    tensorMap I ((map I f₀).comp (of I A)) (of I B) =
      map I (Algebra.TensorProduct.map f₀ (AlgHom.id k B)) := by
  have h : (map I f₀).comp (of I A) = (of I A').comp f₀ := AlgHom.ext fun a => map_of I f₀ a
  rw [h, ← AlgHom.comp_id (of I B), tensorMap_of_comp]

/-- The completed tensor product `f ⊗̂ g` respects the filtration. -/
theorem tensorMap_apply_eq_zero (f : A →ₐ[k] completion I A') (g : B →ₐ[k] completion I B')
    (x : completion I (A ⊗[k] B)) (n : ℕ) (h : x.1 n = 0) : (tensorMap I f g x).1 n = 0 :=
  extend_apply_eq_zero I _ x n h

/-- Two algebra maps from the completion of `A ⊗ B` to a completion that respect the
filtration are equal when they agree on the images of the tensors `a ⊗ 1` and `1 ⊗ b`. -/
theorem algHom_ext_of_tmul {T : Type*} [Ring T] [Algebra k T]
    {F G : completion I (A ⊗[k] B) →ₐ[k] completion I T}
    (hF : ∀ (x : completion I (A ⊗[k] B)) (n : ℕ), x.1 n = 0 → (F x).1 n = 0)
    (hG : ∀ (x : completion I (A ⊗[k] B)) (n : ℕ), x.1 n = 0 → (G x).1 n = 0)
    (hl : ∀ a : A, F (of I (A ⊗[k] B) (a ⊗ₜ[k] 1)) = G (of I (A ⊗[k] B) (a ⊗ₜ[k] 1)))
    (hr : ∀ b : B, F (of I (A ⊗[k] B) (1 ⊗ₜ[k] b)) = G (of I (A ⊗[k] B) (1 ⊗ₜ[k] b))) :
    F = G := by
  have e : F.toLinearMap = G.toLinearMap :=
    linearMap_ext_of_filtered I hF hG fun s => by
      induction s using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul a b =>
        have hab : a ⊗ₜ[k] b = (a ⊗ₜ[k] (1 : B)) * ((1 : A) ⊗ₜ[k] b) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        simp only [AlgHom.toLinearMap_apply, hab, map_mul, hl a, hr b]
      | add x y hx hy => simp only [map_add, hx, hy]
  exact AlgHom.ext fun x => LinearMap.congr_fun e x

end TensorMap

section Legs

variable {H : Type*} [Ring H] [Algebra k H]

/-- For a comultiplication with values in `H ⊗ H`, the map `Δ ⊗̂ id` is the map of completions
induced by `Δ ⊗ id`. -/
theorem comulLeft_of_comp (Δ₀ : H →ₐ[k] H ⊗[k] H) :
    comulLeft I ((of I (H ⊗[k] H)).comp Δ₀) =
      map I (Algebra.TensorProduct.map Δ₀ (AlgHom.id k H)) := by
  rw [comulLeft, ← AlgHom.comp_id (of I H), tensorMap_of_comp]

/-- For a comultiplication with values in `H ⊗ H`, the map `id ⊗̂ Δ` is the map of completions
induced by `id ⊗ Δ`, read in the left bracketing. -/
theorem comulRight_of_comp (A : Type*) [Ring A] [Algebra k A] (Δ₀ : H →ₐ[k] H ⊗[k] H) :
    comulRight I A ((of I (H ⊗[k] H)).comp Δ₀) = map I (Hopf.comulLast A Δ₀) := by
  rw [comulRight, ← AlgHom.comp_id (of I A), tensorMap_of_comp, ← map_comp]
  rfl

/-- The map `Δ ⊗̂ id` sends the image of `a ⊗ 1` to `Δ a ⊗̂ 1`. -/
theorem comulLeft_of_tmul_one (Δ : H →ₐ[k] completion I (H ⊗[k] H)) (a : H) :
    comulLeft I Δ (of I (H ⊗[k] H) (a ⊗ₜ[k] 1)) = tensorOne I H (Δ a) := by
  refine (tensorMap_of_tmul I Δ (of I H) a 1).trans ?_
  rw [map_one, map_one, mul_one]
  rfl

/-- The map `Δ ⊗̂ id` sends the image of `1 ⊗ b` to the image of `(1 ⊗ 1) ⊗ b`. -/
theorem comulLeft_of_one_tmul (Δ : H →ₐ[k] completion I (H ⊗[k] H)) (b : H) :
    comulLeft I Δ (of I (H ⊗[k] H) (1 ⊗ₜ[k] b)) =
      of I ((H ⊗[k] H) ⊗[k] H) ((1 : H ⊗[k] H) ⊗ₜ[k] b) := by
  refine (tensorMap_of_tmul I Δ (of I H) 1 b).trans ?_
  rw [map_one, map_one, one_mul, map_of]
  rfl

/-- The map `id ⊗̂ Δ` sends the image of `a ⊗ 1` to the image of `(a ⊗ 1) ⊗ 1`. -/
theorem comulRight_of_tmul_one (Δ : H →ₐ[k] completion I (H ⊗[k] H)) (a : H) :
    comulRight I H Δ (of I (H ⊗[k] H) (a ⊗ₜ[k] 1)) =
      of I ((H ⊗[k] H) ⊗[k] H) ((a ⊗ₜ[k] (1 : H)) ⊗ₜ[k] (1 : H)) := by
  refine (congrArg (map I (Algebra.TensorProduct.assoc k k k H H H).symm.toAlgHom)
    (tensorMap_of_tmul I (of I H) Δ a 1)).trans ?_
  rw [map_one, map_one, mul_one, map_of, map_of]
  rfl

/-- The map `id ⊗̂ Δ` sends the image of `1 ⊗ b` to `1 ⊗̂ Δ b`. -/
theorem comulRight_of_one_tmul (Δ : H →ₐ[k] completion I (H ⊗[k] H)) (b : H) :
    comulRight I H Δ (of I (H ⊗[k] H) (1 ⊗ₜ[k] b)) = oneTensor I H (Δ b) := by
  refine (congrArg (map I (Algebra.TensorProduct.assoc k k k H H H).symm.toAlgHom)
    (tensorMap_of_tmul I (of I H) Δ 1 b)).trans ?_
  rw [map_one, map_one, one_mul, oneTensor, ← Hopf.inclLast_self, Hopf.inclLast, map_comp]
  rfl

/-- The map `Δ ⊗̂ id` respects the filtration. -/
theorem comulLeft_apply_eq_zero (Δ : H →ₐ[k] completion I (H ⊗[k] H))
    (x : completion I (H ⊗[k] H)) (n : ℕ) (h : x.1 n = 0) : (comulLeft I Δ x).1 n = 0 :=
  tensorMap_apply_eq_zero I Δ (of I H) x n h

/-- The map `id ⊗̂ Δ` respects the filtration. -/
theorem comulRight_apply_eq_zero (Δ : H →ₐ[k] completion I (H ⊗[k] H))
    (x : completion I (H ⊗[k] H)) (n : ℕ) (h : x.1 n = 0) : (comulRight I H Δ x).1 n = 0 :=
  map_apply_eq_zero I (Algebra.TensorProduct.assoc k k k H H H).symm.toAlgHom
    (tensorMap I (of I H) Δ x) n (tensorMap_apply_eq_zero I (of I H) Δ x n h)

/-- `Δ ⊗̂ id` for the conjugate of `Δ` by `J` is the conjugate of `Δ ⊗̂ id` by `J ⊗̂ 1`. -/
theorem comulLeft_conjHom (Δ : H →ₐ[k] completion I (H ⊗[k] H))
    (J : (completion I (H ⊗[k] H))ˣ) :
    comulLeft I (Hopf.conjHom Δ J) =
      Hopf.conjHom (comulLeft I Δ) (Units.map (tensorOne I H).toMonoidHom J) := by
  refine algHom_ext_of_tmul I (comulLeft_apply_eq_zero I (Hopf.conjHom Δ J))
    (fun x n h => conj_apply_eq_zero I (Units.map (tensorOne I H).toMonoidHom J)
      (comulLeft I Δ x) n (comulLeft_apply_eq_zero I Δ x n h))
    (fun a => ?_) fun b => ?_
  · simp only [comulLeft_of_tmul_one, Hopf.conjHom_apply, map_mul]
    rfl
  · have hc : Commute (of I ((H ⊗[k] H) ⊗[k] H) ((1 : H ⊗[k] H) ⊗ₜ[k] b))
        (Units.map (tensorOne I H).toMonoidHom J).val :=
      ((commute_map_includeLeft_map_includeRight I J.val (of I H b)).symm :)
    simp only [comulLeft_of_one_tmul, Hopf.conjHom_apply]
    rw [mul_assoc, hc.eq, ← mul_assoc, Units.inv_mul, one_mul]

/-- `id ⊗̂ Δ` for the conjugate of `Δ` by `J` is the conjugate of `id ⊗̂ Δ` by `1 ⊗̂ J`. -/
theorem comulRight_conjHom (Δ : H →ₐ[k] completion I (H ⊗[k] H))
    (J : (completion I (H ⊗[k] H))ˣ) :
    comulRight I H (Hopf.conjHom Δ J) =
      Hopf.conjHom (comulRight I H Δ) (Units.map (oneTensor I H).toMonoidHom J) := by
  refine algHom_ext_of_tmul I (comulRight_apply_eq_zero I (Hopf.conjHom Δ J))
    (fun x n h => conj_apply_eq_zero I (Units.map (oneTensor I H).toMonoidHom J)
      (comulRight I H Δ x) n (comulRight_apply_eq_zero I Δ x n h))
    (fun a => ?_) fun b => ?_
  · have hc : Commute (of I ((H ⊗[k] H) ⊗[k] H) ((a ⊗ₜ[k] (1 : H)) ⊗ₜ[k] (1 : H)))
        (Units.map (oneTensor I H).toMonoidHom J).val :=
      commute_of_map I _ _ (fun s => Hopf.tmul_one_one_mul_comm a s) J.val
    simp only [comulRight_of_tmul_one, Hopf.conjHom_apply]
    rw [mul_assoc, hc.eq, ← mul_assoc, Units.inv_mul, one_mul]
  · simp only [comulRight_of_one_tmul, Hopf.conjHom_apply, map_mul]
    rfl

/-- On units, `Δ ⊗̂ id` for the conjugate of `Δ` by `J` is `Δ ⊗̂ id` conjugated by `J ⊗̂ 1`. -/
theorem units_map_comulLeft_conjHom (Δ : H →ₐ[k] completion I (H ⊗[k] H))
    (J K : (completion I (H ⊗[k] H))ˣ) :
    Units.map (comulLeft I (Hopf.conjHom Δ J)).toMonoidHom K =
      (Units.map (tensorOne I H).toMonoidHom J)⁻¹ * Units.map (comulLeft I Δ).toMonoidHom K *
        Units.map (tensorOne I H).toMonoidHom J := by
  rw [comulLeft_conjHom]
  exact Hopf.units_map_conjHom _ _ _

/-- On units, `id ⊗̂ Δ` for the conjugate of `Δ` by `J` is `id ⊗̂ Δ` conjugated by `1 ⊗̂ J`. -/
theorem units_map_comulRight_conjHom (Δ : H →ₐ[k] completion I (H ⊗[k] H))
    (J K : (completion I (H ⊗[k] H))ˣ) :
    Units.map (comulRight I H (Hopf.conjHom Δ J)).toMonoidHom K =
      (Units.map (oneTensor I H).toMonoidHom J)⁻¹ *
        Units.map (comulRight I H Δ).toMonoidHom K * Units.map (oneTensor I H).toMonoidHom J := by
  rw [comulRight_conjHom]
  exact Hopf.units_map_conjHom _ _ _

end Legs

end AdicAlgebra
