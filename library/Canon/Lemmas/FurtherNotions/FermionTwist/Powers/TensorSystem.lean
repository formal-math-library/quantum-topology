import Canon.Lemmas.FurtherNotions.FermionTwist.LocalSystem.Identities
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Tensor products of local systems

## Main definitions

* `FurtherNotions.LocalSystem.tensor L M`: the tensor product of two local systems.
* `FurtherNotions.LocalSystem.tmul L M`: the universal bilinear map.
* `FurtherNotions.LocalSystem.Map.tensor φ ψ`, `FurtherNotions.LocalSystem.Mul.tensor m n`: the tensor
  products of maps and of bilinear maps.
-/

open TopologicalSpace TensorProduct
open scoped Topology

noncomputable section

universe u

namespace FurtherNotions.LocalSystem

open Supermanifold

variable {T S : Supermanifold.{u}} {f : Supermanifold.Hom T S}

/-- The tensor product of two local systems. -/
def tensor (L M : LocalSystem S) : LocalSystem S where
  fibre s := L.fibre s ⊗[ℝ] M.fibre s
  parity s := map (L.parity s) (M.parity s)
  parity_parity s := LinearMap.congr_fun (f := (map (L.parity s) (M.parity s)).comp
    (map (L.parity s) (M.parity s))) (g := .id) (TensorProduct.ext' fun x y =>
      congrArg₂ (· ⊗ₜ[ℝ] ·) (L.parity_parity s x) (M.parity_parity s y))
  move s t := map (L.move s t) (M.move s t)
  move_parity s := ((L.move_parity s).and (M.move_parity s)).mono fun t h =>
    LinearMap.congr_fun (f := (map (L.move s t) (M.move s t)).comp (map (L.parity s) (M.parity s)))
      (g := (map (L.parity t) (M.parity t)).comp (map (L.move s t) (M.move s t)))
      (TensorProduct.ext' fun x y => congrArg₂ (· ⊗ₜ[ℝ] ·) (h.1 x) (h.2 y))
  move_move s := ((L.move_move s).and (M.move_move s)).mono fun t h =>
    ⟨(congr (.ofBijective _ h.1.1) (.ofBijective _ h.2.1)).bijective,
      (h.1.2.and h.2.2).mono fun r h => LinearMap.congr_fun
        (f := (map (L.move t r) (M.move t r)).comp (map (L.move s t) (M.move s t)))
        (g := map (L.move s r) (M.move s r))
        (TensorProduct.ext' fun x y => congrArg₂ (· ⊗ₜ[ℝ] ·) (h.1 x) (h.2 y))⟩

variable {L M L₁ L₂ L₃ L₁₂ L₂₃ M₁ M₂ M₃ M₁₂ M₂₃ : LocalSystem S}

/-- The universal bilinear map of two local systems. -/
def tmul (L M : LocalSystem S) : Mul L M (L.tensor M) where
  app _ := TensorProduct.mk ℝ _ _
  app_parity _ _ _ := rfl
  app_move _ := .of_forall fun _ _ _ => rfl

/-- A property of vectors in a tensor product that is additive holds for all of them if it holds for
the products of homogeneous vectors. -/
theorem tensor_induction {s : S.space} {C : (L.tensor M).fibre s → Prop}
    (hadd : ∀ x y, C x → C y → C (x + y)) (h : ∀ (p q : ℕ) x y, L.parity s x = (-1 : ℤ) ^ p • x →
      M.parity s y = (-1 : ℤ) ^ q • y → C ((tmul L M).app s x y)) (z : (L.tensor M).fibre s) :
    C z :=
  induction_tmul (L.parity_parity s) (M.parity_parity s) hadd h z

/-- The tensor product of maps of local systems. -/
def Map.tensor {L' M' : LocalSystem T} (φ : Map f L L') (ψ : Map f M M') :
    Map f (L.tensor M) (L'.tensor M') where
  app t := map (φ.app t) (ψ.app t)
  app_parity t := LinearMap.congr_fun
    (f := (map (φ.app t) (ψ.app t)).comp (map (L.parity (f t)) (M.parity (f t))))
    (g := (map (L'.parity t) (M'.parity t)).comp (map (φ.app t) (ψ.app t)))
    (TensorProduct.ext' fun x y => congrArg₂ (· ⊗ₜ[ℝ] ·) (φ.app_parity t x) (ψ.app_parity t y))
  app_move t := ((φ.app_move t).and (ψ.app_move t)).mono fun r h => LinearMap.congr_fun
    (f := (map (L'.move t r) (M'.move t r)).comp (map (φ.app t) (ψ.app t)))
    (g := (map (φ.app r) (ψ.app r)).comp (map (L.move (f t) (f r)) (M.move (f t) (f r))))
    (TensorProduct.ext' fun x y => congrArg₂ (· ⊗ₜ[ℝ] ·) (h.1 x) (h.2 y))

theorem Map.tensor_comp {R : Supermanifold.{u}} {g : Supermanifold.Hom R T} {L' M' : LocalSystem T}
    {L'' M'' : LocalSystem R} {φ : Map f L L'} {φ' : Map g L' L''} {φ'' : Map (f.comp g) L L''}
    {ψ : Map f M M'} {ψ' : Map g M' M''} {ψ'' : Map (f.comp g) M M''} {r : R.space}
    (h : ∀ x, φ''.app r x = φ'.app r (φ.app (g r) x))
    (h' : ∀ x, ψ''.app r x = ψ'.app r (ψ.app (g r) x)) (z : (L.tensor M).fibre (f (g r))) :
    (φ''.tensor ψ'').app r z = (φ'.tensor ψ').app r ((φ.tensor ψ).app (g r) z) :=
  LinearMap.congr_fun (f := map _ _) (g := (map _ _).comp (map _ _)) (TensorProduct.ext' fun x y =>
    congrArg₂ (· ⊗ₜ[ℝ] ·) (h x) (h' y)) z

theorem Map.tensor_parity {φ : Map (parityHom S) L L} {ψ : Map (parityHom S) M M} {s : S.space}
    (h : ∀ x, φ.app s x = L.parity s x) (h' : ∀ x, ψ.app s x = M.parity s x)
    (z : (L.tensor M).fibre s) : (φ.tensor ψ).app s z = (L.tensor M).parity s z :=
  LinearMap.congr_fun (f := map _ _) (g := map _ _) (TensorProduct.ext' fun x y =>
    congrArg₂ (· ⊗ₜ[ℝ] ·) (h x) (h' y)) z

theorem Map.bijective_tensor {L' M' : LocalSystem T} {φ : Map f L L'} {ψ : Map f M M'} {t : T.space}
    (h : Function.Bijective (φ.app t)) (h' : Function.Bijective (ψ.app t)) :
    Function.Bijective ((φ.tensor ψ).app t) :=
  (congr (.ofBijective _ h) (.ofBijective _ h')).bijective

/-- The tensor product of two bilinear maps, with the sign for exchanging the vectors in the
middle. -/
def Mul.tensor (m : Mul L₂ L₁ L) (n : Mul M₂ M₁ M) :
    Mul (L₂.tensor M₂) (L₁.tensor M₁) (L.tensor M) where
  app s := signedTensor (L₁.parity s) (M₂.parity s) (m.app s) (n.app s)
  app_parity s := map_signedTensor (m.app_parity s) (n.app_parity s) (fun _ => rfl) fun _ => rfl
  app_move s := ((m.app_move s).and ((n.app_move s).and ((L₁.move_parity s).and
    (M₂.move_parity s)))).mono fun _ h => map_signedTensor h.1 h.2.1 h.2.2.1 h.2.2.2

theorem Mul.tensor_app (m : Mul L₂ L₁ L) (n : Mul M₂ M₁ M) {s : S.space} {p q : ℕ}
    {x₁ : L₁.fibre s} {y₂ : M₂.fibre s} (hx : L₁.parity s x₁ = (-1 : ℤ) ^ p • x₁)
    (hy : M₂.parity s y₂ = (-1 : ℤ) ^ q • y₂) (x₂ : L₂.fibre s) (y₁ : M₁.fibre s) :
    (m.tensor n).app s ((tmul L₂ M₂).app s x₂ y₂) ((tmul L₁ M₁).app s x₁ y₁) =
      (-1 : ℤ) ^ (p * q) • (tmul L M).app s (m.app s x₂ x₁) (n.app s y₂ y₁) :=
  signedTensor_tmul hx hy x₂ y₁

/-- Tensor products of associative products are associative. -/
theorem Mul.tensor_assoc {m₁₂ : Mul L₁ L₂ L₁₂} {m : Mul L₁₂ L₃ L} {m₂₃ : Mul L₂ L₃ L₂₃}
    {m' : Mul L₁ L₂₃ L} {n₁₂ : Mul M₁ M₂ M₁₂} {n : Mul M₁₂ M₃ M} {n₂₃ : Mul M₂ M₃ M₂₃}
    {n' : Mul M₁ M₂₃ M} {s : S.space}
    (h : ∀ x y z, m.app s (m₁₂.app s x y) z = m'.app s x (m₂₃.app s y z))
    (h' : ∀ x y z, n.app s (n₁₂.app s x y) z = n'.app s x (n₂₃.app s y z))
    (x : (L₁.tensor M₁).fibre s) (y : (L₂.tensor M₂).fibre s) (z : (L₃.tensor M₃).fibre s) :
    (m.tensor n).app s ((m₁₂.tensor n₁₂).app s x y) z =
      (m'.tensor n').app s x ((m₂₃.tensor n₂₃).app s y z) := by
  induction x using tensor_induction with
  | hadd x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | h p₁ q₁ x₁ y₁ hx₁ hy₁ =>
    induction y using tensor_induction with
    | hadd x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
    | h p₂ q₂ x₂ y₂ hx₂ hy₂ =>
      induction z using tensor_induction with
      | hadd x x' hx hx' => simp only [map_add, hx, hx']
      | h p₃ q₃ x₃ y₃ hx₃ hy₃ =>
        rw [m₁₂.tensor_app _ hx₂ hy₁, m₂₃.tensor_app _ hx₃ hy₂, map_zsmul, map_zsmul,
          LinearMap.smul_apply, m.tensor_app _ hx₃ (n₁₂.parity_app hy₁ hy₂),
          m'.tensor_app _ (m₂₃.parity_app hx₂ hx₃) hy₁, h, h', smul_smul, smul_smul, ← pow_add,
          ← pow_add]
        congr 2
        ring

/-- The sign for exchanging the factors of two products is that of their tensor product. -/
theorem Mul.tensor_comm {m : Mul L₁ L₂ L} {m' : Mul L₂ L₁ L} {n : Mul M₁ M₂ M} {n' : Mul M₂ M₁ M}
    {s : S.space} (h : ∀ x y (p q : ℕ), L₁.parity s x = (-1 : ℤ) ^ p • x →
      L₂.parity s y = (-1 : ℤ) ^ q • y → m.app s x y = (-1 : ℤ) ^ (p * q) • m'.app s y x)
    (h' : ∀ x y (p q : ℕ), M₁.parity s x = (-1 : ℤ) ^ p • x →
      M₂.parity s y = (-1 : ℤ) ^ q • y → n.app s x y = (-1 : ℤ) ^ (p * q) • n'.app s y x)
    {x : (L₁.tensor M₁).fibre s} {y : (L₂.tensor M₂).fibre s} {p q : ℕ}
    (hx : (L₁.tensor M₁).parity s x = (-1 : ℤ) ^ p • x)
    (hy : (L₂.tensor M₂).parity s y = (-1 : ℤ) ^ q • y) :
    (m.tensor n).app s x y = (-1 : ℤ) ^ (p * q) • (m'.tensor n').app s y x := by
  refine Eq.trans ?_ (signed_apply hx hy ((m'.tensor n').app s).flip)
  clear hx hy
  induction x using tensor_induction with
  | hadd x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | h p₁ q₁ x₁ y₁ hx₁ hy₁ =>
    induction y using tensor_induction with
    | hadd x x' hx hx' => simp only [map_add, hx, hx']
    | h p₂ q₂ x₂ y₂ hx₂ hy₂ =>
      rw [signed_apply ((tmul L₁ M₁).parity_app hx₁ hy₁) ((tmul L₂ M₂).parity_app hx₂ hy₂),
        LinearMap.flip_apply, m.tensor_app _ hx₂ hy₁, m'.tensor_app _ hx₁ hy₂, h _ _ _ _ hx₁ hx₂,
        h' _ _ _ _ hy₁ hy₂, map_zsmul, map_zsmul, LinearMap.smul_apply, smul_smul, smul_smul,
        smul_smul, ← pow_add, ← pow_add, ← pow_add]
      rw [show (p₁ + q₁) * (p₂ + q₂) + p₁ * q₂ = p₂ * q₁ + q₁ * q₂ + p₁ * p₂ + 2 * (p₁ * q₂) by
        ring, neg_one_pow_add_two_mul]

theorem tensor_ext {Z : Type*} [AddCommGroup Z] [Module ℝ Z] {s : S.space}
    {φ ψ : (L.tensor M).fibre s →ₗ[ℝ] Z}
    (h : ∀ x y, φ ((tmul L M).app s x y) = ψ ((tmul L M).app s x y)) (z : (L.tensor M).fibre s) :
    φ z = ψ z :=
  LinearMap.congr_fun (TensorProduct.ext' h) z

section Unit

variable {A B : LocalSystem S} {s : S.space} {e : A.fibre s} {e' : B.fibre s}

theorem Mul.tensor_unit_app {m : Mul A L₁ L} {n : Mul B M₁ M} (he' : B.parity s e' = e')
    (z : (L₁.tensor M₁).fibre s) : (m.tensor n).app s ((tmul A B).app s e e') z =
      map (m.app s e) (n.app s e') z :=
  signedTensor_tmul_left he' e z

theorem Mul.unit_tensor {m : Mul A L L} {n : Mul B M M} (he' : B.parity s e' = e')
    (h : ∀ x, m.app s e x = x) (h' : ∀ x, n.app s e' x = x) (z : (L.tensor M).fibre s) :
    (m.tensor n).app s ((tmul A B).app s e e') z = z :=
  (Mul.tensor_unit_app he' z).trans (tensor_ext (φ := map _ _) (ψ := .id)
    (fun x y => congrArg₂ (· ⊗ₜ[ℝ] ·) (h x) (h' y)) z)

theorem Mul.tensor_unit {m : Mul L A L} {n : Mul M B M} (he : A.parity s e = e)
    (h : ∀ x, m.app s x e = x) (h' : ∀ x, n.app s x e' = x) (z : (L.tensor M).fibre s) :
    (m.tensor n).app s z ((tmul A B).app s e e') = z :=
  (signedTensor_tmul_right he z e').trans (tensor_ext (φ := map _ _) (ψ := .id)
    (fun x y => congrArg₂ (· ⊗ₜ[ℝ] ·) (h x) (h' y)) z)

theorem Map.tensor_unit {φ : Map (.id S) L L₁} {ψ : Map (.id S) M M₁} {m : Mul A L₁ L}
    {n : Mul B M₁ M} (he' : B.parity s e' = e') (h : ∀ x, φ.app s (m.app s e x) = x)
    (h' : ∀ x, ψ.app s (n.app s e' x) = x) (z : (L₁.tensor M₁).fibre s) :
    (φ.tensor ψ).app s ((m.tensor n).app s ((tmul A B).app s e e') z) = z :=
  (congrArg ((φ.tensor ψ).app s) (Mul.tensor_unit_app he' z)).trans
    (tensor_ext (φ := (map (φ.app s) (ψ.app s)).comp (map _ _)) (ψ := .id)
      (fun x y => congrArg₂ (· ⊗ₜ[ℝ] ·) (h x) (h' y)) z)

/-- If two fibres are generated by one vector, then so is their tensor product. -/
theorem existsUnique_smul_tmul (h : ∀ x, ∃! c : ℝ, c • e = x) (h' : ∀ x, ∃! c : ℝ, c • e' = x)
    (z : (A.tensor B).fibre s) : ∃! c : ℝ, c • (tmul A B).app s e e' = z := by
  let E := LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℝ _ e)
    ((Function.bijective_iff_existsUnique _).2 h)
  let E' := LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℝ _ e')
    ((Function.bijective_iff_existsUnique _).2 h')
  have hE c : (TensorProduct.lid ℝ ℝ).symm.trans (congr E E') c = c • (tmul A B).app s e e' := by
    change ((1 : ℝ) • e) ⊗ₜ[ℝ] (c • e') = c • e ⊗ₜ[ℝ] e'
    rw [one_smul, tmul_smul]
  exact (Function.bijective_iff_existsUnique _).1 ((congrArg Function.Bijective (funext hE)).mp
    (LinearEquiv.bijective _)) z

end Unit

section Exchange

variable {F F₁ F₂ G G₁ G₂ H H₁ H₂ F' F₁' F₂' G' G₁' G₂' H' H₁' H₂' : LocalSystem S}
  {u₂ : Mul F₂ G₂ H₂} {u₁ : Mul F₁ G₁ H₁} {k : Mul H₂ H₁ H} {g : Mul F₂ F₁ F} {g' : Mul G₂ G₁ G}
  {u : Mul F G H} {v₂ : Mul F₂' G₂' H₂'} {v₁ : Mul F₁' G₁' H₁'} {l : Mul H₂' H₁' H'}
  {f : Mul F₂' F₁' F'} {f' : Mul G₂' G₁' G'} {v : Mul F' G' H'} {s : S.space}

/-- The sign for exchanging the products of four vectors is that of their tensor products. -/
theorem Mul.tensor_exchange (h : ∀ x₂ y₂ x₁ y₁ (p q : ℕ),
      F₁.parity s x₁ = (-1 : ℤ) ^ p • x₁ → G₂.parity s y₂ = (-1 : ℤ) ^ q • y₂ →
        k.app s (u₂.app s x₂ y₂) (u₁.app s x₁ y₁) =
          (-1 : ℤ) ^ (p * q) • u.app s (g.app s x₂ x₁) (g'.app s y₂ y₁))
    (h' : ∀ x₂ y₂ x₁ y₁ (p q : ℕ), F₁'.parity s x₁ = (-1 : ℤ) ^ p • x₁ →
      G₂'.parity s y₂ = (-1 : ℤ) ^ q • y₂ → l.app s (v₂.app s x₂ y₂) (v₁.app s x₁ y₁) =
        (-1 : ℤ) ^ (p * q) • v.app s (f.app s x₂ x₁) (f'.app s y₂ y₁))
    (x₂ : (F₂.tensor F₂').fibre s) (y₂ : (G₂.tensor G₂').fibre s) (x₁ : (F₁.tensor F₁').fibre s)
    (y₁ : (G₁.tensor G₁').fibre s) (p q : ℕ) (hx : (F₁.tensor F₁').parity s x₁ = (-1 : ℤ) ^ p • x₁)
    (hy : (G₂.tensor G₂').parity s y₂ = (-1 : ℤ) ^ q • y₂) :
    (k.tensor l).app s ((u₂.tensor v₂).app s x₂ y₂) ((u₁.tensor v₁).app s x₁ y₁) =
      (-1 : ℤ) ^ (p * q) • (u.tensor v).app s ((g.tensor f).app s x₂ x₁)
        ((g'.tensor f').app s y₂ y₁) := by
  refine Eq.trans ?_ (signed_apply hx hy (((u.tensor v).app s).compl₁₂ ((g.tensor f).app s x₂)
    (((g'.tensor f').app s).flip y₁)))
  clear hx hy
  induction x₂ using tensor_induction with
  | hadd x x' hx hx' =>
    simp only [signed_eq, map_add, LinearMap.add_apply, hx, hx', LinearMap.compl₁₂_apply]
    abel
  | h a₂ a₂' x₂ x₂' hx₂ hx₂' =>
  induction y₂ using tensor_induction with
  | hadd x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | h b₂ b₂' y₂ y₂' hy₂ hy₂' =>
  induction x₁ using tensor_induction with
  | hadd x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | h a₁ a₁' x₁ x₁' hx₁ hx₁' =>
  induction y₁ using tensor_induction with
  | hadd x x' hx hx' =>
    simp only [signed_eq, map_add, LinearMap.add_apply, hx, hx', LinearMap.compl₁₂_apply]
    abel
  | h b₁ b₁' y₁ y₁' hy₁ hy₁' =>
  rw [signed_apply ((tmul F₁ F₁').parity_app hx₁ hx₁') ((tmul G₂ G₂').parity_app hy₂ hy₂'),
    LinearMap.compl₁₂_apply, LinearMap.flip_apply, u₂.tensor_app _ hy₂ hx₂',
    u₁.tensor_app _ hy₁ hx₁', g.tensor_app _ hx₁ hx₂', g'.tensor_app _ hy₁ hy₂']
  simp only [map_zsmul, LinearMap.smul_apply]
  rw [k.tensor_app _ (u₁.parity_app hx₁ hy₁) (v₂.parity_app hx₂' hy₂'),
    u.tensor_app _ (g'.parity_app hy₂ hy₁) (f.parity_app hx₂' hx₁'), h _ _ _ _ _ _ hx₁ hy₂,
    h' _ _ _ _ _ _ hx₁' hy₂']
  simp only [map_zsmul, LinearMap.smul_apply, smul_smul, ← pow_add]
  rw [show (a₁ + a₁') * (b₂ + b₂') + (b₁ * b₂' + (a₁ * a₂' + (b₂ + b₁) * (a₂' + a₁'))) =
    b₁ * a₁' + (b₂ * a₂' + ((a₁ + b₁) * (a₂' + b₂') + (a₁' * b₂' + a₁ * b₂))) + 2 * (a₁' * b₂) by
      ring, neg_one_pow_add_two_mul]

end Exchange

section Products

variable {m : Mul L₂ L₁ L} {n : Mul M₂ M₁ M} {s : S.space}

theorem Mul.lift_tensor (z : (L₂.fibre s ⊗[ℝ] L₁.fibre s) ⊗[ℝ] (M₂.fibre s ⊗[ℝ] M₁.fibre s)) :
    lift ((m.tensor n).app s) (signedExchange _ _ (L₁.parity s) (M₂.parity s) z) =
      map (lift (m.app s)) (lift (n.app s)) z :=
  lift_signedTensor (L₁.parity_parity s) (M₂.parity_parity s) z

/-- The tensor product of surjective products is surjective. -/
theorem Mul.surjective_tensor (hm : Function.Surjective (lift (m.app s)))
    (hn : Function.Surjective (lift (n.app s))) :
    Function.Surjective (lift ((m.tensor n).app s)) := fun z =>
  let ⟨w, hw⟩ := map_surjective hm hn z
  ⟨_, (Mul.lift_tensor w).trans hw⟩

theorem Mul.isTensorProduct_tensor (hm : IsTensorProduct (m.app s))
    (hn : IsTensorProduct (n.app s)) : IsTensorProduct ((m.tensor n).app s) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_, Mul.surjective_tensor hm.2 hn.2⟩
  obtain ⟨w, rfl⟩ := surjective_signedExchange (L₁.parity_parity s) (M₂.parity_parity s) z
  have hw := (congr hm.equiv hn.equiv).injective (((Mul.lift_tensor w).symm.trans hz).trans
    (map_zero (congr hm.equiv hn.equiv)).symm)
  exact (congrArg _ hw).trans (map_zero _)

/-- Tensor products over algebras give a tensor product over their tensor product. -/
theorem Mul.ker_tensor {A B : LocalSystem S} {r : Mul L₂ A L₂} {l : Mul A L₁ L₁} {r' : Mul M₂ B M₂}
    {l' : Mul B M₁ M₁} {e : A.fibre s} {e' : B.fibre s} (he : A.parity s e = e)
    (he' : B.parity s e' = e') (h₂ : ∀ x, r.app s x e = x) (h₁ : ∀ x, l.app s e x = x)
    (h₂' : ∀ x, r'.app s x e' = x) (h₁' : ∀ x, l'.app s e' x = x)
    (hm : Function.Surjective (lift (m.app s))) (hn : Function.Surjective (lift (n.app s)))
    (hk : LinearMap.ker (lift (m.app s)) ≤ Submodule.span ℝ
      {z | ∃ x a y, z = r.app s x a ⊗ₜ[ℝ] y - x ⊗ₜ[ℝ] l.app s a y})
    (hk' : LinearMap.ker (lift (n.app s)) ≤ Submodule.span ℝ
      {z | ∃ x a y, z = r'.app s x a ⊗ₜ[ℝ] y - x ⊗ₜ[ℝ] l'.app s a y}) :
    LinearMap.ker (lift ((m.tensor n).app s)) ≤ Submodule.span ℝ
      {z | ∃ x a y, z = (r.tensor r').app s x a ⊗ₜ[ℝ] y - x ⊗ₜ[ℝ] (l.tensor l').app s a y} :=
  ker_signedTensor (L₁.parity_parity s) (M₂.parity_parity s) (B.parity_parity s)
    (A.parity_parity s) (fun _ _ _ _ => r'.parity_app) (fun _ _ _ _ => l.parity_app) he he' h₂ h₁
    h₂' h₁' hm hn hk hk'

end Products

end FurtherNotions.LocalSystem

end
