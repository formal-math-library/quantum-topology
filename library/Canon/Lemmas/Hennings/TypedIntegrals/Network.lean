/-
The value of lower and upper circles for vectors and forms of any type.
-/
import Canon.Lemmas.Hennings.TypedIntegrals.Phase
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Algebra.Factors
import Mathlib.CategoryTheory.Preadditive.Opposite

/-!
# Systems of circles with vectors and forms of any type

Let `e m : L ⟶ H` and `i m : H ⟶ L` be families of morphisms for a Hopf object `H` and an object
`L`. Lower circles with the vectors `e m` and upper circles with the forms `i m` which list the same
crossings have a value, a morphism between two tensor powers of `L`. If `L` is invertible, then this
is a scalar, and another order of the circles multiplies it by the scalar of a sign.

## Main definitions

* `AdditionalLemmas.Hennings.network e i f h`: the value of a system of circles, with an endomorphism
  `f x` at the crossing `x`.

## Main results

* `AdditionalLemmas.Hennings.powScalar_network_comp_perm`,
  `AdditionalLemmas.Hennings.powScalar_network_comp_perm_upper`: the order of the circles.
* `AdditionalLemmas.Hennings.powScalar_network_op`: the value in the opposite category.
* `AdditionalLemmas.Hennings.network_lower`, `AdditionalLemmas.Hennings.network_upper`,
  `AdditionalLemmas.Hennings.network_replace`: changes of the first circles.
-/

open CategoryTheory MonoidalCategory Kuperberg Opposite
open Kuperberg.TypedIntegrals (lowerHom upperHom)
open FurtherProofs.KuperbergFramed
open scoped MonObj ComonObj HopfObj

universe w v u

namespace AdditionalLemmas.Hennings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {H L Z W : C} {X : Type w}

section Join

variable {x y : List X}

omit [SymmetricCategory C] in
/-- A multiple of the first of two morphisms side by side. -/
@[simp]
theorem join_scale_left (s : 𝟙_ C ⟶ 𝟙_ C) (a : Z ⟶ tensorPow H x.length)
    (b : W ⟶ tensorPow H y.length) : join H (scale s a) b = scale s (join H a b) := by
  rw [join, join, scale_tensorHom, scale_comp]

/-- A multiple of the second of two morphisms side by side. -/
@[simp]
theorem join_scale_right (s : 𝟙_ C ⟶ 𝟙_ C) (a : Z ⟶ tensorPow H x.length)
    (b : W ⟶ tensorPow H y.length) : join H a (scale s b) = scale s (join H a b) := by
  rw [join, join, tensorHom_scale, scale_comp]

end Join

variable [HopfObj H] (e : ℤ → (L ⟶ H)) (i : ℤ → (H ⟶ L)) (f : X → (H ⟶ H))

section Circles

/-- The morphism of the lower circles, the first circle beside the others. -/
theorem lowerHom_cons (c : ℤ × List X) (cs : List (ℤ × List X)) : lowerHom e f (c :: cs) =
    join H (e c.1 ≫ comulPow H c.2.length ≫ tensorMap H f c.2) (lowerHom e f cs) := rfl

/-- The morphism of the lower circles without endomorphisms at the crossings. -/
theorem lowerHom_id_cons (m : ℤ) (l : List X) (cs : List (ℤ × List X)) :
    lowerHom e (fun _ => 𝟙 H) ((m, l) :: cs) =
      join H (e m ≫ comulPow H l.length) (lowerHom e (fun _ => 𝟙 H) cs) := by
  rw [lowerHom_cons, tensorMap_id, Category.comp_id]

/-- The endomorphisms of the crossings follow the coproducts of the lower circles. -/
theorem lowerHom_eq (lower : List (ℤ × List X)) : lowerHom e f lower =
    lowerHom e (fun _ => 𝟙 H) lower ≫ tensorMap H f (lower.flatMap Prod.snd) := by
  induction lower with
  | nil => exact (Category.comp_id _).symm
  | cons c cs ih =>
    have h := join_tensorMap H f (e c.1 ≫ comulPow H c.2.length)
      (lowerHom e (fun _ => 𝟙 H) cs)
    rw [← ih, Category.assoc] at h
    exact h.symm.trans (congrArg (· ≫ tensorMap H f (c.2 ++ cs.flatMap Prod.snd))
      (lowerHom_id_cons e c.1 c.2 cs).symm)

variable {m m' : ℤ} {l l' : List X} {s : 𝟙_ C ⟶ 𝟙_ C}

/-- A morphism which changes the factors of the first lower circle, up to a scalar. -/
theorem lowerHom_onFront {θ : tensorPow H l.length ⟶ tensorPow H l'.length}
    (h : e m ≫ comulPow H l.length ≫ θ = scale s (e m' ≫ comulPow H l'.length))
    (lower : List (ℤ × List X)) :
    lowerHom e (fun _ => 𝟙 H) ((m, l) :: lower) ≫ onFront H θ (lower.flatMap Prod.snd) =
      scale s (lowerHom e (fun _ => 𝟙 H) ((m', l') :: lower)) := by
  rw [lowerHom_id_cons, lowerHom_id_cons]
  refine (join_onFront H _ _ θ).trans ?_
  rw [Category.assoc, h, join_scale_left]
  rfl

/-- A morphism which changes the factors of the first upper circle, up to a scalar. -/
theorem onFront_upperHom {l'' : List X} {θ : tensorPow H l.length ⟶ tensorPow H l'.length}
    {θ' : tensorPow H l.length ⟶ tensorPow H l''.length}
    (h : θ ≫ mulPow H l'.length ≫ i m = scale s (θ' ≫ mulPow H l''.length ≫ i m'))
    (upper : List (ℤ × List X)) :
    onFront H θ (upper.flatMap Prod.snd) ≫ upperHom i ((m, l') :: upper) =
      scale s (onFront H θ' (upper.flatMap Prod.snd) ≫ upperHom i ((m', l'') :: upper)) := by
  have e : ∀ {l' : List X} (θ : tensorPow H l.length ⟶ tensorPow H l'.length) (k : ℤ),
      onFront H θ (upper.flatMap Prod.snd) ≫ upperHom i ((k, l') :: upper) =
        (tensorPowAppend H l (upper.flatMap Prod.snd)).inv ≫
          ((θ ≫ mulPow H l'.length ≫ i k) ⊗ₘ upperHom i upper) := by
    intro l' θ k
    change _ ≫ (tensorPowAppend H l' (upper.flatMap Prod.snd)).inv ≫
      ((mulPow H l'.length ≫ i k) ⊗ₘ upperHom i upper) = _
    rw [onFront]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  rw [e, e, h, scale_tensorHom, comp_scale]
  rfl

end Circles

section Network

variable [DecidableEq X] {lower upper lower' upper' : List (ℤ × List X)}

/-- The value of lower and upper circles which list the same crossings, with an endomorphism of the
Hopf object at every crossing: a vector `e m` for a lower circle with the integer `m`, a form `i m`
for an upper one. -/
def network (h : (lower.flatMap Prod.snd).Perm (upper.flatMap Prod.snd)) :
    tensorPow L lower.length ⟶ tensorPow L upper.length :=
  value H f (lowerHom e (fun _ => 𝟙 H) lower) (upperHom i upper) h

/-- Kuperberg's contraction is the value of the circles. -/
theorem contraction_eq_network (P : TypedIntegrals H L) (a : 𝟙_ C ⟶ H) (α : H ⟶ 𝟙_ C)
    (h : (lower.flatMap Prod.snd).Perm (upper.flatMap Prod.snd)) :
    P.contraction a α f lower upper h =
      network (P.twistedCointegral α) (P.twistedIntegral a) f h := by
  rw [TypedIntegrals.contraction, lowerHom_eq, network, value, reorder]
  simp only [Category.assoc]

variable (hL : ∃ L' : C, Nonempty (L ⊗ L' ≅ 𝟙_ C))

include hL

/-- Two neighbouring lower circles change places. -/
theorem lowerHom_swap (a b : ℤ × List X) (l₂ : List (ℤ × List X)) :
    ∀ (l₁ : List (ℤ × List X)) (h : ((l₁ ++ a :: b :: l₂).flatMap Prod.snd).Perm
        ((l₁ ++ b :: a :: l₂).flatMap Prod.snd))
      (k : (l₁ ++ a :: b :: l₂).length = (l₁ ++ b :: a :: l₂).length),
      ((l₁ ++ a :: b :: l₂).flatMap Prod.snd).Nodup →
      lowerHom e (fun _ => 𝟙 H) (l₁ ++ a :: b :: l₂) ≫ reorder H h =
        scale (signScalar L (-1)) (eqToHom (congrArg (tensorPow L) k) ≫
          lowerHom e (fun _ => 𝟙 H) (l₁ ++ b :: a :: l₂))
  | [], h, _, hn => by
    have h' := join_block H
      (e a.1 ≫ comulPow H a.2.length ≫ tensorMap H (fun _ => 𝟙 H) a.2)
      (e b.1 ≫ comulPow H b.2.length ≫ tensorMap H (fun _ => 𝟙 H) b.2)
      (lowerHom e (fun _ => 𝟙 H) l₂) h hn
    rw [braiding_eq hL, scale_whiskerRight, id_whiskerRight, scale_comp, comp_scale,
      Category.id_comp, Iso.inv_hom_id_assoc] at h'
    refine h'.trans (congrArg (scale _) ?_)
    exact (Category.id_comp _).symm
  | c :: l₁, h, k, hn => by
    have h₁ : ((l₁ ++ a :: b :: l₂).flatMap Prod.snd).Perm
        ((l₁ ++ b :: a :: l₂).flatMap Prod.snd) := (List.perm_append_left_iff c.2).1 h
    have k₁ : (l₁ ++ a :: b :: l₂).length = (l₁ ++ b :: a :: l₂).length := by simp
    have ih := lowerHom_swap a b l₂ l₁ h₁ k₁ hn.of_append_right
    have e₁ : reorder H h = behind H c.2 (reorder H h₁) :=
      (behind_reorder H c.2 h₁ hn).symm
    have e₂ := join_behind H
      (e c.1 ≫ comulPow H c.2.length ≫ tensorMap H (fun _ => 𝟙 H) c.2)
      (lowerHom e (fun _ => 𝟙 H) (l₁ ++ a :: b :: l₂)) (reorder H h₁)
    rw [ih, join_scale_right] at e₂
    rw [e₁]
    refine e₂.trans (congrArg (scale _) ?_)
    have e₃ := comp_join H (𝟙 L)
      (eqToHom (congrArg (tensorPow L) k₁))
      (e c.1 ≫ comulPow H c.2.length ≫ tensorMap H (fun _ => 𝟙 H) c.2)
      (lowerHom e (fun _ => 𝟙 H) (l₁ ++ b :: a :: l₂))
    rw [Category.id_comp, id_tensorHom, whiskerLeft_eqToHom] at e₃
    exact e₃.symm

/-- The value of a system of circles in which two neighbouring lower circles change places. -/
theorem network_swap_lower {a b : ℤ × List X} {l₁ l₂ : List (ℤ × List X)}
    (h : ((l₁ ++ a :: b :: l₂).flatMap Prod.snd).Perm (upper.flatMap Prod.snd))
    (h' : ((l₁ ++ b :: a :: l₂).flatMap Prod.snd).Perm (upper.flatMap Prod.snd))
    (k : (l₁ ++ a :: b :: l₂).length = (l₁ ++ b :: a :: l₂).length)
    (hn : ((l₁ ++ a :: b :: l₂).flatMap Prod.snd).Nodup) :
    network e i f h = scale (signScalar L (-1)) (eqToHom (congrArg (tensorPow L) k) ≫
      network e i f h') := by
  have g : ((l₁ ++ a :: b :: l₂).flatMap Prod.snd).Perm
      ((l₁ ++ b :: a :: l₂).flatMap Prod.snd) := h.trans h'.symm
  have h₁ := lowerHom_swap e hL a b l₂ l₁ g k hn
  rw [network, network, value, value, ← reorder_trans H g h' hn,
    Category.assoc, tensorMap_reorder_assoc H f g hn,
    reassoc_of% h₁]
  simp only [scale_comp, Category.assoc]

variable [Preadditive C]

omit [SymmetricCategory C] hL in
/-- A cast before a morphism of tensor powers does not change the scalar. -/
theorem powScalar_eqToHom_comp {n m k : ℕ} (h : n = m) (φ : tensorPow L m ⟶ tensorPow L k) :
    powScalar (eqToHom (congrArg (tensorPow L) h) ≫ φ) = powScalar φ := by
  subst h
  rw [eqToHom_refl, Category.id_comp]

omit hL in
/-- Two neighbouring members of a family change places. -/
theorem exists_ofFn_swap {α : Type*} : ∀ {n : ℕ} (c : Fin (n + 1) → α) (j : Fin n),
    ∃ l₁ l₂ : List α, List.ofFn c = l₁ ++ c j.castSucc :: c j.succ :: l₂ ∧
      List.ofFn (c ∘ Equiv.swap j.castSucc j.succ) = l₁ ++ c j.succ :: c j.castSucc :: l₂
  | 0, _, j => j.elim0
  | n + 1, c, j => by
    induction j using Fin.cases with
    | zero =>
      refine ⟨[], List.ofFn fun k : Fin n => c k.succ.succ, ?_, ?_⟩
      · rw [List.ofFn_succ, List.ofFn_succ]
        rfl
      · rw [List.ofFn_succ, List.ofFn_succ]
        have h : ∀ k : Fin n, Equiv.swap (0 : Fin (n + 2)) 1 k.succ.succ = k.succ.succ := fun k =>
          Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by
            rw [← Fin.succ_zero_eq_one, Ne, Fin.succ_inj]
            exact Fin.succ_ne_zero _)
        simp [h]
    | succ j =>
      obtain ⟨l₁, l₂, h₁, h₂⟩ := exists_ofFn_swap (c ∘ Fin.succ) j
      refine ⟨c 0 :: l₁, l₂, ?_, ?_⟩
      · rw [List.ofFn_succ]
        exact congrArg (c 0 :: ·) h₁
      · have h : ∀ k : Fin (n + 1), Equiv.swap j.succ.castSucc j.succ.succ k.succ =
            (Equiv.swap j.castSucc j.succ k).succ := fun k => by
          rw [Fin.castSucc_succ, (Fin.succ_injective _).swap_apply]
        have h₀ : Equiv.swap j.succ.castSucc j.succ.succ 0 = 0 :=
          Equiv.swap_apply_of_ne_of_ne (by rw [Fin.castSucc_succ]; exact (Fin.succ_ne_zero _).symm)
            (Fin.succ_ne_zero _).symm
        rw [List.ofFn_succ]
        simp only [Function.comp_apply, h, h₀]
        exact congrArg (c 0 :: ·) h₂

/-- **The order of the lower circles.** If the lower circles are numbered anew, the scalar of the
circles is multiplied by the scalar of the sign of the permutation. -/
theorem powScalar_network_comp_perm {g : ℕ} (ρ : Equiv.Perm (Fin g)) :
    ∀ (c : Fin g → ℤ × List X)
      (h : ((List.ofFn c).flatMap Prod.snd).Perm (upper.flatMap Prod.snd))
      (h' : ((List.ofFn (c ∘ ρ)).flatMap Prod.snd).Perm (upper.flatMap Prod.snd)),
      ((List.ofFn c).flatMap Prod.snd).Nodup →
      powScalar (network e i f h') =
        signScalar L (Equiv.Perm.sign ρ) ≫ powScalar (network e i f h) := by
  cases g with
  | zero =>
    intro c h h' _
    obtain rfl : ρ = 1 := Subsingleton.elim _ _
    rw [Equiv.Perm.sign_one, signScalar_one]
    exact (Category.id_comp _).symm
  | succ n =>
    have hρ : ρ ∈ Submonoid.closure
        (Set.range fun j : Fin n => Equiv.swap j.castSucc j.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]
      exact Submonoid.mem_top ρ
    induction hρ using Submonoid.closure_induction with
    | one =>
      intro c h h' _
      rw [Equiv.Perm.sign_one, signScalar_one]
      exact (Category.id_comp _).symm
    | mem τ hτ =>
      obtain ⟨j, rfl⟩ := hτ
      intro c h h' hn
      obtain ⟨l₁, l₂, h₁, h₂⟩ := exists_ofFn_swap c j
      have key : ∀ {l l' : List (ℤ × List X)}, l = l₁ ++ c j.castSucc :: c j.succ :: l₂ →
          l' = l₁ ++ c j.succ :: c j.castSucc :: l₂ →
          ∀ (h : (l.flatMap Prod.snd).Perm (upper.flatMap Prod.snd))
            (h' : (l'.flatMap Prod.snd).Perm (upper.flatMap Prod.snd)), (l.flatMap Prod.snd).Nodup →
            powScalar (network e i f h') =
              signScalar L (-1) ≫ powScalar (network e i f h) := by
        rintro _ _ rfl rfl h h' hn
        have k : (l₁ ++ c j.succ :: c j.castSucc :: l₂).length =
          (l₁ ++ c j.castSucc :: c j.succ :: l₂).length := by simp
        rw [network_swap_lower e i f hL h' h k ((h'.trans h.symm).nodup_iff.2 hn),
          powScalar_scale hL, powScalar_eqToHom_comp k]
      rw [Equiv.Perm.sign_swap (Fin.castSucc_lt_succ).ne]
      exact key h₁ h₂ h h' hn
    | mul ρ τ _ _ ih ih' =>
      intro c h h' hn
      have k : ((List.ofFn (c ∘ ρ)).flatMap Prod.snd).Perm ((List.ofFn c).flatMap Prod.snd) :=
        (Equiv.Perm.ofFn_comp_perm ρ c).flatMap_right _
      have h₁ := ih' (c ∘ ρ) (k.trans h) h' (k.nodup_iff.2 hn)
      rw [ih c h (k.trans h) hn, signScalar_comp_assoc hL, mul_comm, ← Equiv.Perm.sign_mul] at h₁
      exact h₁

end Network

section Opposite

attribute [local instance] opHopfObj

/-- The morphism of the lower circles in the opposite category is that of the upper circles. -/
@[reassoc]
theorem lowerHom_op (upper : List (ℤ × List X)) :
    lowerHom (H := op H) (L := op L) (fun m => (i m).op) (fun _ => 𝟙 (op H)) upper ≫
        (opPow H (upper.flatMap Prod.snd).length).hom =
      (opPow L upper.length).hom ≫ (upperHom i upper).op := by
  induction upper with
  | nil => rfl
  | cons c cs ih =>
    rw [lowerHom_cons, tensorMap_id, Category.comp_id]
    change (_ ≫ (tensorPowAppend (op H) c.2 (cs.flatMap Prod.snd)).hom) ≫
        (opPow H (c.2 ++ cs.flatMap Prod.snd).length).hom =
      op L ◁ (opPow L cs.length).hom ≫ ((i c.1).op ≫ (mulPow H c.2.length).op ⊗ₘ
        (upperHom i cs).op) ≫ (tensorPowAppend H c.2 (cs.flatMap Prod.snd)).inv.op
    rw [Category.assoc, tensorPowAppend_op,
      tensorHom_comp_tensorHom_assoc, ih, Category.assoc,
      comulPow_op, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
      Category.id_comp]

/-- The morphism of the upper circles in the opposite category is that of the lower circles. -/
theorem upperHom_op (lower : List (ℤ × List X)) :
    upperHom (H := op H) (L := op L) (fun m => (e m).op) lower ≫ (opPow L lower.length).hom =
      (opPow H (lower.flatMap Prod.snd).length).hom ≫ (lowerHom e (fun _ => 𝟙 H) lower).op := by
  induction lower with
  | nil => rfl
  | cons c cs ih =>
    have h : (tensorPowAppend H c.2 (cs.flatMap Prod.snd)).inv.op ≫
        (tensorPowAppend H c.2 (cs.flatMap Prod.snd)).hom.op = 𝟙 _ := by
      rw [← op_comp, Iso.hom_inv_id, op_id]
    rw [← cancel_epi (tensorPowAppend (op H) c.2 (cs.flatMap Prod.snd)).hom, lowerHom_cons,
      tensorMap_id, Category.comp_id]
    change _ ≫ ((tensorPowAppend (op H) c.2 (cs.flatMap Prod.snd)).inv ≫
        ((mulPow (op H) c.2.length ≫ (e c.1).op) ⊗ₘ
          upperHom (H := op H) (L := op L) (fun m => (e m).op) cs)) ≫
        op L ◁ (opPow L cs.length).hom =
      _ ≫ (opPow H (c.2 ++ cs.flatMap Prod.snd).length).hom ≫
      (tensorPowAppend H c.2 (cs.flatMap Prod.snd)).hom.op ≫
        ((comulPow H c.2.length).op ≫ (e c.1).op ⊗ₘ (lowerHom e (fun _ => 𝟙 H) cs).op)
    rw [Category.assoc, Iso.hom_inv_id_assoc, tensorPowAppend_op_assoc,
      reassoc_of% h, tensorHom_comp_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom,
      Category.comp_id, ih, mulPow_op, Category.assoc]

variable [DecidableEq X]

/-- The value of lower and upper circles in the opposite category: the lower and the upper circles
change places. -/
theorem network_op {lower upper : List (ℤ × List X)}
    (h : (lower.flatMap Prod.snd).Perm (upper.flatMap Prod.snd))
    (k : (upper.flatMap Prod.snd).Perm (lower.flatMap Prod.snd))
    (hn : (lower.flatMap Prod.snd).Nodup) :
    network (H := op H) (L := op L) (fun m => (i m).op) (fun m => (e m).op) (fun x => (f x).op) k ≫
        (opPow L lower.length).hom = (opPow L upper.length).hom ≫ (network e i f h).op := by
  rw [network, network, value, value]
  simp only [Category.assoc]
  rw [upperHom_op, reorder_op_assoc H k h (h.nodup_iff.1 hn),
    tensorMap_op_assoc, lowerHom_op_assoc,
    tensorMap_reorder_assoc H f h hn]
  simp only [op_comp, Category.assoc]

variable [Preadditive C] (hL : ∃ L' : C, Nonempty (L ⊗ L' ≅ 𝟙_ C))

include hL

omit [HopfObj H] in
/-- The scalar of a morphism of tensor powers in the opposite category. -/
theorem powScalar_op {n m : ℕ} {φ : tensorPow L n ⟶ tensorPow L m}
    {ψ : tensorPow (op L) m ⟶ tensorPow (op L) n}
    (h : ψ ≫ (opPow L n).hom = (opPow L m).hom ≫ φ.op) : powScalar ψ = (powScalar φ).op := by
  by_cases e : n = m
  · subst e
    refine powScalar_eq (exists_inverse_op hL) rfl ?_
    rw [eq_scale_powScalar hL φ rfl, eqToHom_refl, scale_op, comp_scale, op_id,
      Category.comp_id] at h
    rw [← cancel_mono (opPow L n).hom, h, eqToHom_refl, scale_comp, Category.id_comp]
  · rw [powScalar, powScalar, dif_neg fun h' => e h'.choose_spec.choose.symm,
      dif_neg fun h' => e h'.choose_spec.choose]
    rfl

/-- The scalar of lower and upper circles in the opposite category. -/
theorem powScalar_network_op {lower upper : List (ℤ × List X)}
    (h : (lower.flatMap Prod.snd).Perm (upper.flatMap Prod.snd))
    (k : (upper.flatMap Prod.snd).Perm (lower.flatMap Prod.snd))
    (hn : (lower.flatMap Prod.snd).Nodup) :
    powScalar (network (H := op H) (L := op L) (fun m => (i m).op) (fun m => (e m).op)
      (fun x => (f x).op) k) = (powScalar (network e i f h)).op :=
  powScalar_op hL (network_op e i f h k hn)

/-- **The order of the upper circles.** -/
theorem powScalar_network_comp_perm_upper {g : ℕ} (ρ : Equiv.Perm (Fin g))
    {lower : List (ℤ × List X)} (c : Fin g → ℤ × List X)
    (h : (lower.flatMap Prod.snd).Perm ((List.ofFn c).flatMap Prod.snd))
    (h' : (lower.flatMap Prod.snd).Perm ((List.ofFn (c ∘ ρ)).flatMap Prod.snd))
    (hn : (lower.flatMap Prod.snd).Nodup) : powScalar (network e i f h') =
      signScalar L (Equiv.Perm.sign ρ) ≫ powScalar (network e i f h) := by
  refine Quiver.Hom.op_inj ?_
  have h₁ := powScalar_network_comp_perm (H := op H) (L := op L) (fun m => (i m).op)
    (fun m => (e m).op) (fun x => (f x).op) (exists_inverse_op hL) ρ c h.symm h'.symm
    (h.nodup_iff.1 hn)
  rw [powScalar_network_op e i f hL h h.symm hn, powScalar_network_op e i f hL h' h'.symm hn] at h₁
  rw [h₁, op_comp, signScalar_op_of_inverse hL, unit_comm]
  rfl

end Opposite

section Change

variable [DecidableEq X] {lower upper : List (ℤ × List X)} {m m' k k' : ℤ} {l l' u u' : List X}
  {s : 𝟙_ C ⟶ 𝟙_ C} {f} {g σ τ : X → (H ⟶ H)}

/-- The endomorphisms matter at the crossings only. -/
theorem network_congr (h : (lower.flatMap Prod.snd).Perm (upper.flatMap Prod.snd))
    (hfg : ∀ x ∈ lower.flatMap Prod.snd, f x = g x) : network e i f h = network e i g h := by
  rw [network, network, value, value, tensorMap_congr H hfg]

/-- **The first lower circle with another order of its crossings**, and with an endomorphism at
each of them, up to a scalar. -/
theorem network_lower (hl : l'.Perm l)
    (hσ : e m' ≫ comulPow H l'.length ≫ reorder H hl ≫ tensorMap H σ l =
      scale s (e m ≫ comulPow H l.length))
    (hg : ∀ x ∈ l, g x = σ x ≫ f x) (hgf : ∀ x ∈ lower.flatMap Prod.snd, g x = f x)
    (h : (((m, l) :: lower).flatMap Prod.snd).Perm (upper.flatMap Prod.snd))
    (h' : (((m', l') :: lower).flatMap Prod.snd).Perm (upper.flatMap Prod.snd))
    (hn : (((m', l') :: lower).flatMap Prod.snd).Nodup) :
    network e i g h' = scale s (network e i f h) := by
  have e₁ : tensorMap H g (l ++ lower.flatMap Prod.snd) =
      onFront H (tensorMap H σ l) (lower.flatMap Prod.snd) ≫
        tensorMap H f (l ++ lower.flatMap Prod.snd) := by
    rw [tensorMap_append, tensorMap_append, tensorMap_congr H hgf, tensorMap_congr H hg,
      ← tensorMap_comp, ← onFront_comp, Category.assoc]
  have hn' : (l' ++ lower.flatMap Prod.snd).Nodup := hn
  have k := lowerHom_onFront e (θ := reorder H hl ≫ tensorMap H σ l) hσ lower
  rw [← onFront_comp,
    onFront_reorder H hl _ hn'] at k
  calc network e i g h' = lowerHom e (fun _ => 𝟙 H) ((m', l') :: lower) ≫
        tensorMap H g (l' ++ lower.flatMap Prod.snd) ≫
        reorder H (hl.append_right (lower.flatMap Prod.snd)) ≫ reorder H h ≫ upperHom i upper := by
        rw [reorder_trans_assoc H _ h hn]
        rfl
    _ = (lowerHom e (fun _ => 𝟙 H) ((m', l') :: lower) ≫
        reorder H (hl.append_right (lower.flatMap Prod.snd)) ≫
        onFront H (tensorMap H σ l) (lower.flatMap Prod.snd)) ≫
        tensorMap H f (l ++ lower.flatMap Prod.snd) ≫ reorder H h ≫ upperHom i upper := by
        rw [tensorMap_reorder_assoc H g _ hn', e₁]
        simp only [Category.assoc]
    _ = _ := by
        rw [k, scale_comp]
        rfl

/-- **The first upper circle with other endomorphisms at its crossings** and another integer, up to
a scalar. -/
theorem network_upper {f₀ : X → (H ⟶ H)}
    (hσ : tensorMap H τ u ≫ mulPow H u.length ≫ i k' =
      scale s (tensorMap H σ u ≫ mulPow H u.length ≫ i k))
    (hf : ∀ x ∈ u, f x = f₀ x ≫ σ x) (hg : ∀ x ∈ u, g x = f₀ x ≫ τ x)
    (hgf : ∀ x ∈ upper.flatMap Prod.snd, g x = f x)
    (h : (lower.flatMap Prod.snd).Perm (((k, u) :: upper).flatMap Prod.snd))
    (h' : (lower.flatMap Prod.snd).Perm (((k', u) :: upper).flatMap Prod.snd))
    (hn : (lower.flatMap Prod.snd).Nodup) :
    network e i g h' = scale s (network e i f h) := by
  have e₀ : ∀ {f σ : X → (H ⟶ H)}, (∀ x ∈ u, f x = f₀ x ≫ σ x) →
      tensorMap H f (u ++ upper.flatMap Prod.snd) =
        (onFront H (tensorMap H f₀ u) (upper.flatMap Prod.snd) ≫
          behind H u (tensorMap H f (upper.flatMap Prod.snd))) ≫
          onFront H (tensorMap H σ u) (upper.flatMap Prod.snd) := by
    intro f σ hf
    rw [tensorMap_append, tensorMap_congr H hf, ← tensorMap_comp,
      ← onFront_comp, Category.assoc,
      Category.assoc, onFront_behind]
  have e₁ := e₀ hf
  have e₂ := e₀ hg
  rw [tensorMap_congr H hgf] at e₂
  have hf' := tensorMap_reorder_assoc H f h hn
    (upperHom i ((k, u) :: upper))
  have hg' := tensorMap_reorder_assoc H g h' hn
    (upperHom i ((k', u) :: upper))
  rw [network, network, value, value, hf', hg']
  change _ ≫ _ ≫ tensorMap H g (u ++ upper.flatMap Prod.snd) ≫ _ =
    scale s (_ ≫ _ ≫ tensorMap H f (u ++ upper.flatMap Prod.snd) ≫ _)
  have e₃ := onFront_upperHom i hσ upper
  rw [e₁, e₂, Category.assoc, Category.assoc, Category.assoc, Category.assoc, e₃]
  simp only [comp_scale]

end Change

section Replace

variable [DecidableEq X] {lower upper : List (ℤ × List X)} {m m' : ℤ}
  {x y y' l₁ l₂ u₁ u₂ S : List X}

/-- Crossings which follow each other on the first lower circle are replaced by others. -/
theorem lowerHom_act (φ : tensorPow H x.length ⟶ tensorPow H y.length)
    (hφ : comulPow H x.length ≫ φ = comulPow H y.length)
    (h : (((m, l₁ ++ (x ++ l₂)) :: lower).flatMap Prod.snd).Perm (x ++ S))
    (h' : (y ++ S).Perm (((m, l₁ ++ (y ++ l₂)) :: lower).flatMap Prod.snd))
    (hn : (((m, l₁ ++ (x ++ l₂)) :: lower).flatMap Prod.snd).Nodup)
    (hn' : (((m, l₁ ++ (y ++ l₂)) :: lower).flatMap Prod.snd).Nodup) :
    lowerHom e (fun _ => 𝟙 H) ((m, l₁ ++ (x ++ l₂)) :: lower) ≫ act H φ h h' =
      lowerHom e (fun _ => 𝟙 H) ((m, l₁ ++ (y ++ l₂)) :: lower) := by
  rw [← onFront_behind_onFront φ l₁ l₂ (lower.flatMap Prod.snd) h h' hn hn']
  have k := lowerHom_onFront e (s := 𝟙 _) (m := m) (m' := m) (l' := l₁ ++ (y ++ l₂))
    (θ := behind H l₁ (onFront H φ l₂)) (by
      rw [comulPow_behind H l₁
        (comulPow_onFront H hφ l₂), scale_one]) lower
  rwa [scale_one] at k

/-- Crossings which follow each other on the first upper circle are replaced by others. -/
theorem act_upperHom (ψ : tensorPow H y.length ⟶ tensorPow H x.length)
    (hψ : ψ ≫ mulPow H x.length = mulPow H y.length)
    (h : (((m, u₁ ++ (y ++ u₂)) :: upper).flatMap Prod.snd).Perm (y ++ S))
    (h' : (x ++ S).Perm (((m, u₁ ++ (x ++ u₂)) :: upper).flatMap Prod.snd))
    (hn : (((m, u₁ ++ (y ++ u₂)) :: upper).flatMap Prod.snd).Nodup)
    (hn' : (((m, u₁ ++ (x ++ u₂)) :: upper).flatMap Prod.snd).Nodup) :
    act H ψ h h' ≫ upperHom i ((m, u₁ ++ (x ++ u₂)) :: upper) =
      upperHom i ((m, u₁ ++ (y ++ u₂)) :: upper) := by
  rw [← onFront_behind_onFront ψ u₁ u₂ (upper.flatMap Prod.snd) h h' hn hn']
  have k := onFront_upperHom i (s := 𝟙 _) (m := m) (m' := m) (l' := u₁ ++ (x ++ u₂))
    (θ := behind H u₁ (onFront H ψ u₂)) (θ' := 𝟙 _) (by
      rw [← Category.assoc, behind_mulPow H u₁
        (onFront_mulPow H hψ u₂), scale_one, Category.id_comp])
      upper
  rwa [scale_one, onFront_id, Category.id_comp] at k

/-- **Neighbouring crossings of two circles joined.** The crossings `y` follow each other on the
first lower circle, and in the order `y'` on the first upper circle. If their endomorphisms between
the coproducts and the products give the endomorphisms `g` at the crossings `x`, then `x` can stand
in the place of `y`. -/
theorem network_replace {f g : X → (H ⟶ H)} (φ : tensorPow H x.length ⟶ tensorPow H y.length)
    (ψ : tensorPow H y'.length ⟶ tensorPow H x.length)
    (hφ : comulPow H x.length ≫ φ = comulPow H y.length)
    (hψ : ψ ≫ mulPow H x.length = mulPow H y'.length) (hy : y.Perm y')
    (hx : φ ≫ tensorMap H f y ≫ reorder H hy ≫ ψ = tensorMap H g x)
    (h : (((m, l₁ ++ (x ++ l₂)) :: lower).flatMap Prod.snd).Perm
      (((m', u₁ ++ (x ++ u₂)) :: upper).flatMap Prod.snd))
    (h' : (((m, l₁ ++ (y ++ l₂)) :: lower).flatMap Prod.snd).Perm
      (((m', u₁ ++ (y' ++ u₂)) :: upper).flatMap Prod.snd))
    (hn : (((m, l₁ ++ (x ++ l₂)) :: lower).flatMap Prod.snd).Nodup)
    (hn' : (((m, l₁ ++ (y ++ l₂)) :: lower).flatMap Prod.snd).Nodup)
    (hfg : ∀ a ∈ l₁ ++ (l₂ ++ lower.flatMap Prod.snd), f a = g a) :
    network e i f h' = network e i g h := by
  rw [network, network,
    ← lowerHom_act e φ hφ (perm_block l₁ x l₂ _) (perm_block l₁ y l₂ _).symm hn hn',
    ← act_upperHom i ψ hψ (perm_block u₁ y' u₂ _) (perm_block u₁ x u₂ _).symm
      (h'.nodup_iff.1 hn') (h.nodup_iff.1 hn)]
  exact value_act_act H φ ψ _ _ _ _ h h' hy hn hn' hfg hx

end Replace

end AdditionalLemmas.Hennings
