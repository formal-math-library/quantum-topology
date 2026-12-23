import Canon.Lemmas.FurtherNotions.FermionTwist.Inverse.Glue
import Canon.Lemmas.FurtherNotions.FermionTwist.Powers.TensorSystem

/-!
# Products of linear forms for disjoint unions

## Main definitions

* `FurtherNotions.FlatTwist.unionForms T w`: the product of linear forms for a disjoint union.
-/

open TopologicalSpace TensorProduct

noncomputable section

universe u

namespace FurtherNotions.FlatTwist

open Supermanifold LineBordism LocalSystem

section

variable {T : FlatTwist.{u}} {S' S : Supermanifold.{u}} {Y₀ Y₁ Z₀ Z₁ W₀ W₁ : LineObject S}
  {B : LineBordism Y₀ Y₁} {C : LineBordism Z₀ Z₁} {D : LineBordism W₀ W₁}
  {φ : LineBordism.Map (.id S) B D} {ψ : LineBordism.Map (.id S) C D} {w : φ.IsUnion ψ}
  {s : S.space}

theorem ext_union {Z : Type*} [AddCommGroup Z] [Module ℝ Z] {f g : (T.obj D).fibre s →ₗ[ℝ] Z}
    (h : ∀ x y, f ((T.union w).app s x y) = g ((T.union w).app s x y)) : f = g :=
  (LinearMap.cancel_right (T.isTensorProduct_union w s).2).1 (TensorProduct.ext' h)

theorem forms_ext_union {α β : (T.forms D).fibre s} (h : ∀ x y,
    (T.ev D).app s ((T.union w).app s x y) α = (T.ev D).app s ((T.union w).app s x y) β) : α = β :=
  Subtype.ext (ext_union h)

/-- A property of vectors in the fibre of a disjoint union that is additive holds for all of them if
it holds for the products of homogeneous vectors. -/
theorem union_induction {P : (T.obj D).fibre s → Prop} (hadd : ∀ x y, P x → P y → P (x + y))
    (h : ∀ (p q : ℕ) x y, (T.obj B).parity s x = (-1 : ℤ) ^ p • x →
      (T.obj C).parity s y = (-1 : ℤ) ^ q • y → P ((T.union w).app s x y)) (z : (T.obj D).fibre s) :
    P z := by
  obtain ⟨z, rfl⟩ := (T.isTensorProduct_union w s).2 z
  exact tensor_induction (L := T.obj B) (M := T.obj C)
    (C := fun z => P (lift ((T.union w).app s) z))
    (fun x y hx hy => (map_add (lift ((T.union w).app s)) x y) ▸ hadd _ _ hx hy) h z

variable (T w s)

/-- The products of linear forms for a disjoint union, as linear maps. -/
def unionMap : ((T.forms B).tensor (T.forms C)).fibre s →ₗ[ℝ]
    (T.obj D).fibre s →ₗ[ℝ] (T.obj W₁.refl).fibre s :=
  (((((T.ev B).tensor (T.ev C)).app s).flip.compr₂ (lift ((T.unionTarget w).app s)))).compl₂
    (T.isTensorProduct_union w s).equiv.symm.toLinearMap

variable {T w s}

theorem unionMap_apply (α : ((T.forms B).tensor (T.forms C)).fibre s) (x : (T.obj B).fibre s)
    (y : (T.obj C).fibre s) : T.unionMap w s α ((T.union w).app s x y) =
      lift ((T.unionTarget w).app s) (((T.ev B).tensor (T.ev C)).app s (x ⊗ₜ y) α) :=
  congrArg (fun z => lift ((T.unionTarget w).app s) (((T.ev B).tensor (T.ev C)).app s z α))
    ((LinearEquiv.symm_apply_eq _).2 rfl)

theorem unionMap_tmul {α : (T.forms B).fibre s} {y : (T.obj C).fibre s} {p q : ℕ}
    (hα : (T.forms B).parity s α = (-1 : ℤ) ^ p • α) (hy : (T.obj C).parity s y = (-1 : ℤ) ^ q • y)
    (β : (T.forms C).fibre s) (x : (T.obj B).fibre s) :
    T.unionMap w s ((tmul _ _).app s α β) ((T.union w).app s x y) = (-1 : ℤ) ^ (p * q) •
      (T.unionTarget w).app s ((T.ev B).app s x α) ((T.ev C).app s y β) :=
  (unionMap_apply _ x y).trans ((congrArg (lift ((T.unionTarget w).app s))
    ((T.ev B).tensor_app (T.ev C) hα hy x β)).trans (map_zsmul _ _ _))

theorem unionMap_left (α : ((T.forms B).tensor (T.forms C)).fibre s)
    (a : (T.obj W₁.refl).fibre s) (z : (T.obj D).fibre s) :
    T.unionMap w s α ((T.left D).app s a z) = (T.left W₁.refl).app s a (T.unionMap w s α z) := by
  induction α using tensor_induction with
  | hadd α β hα hβ => simp only [map_add, LinearMap.add_apply, hα, hβ]
  | h p q α β hα hβ =>
  induction z using union_induction (w := w) with
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | h m n x y hx hy =>
  induction a using union_induction (w := Map.isUnion_ofObject w.2.1) with
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | h k l a b ha hb =>
  have h₁ := T.left_union w a y hx hb
  have h₂ := T.left_union (Map.isUnion_ofObject w.2.1) a ((T.ev C).app s y β)
    ((T.ev B).parity_app hx hα) hb
  refine (congrArg (T.unionMap w s ((tmul _ _).app s α β)) h₁).trans ((map_zsmul _ _ _).trans ?_)
  refine Eq.trans ?_ (congrArg ((T.left W₁.refl).app s _) (unionMap_tmul hα hy β x).symm)
  refine Eq.trans ?_ (map_zsmul _ _ _).symm
  refine Eq.trans ?_ (congrArg (((-1 : ℤ) ^ (p * n)) • ·) h₂.symm)
  rw [unionMap_tmul hα ((T.left C).parity_app hb hy), smul_smul, smul_smul, ← pow_add, ← pow_add,
    ev_left, ev_left]
  congr 2
  ring

variable (T w)

variable (s) in
/-- The product of two linear forms for a disjoint union. -/
def unionForm : (T.forms B).fibre s →ₗ[ℝ] (T.forms C).fibre s →ₗ[ℝ] (T.forms D).fibre s :=
  ((tmul (T.forms B) (T.forms C)).app s).compr₂
    ((T.unionMap w s).codRestrict (linearForms _ _) unionMap_left)

/-- Isomorphisms of all structures preserve products of linear forms. -/
theorem map_unionForm {Y₀' Y₁' Z₀' Z₁' W₀' W₁' : LineObject S'} {B' : LineBordism Y₀' Y₁'}
    {C' : LineBordism Z₀' Z₁'} {D' : LineBordism W₀' W₁'} {φ' : LineBordism.Map (.id S') B' D'}
    {ψ' : LineBordism.Map (.id S') C' D'} {w' : φ'.IsUnion ψ'} {t : S'.space}
    {b : (T.obj B).fibre s →ₗ[ℝ] (T.obj B').fibre t}
    {c : (T.obj C).fibre s →ₗ[ℝ] (T.obj C').fibre t}
    {d : (T.obj D).fibre s →ₗ[ℝ] (T.obj D').fibre t}
    {b₁ : (T.obj Y₁.refl).fibre s →ₗ[ℝ] (T.obj Y₁'.refl).fibre t}
    {c₁ : (T.obj Z₁.refl).fibre s →ₗ[ℝ] (T.obj Z₁'.refl).fibre t}
    {d₁ : (T.obj W₁.refl).fibre s →ₗ[ℝ] (T.obj W₁'.refl).fibre t}
    {nb : (T.forms B).fibre s →ₗ[ℝ] (T.forms B').fibre t}
    {nc : (T.forms C).fibre s →ₗ[ℝ] (T.forms C').fibre t}
    {nd : (T.forms D).fibre s →ₗ[ℝ] (T.forms D').fibre t} (hb : Function.Surjective b)
    (hc : Function.Surjective c)
    (h : ∀ x y, d ((T.union w).app s x y) = (T.union w').app t (b x) (c y))
    (h₁ : ∀ x y, d₁ ((T.unionTarget w).app s x y) = (T.unionTarget w').app t (b₁ x) (c₁ y))
    (hnb : ∀ x α, (T.ev B').app t (b x) (nb α) = b₁ ((T.ev B).app s x α))
    (hnc : ∀ x α, (T.ev C').app t (c x) (nc α) = c₁ ((T.ev C).app s x α))
    (hnd : ∀ x α, (T.ev D').app t (d x) (nd α) = d₁ ((T.ev D).app s x α))
    (pc : ∀ y, c ((T.obj C).parity s y) = (T.obj C').parity t (c y))
    (pb : ∀ α, nb ((T.forms B).parity s α) = (T.forms B').parity t (nb α))
    (α : (T.forms B).fibre s) (β : (T.forms C).fibre s) :
    nd (T.unionForm w s α β) = T.unionForm w' t (nb α) (nc β) := by
  refine forms_ext_union (w := w') (hb.forall.2 fun x => hc.forall.2 fun y => ?_)
  refine (congrArg (fun z => (T.ev D').app t z _) (h x y).symm).trans ((hnd _ _).trans ?_)
  refine (congrArg d₁ (unionMap_apply _ x y)).trans (Eq.trans ?_ (unionMap_apply _ _ _).symm)
  have e z : d₁ (lift ((T.unionTarget w).app s) z) =
      lift ((T.unionTarget w').app t) (TensorProduct.map b₁ c₁ z) :=
    LinearMap.congr_fun (f := d₁.comp (lift _)) (g := (lift _).comp (TensorProduct.map b₁ c₁))
      (TensorProduct.ext' h₁) z
  refine (e _).trans (congrArg (lift ((T.unionTarget w').app t)) ?_)
  exact map_signedTensor (fun x α => (hnb x α).symm) (fun x α => (hnc x α).symm) pb pc _ _

/-- The product of linear forms for a disjoint union. -/
def unionForms : Mul (T.forms B) (T.forms C) (T.forms D) where
  app := T.unionForm w
  app_parity s :=
    have h {L : LocalSystem S} : Function.Surjective (L.parity s) := (L.parityEquiv s).surjective
    T.map_unionForm w h h ((T.union w).app_parity s) ((T.unionTarget w).app_parity s)
      (fun x α => ((T.ev B).app_parity s x α).symm) (fun x α => ((T.ev C).app_parity s x α).symm)
      (fun x α => ((T.ev D).app_parity s x α).symm) (fun _ => rfl) fun _ => rfl
  app_move s := by
    filter_upwards [(T.union w).app_move s, (T.unionTarget w).app_move s, (T.ev B).app_move s,
      (T.ev C).app_move s, (T.ev D).app_move s, (T.obj B).move_move s, (T.obj C).move_move s,
      (T.forms B).move_parity s, (T.obj C).move_parity s] with t h h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    exact T.map_unionForm w h₅.1.2 h₆.1.2 h h₁ (fun x φ => (h₂ x φ).symm)
      (fun x φ => (h₃ x φ).symm) (fun x φ => (h₄ x φ).symm) h₈ h₇

variable {T w}

theorem ev_unionForms {α : (T.forms B).fibre s} {y : (T.obj C).fibre s} {p q : ℕ}
    (hα : (T.forms B).parity s α = (-1 : ℤ) ^ p • α) (hy : (T.obj C).parity s y = (-1 : ℤ) ^ q • y)
    (β : (T.forms C).fibre s) (x : (T.obj B).fibre s) :
    (T.ev D).app s ((T.union w).app s x y) ((T.unionForms w).app s α β) = (-1 : ℤ) ^ (p * q) •
      (T.unionTarget w).app s ((T.ev B).app s x α) ((T.ev C).app s y β) :=
  unionMap_tmul hα hy β x

end

end FurtherNotions.FlatTwist

end
