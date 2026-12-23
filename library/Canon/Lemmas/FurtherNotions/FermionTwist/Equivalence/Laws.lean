import Canon.Lemmas.FurtherNotions.FermionTwist.Equivalence.Action

/-!
# Laws for the action of a twist and its inverse

The action on the algebras is compatible with units, gluing, maps of bordisms and disjoint unions.
-/

open TopologicalSpace TensorProduct

noncomputable section

universe u

namespace FurtherNotions.FlatTwist

open Supermanifold LineBordism LocalSystem

variable {T : FlatTwist.{u}} {S : Supermanifold.{u}} {Y₀ Y₁ Y₂ : LineObject S} {s : S.space}

theorem act_one (Y : LineObject S) (a : (T.obj Y.refl).fibre s) : (T.act Y.refl).app s
    ((tmul _ _).app s ((T.oneForms Y).1 ⟨s, trivial⟩) ((T.one Y).1 ⟨s, trivial⟩)) a = a := by
  induction a using induction_homogeneous ((T.obj Y.refl).parity_parity s) with
  | hadd a b ha hb => rw [map_add, ha, hb]
  | h p a ha =>
  have h : (T.obj Y.refl).parity s ((T.one Y).1 ⟨s, trivial⟩) =
      (-1 : ℤ) ^ 0 • (T.one Y).1 ⟨s, trivial⟩ := by rw [T.parity_one, pow_zero, one_smul]
  rw [act_tmul parity_oneForms' h ha, ev_one, right_refl, zero_mul, pow_zero, one_smul]
  exact T.one_glue Y.refl s a

theorem act_glue {B₁ : LineBordism Y₀ Y₁} {B₂ : LineBordism Y₁ Y₂} {B : LineBordism Y₀ Y₂}
    {g₁ : Germ B₁.core B.core} {g₂ : Germ B₂.core B.core} (g : IsGluing g₁ g₂)
    (z₂ : ((T.forms B₂).tensor (T.obj B₂)).fibre s) (z₁ : ((T.forms B₁).tensor (T.obj B₁)).fibre s)
    (a : (T.obj Y₀.refl).fibre s) :
    (T.act B).app s (((T.glueForms g).tensor (T.glue g)).app s z₂ z₁) a =
      (T.act B₂).app s z₂ ((T.act B₁).app s z₁ a) := by
  induction z₂ using tensor_induction with
  | hadd x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | h p₂ q₂ φ₂ x₂ hφ₂ hx₂ =>
  induction z₁ using tensor_induction with
  | hadd x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | h p₁ q₁ φ₁ x₁ hφ₁ hx₁ =>
  induction a using induction_homogeneous ((T.obj Y₀.refl).parity_parity s) with
  | hadd a b ha hb => rw [map_add, ha, hb, map_add, map_add]
  | h r a ha =>
  rw [Mul.tensor_app _ _ hφ₁ hx₂, map_zsmul, LinearMap.smul_apply,
    act_tmul ((T.glueForms g).parity_app hφ₂ hφ₁) ((T.glue g).parity_app hx₂ hx₁) ha, right_glue,
    ev_glueForms hφ₂ hφ₁, act_tmul hφ₁ hx₁ ha, map_zsmul,
    act_tmul hφ₂ hx₂ ((T.ev B₁).parity_app ((T.right B₁).parity_app hx₁ ha) hφ₁)]
  simp only [smul_smul, ← pow_add]
  rw [show p₁ * q₂ + ((p₂ + p₁) * (q₂ + q₁ + r) + p₂ * p₁) =
    p₁ * (q₁ + r) + p₂ * (q₂ + (q₁ + r + p₁)) + 2 * (p₁ * q₂) by ring, neg_one_pow_add_two_mul]

section Union

variable {Z₀ Z₁ W₀ W₁ : LineObject S} {B : LineBordism Y₀ Y₁} {C : LineBordism Z₀ Z₁}
  {D : LineBordism W₀ W₁} {φ : LineBordism.Map (.id S) B D} {ψ : LineBordism.Map (.id S) C D}

theorem act_union (w : φ.IsUnion ψ) (z : ((T.forms B).tensor (T.obj B)).fibre s)
    {z' : ((T.forms C).tensor (T.obj C)).fibre s} {a : (T.obj Y₀.refl).fibre s}
    (b : (T.obj Z₀.refl).fibre s) {p q : ℕ} (ha : (T.obj Y₀.refl).parity s a = (-1 : ℤ) ^ p • a)
    (hz : ((T.forms C).tensor (T.obj C)).parity s z' = (-1 : ℤ) ^ q • z') :
    (T.act D).app s (((T.unionForms w).tensor (T.union w)).app s z z')
        ((T.unionSource w).app s a b) = (-1 : ℤ) ^ (p * q) •
      (T.unionTarget w).app s ((T.act B).app s z a) ((T.act C).app s z' b) := by
  refine Eq.trans ?_ (signed_apply ha hz (((T.unionTarget w).app s).compl₁₂ ((T.act B).app s z)
    (((T.act C).app s).flip b)))
  clear hz
  induction z using tensor_induction with
  | hadd x y hx hy =>
    simp only [signed_eq, map_add, LinearMap.add_apply, hx, hy, LinearMap.compl₁₂_apply]
    abel
  | h p₁ q₁ φ x hφ hx =>
  induction z' using tensor_induction with
  | hadd x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | h p₂ q₂ ψ y hψ hy =>
  induction b using induction_homogeneous ((T.obj Z₀.refl).parity_parity s) with
  | hadd x y hx hy =>
    simp only [signed_eq, map_add, LinearMap.add_apply, hx, hy, LinearMap.compl₁₂_apply]
    abel
  | h r b hb =>
  rw [signed_apply ha ((tmul _ _).parity_app hψ hy), LinearMap.compl₁₂_apply, LinearMap.flip_apply,
    Mul.tensor_app _ _ hψ hx, map_zsmul, LinearMap.smul_apply,
    act_tmul ((T.unionForms w).parity_app hφ hψ) ((T.union w).parity_app hx hy)
      ((T.unionSource w).parity_app ha hb), T.right_union w x b ha hy, map_zsmul,
    LinearMap.smul_apply, ev_unionForms hφ ((T.right C).parity_app hy hb), act_tmul hφ hx ha,
    act_tmul hψ hy hb]
  simp only [map_zsmul, LinearMap.smul_apply, smul_smul, ← pow_add]
  rw [show p₂ * q₁ + ((p₁ + p₂) * (q₁ + q₂ + (p + r)) + (p * q₂ + p₁ * (q₂ + r))) =
    p * (p₂ + q₂) + (p₂ * (q₂ + r) + p₁ * (q₁ + p)) + 2 * (p₂ * q₁ + p₁ * q₂ + p₁ * r) by ring,
    neg_one_pow_add_two_mul]

end Union

theorem act_map {S' : Supermanifold.{u}} {f : Hom S' S} {Y₀' Y₁' : LineObject S'}
    {B' : LineBordism Y₀' Y₁'} {B : LineBordism Y₀ Y₁} {φ : LineBordism.Map f B' B}
    (h : φ.IsFibrewise) (t : S'.space) (z : ((T.forms B).tensor (T.obj B)).fibre (f t))
    (a : (T.obj Y₀.refl).fibre (f t)) : (T.onTarget h).app t ((T.act B).app (f t) z a) =
      (T.act B').app t (((T.mapForms h).tensor (T.map h)).app t z) ((T.onSource h).app t a) :=
  T.map_actMap (T.map_right h t) (T.ev_map h t) ((T.map h).app_parity t)
    ((T.mapForms h).app_parity t) z a

end FurtherNotions.FlatTwist

end
