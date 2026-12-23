import Canon.Lemmas.FurtherNotions.FermionTwist.Inverse.Union

/-!
# Laws for products of linear forms

The products of linear forms for disjoint unions are commutative, up to a sign, and associative, and
are preserved by maps of bordisms and by gluing.
-/

open TopologicalSpace TensorProduct

noncomputable section

universe u

namespace FurtherNotions.FlatTwist

open Supermanifold LineBordism LocalSystem

variable {T : FlatTwist.{u}} {S : Supermanifold.{u}}

section Comm

variable {Y₀ Y₁ Z₀ Z₁ W₀ W₁ : LineObject S}
  {B : LineBordism Y₀ Y₁} {C : LineBordism Z₀ Z₁} {D : LineBordism W₀ W₁}
  {φ : LineBordism.Map (.id S) B D} {ψ : LineBordism.Map (.id S) C D} {s : S.space}

/-- Products of linear forms are commutative up to a sign. -/
theorem unionForms_comm (w : φ.IsUnion ψ) (w' : ψ.IsUnion φ) {α : (T.forms B).fibre s}
    {β : (T.forms C).fibre s} {p q : ℕ} (hα : (T.forms B).parity s α = (-1 : ℤ) ^ p • α)
    (hβ : (T.forms C).parity s β = (-1 : ℤ) ^ q • β) :
    (T.unionForms w).app s α β = (-1 : ℤ) ^ (p * q) • (T.unionForms w').app s β α := by
  refine ev_ext fun z => ?_
  induction z using union_induction (w := w) with
  | hadd x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | h m n x y hx hy =>
  rw [ev_unionForms hα hy, map_zsmul, T.union_comm w w' s x y m n hx hy, map_zsmul,
    LinearMap.smul_apply, ev_unionForms hβ hx]
  refine (congrArg (_ • ·) (T.union_comm (Map.isUnion_ofObject w.2.1)
    (Map.isUnion_ofObject w'.2.1) s _ _ _ _ ((T.ev B).parity_app hx hα)
      ((T.ev C).parity_app hy hβ))).trans ?_
  simp only [smul_smul, ← pow_add]
  rw [show p * n + (m + p) * (n + q) = p * q + (m * n + q * m) + 2 * (p * n) by ring,
    neg_one_pow_add_two_mul]
  rfl

end Comm

section Assoc

variable {Y₁ Z₁ Y₂ Z₂ Y₃ Z₃ Y₁₂ Z₁₂ Y₂₃ Z₂₃ Y Z : LineObject S} {B₁ : LineBordism Y₁ Z₁}
  {B₂ : LineBordism Y₂ Z₂} {B₃ : LineBordism Y₃ Z₃} {B₁₂ : LineBordism Y₁₂ Z₁₂}
  {B₂₃ : LineBordism Y₂₃ Z₂₃} {B : LineBordism Y Z} {a₁ : LineBordism.Map (.id S) B₁ B₁₂}
  {a₂ : LineBordism.Map (.id S) B₂ B₁₂} {b₁ : LineBordism.Map (.id S) B₁₂ B}
  {b₂ : LineBordism.Map (.id S) B₃ B} {c₁ : LineBordism.Map (.id S) B₂ B₂₃}
  {c₂ : LineBordism.Map (.id S) B₃ B₂₃} {d₁ : LineBordism.Map (.id S) B₁ B}
  {d₂ : LineBordism.Map (.id S) B₂₃ B} {s : S.space}

/-- Products of linear forms are associative. -/
theorem unionForms_assoc (a : a₁.IsUnion a₂) (b : b₁.IsUnion b₂) (c : c₁.IsUnion c₂)
    (d : d₁.IsUnion d₂) (h : b₁.comp a₁ = d₁) (h' : b₁.comp a₂ = d₂.comp c₁) (h'' : b₂ = d₂.comp c₂)
    (α : (T.forms B₁).fibre s) (β : (T.forms B₂).fibre s) (γ : (T.forms B₃).fibre s) :
    (T.unionForms b).app s ((T.unionForms a).app s α β) γ =
      (T.unionForms d).app s α ((T.unionForms c).app s β γ) := by
  induction α using induction_homogeneous ((T.forms B₁).parity_parity s) with
  | hadd x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | h p α hα =>
  induction β using induction_homogeneous ((T.forms B₂).parity_parity s) with
  | hadd x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | h q β hβ =>
  refine ev_ext fun v => ?_
  induction v using union_induction (w := b) with
  | hadd x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | h k l v z hv hz =>
  clear hv
  induction v using union_induction (w := a) with
  | hadd x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | h k m x y _ hy =>
  rw [ev_unionForms ((T.unionForms a).parity_app hα hβ) hz, ev_unionForms hα hy,
    T.union_assoc a b c d h h' h'' s x y z, ev_unionForms hα ((T.union c).parity_app hy hz),
    ev_unionForms hβ hz]
  simp only [map_zsmul, LinearMap.smul_apply, smul_smul, ← pow_add]
  have e := T.union_assoc (Map.isUnion_ofObject a.2.1) (Map.isUnion_ofObject b.2.1)
    (Map.isUnion_ofObject c.2.1) (Map.isUnion_ofObject d.2.1)
    (Map.eq_of_onSource (congrArg Map.onTarget h)) (Map.eq_of_onSource (congrArg Map.onTarget h'))
    (Map.eq_of_onSource (congrArg Map.onTarget h'')) s ((T.ev B₁).app s x α) ((T.ev B₂).app s y β)
      ((T.ev B₃).app s z γ)
  refine (congrArg (_ • ·) e).trans (congrArg (· • _) (congrArg (_ ^ ·) ?_))
  ring

end Assoc

section Map

variable {S' : Supermanifold.{u}} {f : Hom S' S} {Y₀' Y₁' Z₀' Z₁' W₀' W₁' : LineObject S'}
  {Y₀ Y₁ Z₀ Z₁ W₀ W₁ : LineObject S} {B' : LineBordism Y₀' Y₁'} {C' : LineBordism Z₀' Z₁'}
  {D' : LineBordism W₀' W₁'} {B : LineBordism Y₀ Y₁} {C : LineBordism Z₀ Z₁}
  {D : LineBordism W₀ W₁} {a' : LineBordism.Map (.id S') B' D'}
  {b' : LineBordism.Map (.id S') C' D'} {a : LineBordism.Map (.id S) B D}
  {b : LineBordism.Map (.id S) C D} {φ : LineBordism.Map f B' B} {ψ : LineBordism.Map f C' C}
  {χ : LineBordism.Map f D' D}

/-- Maps of bordisms preserve the products of linear forms. -/
theorem map_unionForms (w' : a'.IsUnion b') (w : a.IsUnion b) (hφ : φ.IsFibrewise)
    (hψ : ψ.IsFibrewise) (hχ : χ.IsFibrewise) (h : χ.comp a' = a.comp φ) (h' : χ.comp b' = b.comp ψ)
    (t : S'.space) (α : (T.forms B).fibre (f t)) (β : (T.forms C).fibre (f t)) :
    (T.mapForms hχ).app t ((T.unionForms w).app (f t) α β) =
      (T.unionForms w').app t ((T.mapForms hφ).app t α) ((T.mapForms hψ).app t β) :=
  T.map_unionForm w (T.bijective_map hφ t).2 (T.bijective_map hψ t).2
    (T.map_union w' w hφ hψ hχ h h' t)
    (T.map_union (Map.isUnion_ofObject w'.2.1) (Map.isUnion_ofObject w.2.1)
      (Map.isFibrewise_ofObject hφ.2.1) (Map.isFibrewise_ofObject hψ.2.1)
      (Map.isFibrewise_ofObject hχ.2.1) (Map.eq_of_onSource (congrArg Map.onTarget h))
      (Map.eq_of_onSource (congrArg Map.onTarget h')) t)
    (T.ev_map hφ t) (T.ev_map hψ t) (T.ev_map hχ t) ((T.map hψ).app_parity t)
    ((T.mapForms hφ).app_parity t) α β

end Map

section Glue

variable {T : FlatTwist.{0}} {S : Supermanifold.{0}} {Y₀ Y₁ Y₂ Z₀ Z₁ Z₂ W₀ W₁ W₂ : LineObject S}
  {B₁ : LineBordism Y₀ Y₁} {B₂ : LineBordism Y₁ Y₂} {B : LineBordism Y₀ Y₂}
  {C₁ : LineBordism Z₀ Z₁} {C₂ : LineBordism Z₁ Z₂} {C : LineBordism Z₀ Z₂}
  {D₁ : LineBordism W₀ W₁} {D₂ : LineBordism W₁ W₂} {D : LineBordism W₀ W₂}
  {g₁ : Germ B₁.core B.core} {g₂ : Germ B₂.core B.core} {g₁' : Germ C₁.core C.core}
  {g₂' : Germ C₂.core C.core} {k₁ : Germ D₁.core D.core} {k₂ : Germ D₂.core D.core}
  {a₁ : LineBordism.Map (.id S) B₁ D₁} {b₁ : LineBordism.Map (.id S) C₁ D₁}
  {a₂ : LineBordism.Map (.id S) B₂ D₂} {b₂ : LineBordism.Map (.id S) C₂ D₂}
  {a : LineBordism.Map (.id S) B D} {b : LineBordism.Map (.id S) C D} {s : S.space}

/-- Products of linear forms for gluings and for disjoint unions are exchanged up to a sign. -/
theorem glueForms_union (g : IsGluing g₁ g₂) (g' : IsGluing g₁' g₂') (k : IsGluing k₁ k₂)
    (w₁ : a₁.IsUnion b₁) (w₂ : a₂.IsUnion b₂) (w : a.IsUnion b)
    (h₁ : a.onFamily.comp g₁ = k₁.comp a₁.onFamily) (h₂ : a.onFamily.comp g₂ = k₂.comp a₂.onFamily)
    (h₃ : b.onFamily.comp g₁' = k₁.comp b₁.onFamily)
    (h₄ : b.onFamily.comp g₂' = k₂.comp b₂.onFamily) (α₂ : (T.forms B₂).fibre s)
    {β₂ : (T.forms C₂).fibre s} {α₁ : (T.forms B₁).fibre s} (β₁ : (T.forms C₁).fibre s) {p q : ℕ}
    (hα : (T.forms B₁).parity s α₁ = (-1 : ℤ) ^ p • α₁)
    (hβ : (T.forms C₂).parity s β₂ = (-1 : ℤ) ^ q • β₂) :
    (T.glueForms k).app s ((T.unionForms w₂).app s α₂ β₂) ((T.unionForms w₁).app s α₁ β₁) =
      (-1 : ℤ) ^ (p * q) • (T.unionForms w).app s ((T.glueForms g).app s α₂ α₁)
        ((T.glueForms g').app s β₂ β₁) := by
  induction α₂ using induction_homogeneous ((T.forms B₂).parity_parity s) with
  | hadd x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx', smul_add]
  | h m α₂ hα₂ =>
  induction β₁ using induction_homogeneous ((T.forms C₁).parity_parity s) with
  | hadd x x' hx hx' => simp only [map_add, hx, hx', smul_add]
  | h n β₁ hβ₁ =>
  refine forms_ext (g := k) fun z₂ z₁ => ?_
  induction z₂ using union_induction (w := w₂) with
  | hadd x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | h i j x₂ y₂ hx₂ hy₂ =>
  induction z₁ using union_induction (w := w₁) with
  | hadd x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | h i' j' x₁ y₁ hx₁ hy₁ =>
  have e₁ : T.unionTarget w₁ = T.unionSource w₂ := T.union_eq_union
    (congrArg Map.ofObject (g.onTarget_eq_onSource k h₁ h₂))
    (congrArg Map.ofObject (g'.onTarget_eq_onSource k h₃ h₄)) _ _
  rw [ev_glueForms ((T.unionForms w₂).parity_app hα₂ hβ) ((T.unionForms w₁).parity_app hα hβ₁),
    ev_unionForms hα hy₁, map_zsmul, map_zsmul, LinearMap.smul_apply, e₁,
    T.right_union w₂ x₂ _ ((T.ev B₁).parity_app hx₁ hα) hy₂, map_zsmul, LinearMap.smul_apply,
    ev_unionForms hα₂ ((T.right C₂).parity_app hy₂ ((T.ev C₁).parity_app hy₁ hβ₁)),
    T.glue_union g g' k w₁ w₂ w h₁ h₂ h₃ h₄ s x₂ y₂ x₁ y₁ i' j hx₁ hy₂, map_zsmul, map_zsmul,
    LinearMap.smul_apply, ev_unionForms ((T.glueForms g).parity_app hα₂ hα)
      ((T.glue g').parity_app hy₂ hy₁), ev_glueForms hα₂ hα, ev_glueForms hβ hβ₁]
  have e : T.unionTarget w₂ = T.unionTarget w := T.union_eq_union
    (congrArg Map.ofObject (g.onTarget_eq_onTarget k h₂))
      (congrArg Map.ofObject (g'.onTarget_eq_onTarget k h₄)) _ _
  simp only [e, map_zsmul, LinearMap.smul_apply, smul_smul, ← pow_add]
  rw [show (m + q) * (p + n) + (p * j' + ((i' + p) * j + m * (j + (j' + n)))) =
    p * q + (i' * j + ((m + p) * (j + j') + (q * n + m * p))) + 2 * (m * n) by ring,
    neg_one_pow_add_two_mul]

end Glue

end FurtherNotions.FlatTwist

end
