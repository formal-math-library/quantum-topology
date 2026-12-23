/-
Extensions out of strips induced from a smaller ring.
-/
import Canon.Lemmas.FloerLinks.Webster.Moves.BimoduleFunctor
import Canon.Lemmas.FloerLinks.Webster.Moves.StrandEnds
import Canon.Lemmas.FloerLinks.Webster.MinusculeRings

/-!
# Extensions out of induced strips

Let `j` map `R'` to `R`, let the strips from `j q'` into the corner of `v` be projective over the
corner of `q'` and induce those from `j p'`, and let `g` be an idempotent below `v` that commutes
with what lies between `j q'` and itself. Then they induce the strips into the corner of `g` as
well. A module over that corner killed by `j q' g` has no maps and no extensions out of what is
induced, so none out of whatever factors through it.

## Main results

* `FloerLinks.Webster.Strip.subsingleton_ext_tensor`: no extensions out of what is induced.
* `FloerLinks.Webster.Strip.exists_factor_induced`: multiplication by what lies below `j p'`
  factors through what is induced.
* `FloerLinks.Webster.subsingleton_ext_obj_equivalence`,
  `FloerLinks.Webster.exists_factor_of_semilinear`: along isomorphisms of the rings.
-/

noncomputable section

universe u

open MulOpposite BalancedTensorProduct CategoryTheory Limits Abelian

namespace FloerLinks.Webster

attribute [local instance] tensorLeftModule tensorRightModule

variable {R R' : Type u} [Ring R] [Ring R'] {j : R' →ₙ+* R} {p' q' : R'}
  {hp' : IsIdempotentElem p'} {hq' : IsIdempotentElem q'} {v g : R}
  {hv : IsIdempotentElem v} {hg : IsIdempotentElem g}

namespace Strip

/-- The strip into `g` is a summand over the left corner of the one into `v`. -/
theorem projective_left_of_le (hgv : g * v = g)
    [Module.Projective hq'.Corner (Strip j hq' (NonUnitalRingHom.id R) hv)] :
    Module.Projective hq'.Corner (Strip j hq' (NonUnitalRingHom.id R) hg) :=
  Module.Projective.of_split (M := Strip j hq' (NonUnitalRingHom.id R) hv)
    { toFun := fun y => mk y.val y.left_val
        (by rw [← y.val_right]; show y.val * g * v = y.val * g; rw [mul_assoc, hgv])
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    { toFun := fun y => mk (y.val * g) (by rw [← mul_assoc, y.left_val])
        (by show y.val * g * g = y.val * g; rw [mul_assoc, hg.eq])
      map_add' := fun x y => ext (by simp [add_mul])
      map_smul' := fun a y => ext (by simp [mul_assoc]) }
    (LinearMap.ext fun y => ext y.val_right)

variable (hgy : ∀ y, j q' * y = y → y * g = y → g * y = y)
include hgy

/-- The strip into `g` is projective over its corner. -/
theorem projective_right_of_commute :
    Module.Projective hg.Cornerᵐᵒᵖ (Strip j hq' (NonUnitalRingHom.id R) hg) := by
  let x₀ : Strip j hq' (NonUnitalRingHom.id R) hg := mk (j q' * g)
    (by rw [← mul_assoc, ← map_mul, hq'.eq])
    (by show j q' * g * g = j q' * g; rw [mul_assoc, hg.eq])
  let s : Strip j hq' (NonUnitalRingHom.id R) hg →ₗ[hg.Cornerᵐᵒᵖ] hg.Cornerᵐᵒᵖ :=
    { toFun := fun x => op (toCorner hg x.val (hgy _ x.left_val x.val_right) x.val_right)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Projective.of_split s (LinearMap.toSpanSingleton hg.Cornerᵐᵒᵖ _ x₀)
    (LinearMap.ext fun x => ext (by
      show j q' * g * x.val = x.val
      rw [mul_assoc, hgy _ x.left_val x.val_right, x.left_val]))

/-- **No extensions out of what is induced** into a module killed by `j q' g`. -/
theorem subsingleton_ext_tensor (U : ModuleCat.{u} hq'.Cornerᵐᵒᵖ)
    [Module.Projective hq'.Corner (Strip j hq' (NonUnitalRingHom.id R) hg)]
    (N : ModuleCat.{u} hg.Cornerᵐᵒᵖ)
    (hN : ∀ a : hg.Corner, cornerVal a = j q' * g → ∀ x : N, op a • x = 0) (n : ℕ) :
    Subsingleton (Ext ((tensorFunctor hq'.Corner hg.Corner
      (Strip j hq' (NonUnitalRingHom.id R) hg)).obj U) N n) := by
  have := projective_right_of_commute (hq' := hq') (hg := hg) hgy
  let W := Strip j hq' (NonUnitalRingHom.id R) hg
  let x₀ : W := mk (j q' * g)
    (by rw [← mul_assoc, ← map_mul, hq'.eq])
    (by show j q' * g * g = j q' * g; rw [mul_assoc, hg.eq])
  let a : hg.Corner := toCorner hg (j q' * g) (hgy _ x₀.left_val x₀.val_right) x₀.val_right
  have hx₀ : op a • x₀ = x₀ := ext (by
    show j q' * g * x₀.val = x₀.val
    rw [mul_assoc, hgy _ x₀.left_val x₀.val_right, x₀.left_val])
  have hf : ∀ f : W →ₗ[hg.Cornerᵐᵒᵖ] N, f = 0 := fun f => LinearMap.ext fun x => by
    have h₀ : f x₀ = 0 := by rw [← hx₀, map_smul, hN a rfl]
    rw [show x = op (toCorner hg x.val (hgy _ x.left_val x.val_right) x.val_right) • x₀ from
      ext (by
        show x.val = j q' * g * x.val
        rw [mul_assoc, hgy _ x.left_val x.val_right, x.left_val]), map_smul, h₀, smul_zero,
      LinearMap.zero_apply]
  let H := (homFunctor hq'.Corner hg.Corner W).obj N
  have : Subsingleton (W →ₗ[hg.Cornerᵐᵒᵖ] N) := ⟨fun f f' => (hf f).trans (hf f').symm⟩
  have hH : IsZero H := @ModuleCat.isZero_of_subsingleton _ _ H this
  cases n with
  | zero =>
    have : Subsingleton (U ⟶ H) := ⟨fun f f' => hH.eq_of_tgt f f'⟩
    have := ((tensorHomAdjunction hq'.Corner hg.Corner W).homEquiv U N).subsingleton
    exact Ext.homEquiv₀.subsingleton
  | succ n =>
    have := preservesFiniteLimits_tensorFunctor (A := hq'.Corner) (B := hg.Corner) (W := W)
    have := preservesProjectiveObjects_tensorFunctor (A := hq'.Corner) (B := hg.Corner) (W := W)
    refine (isExtOrthogonal_iff_of_adjunction (tensorHomAdjunction hq'.Corner hg.Corner W)
      (isLeftAdapted_of_preservesFiniteLimits _ U) N).2 (fun m => ?_) n
    refine subsingleton_of_forall_eq 0 fun e => ?_
    rw [← Ext.comp_mk₀_id e, hH.eq_of_src (𝟙 H) 0, Ext.mk₀_zero, Ext.comp_zero]

omit hgy in
/-- **Multiplication by what lies below `j p'` factors through what is induced**, when the strips
into `v` are induced. -/
theorem exists_factor_induced (hgv : g * v = g)
    (h : Function.Bijective (pushHom : BalancedTensorProduct hq'.Corner
      (Strip (NonUnitalRingHom.id R') hp' (NonUnitalRingHom.id R') hq')
      (Strip j hq' (NonUnitalRingHom.id R) hv) →+ Strip j hp' (NonUnitalRingHom.id R) hv))
    {e ε : R} {he : IsIdempotentElem e} (hε : j p' * ε = ε) (hε' : e * ε = ε) :
    ∃ (α : Strip (NonUnitalRingHom.id R) he (NonUnitalRingHom.id R) hg →ₗ[hg.Cornerᵐᵒᵖ]
        BalancedTensorProduct hq'.Corner
          (Strip (NonUnitalRingHom.id R') hp' (NonUnitalRingHom.id R') hq')
          (Strip j hq' (NonUnitalRingHom.id R) hg))
      (β : BalancedTensorProduct hq'.Corner
          (Strip (NonUnitalRingHom.id R') hp' (NonUnitalRingHom.id R') hq')
          (Strip j hq' (NonUnitalRingHom.id R) hg) →ₗ[hg.Cornerᵐᵒᵖ]
        Strip (NonUnitalRingHom.id R) he (NonUnitalRingHom.id R) hg),
      ∀ x, (β (α x)).val = ε * (ε * x.val) := by
  let V := Strip j hq' (NonUnitalRingHom.id R) hv
  let V' := Strip j hq' (NonUnitalRingHom.id R) hg
  let ι : V' →ₗ[hq'.Corner] V :=
    { toFun := fun y => mk y.val y.left_val
        (by rw [← y.val_right]; show y.val * g * v = y.val * g; rw [mul_assoc, hgv])
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let π : V →ₗ[hq'.Corner] V' :=
    { toFun := fun y => mk (y.val * g) (by rw [← mul_assoc, y.left_val])
        (by show y.val * g * g = y.val * g; rw [mul_assoc, hg.eq])
      map_add' := fun x y => ext (add_mul x.val y.val g)
      map_smul' := fun a y => ext (mul_assoc (j (cornerVal a)) y.val g) }
  let U := Strip (NonUnitalRingHom.id R') hp' (NonUnitalRingHom.id R') hq'
  let push' : BalancedTensorProduct hq'.Corner U V' →+ Strip j hp' (NonUnitalRingHom.id R) hg :=
    pushHom
  have hπ : ∀ z : BalancedTensorProduct hq'.Corner U V,
      (push' (map LinearMap.id π z)).val = (pushHom z).val * g := fun z => by
    induction z using tmul_induction with
    | zero => simp
    | tmul x y => exact (mul_assoc _ _ _).symm
    | add z z' hz hz' => simp only [map_add, val_add, hz, hz', add_mul]
  have hι : ∀ z : BalancedTensorProduct hq'.Corner U V',
      (pushHom (map LinearMap.id ι z)).val = (push' z).val := fun z => by
    induction z using tmul_induction with
    | zero => simp
    | tmul x y => rfl
    | add z z' hz hz' => simp only [map_add, val_add, hz, hz']
  have hb : Function.Bijective push' := by
    refine ⟨fun z z' hzz => ?_, fun y => ?_⟩
    · have h1 : map LinearMap.id ι z = map LinearMap.id ι z' :=
        h.1 (ext (by rw [hι, hι, hzz]))
      have hid : ∀ w : BalancedTensorProduct hq'.Corner U V',
          map LinearMap.id π (map LinearMap.id ι w) = w := fun w => by
        induction w using tmul_induction with
        | zero => simp
        | tmul x y =>
          show tmulHom hq'.Corner U V' x (π (ι y)) = _
          exact congrArg _ (ext y.val_right)
        | add w w' hw hw' => simp only [map_add, hw, hw']
      rw [← hid z, h1, hid]
    · obtain ⟨z, hz⟩ := h.2 (mk y.val y.left_val
        (by rw [← y.val_right]; show y.val * g * v = y.val * g; rw [mul_assoc, hgv]))
      exact ⟨map LinearMap.id π z, ext (by rw [hπ, hz]; exact y.val_right)⟩
  let E := AddEquiv.ofBijective push' hb
  have hsmul : ∀ (c : hg.Cornerᵐᵒᵖ) (z : BalancedTensorProduct hq'.Corner U V'),
      (push' (c • z)).val = (push' z).val * cornerVal c.unop := fun c z => by
    induction z using tmul_induction with
    | zero => simp
    | tmul x y => exact (mul_assoc _ _ _).symm
    | add z z' hz hz' => simp only [smul_add, map_add, val_add, hz, hz', add_mul]
  let low (x : Strip (NonUnitalRingHom.id R) he (NonUnitalRingHom.id R) hg) :
      Strip j hp' (NonUnitalRingHom.id R) hg :=
    mk (ε * x.val) (by rw [← mul_assoc, hε]) (by rw [mul_assoc, x.val_right])
  refine ⟨{ toFun := fun x => E.symm (low x)
            map_add' := fun x y => by
              rw [show low (x + y) = low x + low y from ext (by simp [low, mul_add]), map_add]
            map_smul' := fun c x => E.injective (ext (by
              rw [AddEquiv.apply_symm_apply, RingHom.id_apply]
              show _ = (push' (c • E.symm (low x))).val
              rw [hsmul, show push' (E.symm (low x)) = low x from E.apply_symm_apply _]
              exact (mul_assoc _ _ _).symm)) },
    { toFun := fun z => mk (ε * (push' z).val)
        (by show e * _ = _; rw [← mul_assoc, hε']) (by rw [mul_assoc, (push' z).val_right])
      map_add' := fun z z' => ext (by simp [mul_add])
      map_smul' := fun c z => ext (by
        show ε * (push' (c • z)).val = ε * (push' z).val * cornerVal c.unop
        rw [hsmul, mul_assoc]) },
    fun x => congrArg (ε * ·) (congrArg val (E.apply_symm_apply (low x)))⟩

end Strip

/-- Vanishing extensions pass along an equivalence of module categories. -/
theorem subsingleton_ext_obj_equivalence {A B : Type u} [Ring A] [Ring B]
    (E : ModuleCat.{u} A ≌ ModuleCat.{u} B) (X : ModuleCat.{u} A) (Y : ModuleCat.{u} B)
    (h : ∀ n, Subsingleton (Ext X (E.inverse.obj Y) n)) (n : ℕ) :
    Subsingleton (Ext (E.functor.obj X) Y n) := by
  have : E.functor.Additive := Functor.additive_of_preserves_binary_products _
  have : E.functor.PreservesProjectiveObjects :=
    Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms E.toAdjunction
  cases n with
  | zero =>
    have := h 0
    have : Subsingleton (X ⟶ E.inverse.obj Y) := Ext.homEquiv₀.symm.subsingleton
    have := (E.toAdjunction.homEquiv X Y).subsingleton
    exact Ext.homEquiv₀.subsingleton
  | succ n =>
    exact (isExtOrthogonal_iff_of_adjunction E.toAdjunction
      (isLeftAdapted_of_preservesFiniteLimits _ X) Y).2 (fun m => h (m + 1)) n

/-- A factor of a semilinear copy through a module without extensions into what some scalars kill
is a factor through one without extensions into a module killed by their images. -/
theorem exists_factor_of_semilinear {A S : Type u} [Ring A] [Ring S] (e : A ≃+* S)
    {X : ModuleCat.{u} A} {X₀ : Type u} [AddCommGroup X₀] [Module S X₀] (Λ : X →+ X₀)
    (hΛ : ∀ a x, Λ (a • x) = e a • Λ x) (Γ : X₀ →+ X) (hΓ : ∀ a y, Γ (e a • y) = a • Γ y)
    {W₀ : ModuleCat.{u} S} (α : X₀ →ₗ[S] W₀) (β : W₀ →ₗ[S] X₀) {K : S → Prop}
    (hW : ∀ N : ModuleCat.{u} S, (∀ a, K a → ∀ x : N, a • x = 0) → ∀ n,
      Subsingleton (Ext W₀ N n))
    (L : ModuleCat.{u} A) (hL : ∀ a, K a → ∀ x : L, e.symm a • x = 0) :
    ∃ (W : ModuleCat.{u} A) (α' : X ⟶ W) (β' : W ⟶ X), (∀ n, Subsingleton (Ext W L n)) ∧
      ∀ x, (α' ≫ β').hom x = Γ (β (α (Λ x))) := by
  let E := ModuleCat.restrictScalarsEquivalenceOfRingEquiv e
  let α' : X ⟶ E.functor.obj W₀ := ModuleCat.ofHom (X := X) (Y := E.functor.obj W₀)
    { toFun := fun x => α (Λ x)
      map_add' := fun x y => by rw [map_add]; exact map_add α _ _
      map_smul' := fun a x => (congrArg α (hΛ a x)).trans (map_smul α _ _) }
  let β' : E.functor.obj W₀ ⟶ X := ModuleCat.ofHom (X := E.functor.obj W₀) (Y := X)
    { toFun := fun x => Γ (β x)
      map_add' := fun x y => (congrArg Γ (map_add β x y)).trans (map_add Γ _ _)
      map_smul' := fun a x => (congrArg Γ (map_smul β (e a) (show W₀ from x))).trans (hΓ a _) }
  exact ⟨E.functor.obj W₀, α', β',
    subsingleton_ext_obj_equivalence E W₀ L (hW _ fun a ha x => hL a ha x), fun _ => rfl⟩

/-- The summand cut out by an idempotent that factors through `W` has no more extensions than
`W`. -/
theorem subsingleton_ext_of_split {C D : Type*} [Category C] [Category D] [Abelian D]
    [HasExt D] (F : C ⥤ D) {X Y : C} {u : X ⟶ X} {ι : Y ⟶ X} {π : X ⟶ Y} (hιπ : ι ≫ π = 𝟙 Y)
    (hπι : π ≫ ι = u) {W : D} {α : F.obj X ⟶ W} {β : W ⟶ F.obj X} (h : α ≫ β = F.map u) (N : D)
    (n : ℕ) [Subsingleton (Ext W N n)] : Subsingleton (Ext (F.obj Y) N n) := by
  refine subsingleton_of_forall_eq 0 fun e => ?_
  have hid : (F.map ι ≫ α) ≫ β ≫ F.map π = 𝟙 _ := by
    rw [Category.assoc, ← Category.assoc α, h, ← F.map_comp, ← F.map_comp, ← hπι, Category.assoc,
      hιπ, Category.comp_id, hιπ, F.map_id]
  rw [← Ext.mk₀_id_comp e, ← hid, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero,
    Subsingleton.elim ((Ext.mk₀ (β ≫ F.map π)).comp e (zero_add n)) 0, Ext.comp_zero]

end FloerLinks.Webster

end
