/-
Functors coherent up to a function of three degrees force it to be a cocycle.
-/
import Canon.GroupCohomology.Cocycle3
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.LiftedTwistEquiv

/-!
# The scalars of a twisted equivalence form a cocycle

If a linear equivalence of faithfully graded categories has natural tensorators that are coherent
for the associativity constraint multiplied by `ω` on homogeneous objects, then the pentagons of
both categories make `ω` a 3-cocycle.

* `TensorCat.BraidedGCrossed.Tensorator.isMulCocycle₃B`: for tensorators.
* `TensorCat.LiftedExtension.TwistEquiv.isMulCocycle₃B`: for twisted equivalences of extensions.
-/

noncomputable section

universe w w' v v' u u' t

namespace TensorCat

open CategoryTheory MonoidalCategory

namespace BraidedGCrossed.Tensorator

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear k D]
  {ω : G → G → G → kˣ} {S : BraidedGCrossed k G C} {S' : BraidedGCrossed k G D}

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The two pentagons compare the products of the scalars on four homogeneous objects. -/
theorem smul_pentagon_eq (t : Tensorator ω S S') {a b c d : G} {x y z w : C}
    (hx : S.grading.component a x) (hy : S.grading.component b y)
    (hz : S.grading.component c z) (hw : S.grading.component d w) :
    ((ω a b c : k) * ω a (b * c) d * ω b c d) •
        ((α_ x y z).hom ▷ w ≫ (α_ x (y ⊗ z) w).hom ≫ x ◁ (α_ y z w).hom) =
      ((ω (a * b) c d : k) * ω a b (c * d)) •
        ((α_ x y z).hom ▷ w ≫ (α_ x (y ⊗ z) w).hom ≫ x ◁ (α_ y z w).hom) := by
  have h₁ := t.tensorIso_assoc hx hy hz
  have h₂ := t.tensorIso_assoc hx (S.grading.tensor_mem hy hz) hw
  have h₃ := t.tensorIso_assoc hy hz hw
  have h₄ := t.tensorIso_assoc (S.grading.tensor_mem hx hy) hz hw
  have h₅ := t.tensorIso_assoc hx hy (S.grading.tensor_mem hz hw)
  simp only [Functor.map_smul, Linear.comp_smul] at h₁ h₂ h₃ h₄ h₅
  apply t.functor.map_injective
  rw [← cancel_epi ((t.tensorIso x y).hom ▷ t.functor.obj z ▷ t.functor.obj w ≫
    (t.tensorIso (x ⊗ y) z).hom ▷ t.functor.obj w ≫ (t.tensorIso ((x ⊗ y) ⊗ z) w).hom)]
  conv_rhs => rw [pentagon x y z w]
  simp only [Functor.map_smul, Functor.map_comp, Linear.comp_smul, Category.assoc]
  have n₁ := t.tensorIso_naturality_left (α_ x y z).hom w
  have n₂ := t.tensorIso_naturality_right x (α_ y z w).hom
  rw [← reassoc_of% n₁, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc]
  have e₁ := congrArg (fun f => f ▷ t.functor.obj w) h₁
  have e₃ := congrArg (fun f => t.functor.obj x ◁ f) h₃
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, Category.assoc] at e₁ e₃ ⊢
  calc _ = ((ω a (b * c) d : k) * ω b c d) •
        (((ω a b c : k) • ((t.tensorIso x y).hom ▷ t.functor.obj z ▷ t.functor.obj w ≫
          (t.tensorIso (x ⊗ y) z).hom ▷ t.functor.obj w ≫
          t.functor.map (α_ x y z).hom ▷ t.functor.obj w)) ≫
          (t.tensorIso (x ⊗ y ⊗ z) w).hom ≫ t.functor.map (α_ x (y ⊗ z) w).hom ≫
          t.functor.map (x ◁ (α_ y z w).hom)) := by
        simp only [Linear.smul_comp, smul_smul, Category.assoc]
        congr 1
        ring
    _ = _ := by
      rw [e₁]
      simp only [Category.assoc]
      have l₂ : (α_ (t.functor.obj x) (t.functor.obj y) (t.functor.obj z)).hom ▷ t.functor.obj w ≫
          (t.functor.obj x ◁ (t.tensorIso y z).hom) ▷ t.functor.obj w ≫
            ((ω a (b * c) d : k) • ((t.tensorIso x (y ⊗ z)).hom ▷ t.functor.obj w ≫
              (t.tensorIso (x ⊗ y ⊗ z) w).hom ≫ t.functor.map (α_ x (y ⊗ z) w).hom)) ≫
              t.functor.map (x ◁ (α_ y z w).hom) =
          (α_ (t.functor.obj x) (t.functor.obj y) (t.functor.obj z)).hom ▷ t.functor.obj w ≫
            (α_ _ _ _).hom ≫ t.functor.obj x ◁ (t.tensorIso y z).hom ▷ t.functor.obj w ≫
              t.functor.obj x ◁ (t.tensorIso (y ⊗ z) w).hom ≫
                t.functor.obj x ◁ t.functor.map (α_ y z w).hom ≫
                  (t.tensorIso x (y ⊗ z ⊗ w)).hom := by
        rw [h₂, n₂]
        simp only [Category.assoc, associator_naturality_middle_assoc]
      have r₄ : (t.tensorIso x y).hom ▷ t.functor.obj z ▷ t.functor.obj w ≫
          ((ω (a * b) c d : k) • ((t.tensorIso (x ⊗ y) z).hom ▷ t.functor.obj w ≫
            (t.tensorIso ((x ⊗ y) ⊗ z) w).hom ≫ t.functor.map (α_ (x ⊗ y) z w).hom)) ≫
            t.functor.map (α_ x y (z ⊗ w)).hom =
          (α_ _ _ _).hom ≫ (t.functor.obj x ⊗ t.functor.obj y) ◁ (t.tensorIso z w).hom ≫
            (t.tensorIso x y).hom ▷ t.functor.obj (z ⊗ w) ≫ (t.tensorIso (x ⊗ y) (z ⊗ w)).hom ≫
              t.functor.map (α_ x y (z ⊗ w)).hom := by
        rw [h₄]
        simp only [Category.assoc, associator_naturality_left_assoc, ← whisker_exchange_assoc]
      have l₃ := congrArg ((ω b c d : k) • ·) l₂
      have r₅ := congrArg ((ω a b (c * d) : k) • ·) r₄
      simp only [Linear.smul_comp, Linear.comp_smul, smul_smul, Category.assoc] at l₃ r₅ ⊢
      rw [mul_comm (ω a (b * c) d : k), l₃, mul_comm (ω (a * b) c d : k), r₅]
      have e₃' := congrArg (· ≫ (t.tensorIso x (y ⊗ z ⊗ w)).hom) e₃
      simp only [Linear.smul_comp, Category.assoc] at e₃'
      simp only [← Linear.comp_smul] at e₃' h₅ ⊢
      rw [e₃', h₅]
      simp only [associator_naturality_right_assoc, pentagon_assoc]

/-- Between faithfully graded categories with simple unit a function with coherent tensorators is a
3-cocycle. -/
theorem isMulCocycle₃B (t : Tensorator ω S S') (h₀ : (𝟙 (𝟙_ C) : 𝟙_ C ⟶ 𝟙_ C) ≠ 0)
    (p : ∀ g, Grading.Anchor k S.grading g) : groupCohomology.IsMulCocycle₃B ω := fun a b c d => by
  have h := t.smul_pentagon_eq (p a).mem (p b).mem (p c).mem (p d).mem
  refine (Units.ext ?_).symm
  simp only [Units.val_mul]
  refine sub_eq_zero.1 (by_contra fun hne => h₀ ?_)
  rw [← sub_eq_zero, ← sub_smul] at h
  have h' := congrArg (fun f => (((ω a b c : k) * ω a (b * c) d * ω b c d) -
    (ω (a * b) c d : k) * ω a b (c * d))⁻¹ • f) h
  simp only [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_zero] at h'
  have hI : 𝟙 ((((p a).V ⊗ (p b).V) ⊗ (p c).V) ⊗ (p d).V) = 0 := by
    rw [← cancel_mono ((α_ (p a).V (p b).V (p c).V).hom ▷ (p d).V ≫
      (α_ (p a).V ((p b).V ⊗ (p c).V) (p d).V).hom ≫ (p a).V ◁ (α_ _ _ _).hom), Category.id_comp,
      Limits.zero_comp, h']
  refine (p a).eq_of_whiskerRight ((p b).eq_of_whiskerRight ((p c).eq_of_whiskerRight
    ((p d).eq_of_whiskerRight ?_)))
  simp only [id_whiskerRight, MonoidalPreadditive.zero_whiskerRight]
  rw [← cancel_mono ((((λ_ (p a).V).hom ▷ (p b).V) ▷ (p c).V) ▷ (p d).V), Category.id_comp,
    Limits.zero_comp, ← Category.comp_id ((((λ_ (p a).V).hom ▷ (p b).V) ▷ (p c).V) ▷ (p d).V), hI,
    Limits.comp_zero]

end BraidedGCrossed.Tensorator

/-- **The function of a twisted equivalence of extensions with a lift is a 3-cocycle.** -/
theorem LiftedExtension.TwistEquiv.isMulCocycle₃B {k : Type w} [Field k] [IsAlgClosed k]
    {C : FinTensorCat.{w, v, u} k} [BraidedCategory C.carrier] {G : Type t} [Group G]
    {L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)}
    {E E' : LiftedExtension L} {ω : G → G → G → kˣ} (T : TwistEquiv ω E E') :
    groupCohomology.IsMulCocycle₃B ω := by
  have := E.extension.total.isFusion
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := E.extension.total.carrier)
  have := IsMultitensor.monoidalLinear (k := k) (C := E.extension.total.carrier)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := E'.extension.total.carrier)
  have := IsMultitensor.monoidalLinear (k := k) (C := E'.extension.total.carrier)
  have : Simple (𝟙_ E.extension.total.carrier) := IsFusion.simple_unit k _
  obtain ⟨p⟩ := E.extension.total.crossed.grading.nonempty_anchor_of_isFaithful (k := k)
    E.extension.isFaithful
  exact T.toTensorator.isMulCocycle₃B (id_nonzero _) p

end TensorCat

end
