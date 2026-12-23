import Canon.CategoryTheory.Monoidal.Action.Linear
import Canon.Lemmas.TensorCat.VecG.Basic
import Canon.Published.VecG.SingleTensorIso
import Canon.TensorCat.VecG.TwistedGroupAlgebra

/-!
# The regular module over a twisted group algebra

Let `A(L, ψ)` be the twisted group algebra of a finite subgroup `L` of `G` in `Vec_G^ω`. It is a
left module over itself, and so an object of the module category `M(L, ψ)`. Right multiplication by
the basis vector of degree `a` is an isomorphism `A(L, ψ) ⊗ δ_a ≅ A(L, ψ)` of left modules.

* `Published.VecG.RegularModule.rightMulIso`: this isomorphism.
* `Published.VecG.RegularModule.rightMul_comp_rightMul`: multiplying on the right by `a` and then by
  `b` is multiplying by `a * b`, up to the scalar `ψ a b`.
* `Published.VecG.RegularModule.isLinearRightAction`: `Vec_G^ω` acts linearly on `M(L, ψ)`.
-/

namespace Published.VecG.RegularModule

open CategoryTheory MonoidalCategory MonoidalRightAction TensorCat TensorCat.VecG

universe u

variable {k : Type u} [Field k] {G : Type} [Group G] (ω : groupCohomology.mulCocycles₃ G kˣ)
  (L : Subgroup G) [Finite L] (ψ : L → L → kˣ) (hψ : IsTwistedCochain ω L ψ)

/-- The algebra `A(L, ψ)` as a left module over itself. -/
noncomputable def regular : TwistedModuleCat ω L ψ hψ :=
  { X := (twistedGroupAlgebra ω L ψ hψ).X, mod := ModObj.regular _ }

/-- Right multiplication by `a` on the basis vectors of `A(L, ψ) ⊗ δ_a`. -/
def mulRightEquiv (a : L) :
    (subgroupObj ω L ⊗ single k ω (a : G)).ι ≃ (subgroupObj ω L).ι :=
  (Equiv.prodPUnit L).trans (Equiv.mulRight a)

/-- Right multiplication by `a` multiplies the degrees by `a`. -/
theorem degPreserving_mulRightEquiv (a : L) : Obj.DegPreserving
    (subgroupObj ω L ⊗ single k ω (a : G)) (subgroupObj ω L) (mulRightEquiv ω L a) :=
  fun _ => rfl

/-- Right multiplication by the basis vector of degree `a`, as an isomorphism
`A(L, ψ) ⊗ δ_a ≅ A(L, ψ)` of graded vector spaces. -/
noncomputable def rightMul (a : L) :
    subgroupObj ω L ⊗ single k ω (a : G) ≅ subgroupObj ω L :=
  monoIso (mulRightEquiv ω L a) (degPreserving_mulRightEquiv ω L a) fun p : L × PUnit => ψ p.1 a

/-- The entries of a composite with right multiplication. -/
theorem mat_comp_rightMul {X : VecG k ω} (a : L) (g : X ⟶ subgroupObj ω L ⊗ single k ω (a : G))
    (i : X.ι) (z : L) : mat (g ≫ (rightMul ω L ψ a).hom) i z =
      mat g i (z * a⁻¹, PUnit.unit) * ψ (z * a⁻¹) a :=
  mat_comp_mono g (mulRightEquiv ω L a) (degPreserving_mulRightEquiv ω L a) _ i z

/-- The entries of a composite that begins with right multiplication on the second factor. -/
theorem mat_whiskerLeft_rightMul_comp {X : VecG k ω} (a : L)
    (g : subgroupObj ω L ⊗ subgroupObj ω L ⟶ X) (x y : L) (u : PUnit) (i : X.ι) :
    mat (subgroupObj ω L ◁ (rightMul ω L ψ a).hom ≫ g) (x, y, u) i =
      ψ y a * mat g (x, y * a) i := by
  rw [rightMul, monoIso_hom, whiskerLeft_mono]
  exact (mat_mono_comp _ _ _ g _ i).trans rfl

variable {ω L ψ}

/-- Right multiplication is a map of left modules. -/
theorem mul_comp_rightMul (hψ : IsTwistedCochain ω L ψ) (a : L) :
    ((α_ (subgroupObj ω L) (subgroupObj ω L) (single k ω (a : G))).inv ≫
        twistedMul ω L ψ ▷ single k ω (a : G)) ≫ (rightMul ω L ψ a).hom =
      subgroupObj ω L ◁ (rightMul ω L ψ a).hom ≫ twistedMul ω L ψ := by
  refine hom_ext fun p z => ?_
  obtain ⟨x, y, u⟩ := p
  refine (mat_comp_rightMul ω L ψ a _ _ z).trans (Eq.trans ?_
    (mat_whiskerLeft_rightMul_comp ω L ψ a _ x y u z).symm)
  rw [mat_associator_inv_comp, mat_whiskerRight, if_pos (Subsingleton.elim _ _)]
  have h₁ := mat_twistedMul ω L ψ (x, y) (z * a⁻¹)
  have h₂ := mat_twistedMul ω L ψ (x, y * a) z
  by_cases h : x * y * a = z
  · subst h
    rw [if_pos (mul_inv_cancel_right _ _).symm] at h₁
    rw [if_pos (mul_assoc _ _ _).symm] at h₂
    have h := congrArg Units.val (hψ x y a)
    push_cast at h
    change ((ω.1 (x : G) (y : G) (a : G))⁻¹ : kˣ).val *
      mat (twistedMul ω L ψ) (x, y) (x * y * a * a⁻¹ : L) * ψ (x * y * a * a⁻¹) a = _
    rw [h₁, h₂, mul_inv_cancel_right, mul_assoc, h, Units.inv_mul_cancel_left]
  · rw [if_neg (fun h' => h (eq_mul_inv_iff_mul_eq.1 h'))] at h₁
    rw [if_neg (fun h' => h ((mul_assoc _ _ _).trans h'))] at h₂
    change _ * mat (twistedMul ω L ψ) (x, y) (z * a⁻¹ : L) * _ = _
    rw [h₁, h₂, mul_zero, zero_mul, mul_zero]

/-- Multiplying on the right by `a` and then by `b` is multiplying by `a * b`, up to the scalar
`ψ a b`. -/
theorem rightMul_comp_rightMul (hψ : IsTwistedCochain ω L ψ) (a b : L) :
    (α_ (subgroupObj ω L) (single k ω (a : G)) (single k ω (b : G))).inv ≫
        (rightMul ω L ψ a).hom ▷ single k ω (b : G) ≫ (rightMul ω L ψ b).hom =
      (ψ a b : k) •
        (subgroupObj ω L ◁ (singleTensorIso rfl).hom ≫ (rightMul ω L ψ (a * b)).hom) := by
  refine hom_ext fun p z => ?_
  obtain ⟨x, u, v⟩ := p
  rw [mat_associator_inv_comp, mat_smul_apply, rightMul, monoIso_hom, mono_whiskerRight,
    singleTensorIso, monoIso_hom, whiskerLeft_mono]
  refine (congrArg (_ * ·) (mat_mono_comp _ _ _ _ _ _)).trans (Eq.trans ?_
    (congrArg (_ * ·) (mat_mono_comp _ _ _ _ _ _)).symm)
  rw [rightMul, rightMul, monoIso_hom, monoIso_hom, mat_mono_apply, mat_mono_apply]
  have h := congrArg Units.val (hψ x a b)
  push_cast at h
  by_cases hz : x * a * b = z
  · refine (congrArg (_ * ·) (congrArg (_ * ·) (if_pos hz))).trans (Eq.trans ?_
      (congrArg (_ * ·) (congrArg (_ * ·) (if_pos ((mul_assoc x a b).symm.trans hz)))).symm)
    change ((ω.1 (x : G) (a : G) (b : G))⁻¹ : kˣ).val * ((ψ x a : k) * ψ (x * a) b) =
      (ψ a b : k) * (1 * ψ x (a * b))
    rw [h, Units.inv_mul_cancel_left, one_mul]
  · refine (congrArg (_ * ·) (congrArg (_ * ·) (if_neg hz))).trans (Eq.trans ?_
      (congrArg (_ * ·) (congrArg (_ * ·) (if_neg fun h' => hz ((mul_assoc x a b).trans h')))).symm)
    rw [mul_zero, mul_zero, mul_zero, mul_zero]

/-- Right multiplication, as an isomorphism of left modules over `A(L, ψ)`. -/
noncomputable def rightMulIso (hψ : IsTwistedCochain ω L ψ) (a : L) :
    regular ω L ψ hψ ⊙ᵣ single k ω (a : G) ≅ regular ω L ψ hψ :=
  have h := mul_comp_rightMul hψ a
  { hom := Mod.Hom.mk' (rightMul ω L ψ a).hom h
    inv := Mod.Hom.mk' (rightMul ω L ψ a).inv (by
      have h' := congrArg (fun F => subgroupObj ω L ◁ (rightMul ω L ψ a).inv ≫ F ≫
        (rightMul ω L ψ a).inv) h
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id,
        whiskerLeft_inv_hom_assoc] at h'
      exact h'.symm)
    hom_inv_id := Mod.hom_ext _ _ (rightMul ω L ψ a).hom_inv_id
    inv_hom_id := Mod.hom_ext _ _ (rightMul ω L ψ a).inv_hom_id }

/-- The action of `Vec_G^ω` on the module category `M(L, ψ)` is linear. -/
theorem isLinearRightAction (hψ : IsTwistedCochain ω L ψ) :
    IsLinearRightAction k (VecG k ω) (TwistedModuleCat ω L ψ hψ) where
  add_actionHomLeft _ _ _ := Mod.hom_ext _ _ (MonoidalPreadditive.add_whiskerRight ..)
  smul_actionHomLeft _ _ _ _ _ := Mod.hom_ext _ _ (MonoidalLinear.smul_whiskerRight ..)
  actionHomRight_add _ _ _ _ _ := Mod.hom_ext _ _ (MonoidalPreadditive.whiskerLeft_add ..)
  actionHomRight_smul _ _ _ _ _ := Mod.hom_ext _ _ (MonoidalLinear.whiskerLeft_smul ..)

/-- The regular module is not zero. -/
theorem id_regular_ne_zero (hψ : IsTwistedCochain ω L ψ) : 𝟙 (regular ω L ψ hψ) ≠ 0 := by
  intro h
  have h' := congrArg (fun f => mat (Mod.Hom.hom f) (1 : L) (1 : L)) h
  exact one_ne_zero ((mat_id_apply_self (X := subgroupObj ω L) (1 : L)).symm.trans h')

end Published.VecG.RegularModule
