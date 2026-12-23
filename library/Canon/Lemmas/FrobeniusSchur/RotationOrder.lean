import Canon.Lemmas.FrobeniusSchur.GenRotation
import Canon.Lemmas.FrobeniusSchur.Rotation
import Canon.Lemmas.ModularData.Cauchy.PrimeOrderTrace
import Canon.Lemmas.TensorCat.VerlindeGenus

/-!
# The order of the rotation operator, and the indicators of prime index modulo `1 - ζ_p`

In a linear pivotal category the rotation operator on `Hom(𝟙, V^{⊗n})` has `n`-th power the
identity (`FrobeniusSchur.rotation_pow_eq_one`).  In a modular category over an algebraically
closed field, with the pivotal structure of its twist, this makes the `p`-th indicator of a
simple object, for a prime `p`, congruent to the dimension of `Hom(𝟙, V^{⊗p})` modulo `1 - ζ_p`
in the ring of algebraic integers; this dimension is the multiplicity of the unit class in the
`p`-th power of the class of the object for the fusion rules
(`FrobeniusSchur.isIntegral_indicator_sub_classPowLeft_div`).
-/

open CategoryTheory MonoidalCategory BraidRep Module

universe w v u

namespace FrobeniusSchur

section General

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The `n`-th power of the rotation operator on `Hom(𝟙, V^{⊗n})` is the identity: each of the
`n` tensor factors has been moved once around the morphism. -/
theorem rotation_pow_eq_one (V : C) (n : ℕ) : rotation k V n ^ n = 1 := by
  cases n with
  | zero => rfl
  | succ n =>
    refine LinearMap.ext fun f => ?_
    have hrot : (⇑(rotation k V (n + 1)) : (𝟙_ C ⟶ tensorPow V (n + 1)) → _) =
        genIndicator.rotate (𝟙_ (Center C)) V (n + 1) :=
      funext fun g => (genIndicator.rotate_unit_succ V n g).symm
    have hunit : @Pivotal.leftPartialTrace C _ _ (𝟙_ C) _
        (RightRigidCategory.rightDual (𝟙_ C)).exact (PivotalCategoryB.leftDualPairing (𝟙_ C))
        (𝟙_ C) (𝟙_ C) ((ρ_ (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).inv) = 𝟙 (𝟙_ C) := by
      have hd := PivotalCategoryB.dim_eq (𝟙_ C)
      rw [PivotalCategoryB.dim_unit] at hd
      dsimp only [Pivotal.leftPartialTrace]
      rw [unitors_inv_equal, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.id_comp,
        Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, ← hd, id_whiskerRight,
        Category.id_comp, unitors_equal, Iso.inv_hom_id]
    rw [Module.End.pow_apply, hrot]
    exact ((genIndicator.iterate_rotate_eq_leftPartialTrace_comp (𝟙_ (Center C)) V (n + 1)
      f).trans (congrArg (· ≫ f) hunit)).trans (Category.id_comp f)

end General

section Modular

open TensorCat

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RightRigidCategory C] [IsFusion k C] [Fintype (SimpleClass C)]
  [DecidableEq (SimpleClass C)]

variable (k) in
omit [BraidedCategory C] in
/-- In a fusion category, the dimension of the space of morphisms from the unit object to the
`g`-th tensor power of a representative of a class `a` of simple objects is the multiplicity of
the unit class in the `g`-th power of `a` for the fusion rules. -/
theorem finrank_unit_hom_tensorPow_out (a : SimpleClass C) (g : ℕ) :
    finrank k (𝟙_ C ⟶ tensorPow a.out g) =
      ModularData.classPowLeft (fun x y z : SimpleClass C => fusionCoeff k x.out y.out z.out)
        (SimpleClass.unit k C) (Pi.single a 1) g (SimpleClass.unit k C) := by
  let _ : ∀ a : SimpleClass C, HasLeftDual a.out := fun a =>
    { leftDual := (IsMultitensor.exists_leftDual k a.out).choose
      exact := (IsMultitensor.exists_leftDual k a.out).choose_spec.some }
  have hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X := fun X _ f =>
    (exists_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end k X) f).imp fun _ h => h.symm
  obtain ⟨e1⟩ := SimpleClass.nonempty_unit_out_iso (C := C) k
  have key := congrFun (Semisimple.finrank_hom_pow_eq_classPowLeft (k := k)
    (V := fun a : SimpleClass C => a.out) (finrank_hom_eq_sum_simpleClass k hsplit)
    (SimpleClass.finrank_hom_out k hsplit) (one := SimpleClass.unit k C) e1.symm
    (H := a.out) (P := tensorPow a.out) (Iso.refl _) (fun g => Iso.refl _) g)
    (SimpleClass.unit k C)
  have hsingle : (fun j : SimpleClass C => finrank k (j.out ⟶ a.out)) = Pi.single a 1 := by
    funext j
    rw [SimpleClass.finrank_hom_out k hsplit, Pi.single_apply]
  rw [hsingle] at key
  exact ((Linear.homCongr k e1.symm (Iso.refl _)).finrank_eq).trans key

/-- **The indicators of prime index modulo `1 - ζ_p`.** In a modular category over an
algebraically closed field, with the pivotal structure of its twist, the `p`-th Frobenius–Schur
indicator of a representative of a class `a` of simple objects, for a prime `p`, is congruent
modulo `1 - ω`, for a primitive `p`-th root of unity `ω`, to the multiplicity of the unit class
in the `p`-th power of `a`. -/
theorem isIntegral_indicator_sub_classPowLeft_div {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ)
    {p : ℕ} (hp : p.Prime) {ω : k} (hω : IsPrimitiveRoot ω p) (a : SimpleClass C) :
    IsIntegral ℤ ((@indicator k _ C _ _ _ _ _ _ _ (twistPivotal θ h.1.2.1) p a.out -
      (ModularData.classPowLeft (fun x y z : SimpleClass C => fusionCoeff k x.out y.out z.out)
        (SimpleClass.unit k C) (Pi.single a 1) p (SimpleClass.unit k C) : k)) / (1 - ω)) := by
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  let _ : PivotalCategoryB C := twistPivotal θ h.1.2.1
  rw [← finrank_unit_hom_tensorPow_out k a p]
  exact ModularData.isIntegral_trace_sub_finrank_div hp hω (rotation k a.out p)
    (rotation_pow_eq_one k a.out p)

end Modular

end FrobeniusSchur
