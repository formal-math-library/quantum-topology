/-
A finite group acting on a module 2-category through all simple invertible endofunctors.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Obstruction.Inverses
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Obstruction.InvertibleGroup
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Obstruction.Uniform

/-!
# A finite group acting through the simple endofunctors

When the simple objects of the fusion 2-category of linear module endofunctors are invertible, a
finite group acts on the module 2-category by module 2-functors, coherently, so that every simple
endofunctor is equivalent to one of the action.

* `HigherFusion.Reduction.ModuleMergeData.pullback`,
  `HigherFusion.Reduction.ModuleMergeData.rescale`: the two operations on actions.
* `HigherFusion.Reduction.ModuleMergeData.ofFamily`: a weak action from a family of objects of
  `End_C(M)` multiplying up to equivalence.
* `HigherFusion.Reduction.exists_moduleMergeData`: the statement.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Reduction

open ModuleTwoFunctor

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  [∀ a b : C, Preadditive (a ⟶ b)] {k : Type w} [Field k] [∀ a b : C, Linear k (a ⟶ b)]
  {M : Type u₂} [Bicategory.{w₂, v₂} M] [∀ a b : M, Preadditive (a ⟶ b)]
  [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}

namespace ModuleMergeData

variable {G K : Type} [Mul G] [Mul K] (D : ModuleMergeData k G A)

/-- The pullback along a homomorphism. -/
def pullback (π : K →ₙ* G) : ModuleMergeData k K A where
  φ g := D.φ (π g)
  linear g := D.linear (π g)
  m {g h _} p := D.m ((map_mul π g h).symm.trans (congrArg π p))
  α := fun _ _ _ _ ↦ D.α _ _ _ _

omit [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] in
/-- Pulling back commutes with forgetting the module structure. -/
theorem toMergeData_pullback (π : K →ₙ* G) :
    (D.pullback π).toMergeData = D.toMergeData.pullback π :=
  rfl

variable [LocallyLinear k M] [A.IsLinear k]

/-- The associativity cells multiplied by units. -/
def rescale (D : ModuleMergeData k K A) (c : K → K → K → kˣ) : ModuleMergeData k K A where
  φ := D.φ
  linear := D.linear
  m := D.m
  α {g h l u v n} p q r s :=
    { hom := smulModification k (c g h l : k) (D.α p q r s).hom
      inv := smulModification k ((c g h l)⁻¹ : kˣ).val (D.α p q r s).inv
      hom_inv_id := modification_ext fun X ↦ by
        change ((c g h l : k) • _) ≫ (((c g h l)⁻¹ : kˣ).val • _) = _
        rw [Linear.smul_comp, Linear.comp_smul, smul_smul, Units.mul_inv, one_smul]
        exact congrArg (fun Γ ↦ Γ.1.as.app X) (D.α p q r s).hom_inv_id
      inv_hom_id := modification_ext fun X ↦ by
        change (((c g h l)⁻¹ : kˣ).val • _) ≫ ((c g h l : k) • _) = _
        rw [Linear.smul_comp, Linear.comp_smul, smul_smul, Units.inv_mul, one_smul]
        exact congrArg (fun Γ ↦ Γ.1.as.app X) (D.α p q r s).inv_hom_id }

/-- Rescaling commutes with forgetting the module structure. -/
theorem toMergeData_rescale (D : ModuleMergeData k K A) (c : K → K → K → kˣ) :
    (D.rescale c).toMergeData = D.toMergeData.rescale c := by
  unfold MergeData.rescale rescale toMergeData
  congr 1
  funext g h l u v n p q r s X
  exact Iso.ext (Linear.smul_comp _ _ _ _ _ _)

omit [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] [LocallyLinear k M]
  [A.IsLinear k] in
/-- An invertible 2-morphism of `End_C(M)` as an invertible module modification. -/
def homIso {F G : LinearModuleEnd k A} {f g : F ⟶ G} (η : f ≅ g) : f.hom ≅ g.hom where
  hom := η.hom.hom
  inv := η.inv.hom
  hom_inv_id := congrArg (fun Γ ↦ Γ.hom) η.hom_inv_id
  inv_hom_id := congrArg (fun Γ ↦ Γ.hom) η.inv_hom_id

/-- The weak action of a family of objects of `End_C(M)` that multiplies associatively up to
invertible 2-morphisms. -/
def ofFamily (φ : K → LinearModuleEnd k A)
    (m : ∀ {g h u : K}, g * h = u →
      ((LinearModuleEnd.monoidal k A).tensorObj (φ g) (φ h) ⟶ φ u))
    (hα : ∀ {g h l u v n : K} (p : g * h = u) (q : h * l = v) (r : u * l = n) (s : g * v = n),
      Nonempty ((LinearModuleEnd.monoidal k A).tensorHom (m p) (𝟙 (φ l)) ≫ m r ≅
        (LinearModuleEnd.monoidal k A).assocApp (φ g) (φ h) (φ l) ≫
          (LinearModuleEnd.monoidal k A).tensorHom (𝟙 (φ g)) (m q) ≫ m s)) :
    ModuleMergeData k K A where
  φ g := (φ g).1
  linear g := (φ g).2
  m p := (m p).hom
  α {g h l u _ _} p q r s :=
    whiskerRightIso ((ρ_ _).symm ≪≫
        whiskerLeftIso _ (preWhiskerIdIso (φ u).1 (φ l).1).symm) _ ≪≫
      homIso (hα p q r s).some ≪≫
      whiskerLeftIso _ (whiskerRightIso
        (whiskerRightIso (postWhiskerIdIso (φ g).1 ((φ h).1.comp (φ l).1)) _ ≪≫ λ_ _) _)

end ModuleMergeData

variable [LocallyLinear k M] [A.IsLinear k] [IsAlgClosed k]

/-- **A finite group acts through all simple endofunctors, if these are invertible.** -/
theorem exists_moduleMergeData (hM : IsFiniteSemisimpleTwoCategory M k) {J : M} [Simple (𝟙 J)]
    (hgen : ∀ m : M, ¬ IsZero (𝟙 m) → ∃ (c : C) (f : A.actObj c J ⟶ m), ¬ IsZero f)
    (hD : IsFusionTwoCategory k (LinearModuleEnd.monoidal k A))
    (hinv : ∀ F : LinearModuleEnd k A, Simple (𝟙 F) → ∃ G,
      Equivalent (LinearModuleEnd k A) ((LinearModuleEnd.monoidal k A).tensorObj G F)
          (LinearModuleEnd.monoidal k A).tensorUnit.unit ∧
        Equivalent (LinearModuleEnd k A) ((LinearModuleEnd.monoidal k A).tensorObj F G)
          (LinearModuleEnd.monoidal k A).tensorUnit.unit) :
    ∃ (K : Type) (_ : Group K) (_ : Finite K) (D : ModuleMergeData k K A),
      D.toMergeData.Defect (fun _ _ _ _ ↦ (1 : k)) ∧
      (∀ {g h u : K} (p : g * h = u) (X : M), IsEquivalence ((D.m p).trans.app X)) ∧
      (∀ g, ∃ G : LinearModuleEnd k A,
        Equivalent (LinearModuleEnd k A)
            ((LinearModuleEnd.monoidal k A).tensorObj G ⟨D.φ g, D.linear g⟩)
            (LinearModuleEnd.monoidal k A).tensorUnit.unit ∧
          Equivalent (LinearModuleEnd k A)
            ((LinearModuleEnd.monoidal k A).tensorObj ⟨D.φ g, D.linear g⟩ G)
            (LinearModuleEnd.monoidal k A).tensorUnit.unit) ∧
      ∀ F : LinearModuleEnd k A, Simple (𝟙 F) →
        ∃ g, Equivalent (LinearModuleEnd k A) F ⟨D.φ g, D.linear g⟩ := by
  obtain ⟨G, _, _, φ, m, hcover, hφ, hm, hα⟩ := exists_finite_cover hD hinv
  let D := ModuleMergeData.ofFamily φ m hα
  have hmX {g h u : G} (p : g * h = u) (X : M) : IsEquivalence ((D.m p).trans.app X) :=
    isEquivalence_app (hm p) X
  have hS (g : G) (x : M) (hx : Simple (𝟙 x)) : Simple (𝟙 ((D.φ g).obj x)) := by
    obtain ⟨Y, hY, hY'⟩ := hφ g
    exact simple_id_obj hY' hY hM x
  obtain ⟨z, hz⟩ := D.exists_defect hM hgen
    (fun g _ _ _ hf ↦ isZero_of_isZero_map (hφ g).choose_spec.2 hf) hS hmX
  have : ∀ g, (D.toMergeData.T g).IsLinear k := D.linear
  have hX (g : G) : ¬ IsZero (𝟙 ((D.toMergeData.T g).obj J)) := fun h0 ↦
    haveI := hS g J inferInstance; Simple.not_isZero (𝟙 ((D.φ g).obj J)) h0
  obtain ⟨K, _, _, π, hπ, c, hc⟩ := MergeData.exists_surjective_defect_one hz hmX hX
  refine ⟨K, inferInstance, inferInstance, (D.pullback π.toMulHom).rescale c, ?_,
    fun p X ↦ hmX _ X, fun g ↦ hφ (π g), fun F hF ↦ ?_⟩
  · rw [ModuleMergeData.toMergeData_rescale, ModuleMergeData.toMergeData_pullback]
    exact hc
  · obtain ⟨g, hg⟩ := hcover F hF
    obtain ⟨a, rfl⟩ := hπ g
    exact ⟨a, hg⟩

end HigherFusion.Reduction
