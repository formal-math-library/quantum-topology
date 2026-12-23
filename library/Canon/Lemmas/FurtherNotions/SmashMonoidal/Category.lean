import Canon.Lemmas.ComplementaryLemmas.RingSmash.Unit
import Canon.Lemmas.FurtherNotions.SmashMonoidal.Unit
import Mathlib.CategoryTheory.Monoidal.Category

/-!
# The monoidal category of orthogonal spectra

The orthogonal spectra with compactly generated weak Hausdorff levels form a monoidal category under
the smash product.  Its unit is the sphere spectrum.

## Main definition

* `OrthogonalSpectrum.SmashMonoidal.monoidalCategory`: this monoidal category.
-/

open ComplementaryLemmas ComplementaryLemmas.OrthogonalSmash CategoryTheory MatrixGroupSpectrum MonoidalCategory

noncomputable section

namespace OrthogonalSpectrum.SmashMonoidal

variable {X Y Z X' Y' Z' W : OrthogonalSpectrum.{0}}

theorem comp_f (φ : X ⟶ Y) (ψ : Y ⟶ Z) (k : ℕ) (x : X.X k) :
    (φ ≫ ψ).f k x = ψ.f k (φ.f k x) :=
  rfl

/-- The isomorphism `v ∧ x ↦ σ(x, v)`, up to the order of the coordinates. -/
def leftUnitIso (hX : HasConvenientLevels X) : smash (sphere ℝ) X ≅ X :=
  twistIso (sphere ℝ) X ≪≫ unitIso X hX

section

variable (hX : HasConvenientLevels X) {n m k : ℕ} (h : n + m = k)

theorem unitIso_tmul (x : X.X n) (v : (sphere ℝ).X m) :
    (unitIso X hX).hom.f k (tmul h x v) = X.σ n m k h x v :=
  eval_pairWord (structureMap X) h x v

theorem leftUnitIso_tmul (h' : m + n = k) (v : (sphere ℝ).X n) (x : X.X m) :
    (leftUnitIso hX).hom.f k (tmul h v x) =
      X.act k (exchange 0 m n (by omega)) (X.σ m n k h' x v) := by
  refine (congrArg ((unitIso X hX).hom.f k) (twist_map h h' v x)).trans ?_
  exact ((unitIso X hX).hom.f_act k _ _).trans (congrArg (X.act k _) (unitIso_tmul hX h' x v))

end

theorem smashMap_id : smashMap (𝟙 X) (𝟙 Y) = 𝟙 (smash X Y) :=
  smash_ext fun _ _ _ h x y => smashMap_tmul (𝟙 X) (𝟙 Y) h x y

theorem smashMap_comp (f : X ⟶ Y) (f' : X' ⟶ Y') (g : Y ⟶ Z) (g' : Y' ⟶ Z') :
    smashMap f f' ≫ smashMap g g' = smashMap (f ≫ g) (f' ≫ g') :=
  smash_ext fun n m k h x y => by simp only [comp_f, smashMap_tmul]

theorem smashMap_assocHom (f : X ⟶ X') (g : Y ⟶ Y') (i : Z ⟶ Z') :
    smashMap (smashMap f g) i ≫ assocHom X' Y' Z' =
      assocHom X Y Z ≫ smashMap f (smashMap g i) :=
  smash_ext₃ fun n m p k l h₁ h₂ x y z => by
    have h₄ : n + (m + p) = l := by omega
    simp only [comp_f, smashMap_tmul, assocHom_tmul h₁ h₂ rfl h₄]

theorem smashMap_leftUnitIso (hX : HasConvenientLevels X) (hY : HasConvenientLevels Y)
    (f : X ⟶ Y) : smashMap (𝟙 (sphere ℝ)) f ≫ (leftUnitIso hY).hom = (leftUnitIso hX).hom ≫ f :=
  smash_ext fun n m k h v x => by
    have h' : m + n = k := by omega
    rw [comp_f, comp_f, smashMap_tmul, leftUnitIso_tmul hX h h', leftUnitIso_tmul hY h h', f.f_act]
    exact congrArg (Y.act k _) (f.f_σ m n k h' x v).symm

theorem smashMap_unitIso (hX : HasConvenientLevels X) (hY : HasConvenientLevels Y) (f : X ⟶ Y) :
    smashMap f (𝟙 (sphere ℝ)) ≫ (unitIso Y hY).hom = (unitIso X hX).hom ≫ f :=
  smash_ext fun n m k h x v => by
    rw [comp_f, comp_f, smashMap_tmul, unitIso_tmul, unitIso_tmul]
    exact (f.f_σ n m k h x v).symm

variable (W X Y Z) in
theorem assocHom_pentagon :
    smashMap (assocHom W X Y) (𝟙 Z) ≫ assocHom W (smash X Y) Z ≫ smashMap (𝟙 W) (assocHom X Y Z) =
      assocHom (smash W X) Y Z ≫ assocHom W X (smash Y Z) :=
  smash_ext₄ fun n m p q k l r h₁ h₂ h₃ w x y z => by
    have e₁ : n + (m + p) = l := by omega
    have e₂ : n + (m + p + q) = r := by omega
    have e₃ : m + (p + q) = m + p + q := by omega
    have e₄ : k + (p + q) = r := by omega
    simp only [comp_f, smashMap_tmul, assocHom_tmul h₁ h₂ rfl e₁, assocHom_tmul e₁ h₃ rfl e₂,
      assocHom_tmul rfl rfl rfl e₃, assocHom_tmul h₂ h₃ rfl e₄, assocHom_tmul h₁ e₄ e₃ e₂]
    rfl

theorem assocHom_triangle (hX : HasConvenientLevels X) (hY : HasConvenientLevels Y) :
    assocHom X (sphere ℝ) Y ≫ smashMap (𝟙 X) (leftUnitIso hY).hom =
      smashMap (unitIso X hX).hom (𝟙 Y) :=
  smash_ext₃ fun n m p k l h₁ h₂ x v y => by
    have e₁ : n + (m + p) = l := by omega
    have e₂ : p + m = m + p := Nat.add_comm p m
    have e₃ : n + p + m = l := by omega
    rw [comp_f, assocHom_tmul h₁ h₂ rfl e₁, smashMap_tmul, smashMap_tmul,
      leftUnitIso_tmul hY rfl e₂, unitIso_tmul, tmul_act]
    refine Eq.trans (congrArg ((smash X Y).act l _)
      ((pairing X Y).map_σ_right n p m (m + p) (n + p) l e₂ e₁ rfl e₃ x y v)) ?_
    refine ((pairing X Y).map_σ_left n p m k (n + p) l h₁ h₂ rfl e₃ _ (fun a b c => ?_) x y v).symm
    change (blockSum e₁ 1 (exchange 0 p m _)).1.mulVec (join e₃ (join rfl a b) c) =
      join h₂ (join h₁ a c) b
    rw [join_join rfl e₃ e₂ e₁, blockSum_join, exchange_zero_join e₂ rfl, OneMemClass.coe_one,
      Matrix.one_mulVec, join_join h₁ h₂ rfl e₁]

/-- The smash product, its unit and its isomorphisms of associativity. -/
instance monoidalCategoryStruct : MonoidalCategoryStruct ConvenientSpectrum.{0} where
  tensorObj X Y := ⟨smash X.obj Y.obj, hasConvenientLevels_smash X.obj Y.obj⟩
  whiskerLeft X _ _ g := ObjectProperty.homMk (smashMap (𝟙 X.obj) g.hom)
  whiskerRight f Y := ObjectProperty.homMk (smashMap f.hom (𝟙 Y.obj))
  tensorHom f g := ObjectProperty.homMk (smashMap f.hom g.hom)
  tensorUnit := ⟨sphere ℝ, hasConvenientLevels_sphere⟩
  associator X Y Z := ObjectProperty.isoMk _ (assocIso X.obj Y.obj Z.obj)
  leftUnitor X := ObjectProperty.isoMk _ (leftUnitIso X.property)
  rightUnitor X := ObjectProperty.isoMk _ (unitIso X.obj X.property)

/-- **Orthogonal spectra form a monoidal category under the smash product**, with the sphere
spectrum as its unit. -/
instance monoidalCategory : MonoidalCategory ConvenientSpectrum.{0} := .ofTensorHom
  (id_tensorHom_id := fun _ _ => ObjectProperty.hom_ext _ smashMap_id)
  (id_tensorHom := fun _ _ _ _ => rfl)
  (tensorHom_id := fun _ _ => rfl)
  (tensorHom_comp_tensorHom := fun _ _ _ _ => ObjectProperty.hom_ext _ (smashMap_comp _ _ _ _))
  (associator_naturality := fun _ _ _ => ObjectProperty.hom_ext _ (smashMap_assocHom _ _ _))
  (leftUnitor_naturality := fun {X Y} f => ObjectProperty.hom_ext _
    (smashMap_leftUnitIso X.property Y.property f.hom))
  (rightUnitor_naturality := fun {X Y} f => ObjectProperty.hom_ext _
    (smashMap_unitIso X.property Y.property f.hom))
  (pentagon := fun _ _ _ _ => ObjectProperty.hom_ext _ (assocHom_pentagon _ _ _ _))
  (triangle := fun X Y => ObjectProperty.hom_ext _ (assocHom_triangle X.property Y.property))

end OrthogonalSpectrum.SmashMonoidal
