/-
The coordinates and the positive twist of a unitary braided fusion category.
-/
import Canon.FusionTheory.Coordinates
import Canon.Lemmas.FSymbol.OfSimples
import Canon.Lemmas.FusionTheory.Spin
import Canon.Lemmas.FusionTheory.UnitaryCoordinates.Braiding
import Canon.Lemmas.LatticeConjectures.Skein.Transfer.Dimension
import Canon.Lemmas.Semisimple.AdditiveExtension
import Canon.Lemmas.Semisimple.BiadditiveExtension
import Canon.Lemmas.TensorCat.RibbonGenerators

/-!
# The twist in orthonormal bases of splittings

The topological spins of the fusion theory of a unitary braided fusion category are the scalars of a
twist.  It is a ribbon structure with positive dimensions, and the theory gives the coordinates of
the category with this twist.

## Main statements

* `FusionTheory.OrthonormalSplittings.exists_isPositiveTwist_isCoordinatesOf`
* `FusionTheory.Braiding.IsCoordinatesOf.isPositiveTwist`: only positive twists have coordinates.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

namespace FusionTheory

/-- A ribbon structure is positive if a fusion theory gives the coordinates of the category with it:
the dimensions are the quantum dimensions of the labels. -/
theorem Braiding.IsCoordinatesOf.isPositiveTwist {M : Type w} [Fintype M] [DecidableEq M]
    {T : FusionTheory M} {B : T.Braiding} {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {S : M → C}
    (hS : B.IsCoordinatesOf θ S) (hC : IsPremodular ℂ θ) : IsPositiveTwist (RingHom.id ℂ) θ := by
  obtain ⟨_, _⟩ := hS.1
  refine ⟨hC, fun a => ?_⟩
  have := SimpleClass.simple_out a
  obtain ⟨b, -, hb⟩ := LatticeConjectures.Skein.exists_ribbonScalarDim_eq_qdim hC hS a.out
  exact ⟨T.qdim b, T.qdim_pos b, hb⟩

namespace OrthonormalSplittings

variable {M : Type w} [Fintype M] {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [MonoidalCategory C] [DaggerCategory C] {S : M → C} (E : OrthonormalSplittings S)

/-- Morphisms out of the product of two objects agree if they do so on the basis vectors. -/
theorem hom_ext {a b : M} {X : C} {f g : S a ⊗ S b ⟶ X}
    (h : ∀ c (i : Fin (E.dim a b c)), E.e i ≫ f = E.e i ≫ g) : f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← E.sum_dagger_comp]
  simp only [Preadditive.sum_comp, Category.assoc, h]

section Twist

variable [IsFusion ℂ C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} {t : M → ℂ}

/-- An automorphism of the identity functor that acts by scalars on the objects `S a` is a twist if
the double braidings are the quotients of these scalars. -/
theorem isTwist_of_braiding_comp_braiding (hsurj : ∀ X : C, Simple X → ∃ a, Nonempty (X ≅ S a))
    (ht : ∀ a, t a ≠ 0) (hθ : ∀ a, θ.hom.app (S a) = t a • 𝟙 (S a))
    (h : ∀ (a b c : M) (i : Fin (E.dim a b c)), E.e i ≫ (β_ (S a) (S b)).hom ≫
      (β_ (S b) (S a)).hom = (t c / (t a * t b)) • E.e i) : IsTwist θ := by
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB ℂ
  have : MonoidalLinear ℂ C := IsMultitensor.monoidalLinear
  have hdec := FSymbol.nonempty_decomposition_of_simple (k := ℂ) S hsurj
  let τ : MonoidalCategory.tensor C ⟶ MonoidalCategory.tensor C :=
    { app := fun X => θ.hom.app (X.1 ⊗ X.2)
      naturality := fun X Y f => θ.hom.naturality (f.1 ⊗ₘ f.2) }
  let τ' : MonoidalCategory.tensor C ⟶ MonoidalCategory.tensor C :=
    { app := fun X => (β_ X.1 X.2).hom ≫ (β_ X.2 X.1).hom ≫ (θ.hom.app X.1 ⊗ₘ θ.hom.app X.2)
      naturality := fun X Y f => by
        have h1 := θ.hom.naturality f.1
        have h2 := θ.hom.naturality f.2
        simp only [Functor.id_map, Functor.id_obj] at h1 h2
        simp [h1, h2, BraidedCategory.braiding_naturality_assoc] }
  have key : τ = τ' := by
    refine Semisimple.natTrans_ext_of_decomposition hdec hdec ⟨?_, ?_⟩ fun a b => ?_
    · intro _ _ _ _ f f' g
      simp [MonoidalPreadditive.add_tensor]
    · intro _ _ _ _ f g g'
      simp [MonoidalPreadditive.tensor_add]
    · change θ.hom.app (S a ⊗ S b) =
        (β_ (S a) (S b)).hom ≫ (β_ (S b) (S a)).hom ≫ (θ.hom.app (S a) ⊗ₘ θ.hom.app (S b))
      have hs : θ.hom.app (S a) ⊗ₘ θ.hom.app (S b) = (t a * t b) • 𝟙 (S a ⊗ S b) := by
        rw [hθ, hθ, tensorHom_def, MonoidalLinear.smul_whiskerRight,
          MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, smul_smul]
        simp
      refine E.hom_ext fun c i => ?_
      have h1 := θ.hom.naturality (E.e i)
      simp only [Functor.id_map, Functor.id_obj] at h1
      rw [h1, hθ, hs, reassoc_of% h a b c i, Linear.smul_comp, Linear.smul_comp, Linear.comp_smul,
        smul_smul, div_mul_cancel₀ _ (mul_ne_zero (ht a) (ht b)), Category.id_comp,
        Category.comp_id]
  exact fun X Y => congrArg (fun τ : MonoidalCategory.tensor C ⟶ _ => τ.app (X, Y)) key

omit [DaggerCategory C] [Fintype M] in
/-- A twist that acts by the same scalar on dual objects is a ribbon structure. -/
theorem isRibbon_of_dual [RightRigidCategory C]
    (hsurj : ∀ X : C, Simple X → ∃ a, Nonempty (X ≅ S a)) (h : IsTwist θ)
    (hθ : ∀ a, θ.hom.app (S a) = t a • 𝟙 (S a)) {d : M → M}
    (hd : ∀ a, Nonempty (ExactPairing (S a) (S (d a)))) (ht : ∀ a, t (d a) = t a) :
    IsRibbon θ := by
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB ℂ
  have : MonoidalLinear ℂ C := IsMultitensor.monoidalLinear
  refine ⟨h, fun X => ?_⟩
  obtain ⟨D⟩ := FSymbol.nonempty_decomposition_of_simple (k := ℂ) S hsurj X
  refine rightAdjointMate_app_of_sum_comp_eq_id θ (fun j => S (D.idx j)) D.π D.ι D.total fun j => ?_
  let e : S (d (D.idx j)) ≅ ((S (D.idx j))ᘁ : C) := rightDualIso (hd (D.idx j)).some inferInstance
  have h1 : θ.hom.app ((S (D.idx j))ᘁ : C) = t (D.idx j) • 𝟙 _ := by
    have h := θ.hom.naturality e.hom
    dsimp only [Functor.id_obj, Functor.id_map] at h
    rw [hθ, ht, Linear.smul_comp, Category.id_comp] at h
    rw [← cancel_epi e.hom, h, Linear.comp_smul]
    exact congrArg _ (Category.comp_id e.hom).symm
  rw [h1, hθ]
  exact rightAdjointMate_smul_id ℂ _ _

end Twist

variable [IsFusion ℂ C] [IsUnitaryFusion C] [hsimple : ∀ a, Simple (S a)]
  (hS : ∀ a b, Nonempty (S a ≅ S b) → a = b)

/-- The splittings of `c` into `a` and `b` have the basis vectors as a basis. -/
noncomputable def basis (a b c : M) : Module.Basis (Fin (E.dim a b c)) ℂ (S c ⟶ S a ⊗ S b) :=
  .mk (v := E.e) (Fintype.linearIndependent_iff.2 fun g hg i => by
      have h := congrArg (daggerInner · (E.e i)) hg
      rw [daggerInner_sum_left, Finset.sum_eq_single i (fun j _ hj => ?_) (by simp),
        daggerInner_smul_left, daggerInner_eq_ite (E.e_comp_dagger i i), if_pos rfl, mul_one] at h
      · rw [h, daggerInner, Limits.zero_comp, endScalar_zero]
      · rw [daggerInner_smul_left, daggerInner_eq_ite (E.e_comp_dagger j i), if_neg hj, mul_zero])
    fun f _ => by
      rw [← E.sum_daggerInner_smul_e hS f]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

omit [IsUnitaryFusion C] in
theorem basis_apply {a b c : M} (i : Fin (E.dim a b c)) : E.basis hS a b c i = E.e i :=
  Module.Basis.mk_apply _ _ _

variable [DecidableEq M] [BraidedCategory C] (hβ : ∀ X Y : C, dagger (β_ X Y).hom = (β_ X Y).inv)
  (d : M → M) (hd : ∀ a, Nonempty (ExactPairing (S a) (S (d a))))

/-- The fusion theory of a unitary braided fusion category gives its coordinates, with every twist
that acts by the topological spins. -/
theorem isCoordinatesOf (hsurj : ∀ X : C, Simple X → ∃ a, Nonempty (X ≅ S a)) {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : IsTwist θ) (h : ∀ a, θ.hom.app (S a) =
      (E.theory hS d hd).topologicalSpin (E.braiding hS hβ d hd) a • 𝟙 (S a)) :
    (E.braiding hS hβ d hd).IsCoordinatesOf θ S := by
  refine ⟨⟨IsMultitensor.monoidalPreadditiveB ℂ, IsMultitensor.monoidalLinear⟩, ?_,
    IsMultifusion.toIsSemisimple (k := ℂ), hθ, hsimple, hS, hsurj, fun a => ?_, hd, h, E.unit,
    E.basis hS, fun a => ?_, fun a => ?_, fun a b c u l => ?_, fun a b c i => ?_⟩
  · exact IsLocallyFinite.hasFiniteBiproducts ℂ C
  · exact (finrank_eq_one_iff_of_nonzero' (𝟙 (S a)) (id_nonzero (S a))).2 fun f =>
      exists_smul_id_eq (bijective_algebraMap_end_of_simple' (S a)) f
  · refine (congrArg (· ≫ _) ((E.basis_apply hS _).trans (E.e_right a _))).trans ?_
    simp [theory, ← whiskerLeft_comp_assoc]
  · refine (congrArg (· ≫ _) ((E.basis_apply hS _).trans (E.e_left a _))).trans ?_
    simp [theory, ← comp_whiskerRight_assoc]
  · have h (l : Σ p, Fin (E.dim a b p) × Fin (E.dim p c u)) : E.basis hS l.1 c u l.2.2 ≫
        (E.basis hS a b l.1 l.2.1 ▷ S c) ≫ (α_ (S a) (S b) (S c)).hom =
        ∑ r : Σ q, Fin (E.dim a q u) × Fin (E.dim b c q), E.fSymbol a b c u l r •
          (E.basis hS a r.1 u r.2.1 ≫ (S a ◁ E.basis hS b c r.1 r.2.2)) := by
      simp only [basis_apply]
      exact (Category.assoc _ _ _).symm.trans (E.leftTree_associator hS l)
    exact h l
  · have h (i : Fin (E.dim a b c)) : E.basis hS a b c i ≫ (β_ (S a) (S b)).hom =
        ∑ j, E.exchange (fun X Y => (β_ X Y).hom) a b c i j • E.basis hS b a c j := by
      simp only [basis_apply]
      exact E.e_comp_exchange hS (fun X Y => (β_ X Y).hom) i
    exact h i

/-- **Coordinates of a unitary braided fusion category.**  Its fusion theory with the braiding gives
the coordinates of the category with its positive twist. -/
theorem exists_isPositiveTwist_isCoordinatesOf [RightRigidCategory C]
    (hsurj : ∀ X : C, Simple X → ∃ a, Nonempty (X ≅ S a)) :
    ∃ θ : 𝟭 C ≅ 𝟭 C, IsPositiveTwist (RingHom.id ℂ) θ ∧
      (E.braiding hS hβ d hd).IsCoordinatesOf θ S := by
  let T := E.theory hS d hd
  let B : T.Braiding := E.braiding hS hβ d hd
  have ht (a : M) : T.topologicalSpin B a ≠ 0 := B.topologicalSpin_ne_zero a
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝟭 C ≅ 𝟭 C, ∀ a, θ.hom.app (S a) = T.topologicalSpin B a • 𝟙 (S a) := by
    refine Semisimple.exists_natIso_of_additive
      (FSymbol.nonempty_decomposition_of_simple (k := ℂ) S hsurj) (𝟭 C) (𝟭 C)
      (fun a => ⟨T.topologicalSpin B a • 𝟙 (S a), (T.topologicalSpin B a)⁻¹ • 𝟙 (S a), ?_, ?_⟩)
      fun {a b} f => ?_
    · simp [smul_smul, ht a]
    · simp [smul_smul, ht a]
    · by_cases h : a = b
      · subst h
        simp
      · simp [hom_eq_zero_of_ne hS h f]
  have h1 : IsTwist θ := E.isTwist_of_braiding_comp_braiding hsurj ht hθ fun a b c i => by
    have h : E.exchange (fun X Y => (β_ X Y).hom) a b c *
        E.exchange (fun X Y => (β_ X Y).hom) b a c =
        (T.topologicalSpin B c / (T.topologicalSpin B a * T.topologicalSpin B b)) • 1 :=
      B.R_mul_R a b c
    rw [E.e_comp_exchange_comp_exchange hS (fun X Y => (β_ X Y).hom), h]
    simp [Matrix.one_apply]
  have h2 : IsRibbon θ := isRibbon_of_dual hsurj h1 hθ hd B.topologicalSpin_dual
  have h3 := E.isCoordinatesOf hS hβ d hd hsurj h1 hθ
  exact ⟨θ, h3.isPositiveTwist ⟨inferInstance, h2⟩, h3⟩

end OrthonormalSplittings

end FusionTheory
