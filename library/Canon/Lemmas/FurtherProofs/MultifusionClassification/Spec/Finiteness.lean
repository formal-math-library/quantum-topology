import Canon.Lemmas.CategoryTheory.RetractFamily.NatTrans
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Spec.Restriction
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# The fibres of the restriction of spectra are finite

Let `π : E ⥤ F` be a dominant braided linear functor of multifusion categories, and let the algebra
`A` of `E` represent the morphisms from values of `π` to the unit object of `F`.  A super fibre
functor of `F` which extends `t` gives a character of the algebra `t A`, and this character
determines it up to isomorphism.  An algebra in a semisimple category with simple unit object has
finitely many characters, because different multiplicative maps to the field are independent.

* `FurtherProofs.MultifusionClassification.finite_character`: finitely many characters.
* `FurtherProofs.MultifusionClassification.exists_iso_of_evaluation`: functors with the same
  character are isomorphic.
* `FurtherProofs.MultifusionClassification.finite_fibre`: the fibres are finite.
-/

universe w v u v₁ u₁ v₂ u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat HigherFusion

open scoped MonObj Obj

namespace FurtherProofs.MultifusionClassification

/-- The tensor product of endomorphisms of the unit object is their composition. -/
theorem unit_tensorHom {D : Type u} [Category.{v} D] [MonoidalCategory D]
    (f g : 𝟙_ D ⟶ 𝟙_ D) : (λ_ (𝟙_ D)).inv ≫ (f ⊗ₘ g) ≫ (λ_ (𝟙_ D)).hom = g ≫ f := by
  rw [MonoidalCategory.tensorHom_def', Category.assoc, unitors_equal, rightUnitor_naturality,
    ← unitors_equal, leftUnitor_naturality_assoc, Iso.inv_hom_id_assoc]

section Character

variable (k : Type w) [Field k] [IsAlgClosed k] {D : Type u} [Category.{v} D] [Preadditive D]
  [Linear k D] [MonoidalCategory D] [IsLocallyFinite k D] [IsSemisimple D] [Simple (𝟙_ D)]

variable (D) in
/-- The endomorphisms of a simple unit object are the scalars. -/
noncomputable def unitScalar : End (𝟙_ D) ≃ₐ[k] k :=
  (AlgEquiv.ofBijective (Algebra.ofId k (End (𝟙_ D)))
    (IsLocallyFinite.bijective_algebraMap_end k (𝟙_ D))).symm

theorem unitScalar_smul (r : k) : unitScalar k D (r • 𝟙 (𝟙_ D)) = r :=
  (congrArg (unitScalar k D) (Algebra.algebraMap_eq_smul_one r).symm).trans
    ((unitScalar k D).commutes r)

include k in
omit [IsAlgClosed k] [MonoidalCategory D] [Simple (𝟙_ D)] in
/-- A morphism to a simple object is determined by its values on the morphisms from it. -/
theorem hom_ext_of_simple {X S : D} [Simple S] {g g' : X ⟶ S}
    (h : ∀ a : S ⟶ X, a ≫ g = a ≫ g') : g = g' := by
  have : HasKernels D := IsLocallyFinite.hasKernels k D
  obtain ⟨m, s, i, p, hsum⟩ := exists_simpleClass_decomposition k X
  have h2 (j : Fin m) : i j ≫ g = i j ≫ g' := by
    by_cases hj : Nonempty (S ≅ (s j).out)
    · obtain ⟨φ⟩ := hj
      rw [← cancel_epi φ.hom, ← Category.assoc, h, Category.assoc]
    · have h3 (f : (s j).out ⟶ S) : f = 0 := by
        by_contra hf
        have : Simple (s j).out := inferInstance
        have : IsIso f := isIso_of_hom_simple hf
        exact hj ⟨(asIso f).symm⟩
      rw [h3 (i j ≫ g), h3 (i j ≫ g')]
  rw [← Category.id_comp g, ← Category.id_comp g', ← hsum, Preadditive.sum_comp,
    Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun j _ => by rw [Category.assoc, Category.assoc, h2]

/-- Different characters of an algebra are linearly independent on its elements. -/
theorem linearIndependent_character (R : D) [MonObj R] : LinearIndependent k
    fun χ : {χ : R ⟶ 𝟙_ D // η[R] ≫ χ = 𝟙 (𝟙_ D) ∧
      μ[R] ≫ χ = (χ ⊗ₘ χ) ≫ (λ_ (𝟙_ D)).hom} =>
        (unitScalar k D).toLinearMap ∘ₗ Linear.rightComp k (𝟙_ D) χ.1 := by
  -- the algebra of the morphisms from the unit object
  let _ : MulOneClass (𝟙_ D ⟶ R) :=
    { one := η[R]
      mul a b := (λ_ (𝟙_ D)).inv ≫ (a ⊗ₘ b) ≫ μ[R]
      one_mul a := by
        change (λ_ (𝟙_ D)).inv ≫ (η[R] ⊗ₘ a) ≫ μ[R] = a
        rw [MonoidalCategory.tensorHom_def', Category.assoc, MonObj.one_mul, leftUnitor_naturality,
          Iso.inv_hom_id_assoc]
      mul_one a := by
        change (λ_ (𝟙_ D)).inv ≫ (a ⊗ₘ η[R]) ≫ μ[R] = a
        rw [MonoidalCategory.tensorHom_def, Category.assoc, MonObj.mul_one, rightUnitor_naturality,
          ← unitors_equal, Iso.inv_hom_id_assoc] }
  -- a character takes scalar values on it
  let c := unitScalar k D
  let X := {χ : R ⟶ 𝟙_ D // η[R] ≫ χ = 𝟙 (𝟙_ D) ∧ μ[R] ≫ χ = (χ ⊗ₘ χ) ≫ (λ_ (𝟙_ D)).hom}
  let e (χ : X) : (𝟙_ D ⟶ R) →ₗ[k] End (𝟙_ D) := Linear.rightComp k (𝟙_ D) χ.1
  let v (χ : X) : (𝟙_ D ⟶ R) →* k :=
    { toFun a := c (e χ a)
      map_one' := (congrArg c χ.2.1).trans (map_one c)
      map_mul' a b := by
        refine Eq.trans (congrArg c ?_) (map_mul c (e χ a) (e χ b))
        change ((λ_ (𝟙_ D)).inv ≫ (a ⊗ₘ b) ≫ μ[R]) ≫ χ.1 = (b ≫ χ.1) ≫ a ≫ χ.1
        rw [Category.assoc, Category.assoc, χ.2.2, tensorHom_comp_tensorHom_assoc, unit_tensorHom] }
  have hv : Function.Injective v := fun χ χ' h => Subtype.ext <|
    hom_ext_of_simple k fun a => c.injective (DFunLike.congr_fun h a)
  exact .of_comp (LinearMap.ltoFun k (𝟙_ D ⟶ R) k k)
    ((linearIndependent_monoidHom (𝟙_ D ⟶ R) k).comp v hv)

include k in
/-- An algebra in a semisimple category has finitely many characters. -/
theorem finite_character (R : D) [MonObj R] : {χ : R ⟶ 𝟙_ D | η[R] ≫ χ = 𝟙 (𝟙_ D) ∧
    μ[R] ≫ χ = (χ ⊗ₘ χ) ≫ (λ_ (𝟙_ D)).hom}.Finite := by
  have : ∀ X Y : D, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom
  exact Set.finite_coe_iff.1 (linearIndependent_character k R).finite

end Character

section Evaluation

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] {F : Type u₁} [Category.{v₁} F]
  [Preadditive F] [MonoidalCategory F] {D : Type u₂} [Category.{v₂} D] [Preadditive D]
  [MonoidalCategory D] [MonoidalPreadditive D] {π : E ⥤ F} [π.Monoidal] {G G' : F ⥤ D}
  [G.Additive] [G.Monoidal] [G'.Additive] [G'.Monoidal] {A : E} {e : π.obj A ⟶ 𝟙_ F}

omit [Preadditive F] [Preadditive D] [MonoidalPreadditive D] [G.Additive] in
/-- The image of the evaluation of a free module. -/
private theorem μ_map_evalAt (W : E) : Functor.LaxMonoidal.μ (π ⋙ G) W A ≫
    G.map (FreeMod.evalAt π e W) = G.obj (π.obj W) ◁ (G.map e ≫ Functor.OplaxMonoidal.η G) ≫
      (ρ_ (G.obj (π.obj W))).hom := by
  rw [Functor.LaxMonoidal.comp_μ, Category.assoc, ← G.map_comp, FreeMod.μ_evalAt, G.map_comp,
    ← Functor.LaxMonoidal.μ_natural_right_assoc, Functor.Monoidal.map_rightUnitor,
    Functor.Monoidal.μ_δ_assoc, MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- **An isomorphism of monoidal functors along a generating functor** extends if it respects the
evaluation of the object that represents the morphisms to the unit. -/
theorem exists_iso_of_evaluation (g : RetractPres.Generates π.obj)
    (hE : ∀ X : E, ∃ Y : E, Nonempty (ExactPairing X Y))
    (he : ∀ X : E, Function.Bijective fun g : X ⟶ A => π.map g ≫ e) (κ : π ⋙ G ≅ π ⋙ G')
    (hκ : NatTrans.IsMonoidal κ.hom) (hκe : κ.hom.app A ≫ G'.map e ≫ Functor.OplaxMonoidal.η G' =
      G.map e ≫ Functor.OplaxMonoidal.η G) :
    ∃ σ : G ≅ G', NatTrans.IsMonoidal σ.hom ∧ ∀ X, σ.hom.app (π.obj X) = κ.hom.app X := by
  have h0 {X X' Y Y' : D} (f : X ⟶ X') (g : Y ⟶ Y') (y : Y' ⟶ 𝟙_ D) : X ◁ (g ≫ y) ≫ f ▷ 𝟙_ D ≫
      (ρ_ X').hom = (f ⊗ₘ g) ≫ X' ◁ y ≫ (ρ_ X').hom := by
    rw [MonoidalCategory.tensorHom_def', Category.assoc, ← whisker_exchange_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc]
  have h1 (W : E) : G.map (FreeMod.evalAt π e W) ≫ κ.hom.app W =
      κ.hom.app (W ⊗ A) ≫ G'.map (FreeMod.evalAt π e W) := by
    have h2 := hκ.tensor W A
    rw [← cancel_epi (Functor.LaxMonoidal.μ (π ⋙ G) W A), reassoc_of% h2, μ_map_evalAt,
      reassoc_of% μ_map_evalAt (G := G) (e := e) W, ← rightUnitor_naturality, ← hκe]
    exact h0 _ _ _
  obtain ⟨σ, hσ⟩ := g.exists_natIso (G := G) (G' := G') (fun X => κ.app X) fun {V W} f => by
    obtain ⟨W', ⟨_⟩⟩ := hE W
    obtain ⟨h, rfl⟩ := (bijective_map_evalAt π e he V (W' := W')).2 f
    have h2 := κ.hom.naturality h
    simp only [Functor.comp_map] at h2
    simp only [Functor.map_comp, Category.assoc, Iso.app_hom, h1, reassoc_of% h2]
  refine ⟨σ, g.isMonoidal σ.hom ?_, hσ⟩
  convert hκ
  exact NatTrans.ext (funext hσ)

omit [Preadditive F] [Preadditive D] [MonoidalPreadditive D] [G.Additive] in
/-- The evaluation is a character. -/
private theorem isCharacter_evaluation [MonObj A] {t : E ⥤ D} [t.Monoidal]
    (he₁ : Functor.LaxMonoidal.ε π ≫ π.map η[A] ≫ e = 𝟙 (𝟙_ F))
    (he₂ : Functor.LaxMonoidal.μ π A A ≫ π.map μ[A] ≫ e = (e ⊗ₘ e) ≫ (λ_ (𝟙_ F)).hom)
    (i : t ⟶ π ⋙ G) (hi : NatTrans.IsMonoidal i) {χ : t.obj A ⟶ 𝟙_ D}
    (hχ : χ = i.app A ≫ G.map e ≫ Functor.OplaxMonoidal.η G) :
    η[t.obj A] ≫ χ = 𝟙 (𝟙_ D) ∧ μ[t.obj A] ≫ χ = (χ ⊗ₘ χ) ≫ (λ_ (𝟙_ D)).hom := by
  subst hχ
  constructor
  · have h1 := hi.unit
    rw [Functor.LaxMonoidal.comp_ε] at h1
    rw [Functor.obj.η_def, Category.assoc, i.naturality_assoc, reassoc_of% h1, Functor.comp_map,
      ← G.map_comp_assoc, ← G.map_comp_assoc, Category.assoc, he₁, G.map_id, Category.id_comp,
      Functor.Monoidal.ε_η]
  · have h1 := hi.tensor A A
    rw [Functor.LaxMonoidal.comp_μ] at h1
    rw [Functor.obj.μ_def, Category.assoc, i.naturality_assoc, reassoc_of% h1, Functor.comp_map,
      ← G.map_comp_assoc, ← G.map_comp_assoc, Category.assoc, he₂, G.map_comp, Category.assoc,
      ← Functor.LaxMonoidal.μ_natural_assoc, Functor.Monoidal.map_leftUnitor, Category.assoc,
      Category.assoc, Functor.Monoidal.μ_δ_assoc, ← leftUnitor_naturality, ← whisker_exchange_assoc,
      ← MonoidalCategory.tensorHom_def'_assoc, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc, Category.assoc]

end Evaluation

section Restrict

variable (k : Type w) [Field k] [IsAlgClosed k] {E : Type u} [Category.{v} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E] {F : Type u₁} [Category.{v₁} F]
  [Preadditive F] [Linear k F] [MonoidalCategory F] [BraidedCategory F] (π : E ⥤ F) [π.Braided]
  [π.Additive] [π.Linear k] [IsMultifusion k E] [IsMultifusion k F]

omit [IsAlgClosed k] in
/-- Points of a fibre with the same character are isomorphic. -/
theorem nonempty_iso_of_evaluation (h : IsDominant π) {A : E} {e : π.obj A ⟶ 𝟙_ F}
    (he : ∀ X : E, Function.Bijective fun g : X ⟶ A => π.map g ≫ e) {t : SuperFiberFunctor k E}
    {x y : CostructuredArrow (SuperFiberFunctor.restrict (k := k) π) t}
    (hxy : x.hom.iso.inv.app A ≫ x.left.functor.map e ≫ Functor.OplaxMonoidal.η x.left.functor =
      y.hom.iso.inv.app A ≫ y.left.functor.map e ≫ Functor.OplaxMonoidal.η y.left.functor) :
    Nonempty (x ≅ y) := by
  have hE : ∀ X : E, ∃ Y : E, Nonempty (ExactPairing X Y) := fun X => by
    obtain ⟨_⟩ := IsMultitensor.rigid (k := k) (C := E)
    exact ⟨Xᘁ, ⟨inferInstance⟩⟩
  have hS : IsFusion k (SuperVec k).1 := SuperVec.isFusion k
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := (SuperVec k).1)
  have := x.left.linear.1
  have := y.left.linear.1
  let κ := x.hom ≫ Groupoid.inv y.hom
  obtain ⟨σ, hσ, hσκ⟩ := exists_iso_of_evaluation (generates_of_isDominant k h) hE he κ.iso
    κ.isMonoidal (by
      refine (Category.assoc _ _ _).trans
        ((congrArg (x.hom.iso.hom.app A ≫ ·) hxy.symm).trans ?_)
      exact x.hom.iso.hom_inv_id_app_assoc A _)
  refine ⟨CostructuredArrow.isoMk ((Groupoid.isoEquivHom _ _).symm ⟨σ⟩) ?_⟩
  refine SuperFiberFunctor.Hom.ext (Iso.ext (NatTrans.ext (funext fun X => ?_)))
  refine (congrArg (· ≫ y.hom.iso.hom.app X) (hσκ X)).trans ((Category.assoc _ _ _).trans ?_)
  exact (congrArg (x.hom.iso.hom.app X ≫ ·) (y.hom.iso.inv_hom_id_app X)).trans
    (Category.comp_id _)

/-- **The fibres of the restriction of spectra along a dominant functor are finite.** -/
theorem finite_fibre (h : IsDominant π) (t : SuperFiberFunctor k E) :
    Finite (Quotient (isIsomorphicSetoid
      (CostructuredArrow (SuperFiberFunctor.restrict (k := k) π) t))) := by
  have : ∀ X Y : F, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom
  have hS : IsFusion k (SuperVec k).1 := SuperVec.isFusion k
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := (SuperVec k).1)
  have : Simple (𝟙_ (SuperVec k).1) := IsFusion.simple_unit k _
  obtain ⟨A, _, _, e, he, he₁, he₂⟩ := exists_unit_algebra k π
  -- the character of a point of the fibre
  let χ (x : CostructuredArrow (SuperFiberFunctor.restrict (k := k) π) t) :
      t.functor.obj A ⟶ 𝟙_ (SuperVec k).1 :=
    x.hom.iso.inv.app A ≫ x.left.functor.map e ≫ Functor.OplaxMonoidal.η x.left.functor
  have hχ (x) : η[t.functor.obj A] ≫ χ x = 𝟙 (𝟙_ (SuperVec k).1) ∧
      μ[t.functor.obj A] ≫ χ x = (χ x ⊗ₘ χ x) ≫ (λ_ (𝟙_ (SuperVec k).1)).hom :=
    isCharacter_evaluation he₁ he₂ (Groupoid.inv x.hom).iso.hom (Groupoid.inv x.hom).isMonoidal rfl
  have := (finite_character k (t.functor.obj A)).to_subtype
  refine Finite.of_injective (fun q => (⟨χ q.out, hχ _⟩ : {χ : t.functor.obj A ⟶ 𝟙_ (SuperVec k).1 |
    η[t.functor.obj A] ≫ χ = 𝟙 (𝟙_ (SuperVec k).1) ∧
      μ[t.functor.obj A] ≫ χ = (χ ⊗ₘ χ) ≫ (λ_ (𝟙_ (SuperVec k).1)).hom})) fun q r hqr => ?_
  rw [← q.out_eq, ← r.out_eq]
  exact Quotient.sound (nonempty_iso_of_evaluation k π h he (congrArg Subtype.val hqr))

end Restrict

end FurtherProofs.MultifusionClassification
