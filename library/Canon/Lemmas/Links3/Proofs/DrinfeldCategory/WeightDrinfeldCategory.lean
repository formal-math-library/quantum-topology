import Canon.Bridge.Proofs.DrinfeldCategory.EssSurj
import Canon.Bridge.Proofs.DrinfeldCategory.Integration
import Canon.Bridge.Proofs.DrinfeldCategory.Weights
import Canon.Lemmas.Links3.Proofs.DrinfeldCategory.ExpBraiding
import Canon.Lemmas.Links3.Proofs.DrinfeldCategory.SeriesAssociator
import Canon.Other.Proofs.Lemmas.QuantumGroup.DrinfeldCategory.Existence

/-!
# The Drinfeld category of weight representations

`Canon.WeightRepresentation.IsDrinfeldCategory B Φ M b` says that the monoidal structure `M` and the
braiding `b` on the weight representations of a root datum over formal power series are those of the
Drinfeld category of the form `B` and the associator `Φ`.  For a connected complex reductive group
these weight representations are the formal representations of the group, and a structure on them is
the Drinfeld category exactly if this equivalence is braided monoidal for the official Drinfeld
category `TopologicallyFreeLieModule.IsDrinfeldCategory` of the formal representations.

## Main results

* `Published3.Links.WeightDrinfeldCategory.isDrinfeldCategory_iff`
-/

noncomputable section

open CategoryTheory LinearAlgebraicGroup TopologicallyFreeLieModule Bridge.FormalRep

open scoped TensorProduct Matrix.Norms.L2Operator MonoidalCategory

namespace Published3.Links.WeightDrinfeldCategory

open Canon (FreeSeries WeightRepresentation)
open Canon.WeightRepresentation (IsSeriesAssociator IsExpBraiding tensor tensorHom tensorStruct)
open Published3.Links.SeriesAssociator (valueAt)

attribute [local instance 100] LieRing.ofAssociativeRing

section Functor

variable {C E : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] [Category E]
  [MonoidalCategory E] [BraidedCategory E]

/-- A functor with comparison isomorphisms that carry every operation of one braided monoidal
category to the other is braided through these isomorphisms. -/
theorem exists_braided (F : C ⥤ E) (μ : ∀ X Y : C, F.obj X ⊗ F.obj Y ≅ F.obj (X ⊗ Y))
    (ε : 𝟙_ E ≅ F.obj (𝟙_ C))
    (hleft : ∀ (U : C) {V W : C} (f : V ⟶ W),
      F.map (U ◁ f) = (μ U V).inv ≫ (F.obj U ◁ F.map f) ≫ (μ U W).hom)
    (hright : ∀ {V W : C} (f : V ⟶ W) (U : C),
      F.map (f ▷ U) = (μ V U).inv ≫ (F.map f ▷ F.obj U) ≫ (μ W U).hom)
    (hassoc : ∀ U V W : C, (α_ (F.obj U) (F.obj V) (F.obj W)).hom =
      (((μ U V).hom ▷ F.obj W) ≫ (μ (U ⊗ V) W).hom) ≫ F.map (α_ U V W).hom ≫
        (μ U (V ⊗ W)).inv ≫ (F.obj U ◁ (μ V W).inv))
    (hlu : ∀ V : C, F.map (λ_ V).hom =
      ((μ (𝟙_ C) V).inv ≫ (ε.inv ▷ F.obj V)) ≫ (λ_ (F.obj V)).hom)
    (hru : ∀ V : C, F.map (ρ_ V).hom =
      ((μ V (𝟙_ C)).inv ≫ (F.obj V ◁ ε.inv)) ≫ (ρ_ (F.obj V)).hom)
    (hbraid : ∀ V W : C, (β_ (F.obj V) (F.obj W)).hom =
      (μ V W).hom ≫ F.map (β_ V W).hom ≫ (μ W V).inv) :
    ∃ _ : F.Braided, ∀ X Y, Functor.LaxMonoidal.μ F X Y = (μ X Y).hom :=
  let core : F.CoreMonoidal :=
    { εIso := ε
      μIso := μ
      μIso_hom_natural_left := fun _ _ => by simp [hright]
      μIso_hom_natural_right := fun _ _ => by simp [hleft]
      associativity := fun _ _ _ => by simp [hassoc]
      left_unitality := fun _ => by simp [hlu]
      right_unitality := fun _ => by simp [hru] }
  ⟨{ core.toMonoidal with
      braided := fun V W => by
        change (μ V W).hom ≫ F.map _ = _ ≫ (μ W V).hom
        simp [hbraid] }, fun _ _ => rfl⟩

omit [BraidedCategory C] [BraidedCategory E] in
/-- The associativity constraint at the images of a monoidal functor. -/
theorem associator_of_monoidal (F : C ⥤ E) [F.Monoidal]
    (μ : ∀ X Y : C, F.obj X ⊗ F.obj Y ≅ F.obj (X ⊗ Y))
    (hμ : ∀ X Y, Functor.LaxMonoidal.μ F X Y = (μ X Y).hom) (U V W : C) :
    (α_ (F.obj U) (F.obj V) (F.obj W)).hom =
      (((μ U V).hom ▷ F.obj W) ≫ (μ (U ⊗ V) W).hom) ≫ F.map (α_ U V W).hom ≫
        (μ U (V ⊗ W)).inv ≫ (F.obj U ◁ (μ V W).inv) := by
  have h := Functor.LaxMonoidal.associativity F U V W
  simp only [hμ] at h
  rw [Category.assoc, reassoc_of% h]
  simp

/-- The braiding at the images of a braided functor. -/
theorem braiding_of_braided (F : C ⥤ E) [F.Braided]
    (μ : ∀ X Y : C, F.obj X ⊗ F.obj Y ≅ F.obj (X ⊗ Y))
    (hμ : ∀ X Y, Functor.LaxMonoidal.μ F X Y = (μ X Y).hom) (V W : C) :
    (β_ (F.obj V) (F.obj W)).hom = (μ V W).hom ≫ F.map (β_ V W).hom ≫ (μ W V).inv := by
  have h := Functor.LaxBraided.braided (F := F) V W
  simp only [hμ] at h
  rw [reassoc_of% h]
  simp

end Functor

section Constraints

variable {I : Type*} {D : Canon.CartanDatum I} {Y : Type*} [AddCommGroup Y]
  {R : Canon.RootDatum D Y} {S : Type*} [CommRing S] {q : Sˣ}
  {α : ∀ U V W : WeightRepresentation R q, tensor (tensor U V) W ≅ tensor U (tensor V W)}

/-- The associativity constraints of a monoidal structure are natural. -/
theorem tensorHom_comp_associator (M : MonoidalCategory (WeightRepresentation R q))
    (hM : M.toMonoidalCategoryStruct = tensorStruct R q α)
    {U U' V V' W W' : WeightRepresentation R q} (f : U ⟶ U') (g : V ⟶ V') (h : W ⟶ W') :
    tensorHom (tensorHom f g) h ≫ (α U' V' W').hom =
      (α U V W).hom ≫ tensorHom f (tensorHom g h) := by
  obtain @⟨S, k₁, k₂, k₃, k₄, k₅, k₆, k₇, k₈, k₉, k₁₀⟩ := M
  cases hM
  exact k₆ f g h

/-- The braidings of a braided monoidal structure are natural. -/
theorem tensorHom_comp_braiding (M : MonoidalCategory (WeightRepresentation R q))
    (b : @BraidedCategory (WeightRepresentation R q) _ M)
    (hM : M.toMonoidalCategoryStruct = tensorStruct R q α)
    {c : ∀ V W : WeightRepresentation R q, tensor V W ≅ tensor W V}
    (hb : ∀ V W, HEq (b.braiding V W) (c V W)) {V V' W W' : WeightRepresentation R q}
    (f : V ⟶ V') (g : W ⟶ W') :
    tensorHom f g ≫ (c V' W').hom = (c V W).hom ≫ tensorHom g f := by
  obtain @⟨S, k₁, k₂, k₃, k₄, k₅, k₆, k₇, k₈, k₉, k₁₀⟩ := M
  cases hM
  simp only [← eq_of_heq (hb _ _)]
  let _ : MonoidalCategory (WeightRepresentation R q) :=
    @MonoidalCategory.mk _ _ (tensorStruct R q α) k₁ k₂ k₃ k₄ k₅ k₆ k₇ k₈ k₉ k₁₀
  exact BraidedCategory.braiding_naturality f g

/-- The tensor product of two isomorphisms is an isomorphism. -/
theorem isIso_tensorHom {V V' W W' : WeightRepresentation R q} (f : V ⟶ V') (g : W ⟶ W') [IsIso f]
    [IsIso g] : IsIso (tensorHom f g) :=
  inferInstanceAs (IsIso (f ⊗ₘ g))

/-- Two monoidal structures with the same tensor product have the same associativity constraints if
these agree at objects that represent all isomorphism classes. -/
theorem associator_eq_of_essSurj {α' : ∀ U V W : WeightRepresentation R q,
      tensor (tensor U V) W ≅ tensor U (tensor V W)}
    {M M' : MonoidalCategory (WeightRepresentation R q)}
    (hM : M.toMonoidalCategoryStruct = tensorStruct R q α)
    (hM' : M'.toMonoidalCategoryStruct = tensorStruct R q α') {C : Type*} [Category C]
    (F : C ⥤ WeightRepresentation R q) [F.EssSurj]
    (h : ∀ U V W, (α (F.obj U) (F.obj V) (F.obj W)).hom = (α' (F.obj U) (F.obj V) (F.obj W)).hom)
    (U V W : WeightRepresentation R q) : (α U V W).hom = (α' U V W).hom := by
  have := isIso_tensorHom (F.objObjPreimageIso U).hom (F.objObjPreimageIso V).hom
  have := isIso_tensorHom (tensorHom (F.objObjPreimageIso U).hom (F.objObjPreimageIso V).hom)
    (F.objObjPreimageIso W).hom
  rw [← cancel_epi (tensorHom (tensorHom (F.objObjPreimageIso U).hom (F.objObjPreimageIso V).hom)
    (F.objObjPreimageIso W).hom), tensorHom_comp_associator M hM,
    tensorHom_comp_associator M' hM', h]

/-- Two braided structures with the same tensor product have the same braidings if these agree at
objects that represent all isomorphism classes. -/
theorem braiding_eq_of_essSurj {α' : ∀ U V W : WeightRepresentation R q,
      tensor (tensor U V) W ≅ tensor U (tensor V W)}
    {M M' : MonoidalCategory (WeightRepresentation R q)}
    {b : @BraidedCategory (WeightRepresentation R q) _ M}
    {b' : @BraidedCategory (WeightRepresentation R q) _ M'}
    (hM : M.toMonoidalCategoryStruct = tensorStruct R q α)
    (hM' : M'.toMonoidalCategoryStruct = tensorStruct R q α')
    {c c' : ∀ V W : WeightRepresentation R q, tensor V W ≅ tensor W V}
    (hb : ∀ V W, HEq (b.braiding V W) (c V W)) (hb' : ∀ V W, HEq (b'.braiding V W) (c' V W))
    {C : Type*} [Category C] (F : C ⥤ WeightRepresentation R q) [F.EssSurj]
    (h : ∀ V W, (c (F.obj V) (F.obj W)).hom = (c' (F.obj V) (F.obj W)).hom)
    (V W : WeightRepresentation R q) : (c V W).hom = (c' V W).hom := by
  have := isIso_tensorHom (F.objObjPreimageIso V).hom (F.objObjPreimageIso W).hom
  rw [← cancel_epi (tensorHom (F.objObjPreimageIso V).hom (F.objObjPreimageIso W).hom),
    tensorHom_comp_braiding M b hM hb, tensorHom_comp_braiding M' b' hM' hb', h]

end Constraints

variable {n : Type} [Fintype n] [DecidableEq n] {G T : Subgroup (GL n ℂ)}
  {I : Type} [DecidableEq I] {D : Canon.CartanDatum I} {Y : Type} [AddCommGroup Y]
  {κ : LinearMap.BilinForm ℂ (lieAlgebra G)} {R : Canon.RootDatum D Y}
  {B : Y →ₗ[ℤ] Y →ₗ[ℤ] ℂ} {φ : Y →+ Module.Dual ℂ (lieSubalgebra G T)}
  {Ψ : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ lieAlgebra G}

/-- The functor from formal representations to weight representations is braided monoidal between
the two Drinfeld categories, through the identification of tensor products. -/
theorem exists_braided_of_isDrinfeldCategory (h : IsGroupMatch G T κ R B φ Ψ)
    (hw : ∀ X, IsFormalRep G X → IsWeightDiagonal φ (classicalAction X)) {s : ℂ} (hs0 : s ≠ 0)
    {Φ : FreeSeries ℂ (Fin 2)}
    (M' : MonoidalCategory (IsFormalRep G).FullSubcategory)
    (b' : @BraidedCategory (IsFormalRep G).FullSubcategory _ M')
    (hD : @TopologicallyFreeLieModule.IsDrinfeldCategory _ _ _ _ _ (IsFormalRep G) _
      (s • LieAlgebra.casimirTensor κ) (valueAt (s • LieAlgebra.casimirTensor κ) Φ) M' b')
    (M : MonoidalCategory (WeightRepresentation R (1 : (PowerSeries ℂ)ˣ)))
    (b : @BraidedCategory (WeightRepresentation R (1 : (PowerSeries ℂ)ˣ)) _ M)
    (hM : Canon.WeightRepresentation.IsDrinfeldCategory (s • B) Φ M b) :
    ∃ F : @Functor.Braided _ _ M' b' _ _ M b (h.toWeightFunctor hw), ∀ V W,
      HEq (@Functor.LaxMonoidal.μ _ _ M' _ _ M (h.toWeightFunctor hw)
        F.toMonoidal.toLaxMonoidal V W) (h.tensorIso hw V W).hom := by
  obtain ⟨hΦ', _, _, hs', hb'⟩ := hD
  obtain ⟨hΦ, α, c, hs, hb, hα, hc⟩ := hM
  have ht := hΦ'.symmInvariant.2
  obtain @⟨S', g₁, g₂, g₃, g₄, g₅, g₆, g₇, g₈, g₉, g₁₀⟩ := M'
  cases hs'
  obtain @⟨S, k₁, k₂, k₃, k₄, k₅, k₆, k₇, k₈, k₉, k₁₀⟩ := M
  cases hs
  let _ : MonoidalCategory (IsFormalRep G).FullSubcategory :=
    @MonoidalCategory.mk _ _ (TopologicallyFreeLieModule.IsDrinfeldCategory.monoidalStruct
      (isFormalRep_unit G) (isFormalRep_tensorObj G)
      (valueAt (s • LieAlgebra.casimirTensor κ) Φ)) g₁ g₂ g₃ g₄ g₅ g₆ g₇ g₈ g₉ g₁₀
  let _ : BraidedCategory (IsFormalRep G).FullSubcategory := b'
  let _ : MonoidalCategory (WeightRepresentation R (1 : (PowerSeries ℂ)ˣ)) :=
    @MonoidalCategory.mk _ _ (tensorStruct R 1 α) k₁ k₂ k₃ k₄ k₅ k₆ k₇ k₈ k₉ k₁₀
  let _ : BraidedCategory (WeightRepresentation R (1 : (PowerSeries ℂ)ˣ)) := b
  obtain ⟨F, hF⟩ := exists_braided (h.toWeightFunctor hw) (h.tensorIso hw) (h.unitIso hw)
    (fun U _ _ f => h.map_lTensorHom hw U f) (fun f U => h.map_rTensorHom hw f U)
    (fun U V W => (SeriesAssociator.isSeriesAssociator_iff h hw hs0 ht hΦ.isGroupLike.1 U V W _).1
      (hα _ _ _))
    (h.map_leftUnitor hw) (h.map_rightUnitor hw)
    (fun V W => (congrArg Iso.hom (eq_of_heq (hb _ _))).trans
      (((ExpBraiding.isExpBraiding_iff h hw hs0 ht V W _).1 (hc _ _)).trans
        (congrArg (fun u => (h.tensorIso hw V W).hom ≫ (h.toWeightFunctor hw).map u ≫
          (h.tensorIso hw W V).inv) (eq_of_heq (hb' V W)).symm)))
  exact ⟨F, fun V W => heq_of_eq (hF V W)⟩

/-- The Drinfeld category of weight representations, for a group whose formal representations give
all of them. -/
theorem isDrinfeldCategory_iff_of_essSurj (h : IsGroupMatch G T κ R B φ Ψ)
    (hw : ∀ X, IsFormalRep G X → IsWeightDiagonal φ (classicalAction X))
    [(h.toWeightFunctor hw).EssSurj] {s : ℂ} (hs0 : s ≠ 0)
    {Φ : FreeSeries ℂ (Fin 2)} (hΦ : Canon.FiniteType.IsDrinfeldSeries Φ)
    (M' : MonoidalCategory (IsFormalRep G).FullSubcategory)
    (b' : @BraidedCategory (IsFormalRep G).FullSubcategory _ M')
    (hD : @TopologicallyFreeLieModule.IsDrinfeldCategory _ _ _ _ _ (IsFormalRep G) _
      (s • LieAlgebra.casimirTensor κ) (valueAt (s • LieAlgebra.casimirTensor κ) Φ) M' b')
    (M : MonoidalCategory (WeightRepresentation R (1 : (PowerSeries ℂ)ˣ)))
    (b : @BraidedCategory (WeightRepresentation R (1 : (PowerSeries ℂ)ˣ)) _ M)
    {α : ∀ U V W : WeightRepresentation R (1 : (PowerSeries ℂ)ˣ),
      tensor (tensor U V) W ≅ tensor U (tensor V W)}
    (hM : M.toMonoidalCategoryStruct = tensorStruct R 1 α) :
    Canon.WeightRepresentation.IsDrinfeldCategory (s • B) Φ M b ↔
      ∃ F : @Functor.Braided _ _ M' b' _ _ M b (h.toWeightFunctor hw), ∀ V W,
        HEq (@Functor.LaxMonoidal.μ _ _ M' _ _ M (h.toWeightFunctor hw)
          F.toMonoidal.toLaxMonoidal V W) (h.tensorIso hw V W).hom := by
  refine ⟨exists_braided_of_isDrinfeldCategory h hw hs0 M' b' hD M b, ?_⟩
  rintro ⟨F, hF⟩
  obtain ⟨M₀, b₀, hD₀⟩ : ∃ (M : MonoidalCategory (WeightRepresentation R (1 : (PowerSeries ℂ)ˣ)))
      (b : @BraidedCategory (WeightRepresentation R (1 : (PowerSeries ℂ)ˣ)) _ M),
        Canon.WeightRepresentation.IsDrinfeldCategory (s • B) Φ M b := by
    refine Canon.WeightRepresentation.exists_isDrinfeldCategory h.reductive (s • B)
      (fun μ ν => by simp [h.form_symm μ ν]) ?_ (fun i μ ν => by simp [h.form_reflection i μ ν]) hΦ
    have e : (s • B).liftBaseChange ℂ = s • B.liftBaseChange ℂ :=
      TensorProduct.AlgebraTensorModule.ext fun c μ => LinearMap.ext fun ν => by simp
    rw [e]
    exact fun u v e => h.form_injective (smul_right_injective _ hs0 e)
  obtain ⟨-, α₀, c₀, hs₀, hb₀, hα₀, hc₀⟩ := hD₀
  obtain ⟨hΦ', _, _, hs', hb'⟩ := hD
  have ht := hΦ'.symmInvariant.2
  obtain @⟨S', g₁, g₂, g₃, g₄, g₅, g₆, g₇, g₈, g₉, g₁₀⟩ := M'
  cases hs'
  obtain @⟨S, k₁, k₂, k₃, k₄, k₅, k₆, k₇, k₈, k₉, k₁₀⟩ := M
  cases hM
  let _ : MonoidalCategory (IsFormalRep G).FullSubcategory :=
    @MonoidalCategory.mk _ _ (TopologicallyFreeLieModule.IsDrinfeldCategory.monoidalStruct
      (isFormalRep_unit G) (isFormalRep_tensorObj G)
      (valueAt (s • LieAlgebra.casimirTensor κ) Φ)) g₁ g₂ g₃ g₄ g₅ g₆ g₇ g₈ g₉ g₁₀
  let _ : BraidedCategory (IsFormalRep G).FullSubcategory := b'
  let M₁ : MonoidalCategory (WeightRepresentation R (1 : (PowerSeries ℂ)ˣ)) :=
    @MonoidalCategory.mk _ _ (tensorStruct R 1 α) k₁ k₂ k₃ k₄ k₅ k₆ k₇ k₈ k₉ k₁₀
  let _ : BraidedCategory (WeightRepresentation R (1 : (PowerSeries ℂ)ˣ)) := b
  let _ : (h.toWeightFunctor hw).Braided := F
  have hF' : ∀ V W, Functor.LaxMonoidal.μ (h.toWeightFunctor hw) V W = (h.tensorIso hw V W).hom :=
    fun V W => eq_of_heq (hF V W)
  have hα : ∀ U V W, (α U V W).hom = (α₀ U V W).hom :=
    associator_eq_of_essSurj (M := M₁) (M' := M₀) rfl hs₀ (h.toWeightFunctor hw) fun U V W =>
      (associator_of_monoidal (h.toWeightFunctor hw) (h.tensorIso hw) hF' U V W).trans
        ((SeriesAssociator.isSeriesAssociator_iff h hw hs0 ht hΦ.isGroupLike.1 U V W _).1
          (hα₀ _ _ _)).symm
  have hc : ∀ V W, (β_ V W).hom = (c₀ V W).hom :=
    braiding_eq_of_essSurj (M := M₁) (M' := M₀) rfl hs₀ (fun _ _ => HEq.rfl) hb₀
      (h.toWeightFunctor hw) fun V W =>
        (braiding_of_braided (h.toWeightFunctor hw) (h.tensorIso hw) hF' V W).trans
          ((congrArg (fun u => (h.tensorIso hw V W).hom ≫ (h.toWeightFunctor hw).map u ≫
            (h.tensorIso hw W V).inv) (eq_of_heq (hb' V W))).trans
              ((ExpBraiding.isExpBraiding_iff h hw hs0 ht V W _).1 (hc₀ _ _)).symm)
  refine ⟨hΦ, α, fun V W => β_ V W, rfl, fun _ _ => HEq.rfl, fun U V W => ?_, fun V W => ?_⟩
  · rw [hα]
    exact hα₀ U V W
  · rw [hc]
    exact hc₀ V W

/-- **The Drinfeld category of weight representations.** Let `G` be a connected reductive group with
a maximal torus `T`, a root datum `R` on the character lattice and an invariant form, and let `M'`,
`b'` be the official Drinfeld category of the formal representations of `G` for the multiple `t` of
the Casimir tensor by `s` and for `Φ(ℏ t₁₂, ℏ t₂₃)`.  A braided monoidal structure `M`, `b` on the
weight representations of `R` that has the usual tensor product and unit is the Drinfeld category of
the form `s • B` and of `Φ` if and only if the functor from formal representations to weight
representations, with the identification of tensor products, is braided monoidal. -/
theorem isDrinfeldCategory_iff (hG : IsReductive G)
    (hconn : @IsConnected (GL n ℂ) (zariskiTopology n ℂ) (G : Set (GL n ℂ)))
    (hT : IsMaximalTorus G T) {R : Canon.RootDatum D (characterLattice G T)}
    {B : characterLattice G T →ₗ[ℤ] characterLattice G T →ₗ[ℤ] ℂ}
    (h : IsGroupMatch G T κ R B (characterLattice G T).subtype Ψ) {s : ℂ} (hs0 : s ≠ 0)
    {Φ : FreeSeries ℂ (Fin 2)} (hΦ : Canon.FiniteType.IsDrinfeldSeries Φ)
    (M' : MonoidalCategory (IsFormalRep G).FullSubcategory)
    (b' : @BraidedCategory (IsFormalRep G).FullSubcategory _ M')
    (hD : @TopologicallyFreeLieModule.IsDrinfeldCategory _ _ _ _ _ (IsFormalRep G) _
      (s • LieAlgebra.casimirTensor κ) (valueAt (s • LieAlgebra.casimirTensor κ) Φ) M' b')
    (M : MonoidalCategory (WeightRepresentation R (1 : (PowerSeries ℂ)ˣ)))
    (b : @BraidedCategory (WeightRepresentation R (1 : (PowerSeries ℂ)ˣ)) _ M)
    {α : ∀ U V W : WeightRepresentation R (1 : (PowerSeries ℂ)ˣ),
      tensor (tensor U V) W ≅ tensor U (tensor V W)}
    (hM : M.toMonoidalCategoryStruct = tensorStruct R 1 α) :
    Canon.WeightRepresentation.IsDrinfeldCategory (s • B) Φ M b ↔
      ∃ F : @Functor.Braided _ _ M' b' _ _ M b
          (h.toWeightFunctor (isWeightDiagonal_classicalAction hT)), ∀ V W,
        HEq (@Functor.LaxMonoidal.μ _ _ M' _ _ M
          (h.toWeightFunctor (isWeightDiagonal_classicalAction hT)) F.toMonoidal.toLaxMonoidal V W)
            (h.tensorIso (isWeightDiagonal_classicalAction hT) V W).hom :=
  have := h.toWeightFunctor_essSurj (isWeightDiagonal_classicalAction hT) fun _ _ _ _ σ hσ =>
    exists_isDifferential_of_isWeightDiagonal hG hconn hT σ hσ
  isDrinfeldCategory_iff_of_essSurj h _ hs0 hΦ M' b' hD M b hM

end Published3.Links.WeightDrinfeldCategory
