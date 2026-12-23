/-
Retractions lifted to equivariant objects by averaging.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.LiftAdjoint
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.Semisimple
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.HomCategoryAdditive

/-!
# Retractions into equivariant objects

Conjugates of a module modification between underlying module transformations are module
modifications, so their average over the group is one between the lifts. A retraction of the unit
of an ambidextrous adjunction of underlying transformations thus gives one of the lifted unit.

* `HigherFusion.Reduction.ModuleMerge.exists_retraction_lift`: the lifted retraction.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w v u t

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Reduction

open ModuleTwoFunctor

namespace Pointed

variable {M : Type u} [Bicategory.{w, v} M] {K : Type} {T : K → M ⥤ᵖ M} {X Y Z : Pointed T}
  {i : K}

/-- Commuting legs between squares stay so after a 1-morphism on the left. -/
theorem legsComm_whiskerLeft (f : X ⟶ Y) {g g' : Y ⟶ Z} {γ δ : g.hom ⟶ g'.hom}
    (h : LegsComm (g.sq i) (g'.sq i) γ ((T i).map₂ δ)) :
    LegsComm ((f ≫ g).sq i) ((f ≫ g').sq i) (f.hom ◁ γ) ((T i).map₂ (f.hom ◁ δ)) := by
  have h' := (LegsComm.refl (f.sq i)).sqVPaste h
  simp only [id_whiskerRight, Category.id_comp] at h'
  refine legsComm_congr_right h' _ _ ?_
  simp [(T i).map₂_whisker_left]

/-- Commuting legs between squares stay so after a 1-morphism on the right. -/
theorem legsComm_whiskerRight {g g' : X ⟶ Y} {γ δ : g.hom ⟶ g'.hom}
    (h : LegsComm (g.sq i) (g'.sq i) γ ((T i).map₂ δ)) (f : Y ⟶ Z) :
    LegsComm ((g ≫ f).sq i) ((g' ≫ f).sq i) (γ ▷ f.hom) ((T i).map₂ (δ ▷ f.hom)) := by
  have h' := h.sqVPaste (LegsComm.refl (f.sq i))
  simp only [whiskerLeft_id, Category.comp_id] at h'
  refine legsComm_congr_right h' _ _ ?_
  simp [(T i).map₂_whisker_right]

/-- Commuting legs between squares compose. -/
theorem legsComm_comp {g g' g'' : X ⟶ Y} {γ δ : g.hom ⟶ g'.hom} {γ' δ' : g'.hom ⟶ g''.hom}
    (h : LegsComm (g.sq i) (g'.sq i) γ ((T i).map₂ δ))
    (h' : LegsComm (g'.sq i) (g''.sq i) γ' ((T i).map₂ δ')) :
    LegsComm (g.sq i) (g''.sq i) (γ ≫ γ') ((T i).map₂ (δ ≫ δ')) := by
  rw [(T i).map₂_comp]
  exact h.comp h'

end Pointed

namespace MergeData.Equivariant

variable {M : Type u} [Bicategory.{w, v} M] {k : Type t} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, CategoryTheory.Linear k (a ⟶ b)]
  [LocallyLinear k M] {K : Type} [Group K] [Fintype K] {D : MergeData K M}
  [∀ g, (D.T g).IsLinear k] {a b : D.Equivariant} (hb : ∀ g, Bicategory.IsEquivalence (b.pt g))

/-- The value of an average. -/
theorem average_apply (f f' : a ⟶ b) (γ : f.1.hom ⟶ f'.1.hom) :
    average (k := k) hb f f' γ =
      (Fintype.card K : k)⁻¹ • ∑ g, conj (k := k) hb f f' g γ := by
  simp only [average, LinearMap.smul_apply, LinearMap.sum_apply]

/-- A composite with an average whose composites with all conjugates agree. -/
theorem comp_average (hK : (Fintype.card K : k) ≠ 0) {f f' : a ⟶ b} {x : a.obj ⟶ b.obj}
    {η : x ⟶ f.1.hom} {γ : f.1.hom ⟶ f'.1.hom} {c : x ⟶ f'.1.hom}
    (h : ∀ g, η ≫ conj (k := k) hb f f' g γ = c) : η ≫ average (k := k) hb f f' γ = c := by
  rw [average_apply, CategoryTheory.Linear.comp_smul, Preadditive.comp_sum,
    Finset.sum_congr rfl fun g _ ↦ h g, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ hK, one_smul]

end MergeData.Equivariant

namespace ModuleMerge

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u} [Bicategory.{w, v} M] {A : ModuleTwoCategory MC M}
  {N : Type u₂} [Bicategory.{w₂, v₂} N] {B : ModuleTwoCategory MC N}
  {k : Type t} [Field k] [∀ a b : C, Preadditive (a ⟶ b)]
  [∀ a b : C, CategoryTheory.Linear k (a ⟶ b)] [∀ a b : M, Preadditive (a ⟶ b)]
  [∀ a b : M, CategoryTheory.Linear k (a ⟶ b)] [LocallyLinear k M] [A.IsLinear k]
  {K : Type} [Group K] [Fintype K] {W : ModuleMerge A K} [∀ g, (W.mergeData.T g).IsLinear k]
  {G G' : ModuleTwoFunctor B W.equivariantModule} {θ θ' : G ⟶ G'}

open MergeData.Equivariant

omit [Fintype K] [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, CategoryTheory.Linear k (a ⟶ b)]
  [A.IsLinear k] in
/-- Conjugates of a module modification of underlying transformations form one. -/
theorem exists_conjModification (Γ : underlyingTransformation θ ⟶ underlyingTransformation θ')
    (g : K) : ∃ Δ : underlyingTransformation θ ⟶ underlyingTransformation θ', ∀ X,
      Δ.1.as.app X = conj (k := k) (G'.obj X).pt_isEquivalence (θ.trans.app X) (θ'.trans.app X) g
        (Γ.1.as.app X) := by
  have L (X : N) := legsComm_legsPreimage ((G'.obj X).pt_isEquivalence g)
    ((θ.trans.app X).1.sq g) ((θ'.trans.app X).1.sq g) ((W.F g).map₂ (Γ.1.as.app X))
  refine ⟨⟨{ as :=
    { app := fun X ↦ conj (k := k) (G'.obj X).pt_isEquivalence (θ.trans.app X) (θ'.trans.app X) g
        (Γ.1.as.app X)
      naturality := fun {X Y} f ↦ ?_ } }, fun c X ↦ ?_⟩, fun X ↦ rfl⟩
  · refine legsComm_unique ((G'.obj Y).pt_isEquivalence g)
      (Pointed.legsComm_comp (Pointed.legsComm_whiskerLeft (G.map f).1 (L Y))
        ((θ'.trans.naturality f).hom.2 g)) ?_
    have h := Pointed.legsComm_comp ((θ.trans.naturality f).hom.2 g)
      (Pointed.legsComm_whiskerRight (L X) (G'.map f).1)
    exact (congrArg (fun z ↦ LegsComm _ _ _ ((W.F g).map₂ z)) (Γ.1.as.naturality f)).mpr h
  · refine legsComm_unique ((G'.obj (B.actObj c X)).pt_isEquivalence g)
      (Pointed.legsComm_comp (Pointed.legsComm_whiskerLeft (G.χApp c X).1 (L (B.actObj c X)))
        ((θ'.comparison c X).hom.2 g)) ?_
    have hA : LegsComm ((W.actPointed (𝟙 c) (θ.trans.app X).1).sq g)
        ((W.actPointed (𝟙 c) (θ'.trans.app X).1).sq g)
        (A.actHom₂ (𝟙 (𝟙 c)) (conj (k := k) (G'.obj X).pt_isEquivalence (θ.trans.app X)
          (θ'.trans.app X) g (Γ.1.as.app X)))
        ((W.F g).map₂ (A.actHom₂ (𝟙 (𝟙 c)) (Γ.1.as.app X))) :=
      sqPaste2_legs (actNat_legsComm (𝟙 (𝟙 c)) (L X))
        ((W.F g).χ.naturality_naturality
          (f := 𝟙 c ×ₘ (θ.trans.app X).1.hom) (g := 𝟙 c ×ₘ (θ'.trans.app X).1.hom)
          (𝟙 (𝟙 c) ×ₘ Γ.1.as.app X))
    have h := Pointed.legsComm_comp ((θ.comparison c X).hom.2 g)
      (Pointed.legsComm_whiskerRight hA (G'.χApp c X).1)
    exact (congrArg (fun z ↦ LegsComm _ _ _ ((W.F g).map₂ z)) (Γ.2 c X)).mpr h

/-- The average of a module modification of underlying transformations lifts. -/
theorem exists_averageModification
    (Γ : underlyingTransformation θ ⟶ underlyingTransformation θ') :
    ∃ Δ : θ ⟶ θ', ∀ X, (Δ.1.as.app X).1 = average (k := k) (G'.obj X).pt_isEquivalence
      (θ.trans.app X) (θ'.trans.app X) (Γ.1.as.app X) := by
  let := ModuleTwoFunctor.homPreadditive k B A (underlying G) (underlying G')
  let := ModuleTwoFunctor.homLinear k B A (underlying G) (underlying G')
  choose Δ hΔ using exists_conjModification (k := k) Γ
  let S : underlyingTransformation θ ⟶ underlyingTransformation θ' :=
    (Fintype.card K : k)⁻¹ • ∑ g, Δ g
  let app (X : N) := average (k := k) (G'.obj X).pt_isEquivalence
    (θ.trans.app X) (θ'.trans.app X) (Γ.1.as.app X)
  have hS (X : N) : S.1.as.app X = app X := by
    refine Eq.trans ?_ (average_apply (G'.obj X).pt_isEquivalence _ _ _).symm
    refine congrArg ((Fintype.card K : k)⁻¹ • ·) ((map_sum (AddMonoidHom.mk'
      (fun Γ : underlyingTransformation θ ⟶ underlyingTransformation θ' ↦ Γ.1.as.app X)
      fun _ _ ↦ rfl) Δ Finset.univ).trans ?_)
    exact Finset.sum_congr rfl fun g _ ↦ hΔ g X
  refine ⟨liftModification (fun X ↦ ⟨app X, isCompat_average _ _ _ _⟩) (fun {X Y} f ↦ ?_)
    (fun c X ↦ ?_), fun X ↦ rfl⟩
  · dsimp only
    rw [← hS, ← hS]
    exact S.1.as.naturality f
  · dsimp only
    rw [← hS, ← hS]
    exact S.2 c X

/-- **A retraction of the unit of an ambidextrous adjunction lifts.** -/
theorem exists_retraction_lift (hK : (Fintype.card K : k) ≠ 0) (θ : G ⟶ G')
    {φ₀ : underlying G' ⟶ underlying G} (adj : underlyingTransformation θ ⊣ φ₀)
    (adj' : φ₀ ⊣ underlyingTransformation θ) (ρ : underlyingTransformation θ ≫ φ₀ ⟶ 𝟙 _)
    (hρ : adj.unit ≫ ρ = 𝟙 _) :
    ∃ φ : G' ⟶ G, HasAdjoints θ ∧ HasAdjoints φ ∧ Nonempty (Retract (𝟙 G) (θ ≫ φ)) ∧
      ∀ X, (φ.trans.app X).1.hom = φ₀.trans.app X := by
  let φ := rightAdjointLift θ adj
  let a := rightAdjunctionLift θ adj
  obtain ⟨Δ, hΔ⟩ := exists_averageModification (k := k) (θ := θ ≫ φ) (θ' := 𝟙 G) ρ
  refine ⟨φ, (hasAdjoints_lift θ adj adj').1, (hasAdjoints_lift θ adj adj').2,
    ⟨⟨a.unit, Δ, modification_ext fun X ↦ Pointed.hom₂_ext ?_⟩⟩, fun X ↦ rfl⟩
  change adj.unit.1.as.app X ≫ (Δ.1.as.app X).1 = 𝟙 _
  have hconj (g : K) : adj.unit.1.as.app X ≫ conj (k := k) (G.obj X).pt_isEquivalence
      ((θ ≫ φ).trans.app X) ((𝟙 G : G ⟶ G).trans.app X) g (ρ.1.as.app X) = 𝟙 _ := by
    refine legsComm_unique ((G.obj X).pt_isEquivalence g)
      (Pointed.legsComm_comp ((a.unit.1.as.app X).2 g)
        (legsComm_legsPreimage ((G.obj X).pt_isEquivalence g) _ _ _)) ?_
    exact (congrArg (fun z ↦ LegsComm _ _ _ ((W.F g).map₂ z))
      (congrArg (fun Γ ↦ Γ.1.as.app X) hρ)).mpr
        ((𝟙 ((𝟙 G : G ⟶ G).trans.app X).1 : _ ⟶ _).2 g)
  rw [hΔ X]
  exact comp_average (G.obj X).pt_isEquivalence hK (f := (θ ≫ φ).trans.app X)
    (f' := (𝟙 G : G ⟶ G).trans.app X) (x := 𝟙 (G.obj X).obj) (η := adj.unit.1.as.app X)
    (γ := ρ.1.as.app X) (c := 𝟙 _) hconj

end ModuleMerge

end HigherFusion.Reduction
