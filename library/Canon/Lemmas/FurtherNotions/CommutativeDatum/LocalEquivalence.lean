/-
The bimodules with crossings of the datum of a commutative algebra are its local modules.
-/
import Canon.Lemmas.FurtherTheory.Orbifold.Uniqueness
import Canon.Lemmas.Links.LocalModule.LaxLift
import Canon.Lemmas.FurtherNotions.CommutativeDatum.CrossingForm

/-!
# The bimodules with crossings of a commutative algebra

For the orbifold datum of a commutative algebra `A` the category `C_A` is the category of local
modules over `A`.

## Main definitions

* `FurtherNotions.CommutativeDatum.localFunctor`: the functor from `C_A` to local modules.
-/

universe w v u

noncomputable section

namespace FurtherNotions.CommutativeDatum

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT TensorCat
  SpecialOrbifoldDatum Limits

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] [IsCommMonObj A] {θ : 𝟭 C ≅ 𝟭 C} {k : Type w}
  [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (hk : ∃ e : k ≃* End (𝟙_ C), ∀ c, e c = c • 1) (hθ : IsRibbon θ)
  (hs : IsSymmetricAlgebra A θ ε[A]) (hA : Δ[A] ≫ μ[A] = 𝟙 A)

omit [RightRigidCategory C] [IsCommMonObj A] [Preadditive C] [MonoidalPreadditive C] in
/-- A map of local modules commutes with the crossings. -/
theorem crossing_naturality {M N : LocalMod A} (f : M ⟶ N) :
    f.1 ▷ A ≫ crossing N = crossing M ≫ A ◁ f.1 := by
  have h := coLeft_natural (l := leftAct M) (l' := leftAct N) (f := f.1) (LocalMod.hom_lact f).symm
  rw [crossing, crossing, ← reassoc_of% f.2, Category.assoc]
  exact congrArg (M.act ≫ ·) h

omit [BraidedCategory C] [RightRigidCategory C] [IsCommMonObj A] [Preadditive C]
  [MonoidalPreadditive C] in
/-- A linear map out of the algebra, from its value at the unit. -/
theorem one_act_of_linear {Z : C} (P : BimoduleStructure A A Z) {e : A ⟶ Z}
    (h : e ▷ A ≫ P.actRight = μ[A] ≫ e) : (λ_ A).inv ≫ (η[A] ≫ e) ▷ A ≫ P.actRight = e := by
  rw [comp_whiskerRight_assoc, h, MonObj.one_mul_assoc, Iso.inv_hom_id_assoc]

/-- The functor from the bimodules with crossings of the datum of `A` to local modules. -/
def localFunctor : (datum A hk hθ hs hA).CrossingObject ⥤ LocalMod A where
  obj := toLocal
  map f := ⟨f.1, f.2.2.1.symm⟩

instance : (localFunctor hk hθ hs hA).Faithful where
  map_injective {X Y} f g h := by
    have h' : ((localFunctor hk hθ hs hA).map f).1 = ((localFunctor hk hθ hs hA).map g).1 :=
      congrArg Subtype.val h
    exact Subtype.ext h'

instance : (localFunctor hk hθ hs hA).Full where
  map_surjective {X Y} f := by
    change toLocal X ⟶ toLocal Y at f
    refine ⟨⟨f.1, ?_, f.2.symm, fun i => ?_⟩, rfl⟩
    · have h := LocalMod.hom_lact f
      rw [braiding_actRight, braiding_actRight] at h
      exact h.symm
    · have h := crossing_naturality f
      rw [← tauOf_eq X i, ← tauOf_eq Y i] at h
      exact h

instance : (localFunctor hk hθ hs hA).EssSurj where
  mem_essImage M := ⟨localObject hk hθ hs hA M, ⟨Iso.refl _⟩⟩

instance : (localFunctor hk hθ hs hA).IsEquivalence where

section Canonical

variable {hk hθ hs hA} [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  [MonoidalCategory (datum A hk hθ hs hA).CrossingObject]
  [BraidedCategory (datum A hk hθ hs hA).CrossingObject]
  [RightRigidCategory (datum A hk hθ hs hA).CrossingObject]
  {θ' : 𝟭 (datum A hk hθ hs hA).CrossingObject ≅ 𝟭 (datum A hk hθ hs hA).CrossingObject}
  {L : (CrossingObject.forget (datum A hk hθ hs hA)).LaxMonoidal}

/-- The underlying object of the local module of a bimodule with crossings, as a lax monoidal
functor. -/
@[reducible]
def laxMonoidal (L : (CrossingObject.forget (datum A hk hθ hs hA)).LaxMonoidal) :
    (localFunctor hk hθ hs hA ⋙ LocalMod.forget A).LaxMonoidal := L

omit [MonoidalPreadditive C] [MonoidalLinear k C]
  [MonoidalCategory (datum A hk hθ hs hA).CrossingObject]
  [BraidedCategory (datum A hk hθ hs hA).CrossingObject]
  [RightRigidCategory (datum A hk hθ hs hA).CrossingObject] in
/-- The universal balanced maps of bimodules are those of local modules. -/
theorem exists_comp_eq_tensorπ {X Y Z : (datum A hk hθ hs hA).CrossingObject}
    {q : X.X ⊗ Y.X ⟶ Z.X} (hq : X.bimodule.IsTensorOver Y.bimodule Z.bimodule q) :
    Epi q ∧ ∃ g : Z.X ⟶ (toLocal X ⊗ toLocal Y).X,
      q ≫ g = LocalMod.tensorπ (toLocal X) (toLocal Y) := by
  obtain ⟨hu⟩ := hq.isCoequalizer
  refine ⟨⟨fun a b h => Cofork.IsColimit.hom_ext hu h⟩, ?_⟩
  have h := LocalMod.tensorπ_condition (toLocal X) (toLocal Y)
  rw [braiding_actRight] at h
  obtain ⟨g, hg⟩ := Cofork.IsColimit.desc' hu (LocalMod.tensorπ (toLocal X) (toLocal Y))
    (h.trans (Category.assoc _ _ _).symm)
  exact ⟨g, hg⟩

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
open Published.LocalModule in
/-- The tensor product of bimodules with crossings is that of local modules. -/
theorem isLaxLift (hL : (datum A hk hθ hs hA).IsCanonicalStructure θ' L) :
    letI := laxMonoidal L
    IsLaxLift (localFunctor hk hθ hs hA) := by
  let := laxMonoidal L
  refine IsLaxLift.mk (fun X Y => ?_) (fun X Y => ?_) (fun X Y => ?_) ?_
  · refine ((hL.isTensorOver X Y).condition.trans (Category.assoc _ _ _)).trans ?_
    exact congrArg (fun l => (α_ X.X A Y.X).hom ≫ X.X ◁ l ≫
      compTensor (localFunctor hk hθ hs hA) X Y) (braiding_actRight Y).symm
  · exact (hL.isTensorOver X Y).right_compat
  · obtain ⟨hq, g, hg⟩ := exists_comp_eq_tensorπ (hL.isTensorOver X Y)
    have hp : Epi (compTensor (localFunctor hk hθ hs hA) X Y) := hq
    exact @isIso_of_epi C _ _ _ _ (LocalMod.tensorπ (toLocal X) (toLocal Y))
      (compTensor (localFunctor hk hθ hs hA) X Y) inferInstance hp _ _ (tensorπ_descTensor _ _) hg
  · obtain ⟨e, h₁, -, h₂, -⟩ := hL.unit
    let P := bimoduleOf (𝟙_ (datum A hk hθ hs hA).CrossingObject)
    have h : unitHom (localFunctor hk hθ hs hA) = e.hom :=
      (congrArg (fun z => (λ_ A).inv ≫ z ▷ A ≫ P.actRight) h₁.symm).trans (one_act_of_linear P h₂)
    rw [h]
    exact Iso.isIso_hom e

end Canonical

end FurtherNotions.CommutativeDatum
