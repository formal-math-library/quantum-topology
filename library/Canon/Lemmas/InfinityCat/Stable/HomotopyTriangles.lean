import Canon.InfinityFoundations.StableHomotopyCategory
import Canon.Lemmas.Algebra.Homology.MappingConeShortExact
import Canon.Lemmas.InfinityCat.Limits.PullbackSquareFactor
import Canon.Lemmas.InfinityCat.Stable.Additive.Biproduct
import Canon.Lemmas.InfinityCat.Stable.SquareRecorner
import Canon.Lemmas.InfinityCat.Stable.SuspensionTarget

/-!
# Functors from a derived category to a stable homotopy category

Let `Φ` be a functor from the derived category of an abelian category to the homotopy category of
a stable ∞-category `C` which preserves zero objects and sends every short exact sequence of
complexes to a bicartesian square of `C` with a zero lower left corner. Then `Φ` is additive, sends
distinguished triangles to sequences of morphisms which are exact in the middle, and inverts the
shift into suspension on objects.

## Main results

* `InfinityCat.BicartesianOnShortExact`.
* `InfinityCat.BicartesianOnShortExact.exists_comp_map_mor₁_eq`.
* `InfinityCat.BicartesianOnShortExact.additive`.
* `InfinityCat.BicartesianOnShortExact.nonempty_shift_iso`.
-/

universe w v u u'

open CategoryTheory Limits Pretriangulated SSet MonoidalCategory Opposite Simplicial
open InfinityFoundations ZeroObject

noncomputable section

namespace InfinityCat

open Truncated.HomotopyCategory (homMk)

/-- Exactness in the middle passes along isomorphisms of the objects. -/
theorem exists_comp_eq_of_iso {D : Type*} [Category D] [Preadditive D] {a b c a' b' c' : D}
    {f : a ⟶ b} {g : b ⟶ c} {f' : a' ⟶ b'} {g' : b' ⟶ c'} (e₁ : a ≅ a') (e₂ : b ≅ b')
    (e₃ : c ≅ c') (hf : f ≫ e₂.hom = e₁.hom ≫ f') (hg : g ≫ e₃.hom = e₂.hom ≫ g')
    (H : ∀ (x : D) (h : x ⟶ b), h ≫ g = 0 → ∃ k, k ≫ f = h)
    {x : D} (h : x ⟶ b') (w : h ≫ g' = 0) : ∃ k, k ≫ f' = h := by
  obtain ⟨k, hk⟩ := H x (h ≫ e₂.inv) (by
    rw [← cancel_mono e₃.hom, Category.assoc, Category.assoc, hg, e₂.inv_hom_id_assoc, w,
      zero_comp])
  exact ⟨k ≫ e₁.hom, by rw [Category.assoc, ← hf, reassoc_of% hk, e₂.inv_hom_id, Category.comp_id]⟩

variable {A : Type u'} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A] {C : SSet.{u}}
  {Φ : DerivedCategory A ⥤ hoFunctor.obj C}

/-- `Φ` sends the short exact sequences of complexes to bicartesian squares of `C` with a zero
lower left corner. -/
def BicartesianOnShortExact (Φ : DerivedCategory A ⥤ hoFunctor.obj C) : Prop :=
  ∀ S : ShortComplex (CochainComplex A ℤ), S.ShortExact →
    ∃ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C,
      IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) ∧
      IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) ∧
      IsZeroVertex C (z.app _ (unitSquareVertex 0 1)) ∧
      ∃ (e₁ : hoObj (z.app _ (unitSquareVertex 0 0)) ≅ Φ.obj (DerivedCategory.Q.obj S.X₁))
        (e₂ : hoObj (z.app _ (unitSquareVertex 1 0)) ≅ Φ.obj (DerivedCategory.Q.obj S.X₂))
        (e₃ : hoObj (z.app _ (unitSquareVertex 1 1)) ≅ Φ.obj (DerivedCategory.Q.obj S.X₃)),
        homMk ((unitSquareEdge 0 0 1 0).map z).toTruncated ≫ e₂.hom =
            e₁.hom ≫ Φ.map (DerivedCategory.Q.map S.f) ∧
          homMk ((unitSquareEdge 1 0 1 1).map z).toTruncated ≫ e₃.hom =
            e₂.hom ≫ Φ.map (DerivedCategory.Q.map S.g)

namespace BicartesianOnShortExact

variable [Quasicategory C] [Preadditive (hoFunctor.obj C)]

/-- The images of a short exact sequence are exact in the middle. -/
theorem exists_comp_map_f_eq (hsq : BicartesianOnShortExact Φ)
    {S : ShortComplex (CochainComplex A ℤ)} (hS : S.ShortExact) {X : hoFunctor.obj C}
    (h : X ⟶ Φ.obj (DerivedCategory.Q.obj S.X₂))
    (w : h ≫ Φ.map (DerivedCategory.Q.map S.g) = 0) :
    ∃ k, k ≫ Φ.map (DerivedCategory.Q.map S.f) = h := by
  obtain ⟨z, hpb, -, -, e₁, e₂, e₃, hf, hg⟩ := hsq S hS
  refine exists_comp_eq_of_iso e₁ e₂ e₃ hf hg (fun Y a ha => ?_) h w
  obtain ⟨y, rfl⟩ : ∃ y, hoObj y = Y := ⟨Y.as.as, rfl⟩
  exact (exists_comp_top_eq_iff hpb a).2 ⟨0, ha.trans zero_comp.symm⟩

/-- **The images of a distinguished triangle are exact in the middle.** -/
theorem exists_comp_map_mor₁_eq (hsq : BicartesianOnShortExact Φ)
    {T : Triangle (DerivedCategory A)} (hT : T ∈ distTriang _) {X : hoFunctor.obj C}
    (h : X ⟶ Φ.obj T.obj₂) (w : h ≫ Φ.map T.mor₂ = 0) : ∃ k, k ≫ Φ.map T.mor₁ = h := by
  obtain ⟨K, L, φ, e₁, e₂, e₃, h₁, h₂⟩ := DerivedCategory.exists_coneShortComplex_iso hT
  obtain ⟨k, hk⟩ := hsq.exists_comp_map_f_eq
    (CochainComplex.mappingCone.shortExact_coneShortComplex φ) (h ≫ Φ.map e₂.hom) (by
      refine (Category.assoc _ _ _).trans ((congrArg (h ≫ ·)
        ((Φ.map_comp _ _).symm.trans ((congrArg Φ.map h₂).symm.trans (Φ.map_comp _ _)))).trans ?_)
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) w).trans zero_comp))
  refine ⟨k ≫ Φ.map e₁.inv, ?_⟩
  rw [← cancel_mono (Φ.map e₂.hom), ← hk, Category.assoc, Category.assoc, ← Φ.map_comp,
    ← Φ.map_comp, h₁, e₁.inv_hom_id_assoc]

/-- **`Φ` is additive.** -/
theorem additive (hC : IsStableCategory C) (hz : ∀ z, IsZero z → IsZero (Φ.obj z))
    (hsq : BicartesianOnShortExact Φ) : Φ.Additive := by
  have := hasBinaryBiproducts_hoFunctor hC
  have : Φ.PreservesZeroMorphisms := ⟨fun X Y => by
    rw [show (0 : X ⟶ Y) = (0 : X ⟶ 0) ≫ (0 : (0 : DerivedCategory A) ⟶ Y) from zero_comp.symm,
      Φ.map_comp, (hz _ (isZero_zero _)).eq_of_tgt (Φ.map (0 : X ⟶ 0)) 0, zero_comp]⟩
  have hmono (X Y : DerivedCategory A) : Mono (Φ.biprodComparison X Y) := by
    refine Preadditive.mono_of_cancel_zero _ fun h hh => ?_
    have h₁ : h ≫ Φ.map biprod.fst = 0 := by
      rw [← Functor.biprodComparison_fst, ← Category.assoc, hh, zero_comp]
    have h₂ : h ≫ Φ.map biprod.snd = 0 := by
      rw [← Functor.biprodComparison_snd, ← Category.assoc, hh, zero_comp]
    obtain ⟨k, hk⟩ : ∃ k : _ ⟶ Φ.obj X, k ≫ Φ.map biprod.inl = h :=
      hsq.exists_comp_map_mor₁_eq (binaryBiproductTriangle_distinguished X Y) h h₂
    rw [← hk] at h₁ ⊢
    rw [Category.assoc, ← Φ.map_comp, biprod.inl_fst, Φ.map_id, Category.comp_id] at h₁
    rw [h₁, zero_comp]
  have : PreservesBinaryBiproducts Φ := ⟨fun {X Y} =>
    have := hmono X Y
    preservesBinaryBiproduct_of_mono_biprodComparison Φ⟩
  exact Φ.additive_of_preservesBinaryBiproducts

variable [HasShift (hoFunctor.obj C) ℤ]

omit [Preadditive (hoFunctor.obj C)] in
/-- **`Φ` takes the inverse shift to a desuspension**: the suspension of `Φ (Y⟦-1⟧)` is `Φ Y`. -/
theorem nonempty_shift_iso (hC : IsStableCategory C) (hz : ∀ z, IsZero z → IsZero (Φ.obj z))
    (hsq : BicartesianOnShortExact Φ)
    (φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ))) (Y : DerivedCategory A) :
    Nonempty ((Φ.obj (Y⟦(-1 : ℤ)⟧))⟦(1 : ℤ)⟧ ≅ Φ.obj Y) := by
  let K := DerivedCategory.Q.objPreimage (Y⟦(-1 : ℤ)⟧)
  let i : DerivedCategory.Q.obj K ≅ Y⟦(-1 : ℤ)⟧ := DerivedCategory.Q.objObjPreimageIso _
  obtain ⟨z, -, hpo, h₀, e₀, e₁, e₂, -, -⟩ :=
    hsq _ (CochainComplex.mappingCone.shortExact_coneShortComplex (𝟙 K))
  obtain ⟨o, ho⟩ := hC.exists_zero
  have h₁ : IsZeroVertex C (z.app _ (unitSquareVertex 1 0)) := isZeroVertex_of_iso
    ((isZero_hoObj ho).iso (hz _ (DerivedCategory.isZero_Q_obj_mappingCone_id K)) ≪≫ e₁.symm) ho
  have hmem : diagramVertex z ∈ (suspensionDiagrams C).obj (op ⦋0⦌) := by
    rw [mem_suspensionDiagrams_iff, homOfVertex_diagramVertex_eq]
    exact ⟨⟨h₀, hpo⟩, h₁⟩
  let s : (hoObj (z.app _ (unitSquareVertex 0 0)))⟦(1 : ℤ)⟧ ≅
      hoObj (z.app _ (unitSquareVertex 1 1)) :=
    (shiftFunctor _ (1 : ℤ)).mapIso
      (eqToIso (congrArg hoObj (value_app_diagramVertex z (unitSquareVertex 0 0))).symm) ≪≫
      φ.app (hoObj (X := (suspensionDiagrams C : SSet.{u})) ⟨_, hmem⟩) ≪≫
      eqToIso (congrArg hoObj (value_app_diagramVertex z (unitSquareVertex 1 1)))
  exact ⟨(shiftFunctor _ (1 : ℤ)).mapIso (Φ.mapIso i.symm ≪≫ e₀.symm) ≪≫ s ≪≫
    e₂ ≪≫ Φ.mapIso ((DerivedCategory.Q.commShiftIso (1 : ℤ)).app K ≪≫
      (shiftFunctor _ (1 : ℤ)).mapIso i ≪≫
      (shiftEquiv (DerivedCategory A) (1 : ℤ)).counitIso.app Y)⟩

end BicartesianOnShortExact

end InfinityCat
