/-
The super fibre functor of a symmetric fusion category.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Deligne.Anisotropic
import Canon.Lemmas.FurtherProofs.EmergentFermions.Deligne.FreeModules
import Canon.Lemmas.TensorCat.FaithfulOfFusion
import Canon.Lemmas.TensorCat.GroupTheoretical.CentralAlgebra
import Canon.Lemmas.TensorCat.GroupTheoretical.TrivializedPointed

/-!
# Symmetric fusion categories have a super fibre functor

* `FurtherProofs.EmergentFermions.exists_isSuperFibre`: the theorem of Deligne for symmetric
  fusion categories over an algebraically closed field of characteristic zero.
-/

open CategoryTheory MonoidalCategory TensorCat Limits CategoryTheory.Semisimple
open scoped CategoryTheory.Obj

universe w v u

namespace FurtherProofs.EmergentFermions

/-- The value of an endomorphism of the identity functor at a direct sum. -/
theorem sum_app_eq {S : Type u} [Category.{v} S] [Preadditive S] (π : 𝟭 S ⟶ 𝟭 S) {I : Type w}
    {X : I → S} {W : S} (D : Decomposition X W) :
    ∑ j, D.π j ≫ π.app (X (D.idx j)) ≫ D.ι j = π.app W := by
  have h : ∀ j, D.π j ≫ π.app (X (D.idx j)) ≫ D.ι j = D.π j ≫ D.ι j ≫ π.app W := fun j =>
    congrArg (D.π j ≫ ·) (π.naturality (D.ι j)).symm
  rw [Finset.sum_congr rfl fun j _ => h j]
  exact D.total_comp (π.app W)

variable (k : Type v) [Field k] [IsAlgClosed k] [CharZero k] {E : Type u} [Category.{v} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E] [IsFusion k E]

/-- **Every symmetric fusion category has a super fibre functor.** -/
theorem exists_isSuperFibre (hsym : ∀ X Y : E, Centralize X Y) :
    ∃ (V : E ⥤ ModuleCat.{v} k) (_ : V.Monoidal) (θ : 𝟭 E ⟶ 𝟭 E), IsSuperFibre k V θ := by
  obtain ⟨A, _, S, _, _, _, _, _, _, F, _, hA, _, _, hF, hFA, hani', -⟩ :=
    exists_anisotropic_functor.{v, u, v, u} k (E := E)
  have hS (X Y : S) : Centralize X Y := by
    obtain ⟨X', ⟨r⟩⟩ := hF X
    obtain ⟨Y', ⟨t⟩⟩ := hF Y
    exact ((((hsym X' Y').map F).of_retract r).symm.of_retract t).symm
  have hani (B : S) [MonObj B] (hB : IsCondensable k B) : Nonempty (B ≅ 𝟙_ S) :=
    hani' B hB fun Y => hS Y B
  obtain ⟨V, _, π, hV, hπ⟩ := exists_isSuperFibre_of_anisotropic k hS hani
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := S)
  have := IsMultitensor.monoidalLinear (k := k) (C := S)
  have := IsLocallyFinite.hasKernels k S
  have := IsLocallyFinite.hasKernels k E
  have := hV.isMonoidal
  have : Simple (𝟙_ S) := IsFusion.simple_unit k S
  have : F.Faithful := faithful_of_isFusion k F (id_nonzero (𝟙_ S))
  -- the parity of a simple object of `S`
  have hπ1 : ∀ X : S, Nonempty (X ≅ 𝟙_ S) → π.app X = 𝟙 X := fun X ⟨e⟩ => by
    have h1 : π.app (𝟙_ S) = 𝟙 _ :=
      (Category.id_comp _).symm.trans (NatTrans.IsMonoidal.unit (τ := π))
    have h2 : e.hom ≫ π.app (𝟙_ S) = π.app X ≫ e.hom := π.naturality e.hom
    rw [h1] at h2
    exact (cancel_mono e.hom).1 (h2.symm.trans ((Category.comp_id _).trans
      (Category.id_comp _).symm))
  -- the image of a simple object is even or odd
  have hsimple : ∀ X : E, Simple X → ∃ t : X ⟶ X, F.map t = π.app (F.obj X) := fun X _ => by
    obtain ⟨D⟩ := nonempty_decomposition_out k (F.obj X)
    by_cases hX : ∃ f : F.obj X ⟶ 𝟙_ S, f ≠ 0
    · obtain ⟨f, hf⟩ := hX
      have := IsLocallyFinite.finite_hom (k := k) (F.obj X) (𝟙_ S)
      have : Nontrivial (F.obj X ⟶ 𝟙_ S) := ⟨f, 0, hf⟩
      obtain ⟨g, hg⟩ : ∃ g : X ⟶ A, g ≠ 0 := by
        by_contra h
        have : Subsingleton (X ⟶ A) := ⟨fun a b => by
          rw [not_not.1 fun ha => h ⟨a, ha⟩, not_not.1 fun hb => h ⟨b, hb⟩]⟩
        exact (Module.finrank_pos (R := k) (M := F.obj X ⟶ 𝟙_ S)).ne'
          ((hFA X).symm.trans Module.finrank_zero_of_subsingleton)
      obtain ⟨r, hr⟩ := GroupTheoretical.exists_retraction_of_ne_zero k hg
      have : IsCommMonObj A := hA.1
      refine ⟨𝟙 X, ?_⟩
      rw [F.map_id, ← sum_app_eq π D, ← D.total]
      refine Finset.sum_congr rfl fun j _ => ?_
      have : Simple (D.idx j).out := SimpleClass.simple_out _
      by_cases hj : Nonempty ((D.idx j).out ≅ 𝟙_ S)
      · rw [hπ1 _ hj]
        exact congrArg (D.π j ≫ ·) (Category.id_comp _).symm
      · have h0 : D.ι j ≫ F.map g = 0 := hom_eq_zero_of_symmetric_of_anisotropic k hS hani
          (F.obj A) (GroupTheoretical.isSeparableAlgebra_obj F A hA.2.1) _ hj _
        have h1 : D.ι j = 0 := by
          rw [← Category.comp_id (D.ι j), ← F.map_id, ← hr, F.map_comp, ← Category.assoc, h0,
            zero_comp]
        rw [h1, comp_zero, comp_zero, comp_zero]
    · refine ⟨-𝟙 X, ?_⟩
      rw [F.map_neg, F.map_id, ← sum_app_eq π D, ← D.total, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : Nonempty ((D.idx j).out ≅ 𝟙_ S)
      · obtain ⟨e⟩ := hj
        have h1 : D.π j = 0 := by
          rw [← cancel_mono e.hom, zero_comp]
          exact not_not.1 fun h => hX ⟨_, h⟩
        rw [h1, zero_comp, zero_comp, neg_zero]
      · rw [hπ _ (SimpleClass.simple_out _) hj]
        exact ((congrArg (D.π j ≫ ·) ((Preadditive.neg_comp _ _).trans
          (congrArg Neg.neg (Category.id_comp _)))).trans (Preadditive.comp_neg _ _)).symm
  obtain ⟨θ, -, hθ⟩ := hV.comp F fun X => by
    obtain ⟨D⟩ := nonempty_decomposition_out k X
    choose t ht using fun j => hsimple (D.idx j).out (SimpleClass.simple_out _)
    refine ⟨∑ j, D.π j ≫ t j ≫ D.ι j, ?_⟩
    have h1 : ∀ j, F.map (D.π j ≫ t j ≫ D.ι j) = F.map (D.π j ≫ D.ι j) ≫ π.app (F.obj X) :=
      fun j => by
        rw [F.map_comp, F.map_comp, ht, F.map_comp, Category.assoc]
        exact congrArg (F.map (D.π j) ≫ ·) (π.naturality (F.map (D.ι j))).symm
    rw [F.map_sum, Finset.sum_congr rfl fun j _ => h1 j, ← Preadditive.sum_comp, ← F.map_sum,
      D.total, F.map_id]
    exact Category.id_comp _
  exact ⟨F ⋙ V, inferInstance, θ, hθ⟩

end FurtherProofs.EmergentFermions
