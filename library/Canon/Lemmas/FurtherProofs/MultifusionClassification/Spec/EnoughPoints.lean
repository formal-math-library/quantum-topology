/-
Symmetric multifusion categories have enough super fibre functors.
-/
import Canon.HigherFusion.FusionTwo.Classification.Spec
import Canon.Lemmas.CategoryTheory.ConstMonoidal
import Canon.Lemmas.FurtherProofs.EmergentFermions.Deligne.Anisotropic
import Canon.Lemmas.FurtherProofs.EmergentFermions.Deligne.FreeModules
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Spec.Corner
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Spec.Extension
import Canon.Lemmas.TensorCat.ComponentFusion
import Canon.Lemmas.TensorCat.FaithfulOfFusion
import Canon.Lemmas.TensorCat.WittGroup.SuperPresentation

/-!
# Symmetric multifusion categories have enough super fibre functors

* `FurtherProofs.MultifusionClassification.exists_braided_of_forall_iso_unit`: a fusion category
  whose simple objects are isomorphic to the unit has a braided functor to every additive braided
  category in which idempotents split.
* `FurtherProofs.MultifusionClassification.exists_braided_superVec`: a symmetric fusion category
  has a braided functor to super vector spaces.
* `FurtherProofs.MultifusionClassification.exists_superFiberFunctor_not_isZero`: some super fibre
  functor of a symmetric multifusion category is not zero at a given object that is not zero.
-/

universe w v u v₁ u₁

open CategoryTheory MonoidalCategory HigherFusion TensorCat Limits
open FurtherProofs.EmergentFermions

namespace FurtherProofs.MultifusionClassification

private theorem unit_tensorHom {D : Type u} [Category.{v} D] [MonoidalCategory D]
    (f g : 𝟙_ D ⟶ 𝟙_ D) : (λ_ (𝟙_ D)).inv ≫ (f ⊗ₘ g) ≫ (λ_ (𝟙_ D)).hom = g ≫ f := by
  rw [MonoidalCategory.tensorHom_def', Category.assoc, unitors_equal, rightUnitor_naturality,
    ← unitors_equal, leftUnitor_naturality_assoc, Iso.inv_hom_id_assoc]

/-- A fusion category whose simple objects are isomorphic to the unit has a braided functor to every
additive braided category in which idempotents split. -/
theorem exists_braided_of_forall_iso_unit (k : Type w) [Field k] [IsAlgClosed k] {S : Type u}
    [Category.{v} S] [Preadditive S] [Linear k S] [MonoidalCategory S] [BraidedCategory S]
    [IsFusion k S] (hS : ∀ X : S, Simple X → Nonempty (X ≅ 𝟙_ S)) (D : Type u₁) [Category.{v₁} D]
    [Preadditive D] [Linear k D] [MonoidalCategory D] [BraidedCategory D] [MonoidalPreadditive D]
    [MonoidalLinear k D] [HasFiniteBiproducts D] [IsIdempotentComplete D] :
    ∃ (G : S ⥤ D) (_ : G.Braided), G.Additive ∧ G.Linear k := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := S)
  have := IsMultitensor.monoidalLinear (k := k) (C := S)
  let _ := Functor.constUnitBraided (Discrete PUnit.{1}) (D := S)
  let _ := Functor.constUnitBraided (Discrete PUnit.{1}) (D := D)
  let π := (Functor.const (Discrete PUnit.{1})).obj (𝟙_ S)
  let ω := (Functor.const (Discrete PUnit.{1})).obj (𝟙_ D)
  let c : End (𝟙_ S) ≃ₐ[k] k := (AlgEquiv.ofBijective (Algebra.ofId k (End (𝟙_ S)))
    IsFusion.unit_end).symm
  let l : (𝟙_ S ⟶ 𝟙_ S) →ₗ[k] (𝟙_ D ⟶ 𝟙_ D) :=
    (Algebra.linearMap k (End (𝟙_ D))).comp c.toLinearMap
  have hl (f g : 𝟙_ S ⟶ 𝟙_ S) : l (f ≫ g) = l f ≫ l g :=
    (congrArg (algebraMap k (End (𝟙_ D)))
      (map_mul c (show End (𝟙_ S) from g) (show End (𝟙_ S) from f))).trans (map_mul _ _ _)
  have hl' : l (𝟙 _) = 𝟙 _ :=
    (congrArg (algebraMap k (End (𝟙_ D))) (map_one c)).trans (map_one _)
  let Φ : FamilyHom k π.obj ω.obj := ⟨fun _ _ => l, fun _ => hl', hl⟩
  have hg : RetractPres.Generates π.obj := fun Y => by
    obtain ⟨n, i, p, h⟩ := exists_sum_comp_eq_id_of_forall_iso_unit k hS Y
    exact ⟨n, fun _ => ⟨⟨⟩⟩, ⟨p, i, h⟩⟩
  obtain ⟨G, hG, h₁, h₂, -⟩ := exists_braided_extension (π := π) (ω := ω) Φ (fun _ => hl')
    (fun f g => (congrArg l (unit_tensorHom f g)).trans
      ((hl _ _).trans (unit_tensorHom (l f) (l g)).symm)) hg
  exact ⟨G, hG, h₁, h₂⟩

/-- A symmetric fusion category has a braided functor to super vector spaces. -/
theorem exists_braided_superVec (k : Type v) [Field k] [IsAlgClosed k] [CharZero k] {E : Type u}
    [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E]
    [IsFusion k E] (hsym : ∀ X Y : E, Centralize X Y) :
    ∃ (G : E ⥤ (SuperVec k).1) (_ : G.Braided), G.Additive ∧ G.Linear k := by
  obtain ⟨A, _, S, _, _, _, _, _, _, F, _, hA, _, _, hF, -, hani, -⟩ :=
    exists_anisotropic_functor.{v, u, v, u} k (E := E)
  have hS (X Y : S) : Centralize X Y := by
    obtain ⟨X', ⟨r⟩⟩ := hF X
    obtain ⟨Y', ⟨t⟩⟩ := hF Y
    exact ((((hsym X' Y').map F).of_retract r).symm.of_retract t).symm
  obtain h | h := forall_iso_unit_or_isBraidedEquivalent k hS
    fun B _ hB => hani B hB fun Y => hS Y B
  · have := SuperVec.isFusion k
    have := IsMultitensor.monoidalPreadditiveB (k := k) (C := (SuperVec k).1)
    have := IsMultitensor.monoidalLinear (k := k) (C := (SuperVec k).1)
    have := IsLocallyFinite.hasFiniteBiproducts k (SuperVec k).1
    have : IsIdempotentComplete (SuperVec k).1 :=
      SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite k
    obtain ⟨G, _, _, _⟩ := exists_braided_of_forall_iso_unit k h (SuperVec k).1
    exact ⟨F ⋙ G, inferInstance, inferInstance, inferInstance⟩
  · obtain ⟨G, _, hG, -⟩ := h.symm
    have := hG.additive
    have := hG.linear
    exact ⟨F ⋙ G, inferInstance, inferInstance, inferInstance⟩

/-- Some super fibre functor of a symmetric multifusion category is not zero at a given object that
is not zero. -/
theorem exists_superFiberFunctor_not_isZero {k : Type v} [Field k] [IsAlgClosed k] [CharZero k]
    {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
    [SymmetricCategory E] [IsMultifusion k E] {e : E} (he : ¬ IsZero e) :
    ∃ t : SuperFiberFunctor k E, ¬ IsZero (t.functor.obj e) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := E)
  have := IsMultitensor.monoidalLinear (k := k) (C := E)
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨u⟩⟩ := exists_bicone_simple k (𝟙_ E)
  obtain ⟨i, hi⟩ : ∃ i, ¬ IsZero (S i ⊗ e) := by
    by_contra! h
    have h1 : ∑ i, u.hom ≫ (b.π i ≫ b.ι i) ≫ u.inv = 𝟙 (𝟙_ E) := by
      rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, IsBilimit.total hb]
      simp
    have h2 : 𝟙 (𝟙_ E ⊗ e) = 0 := by
      rw [← id_whiskerRight, ← h1, sum_whiskerRight]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Category.assoc, ← Category.assoc, comp_whiskerRight,
        (h i).eq_of_tgt ((u.hom ≫ b.π i) ▷ e) 0, zero_comp]
    exact he (((IsZero.iff_id_eq_zero _).2 h2).of_iso (λ_ e).symm)
  obtain ⟨R⟩ : Nonempty (Retract (S i) (𝟙_ E)) := ⟨⟨b.ι i ≫ u.inv, u.hom ≫ b.π i, by simp⟩⟩
  have := isFusion_component k R (hS i)
  obtain ⟨F, _, _, _⟩ := exists_braided_superVec k (E := Corner R) fun X Y =>
    ObjectProperty.hom_ext _ (SymmetricCategory.symmetry X.obj Y.obj)
  have := SuperVec.isFusion k
  have : Simple (𝟙_ (SuperVec k).1) := IsFusion.simple_unit k _
  have : F.Faithful := faithful_of_isFusion k F (id_nonzero _)
  refine ⟨⟨toCorner R ⋙ F, inferInstance, inferInstance⟩, fun h => hi ?_⟩
  have h1 : 𝟙 ((toCorner R).obj e) = 0 := F.map_injective (h.eq_of_src _ _)
  exact (IsZero.iff_id_eq_zero _).2 (congrArg (fun f => f.hom) h1)

end FurtherProofs.MultifusionClassification
