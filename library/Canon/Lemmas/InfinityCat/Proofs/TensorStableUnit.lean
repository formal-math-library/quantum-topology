import Canon.InfinityCat.PresentableTensorProduct
import Canon.Lemmas.InfinityCat.CocontinuousYoneda
import Canon.Lemmas.InfinityCat.Proofs.TensorRestriction
import Canon.Lemmas.InfinityCat.SmallColimits

/-!
# Tensor products with an object whose evaluation is an equivalence

Let `P : C × D ⟶ T` exhibit a tensor product of presentable infinity-categories and let `s` be an
object of `D` evaluation at which identifies the colimit-preserving functors from `D` to `C`, and
to `T`, with the objects of the target.  Then `x ↦ P (x, s)` is an equivalence from `C` to `T`:
both represent the same functor on such targets.  For spectra and the sphere this says that
tensoring a stable category with spectra does nothing.  The tensor product is symmetric.

## Main results

* `InfinityCat.isEquivalence_lift_const_comp_tensor`
* `InfinityCat.IsPresentableTensorProduct.braiding_comp`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C D E T : SSet.{u}}

/-- Restriction along `x ↦ P (x, s)` is an equivalence on colimit-preserving functors when
evaluation at `s` is one. -/
theorem exists_isEquivalence_restriction_lift_const [Quasicategory C] [Quasicategory D]
    [Quasicategory E] {P : C ⊗ D ⟶ T} (hP : IsPresentableTensorProduct.{w} P)
    (hE : IsPresentable.{w} E) {s : D _⦋0⦌}
    (hs : IsEquivalence ((cocontinuousFunctors.{w} D E).ι ≫ evalAt E s)) :
    ∃ R : (cocontinuousFunctors.{w} T E : SSet.{u}) ⟶ cocontinuousFunctors.{w} C E,
      R ≫ (cocontinuousFunctors.{w} C E).ι = (cocontinuousFunctors.{w} T E).ι ≫
          (MonoidalClosed.pre (lift (𝟙 C) (SSet.const s) ≫ P)).app E ∧ IsEquivalence R := by
  obtain ⟨R₁, hR₁, he₁⟩ := hP.2.2 E inferInstance hE
  obtain ⟨R₂, hR₂, he₂⟩ := exists_isEquivalence_biCocontinuous_restriction (C := C)
    (fun K hK => hE.hasColimitsOfShape hK) hs
  refine ⟨R₁ ≫ R₂, ?_, IsEquivalence.comp he₁ he₂⟩
  rw [Category.assoc, hR₂, ← Category.assoc, hR₁, Category.assoc, ← NatTrans.comp_app,
    ← MonoidalClosed.pre_map]

/-- **Tensoring with an object whose evaluation is an equivalence does nothing.** -/
theorem isEquivalence_lift_const_comp_tensor [Quasicategory C] [Quasicategory D]
    [Quasicategory T] {P : C ⊗ D ⟶ T} (hP : IsPresentableTensorProduct.{w} P)
    (hC : IsPresentable.{w} C) {s : D _⦋0⦌}
    (hsC : IsEquivalence ((cocontinuousFunctors.{w} D C).ι ≫ evalAt C s))
    (hsT : IsEquivalence ((cocontinuousFunctors.{w} D T).ι ≫ evalAt T s)) :
    IsEquivalence (lift (𝟙 C) (SSet.const s) ≫ P) := by
  obtain ⟨⟨_, hT⟩, hb, -⟩ := id hP
  obtain ⟨R, hR, he⟩ := exists_isEquivalence_restriction_lift_const hP hC hsC
  obtain ⟨R', hR', he'⟩ := exists_isEquivalence_restriction_lift_const hP hT hsT
  exact isEquivalence_of_cocontinuousRestriction (hb.1 s) hR he hR' he'

/-- Exchanging the variables exchanges preservation of colimits in the two of them. -/
theorem preservesColimitsInEachVariable_braiding_comp_iff (G : C ⊗ D ⟶ E) :
    PreservesColimitsInEachVariable.{w} ((β_ D C).hom ≫ G) ↔
      PreservesColimitsInEachVariable.{w} G := by
  have e₁ : ∀ c : C _⦋0⦌, lift (𝟙 D) (SSet.const c) ≫ (β_ D C).hom =
      lift (SSet.const c) (𝟙 D) := fun c => by ext : 1 <;> simp
  have e₂ : ∀ d : D _⦋0⦌, lift (SSet.const d) (𝟙 C) ≫ (β_ D C).hom =
      lift (𝟙 C) (SSet.const d) := fun d => by ext : 1 <;> simp
  simp only [PreservesColimitsInEachVariable, reassoc_of% e₁, reassoc_of% e₂]
  exact and_comm

/-- **The tensor product of presentable infinity-categories is symmetric.** -/
theorem IsPresentableTensorProduct.braiding_comp [Quasicategory C] [Quasicategory D]
    {P : C ⊗ D ⟶ T} (hP : IsPresentableTensorProduct.{w} P) :
    IsPresentableTensorProduct.{w} ((β_ D C).hom ≫ P) := by
  refine ⟨hP.1, (preservesColimitsInEachVariable_braiding_comp_iff P).2 hP.2.1,
    fun E hEq hE => ?_⟩
  obtain ⟨R₁, hR₁, he₁⟩ := hP.2.2 E hEq hE
  have hco : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E :=
    fun K hK => hE.hasColimitsOfShape hK
  have hF : IsEquivalence ((MonoidalClosed.pre (β_ D C).hom).app E) := by
    have : IsIso ((MonoidalClosed.pre (β_ D C).hom).app E) :=
      ⟨(MonoidalClosed.pre (β_ D C).inv).app E,
        by rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, Iso.inv_hom_id,
          MonoidalClosed.pre_id, NatTrans.id_app],
        by rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, Iso.hom_inv_id,
          MonoidalClosed.pre_id, NatTrans.id_app]⟩
    exact isEquivalence_of_isIso _
  have hpre : ∀ x, (homVertexEquiv (D ⊗ C) E).symm
      (((MonoidalClosed.pre (β_ D C).hom).app E).app _ x) =
        (β_ D C).hom ≫ (homVertexEquiv (C ⊗ D) E).symm x := fun x => by
    rw [homVertexEquiv_symm_eq_homOfVertex, homVertexEquiv_symm_eq_homOfVertex,
      homOfVertex_pre_app_vertex]
  obtain ⟨R₂, hR₂, he₂⟩ := exists_isEquivalence_restrict_of_iff hF
    (P := {x | PreservesColimitsInEachVariable.{w} ((homVertexEquiv (C ⊗ D) E).symm x)})
    (Q := {x | PreservesColimitsInEachVariable.{w} ((homVertexEquiv (D ⊗ C) E).symm x)})
    (fun x => by
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hpre,
        preservesColimitsInEachVariable_braiding_comp_iff])
    (fun a b hab ha => by
      have h : AreNaturallyEquivalent ((homVertexEquiv (D ⊗ C) E).symm a)
          ((homVertexEquiv (D ⊗ C) E).symm b) := by
        rw [areNaturallyEquivalent_iff_vertexIso, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact hab
      exact ⟨fun y => preservesSmallColimits_of_areNaturallyEquivalent hco (ha.1 y)
          (h.comp_left _),
        fun x => preservesSmallColimits_of_areNaturallyEquivalent hco (ha.2 x) (h.comp_left _)⟩)
  refine ⟨R₁ ≫ R₂, ?_, IsEquivalence.comp he₁ he₂⟩
  refine (Category.assoc R₁ R₂ _).trans ((congrArg (R₁ ≫ ·) hR₂).trans ?_)
  refine (Category.assoc R₁ _ _).symm.trans ?_
  refine (congrArg (· ≫ (MonoidalClosed.pre (β_ D C).hom).app E) hR₁).trans ?_
  rw [MonoidalClosed.pre_map, NatTrans.comp_app, Category.assoc]

end InfinityCat
