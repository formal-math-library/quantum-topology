import Canon.InfinityCat.BiCocontinuousFunctors
import Canon.Lemmas.InfinityCat.CocontinuousFunctors
import Canon.Lemmas.InfinityCat.InitialValues
import Canon.Lemmas.InfinityCat.RelativeTensor.Uniqueness
import Canon.Lemmas.InfinityCat.TerminalTransformation

/-!
# A tensor product with a pointed infinity-category is pointed

Let `P : C × S ⟶ T` preserve small colimits in each variable and let restriction along `P` be
an equivalence from the colimit-preserving endofunctors of `T` to the bilinear functors.  If `S`
has a zero object then every initial object `z` of `T` is a zero object: the transformation from
the identity of `S` to the constant map at its zero object makes one from `P` to the constant map
at `z`, which lifts to one from the identity of `T` to that constant map.

This is the pointed half of the closure of stable presentable infinity-categories under tensor
products (Lurie, *Higher algebra*, Example 4.8.1.21).

## Main results

* `InfinityCat.exists_transformation_of_biCocontinuousRestriction`: transformations between
  bilinear composites come from transformations of colimit-preserving functors.
* `InfinityCat.isHomTerminal_of_biCocontinuousRestriction`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C S T E : SSet.{u}} {P : C ⊗ S ⟶ T}
  {R : (cocontinuousFunctors.{w} T E : SSet.{u}) ⟶ biCocontinuousFunctors.{w} C S E}
  (hR : R ≫ (biCocontinuousFunctors.{w} C S E).ι =
    (cocontinuousFunctors.{w} T E).ι ≫ (MonoidalClosed.pre P).app E)

/-- A morphism of the homotopy category between objects of a full simplicial subset is the
image of one of the subset. -/
theorem exists_hoFunctor_map_ι_eq {X : SSet.{u}} [Quasicategory X] {Q : Set (X _⦋0⦌)}
    (a b : (fullSubcomplex X Q : SSet.{u}) _⦋0⦌)
    (m : Truncated.HomotopyCategory.mk (V := (truncation 2).obj X) a.1 ⟶
      Truncated.HomotopyCategory.mk b.1) :
    ∃ e : Edge a b, Truncated.HomotopyCategory.homMk
      (e.map (fullSubcomplex X Q).ι).toTruncated = m := by
  obtain ⟨ε, hε⟩ := TwoCells.exists_homMk_eq m
  have hε' : ε.edge ∈ (fullSubcomplex X Q).obj (op ⦋1⦌) := fun v ↦ by
    obtain ⟨i, rfl⟩ : ∃ i, v = SimplexCategory.const ⦋0⦌ ⦋1⦌ i :=
      ⟨v.toOrderHom 0, SimplexCategory.eq_const_of_zero v⟩
    fin_cases i
    · refine (congrArg (fun z => z ∈ Q) ?_).mpr ((vertex_mem_fullSubcomplex_iff _).1 a.2)
      refine Eq.trans ?_ ε.src_eq
      exact congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ => X.map f.op ε.edge)
        (SimplexCategory.eq_const_of_zero (SimplexCategory.δ (1 : Fin 2))).symm
    · refine (congrArg (fun z => z ∈ Q) ?_).mpr ((vertex_mem_fullSubcomplex_iff _).1 b.2)
      refine Eq.trans ?_ ε.tgt_eq
      exact congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ => X.map f.op ε.edge)
        (SimplexCategory.eq_const_of_zero (SimplexCategory.δ (0 : Fin 2))).symm
  exact ⟨Edge.mk ⟨ε.edge, hε'⟩ (Subtype.ext ε.src_eq) (Subtype.ext ε.tgt_eq), hε⟩

variable [Quasicategory E]

include hR in
/-- A transformation between the restrictions along `P` of two colimit-preserving functors gives
one between the functors, when restriction is an equivalence. -/
theorem exists_transformation_of_biCocontinuousRestriction (he : IsEquivalence R) {φ ψ : T ⟶ E}
    (hφ : SSet.PreservesSmallColimits.{w} φ) (hψ : SSet.PreservesSmallColimits.{w} ψ)
    (H : (C ⊗ S) ⊗ Δ[1] ⟶ E) (h₀ : ι₀ ≫ H = P ≫ φ) (h₁ : ι₁ ≫ H = P ≫ ψ) :
    ∃ h : T ⊗ Δ[1] ⟶ E, ι₀ ≫ h = φ ∧ ι₁ ≫ h = ψ := by
  let v : ∀ χ : T ⟶ E, SSet.PreservesSmallColimits.{w} χ →
      (cocontinuousFunctors.{w} T E : SSet.{u}) _⦋0⦌ := fun χ hχ =>
    ⟨homVertexEquiv T E χ, (mem_cocontinuousFunctors_iff _).2
      (by rwa [Equiv.symm_apply_apply])⟩
  have key : ∀ χ hχ, (R.app _ (v χ hχ)).1 = homVertexEquiv (C ⊗ S) E (P ≫ χ) := fun χ hχ => by
    refine Eq.trans (ConcreteCategory.congr_hom (congr_app hR (op ⦋0⦌)) (v χ hχ) :) ?_
    exact (congrArg (fun z => ((MonoidalClosed.pre P).app E).app _ z) rfl :)
  obtain ⟨ε, -⟩ := exists_hoFunctor_map_ι_eq (R.app _ (v φ hφ)) (R.app _ (v ψ hψ))
    (eqToHom (congrArg _ (key φ hφ)) ≫ MapEdge.cls H h₀ h₁ ≫
      eqToHom (congrArg _ (key ψ hψ).symm))
  have := isEquivalence_hoFunctor_map he
  let m : hoObj (v φ hφ) ⟶ hoObj (v ψ hψ) :=
    (hoFunctor.map R).toFunctor.preimage (Truncated.HomotopyCategory.homMk ε.toTruncated)
  obtain ⟨h, hh₀, hh₁, -⟩ := MapEdge.exists_cls_eq (f := φ) (g := ψ)
    ((hoFunctor.map (cocontinuousFunctors.{w} T E).ι).toFunctor.map m)
  exact ⟨h, hh₀, hh₁⟩

/-- **A tensor product with a pointed infinity-category is pointed.** -/
theorem isHomTerminal_of_biCocontinuousRestriction [Quasicategory S] [Quasicategory T]
    (hP : PreservesColimitsInEachVariable.{w} P)
    {R : (cocontinuousFunctors.{w} T T : SSet.{u}) ⟶ biCocontinuousFunctors.{w} C S T}
    (hR : R ≫ (biCocontinuousFunctors.{w} C S T).ι =
      (cocontinuousFunctors.{w} T T).ι ≫ (MonoidalClosed.pre P).app T)
    (he : IsEquivalence R) {z₀ : S _⦋0⦌} (hz₀ : IsZeroVertex S z₀) {z : T _⦋0⦌}
    (hz : IsHomInitial T z) : IsHomTerminal T z := by
  obtain ⟨A, hA₀, hA₁⟩ := exists_transformation_of_isStronglyFinal (𝟙 S) (SSet.const z₀)
    fun s ↦ by
      rw [SSet.const_app_vertex]
      exact (isStronglyFinal_iff_isHomTerminal z₀).2 hz₀.2
  let B : (C ⊗ S) ⊗ Δ[1] ⟶ T := (α_ C S Δ[1]).hom ≫ (C ◁ A) ≫ P
  let G : C ⊗ S ⟶ T := fst C S ≫ lift (𝟙 C) (SSet.const z₀) ≫ P
  have hG : ∀ k, IsHomInitial T (G.app _ k) := fun k ↦ by
    have h := isHomInitial_app_of_preservesSmallColimits (hP.2 k.1) hz₀.1
    exact (show G.app _ k = (lift (SSet.const k.1) (𝟙 S) ≫ P).app _ z₀ from
      congrArg (P.app _) (Prod.ext (SSet.const_app_vertex k.1 z₀).symm
        (SSet.const_app_vertex z₀ k.1))) ▸ h
  obtain ⟨D, hD₀, hD₁⟩ := exists_transformation_of_isHomInitial G (P ≫ SSet.const z) hG
  have hB₀ : ι₀ ≫ B = P := by
    have e : ι₀ ≫ (α_ C S Δ[1]).hom = C ◁ (ι₀ : S ⟶ S ⊗ Δ[1]) := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;>
        simp
    rw [← Category.assoc, e, ← whiskerLeft_comp_assoc, hA₀, whiskerLeft_id, Category.id_comp]
  have hB₁ : ι₁ ≫ B = G := by
    have e : ι₁ ≫ (α_ C S Δ[1]).hom = C ◁ (ι₁ : S ⟶ S ⊗ Δ[1]) := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;>
        simp
    have e' : (C ◁ (SSet.const z₀ : S ⟶ S)) =
        fst C S ≫ lift (𝟙 C) (SSet.const z₀) := by ext : 1 <;> simp
    rw [← Category.assoc, e, ← whiskerLeft_comp_assoc, hA₁, e', Category.assoc]
  obtain ⟨H, hH₀, hH₁, -⟩ :=
    MapEdge.exists_cls_eq (MapEdge.cls B hB₀ hB₁ ≫ MapEdge.cls D hD₀ hD₁)
  obtain ⟨h, hh₀, hh₁⟩ := exists_transformation_of_biCocontinuousRestriction hR he
    (PresentableObj.preservesSmallColimits_id T)
    (preservesSmallColimits_const_of_isHomInitial hz) H (hH₀.trans (Category.comp_id P).symm) hH₁
  exact isHomTerminal_of_isHomInitial_of_transformation hz h hh₀ hh₁

end InfinityCat
