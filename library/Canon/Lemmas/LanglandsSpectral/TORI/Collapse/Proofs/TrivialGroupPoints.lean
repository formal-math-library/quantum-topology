import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.QuotientFibre.Model
import Canon.Lemmas.LanglandsSpectral.TORI.Proofs.ClassifyingProduct
import Canon.Models.LanglandsSpectral.SpectralColourCollapse

/-!
# Two isomorphic points are the classifying stack of the trivial group

Two isomorphic points over every algebra form a trivial fibration over the animated algebras, so
like the point they are a derived stack and a classifying stack of the trivial group.

## Main results

* `LanglandsSpectral.ColourCollapse.exists_isClassifyingStack_isomorphicPoints`
-/

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory
open InfinityCat DerivedGeometry

noncomputable section

namespace LanglandsSpectral.ColourCollapse

/-- Maps to two isomorphic points extend along monomorphisms. -/
theorem exists_comp_eq {K L : SSet.{u + 1}} (i : K ⟶ L) [Mono i] (f : K ⟶ pairSet.{u}) :
    ∃ g : L ⟶ pairSet.{u}, i ≫ g = f := by
  have hi : Function.Injective (i.app (op ⦋0⦌)) :=
    (mono_iff_injective (i.app (op ⦋0⦌))).1 inferInstance
  refine ⟨ofVertices (Function.extend (i.app (op ⦋0⦌)) (fun x => ((f.app _ x).obj 0).as.down)
    fun _ => false), hom_ext fun x => ?_⟩
  refine ComposableArrows.ext₀ ((ofVertices_app _ _).trans ?_)
  exact congrArg (fun b => Codiscrete.mk (ULift.up b)) (hi.extend_apply _ _ x)

/-- Two isomorphic points times a simplicial set are deformed to the first point. -/
theorem exists_collapse (A : SSet.{u + 1}) :
    ∃ K : (A ⊗ pairSet.{u}) ⊗ Δ[1] ⟶ A ⊗ pairSet.{u}, ι₀ ≫ K = 𝟙 _ ∧
      ι₁ ≫ K = fst _ _ ≫ lift (𝟙 A) (ofVertices fun _ => false) ∧
        K ≫ fst _ _ = fst _ _ ≫ fst _ _ := by
  let b : ((A ⊗ pairSet.{u}) ⊗ Δ[1]) _⦋0⦌ → Bool := fun x =>
    decide (SSet.stdSimplex.obj₀Equiv x.2 = (0 : Fin 2)) && (x.1.2.obj 0).as.down
  refine ⟨lift (fst _ _ ≫ fst _ _) (ofVertices b), CartesianMonoidalCategory.hom_ext _ _ ?_ ?_,
    CartesianMonoidalCategory.hom_ext _ _ ?_ ?_, lift_fst _ _⟩
  · simp
  · rw [Category.assoc, lift_snd]
    refine hom_ext fun x => ?_
    change (ofVertices b).app _ (ι₀.app _ x) = x.2
    exact ComposableArrows.ext₀ ((ofVertices_app b (ι₀.app _ x)).trans
      (congrArg (fun v => Codiscrete.mk (ULift.up v)) (Bool.true_and (x.2.obj 0).as.down)))
  · simp
  · simp only [Category.assoc, lift_snd]
    refine hom_ext fun x => ?_
    change (ofVertices b).app _ (ι₁.app _ x) = (ofVertices fun _ => false).app _ x.1
    exact ComposableArrows.ext₀ (((ofVertices_app b (ι₁.app _ x)).trans
      (congrArg (fun v => Codiscrete.mk (ULift.up v)) (Bool.false_and (x.2.obj 0).as.down))).trans
        (ofVertices_app (K := A) (fun _ => false) x.1).symm)

variable (k : Type u) [Field k]

/-- Two isomorphic points project to the algebras by a trivial fibration. -/
theorem rlp_monomorphisms_isomorphicPoints :
    (MorphismProperty.monomorphisms SSet.{u + 1}).rlp
      (fst (animatedAlgebras k) pairSet.{u}) := fun K L i (hi : Mono i) => by
  refine ⟨fun {a b} sq => ?_⟩
  obtain ⟨g, hg⟩ := exists_comp_eq i (a ≫ snd _ _)
  exact ⟨⟨{
    l := lift b g
    fac_left := CartesianMonoidalCategory.hom_ext _ _
      (by rw [Category.assoc, lift_fst]; exact sq.w.symm)
      (by rw [Category.assoc, lift_snd, hg])
    fac_right := lift_fst _ _ }⟩⟩

variable [CharZero k]

/-- **Two isomorphic points are a classifying stack of the trivial group.** -/
theorem exists_isClassifyingStack_isomorphicPoints :
    ∃ η : classifyingPoints k k ⟶ (isomorphicPoints k).obj, IsClassifyingStack k k η := by
  obtain ⟨η₀, h₀⟩ := LanglandsSpectral.exists_isClassifyingStack_point (k := k) (H := k) fun R =>
    ⟨fun f g => Units.ext (WithConv.ofConv_injective
      (Subsingleton.elim (α := k →ₐ[k] R) _ _))⟩
  let s : (Prestack.point k).obj ⟶ (isomorphicPoints k).obj :=
    Over.homMk (lift (𝟙 _) (ofVertices fun _ => false)) (lift_fst _ _)
  let r : (isomorphicPoints k).obj ⟶ (Prestack.point k).obj :=
    Over.homMk (fst _ _) (Category.comp_id _)
  have hs : ∀ W : Over (animatedAlgebras k), leftFibrations W.hom → IsLocalAlong s W := by
    intro W hW
    obtain ⟨K, h₀, h₁, hK⟩ := exists_collapse (animatedAlgebras k)
    have hsr : s.left ≫ r.left = 𝟙 _ := lift_fst _ _
    exact isLocalAlong_of_homotopyInverse hW s r (fst _ _) (ι₀_fst _)
      ((ι₁_fst _).trans hsr.symm) rfl K h₀ h₁ hK
  exact ⟨η₀ ≫ s, (isomorphicPoints k).property,
    isDerivedStack_of_rlp r (rlp_monomorphisms_isomorphicPoints k)
      (Prestack.point.isDerivedStack k),
    fun W hW hW' => (h₀.2.2 W hW hW').comp (hs W hW)⟩

end LanglandsSpectral.ColourCollapse

end
