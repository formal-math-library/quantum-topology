import Canon.InfinityCat.CorrespondenceFibre
import Canon.Lemmas.InfinityCat.CorrespondenceSimplex
import Canon.Lemmas.InfinityCat.MarkedDescent.Homotopy
import Canon.Lemmas.LanglandsTheory.LevelFibre.Equivalence

/-!
# Sections in the fibre over a tuple of one colour

When the points over the identity of a tuple of one colour form a trivial fibration over a space,
coCartesian sections over the space are the fibre of the family on correspondences over the tuple:
the one part of the tuple is its identity, and sections descend along trivial fibrations.

## Main results

* `LanglandsTheory.SpectralFibre.isEquivalence_sectionsToFibre`
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat
open LanglandsSpectral (constantChain vertexBase toLevel)

noncomputable section

namespace LanglandsTheory.SpectralFibre

/-- Sections descend along maps with the lifting property against all boundaries. -/
theorem descends_of_hasLiftingProperty {Y S P K : SSet.{w}} [Quasicategory S] {q : Y ⟶ S}
    (hq : InnerFibration q) (v : K ⟶ S) (r : P ⟶ K)
    (hr : ∀ n : ℕ, HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{w}).Subcomplex).ι r) :
    MarkedPair.Descends q v r := by
  obtain ⟨g, H, hg, h₀, h₁, hH⟩ := exists_section_homotopy_over r hr
  refine MarkedPair.descends_of_section hq r g hg (r ≫ g) H (fst _ _ ≫ r ≫ g) ?_ ?_ h₀ h₁
    (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)
  · rw [← Category.assoc, hH, Category.assoc]
  · simp only [Category.assoc, reassoc_of% hg]

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {X : O} {r : Fin (π.obj X).card}
  (hr : ∀ s, s = r) {B E W K : SSet.{w}} (ω : W ⟶ nerve (Operation π)) (β : W ⟶ B)
  (p : E ⟶ B ⊗ NFin.{w}) (a : K ⟶ B)
  (j : pullback (SSet.const (nerveEquiv.symm (Operation.identity X r)) :
    Δ[0] ⟶ nerve (Operation π)) ω ⟶ K)
  (hj : j ≫ a = pullback.snd _ _ ≫ β)

include hr in
/-- The points over the parts of the tuple are those over its identity. -/
theorem isIso_toIdentity_zero : IsIso (partPoints.toIdentity (π := π) hr ω 0) := by
  let x₀ : SubOperation π (constChain X 0) := ⟨0, 0, 0, le_rfl, le_rfl, r⟩
  have hsub : ∀ x : SubOperation π (constChain X 0), x = x₀ := fun x =>
    LanglandsSpectral.part_ext (σ₀ := ComposableArrows.mk₀ X) (n := 0)
      (Subtype.ext (Prod.ext (Subsingleton.elim (α := Fin 1) _ _) (Prod.ext
        (Subsingleton.elim (α := Fin 1) _ _) (Subsingleton.elim (α := Fin 1) _ _))))
      (heq_of_eq (hr x.root))
  have : ∀ d, Subsingleton ((nerve (SubOperation π (constChain X 0))).obj d) := fun d =>
    ⟨fun F G => CategoryTheory.Functor.ext (fun i => (hsub _).trans (hsub _).symm) fun _ _ _ =>
      Subsingleton.elim (α := SubOperation.Hom _ _) _ _⟩
  let f : pullback (SSet.const (nerveEquiv.symm (Operation.identity X r)) :
      Δ[0] ⟶ nerve (Operation π)) ω ⟶ partPoints ω (constChain X 0) :=
    pullback.lift (SSet.const (nerveEquiv.symm x₀)) (pullback.snd _ _) (by
      refine ((congrArg (SSet.const (nerveEquiv.symm x₀) ≫ ·)
        (congrArg nerveMap (SubOperation.toOperation_constChain hr 0))).trans ?_).trans
        (pullback.condition (f := (SSet.const (nerveEquiv.symm (Operation.identity X r)) :
          Δ[0] ⟶ nerve (Operation π))) (g := ω))
      refine (SSet.const_comp _ _).trans ((SSet.comp_const _ _).trans ?_).symm
      exact congrArg SSet.const (ComposableArrows.ext₀ rfl))
  refine ⟨f, pullback.hom_ext (SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun _ =>
    Subsingleton.elim _ _) ?_, pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      ((pullback.lift_snd _ _ _).trans (Category.id_comp _).symm))
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      ((pullback.lift_snd _ _ _).trans (Category.id_comp _).symm))

include hj in
/-- Over the tuple the base of the points over its parts is that of their points in the space,
with one tuple. -/
theorem toIdentity_zero_base :
    (partPoints.toIdentity hr ω 0 ≫ j) ≫
        MarkedPair.baseAt (a ▷ NFin.{w}) (NFin.pt 1) =
      vertexBase ω β (ComposableArrows.mk₀ X) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, Category.assoc, MarkedPair.baseAt, Category.assoc, whiskerRight_fst,
      lift_fst_assoc, Category.id_comp, hj]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ β) (pullback.lift_snd _ _ _)).trans
      (lift_fst _ _).symm)
  · rw [Category.assoc, Category.assoc, MarkedPair.baseAt, Category.assoc, whiskerRight_snd,
      lift_snd]
    refine ((congrArg (_ ≫ ·) (SSet.comp_const _ _)).trans (SSet.comp_const _ _)).trans ?_
    refine Eq.trans ?_ (lift_snd _ _).symm
    refine Eq.trans ?_ (congrArg (pullback.fst _ _ ≫ ·)
      (congrArg nerveMap (SubOperation.toFinPtd_constChain hr 0))).symm
    exact (SSet.comp_const _ _).symm.trans rfl

include hj in
/-- **Sections over a space are the fibre over a tuple of one colour**, when the points over its
identity form a trivial fibration over the space. -/
theorem isEquivalence_sectionsToFibre [Quasicategory (B ⊗ NFin.{w})]
    (hp : IsCoCartesianFibration p)
    (hlift : ∀ n : ℕ, HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{w}).Subcomplex).ι j)
    [Quasicategory (fibre (correspondenceFamily.proj ω β p) (nerveEquiv.symm X) : SSet.{w})] :
    IsEquivalence (correspondenceFamily.sectionsToFibre hr ω β p a j hj) := by
  let σ₀ : ComposableArrows O 0 := ComposableArrows.mk₀ X
  let e : partPoints ω (constantChain σ₀ 0) ⟶ K := partPoints.toIdentity hr ω 0 ≫ j
  have he : e ≫ MarkedPair.baseAt (a ▷ NFin.{w}) (NFin.pt 1) = vertexBase ω β σ₀ :=
    toIdentity_zero_base hr ω β a j hj
  obtain ⟨F, hF⟩ := MarkedPair.exists_restrict (q := p) (g := a ▷ NFin.{w}) (t := NFin.pt 1)
    (g' := fst _ (Δ[0] : SSet.{w}) ≫ vertexBase ω β σ₀) (t' := stdSimplex.obj₀Equiv.symm 0) e
    (he.trans (MarkedPair.baseAt_fst _).symm)
  have hd : MarkedPair.Descends p (MarkedPair.baseAt (a ▷ NFin.{w}) (NFin.pt 1)) e := by
    have := isIso_toIdentity_zero hr ω
    exact (descends_of_hasLiftingProperty hp.1 _ j hlift).comp
      (MarkedPair.descends_of_isIso hp.1 (partPoints.toIdentity hr ω 0))
  have hFe : IsEquivalence F := (MarkedPair.Descends.iff_isEquivalence hp.1 rfl
    ((MarkedPair.baseAt_fst _).trans he.symm) hF).2 hd
  have : Quasicategory (LanglandsSpectral.tupleFibre ω β p σ₀) := ‹_›
  refine (congrArg IsEquivalence ?_).mp
    (hFe.comp (LevelFibre.isEquivalence_toFibre ω β p σ₀ hp))
  refine (cancel_mono (fibre (correspondenceFamily.proj ω β p) (nerveEquiv.symm X)).ι).1 ?_
  refine (Category.assoc _ _ _).trans ((congrArg (F ≫ ·) (SSet.Subcomplex.lift_ι _ _)).trans
    (Eq.trans ?_ (SSet.Subcomplex.lift_ι _ _).symm))
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  refine CorrespondenceSimplex.mk_congr ?_ _ _
  change toLevel ω σ₀ d.unop.len ≫ _ ◁ SSet.yonedaEquiv.symm (F.app d x) ≫ _ =
    sectionsToSimplex hr ω p a j x
  rw [← SSet.yonedaEquiv_symm_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc, hF,
    whisker_exchange_assoc, sectionsToSimplex]
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, partPoints.toSpace]
    refine Eq.trans ?_ (lift_fst _ _).symm
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ j) ?_)
    exact partPoints.restrict_toIdentity (π := π) hr ω ((⦋d.unop.len⦌).const ⦋0⦌ 0)
  · rw [Category.assoc, whiskerRight_snd, lift_snd, partPoints.toSpace]
    exact (lift_snd _ _).symm

end LanglandsTheory.SpectralFibre

end
