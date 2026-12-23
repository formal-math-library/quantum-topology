import Canon.Lemmas.InfinityCat.FinalObjectsBijective
import Canon.Lemmas.InfinityCat.HomotopyIndexFibre
import Canon.Lemmas.LanglandsTheory.Sections.FinalArrows

/-!
# Final arrows on homotopy categories

A vertical arrow that is final over its target factors, in the homotopy category, every arrow from
a value to the target uniquely.  When the maps lie over the nerve of a category and the arrow lies
in a fibre it has the same property in the homotopy category of that fibre.

See more: Lurie, *Higher algebra*, Proposition 7.3.2.6.

## Main results

* `LanglandsTheory.Sections.bijective_comp_of_isFinalOver`: the factorisations.
* `LanglandsTheory.Sections.bijective_fibre_comp`: the factorisations in a fibre.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open InfinityCat

noncomputable section

namespace LanglandsTheory.Sections

/-- **A final vertical arrow factors arrows from values uniquely**, up to homotopy. -/
theorem bijective_comp_of_isFinalOver {M N S : SSet.{u}} {q : N ⟶ S} {F : M ⟶ N}
    [Quasicategory M] [Quasicategory N] {z : (vertArrows q F (𝟙 N)) _⦋0⦌}
    (hz : IsFinalOver (vertArrows.π₁ q F (𝟙 N)) z) {m : M _⦋0⦌} {d : N _⦋0⦌}
    (hm : (vertArrows.π₀ q F (𝟙 N)).app _ z = m) (hd : (vertArrows.π₁ q F (𝟙 N)).app _ z = d)
    (ε : Edge (F.app _ m) d)
    (hε : SSet.yonedaEquiv.symm ε.edge = lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from _) ≫
      vertArrows.arrow (SSet.const (X := Δ[0]) z))
    (x : M _⦋0⦌) :
    Function.Bijective fun g : HomotopyCategory.mk (V := (truncation 2).obj M) x ⟶
        HomotopyCategory.mk m =>
      (mapHomotopyCategory ((truncation 2).map F)).map g ≫
        HomotopyCategory.homMk ε.toTruncated := by
  subst hd
  obtain ⟨v, hv, hvb, hvh⟩ := exists_isStronglyFinal_of_isFinalOver z hz
  have e : SSet.yonedaEquiv (overObjects.pointOfEdge ε) = v := by
    refine SSet.yonedaEquiv.symm.injective ((Equiv.symm_apply_apply _ _).trans ?_)
    refine overObjects.hom_ext ?_ ?_
    · rw [overObjects.pointOfEdge_base, SSet.yonedaEquiv_symm_comp, hvb, hm]
    · rw [overObjects.homotopy_pointOfEdge, hvh, hε, ← Category.assoc]
      refine congrArg (· ≫ vertArrows.arrow (SSet.const (X := Δ[0]) z)) ?_
      rw [comp_lift, Category.comp_id]
      exact congrArg (lift _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  exact overObjects.bijective_map_comp_of_isStronglyFinal (e.symm ▸ hv) x

/-- An arrow lies over an identity if its composite with one over an identity does. -/
theorem isHomLift_id_of_comp {A B S : Type*} [Category* A] [Category* B] [Category* S] {P : A ⥤ S}
    {Q : B ⥤ S} {G : A ⥤ B} (hP : G ⋙ Q = P) {R : S} {a b : A} {c : B} (g : a ⟶ b)
    (e : G.obj b ⟶ c) (he : Q.IsHomLift (𝟙 R) e) (h : Q.IsHomLift (𝟙 R) (G.map g ≫ e)) :
    P.IsHomLift (𝟙 R) g := by
  subst hP
  refine IsHomLift.of_fac' _ _ _ (IsHomLift.domain_eq Q (𝟙 R) (G.map g ≫ e))
    (IsHomLift.domain_eq Q (𝟙 R) e) ?_
  have h' := IsHomLift.fac' Q (𝟙 R) (G.map g ≫ e)
  rw [Q.map_comp, IsHomLift.fac' Q (𝟙 R) e] at h'
  simp only [Functor.comp_map, Category.id_comp, eqToHom_trans, comp_eqToHom_iff] at h' ⊢
  simpa using h'

variable {D : Type u} [Category.{v} D] {M N : SSet.{max u v}} (p : M ⟶ nerve D)
  (q : N ⟶ nerve D) {F : M ⟶ N} (hF : F ≫ q = p) (s : (nerve D) _⦋0⦌)

variable [Quasicategory M] [Quasicategory N] [InnerFibration p] [InnerFibration q]

include hF in
/-- **Factorisations through an arrow of a fibre stay in the fibre.** -/
theorem bijective_fibre_comp {m : (fibre p s : SSet.{max u v}) _⦋0⦌}
    {d : (fibre q s : SSet.{max u v}) _⦋0⦌} (ε : Edge ((fibreMap F hF s).app _ m) d)
    (h : ∀ x : M _⦋0⦌, Function.Bijective fun g :
        HomotopyCategory.mk (V := (truncation 2).obj M) x ⟶ HomotopyCategory.mk m.1 =>
      (mapHomotopyCategory ((truncation 2).map F)).map g ≫
        HomotopyCategory.homMk (ε.map (fibre q s).ι).toTruncated)
    (x : (fibre p s : SSet.{max u v}) _⦋0⦌) :
    Function.Bijective fun t :
        HomotopyCategory.mk (V := (truncation 2).obj (fibre p s : SSet.{max u v})) x ⟶
          HomotopyCategory.mk m =>
      (mapHomotopyCategory ((truncation 2).map (fibreMap F hF s))).map t ≫
        HomotopyCategory.homMk ε.toTruncated := by
  have := isEquivalence_fibreToFiber p s
  have := isEquivalence_fibreToFiber q s
  let Ip := mapHomotopyCategory ((truncation 2).map (fibre p s).ι)
  let Iq := mapHomotopyCategory ((truncation 2).map (fibre q s).ι)
  let G := mapHomotopyCategory ((truncation 2).map F)
  have hsq : mapHomotopyCategory ((truncation 2).map (fibreMap F hF s)) ⋙ Iq = Ip ⋙ G := by
    refine (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp (fibreMap F hF s) _)).symm.trans
      (Eq.trans ?_ (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp (fibre p s).ι F)))
    rw [fibreMap, Subcomplex.lift_ι]
  have hI : ∀ t : HomotopyCategory.mk (V := (truncation 2).obj (fibre p s : SSet.{max u v})) x ⟶
      HomotopyCategory.mk m,
      Iq.map ((mapHomotopyCategory ((truncation 2).map (fibreMap F hF s))).map t) =
        G.map (Ip.map t) := fun t =>
    (Functor.congr_hom hsq t).trans ((Category.id_comp _).trans (Category.comp_id _))
  refine ⟨fun t t' e => ?_, fun w => ?_⟩
  · have e' := (congrArg (· ≫ _) (hI t).symm).trans (((Iq.map_comp _ _).symm.trans
      ((congrArg Iq.map e).trans (Iq.map_comp _ _))).trans (congrArg (· ≫ _) (hI t')))
    exact (fibreToFiber p s).map_injective (Functor.Fiber.hom_ext ((h x.1).1 e'))
  · obtain ⟨g, hg⟩ := (h x.1).2 (Iq.map w)
    have hw : (indexFunctor q).IsHomLift (𝟙 (nerveEquiv s)) (Iq.map w) :=
      ((fibreToFiber q s).map w).2
    have hε : (indexFunctor q).IsHomLift (𝟙 (nerveEquiv s))
        (HomotopyCategory.homMk (ε.map (fibre q s).ι).toTruncated) :=
      ((fibreToFiber q s).map (HomotopyCategory.homMk ε.toTruncated)).2
    have : (indexFunctor p).IsHomLift (𝟙 (nerveEquiv s)) g := isHomLift_id_of_comp
      ((mapHomotopyCategory_comp_indexFunctor q F).trans (congrArg indexFunctor hF)) g
      (HomotopyCategory.homMk (ε.map (fibre q s).ι).toTruncated) hε
      ((congrArg (fun φ => (indexFunctor q).IsHomLift (𝟙 (nerveEquiv s)) φ) hg).mpr hw)
    obtain ⟨t, ht⟩ := (fibreToFiber p s).map_surjective
      (⟨g, this⟩ : (fibreToFiber p s).obj (HomotopyCategory.mk x) ⟶
        (fibreToFiber p s).obj (HomotopyCategory.mk m))
    refine ⟨t, (fibreToFiber q s).map_injective (Functor.Fiber.hom_ext ?_)⟩
    exact ((Iq.map_comp _ _).trans (congrArg (· ≫ _) (hI t))).trans
      ((congrArg (fun g => G.map g ≫ _) (congrArg Subtype.val ht)).trans hg)

end LanglandsTheory.Sections

end
