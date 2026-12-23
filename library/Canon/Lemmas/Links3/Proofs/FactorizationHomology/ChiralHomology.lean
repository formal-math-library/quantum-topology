import Canon.Bridge.Proofs.Export.Higher.RelativeNerveFibration.Comparison
import Canon.Lemmas.InfinityCat.CoCartesianEndsEquivalent
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.Monadicity.EquivalentDiagrams
import Canon.Lemmas.Links3.Proofs.FactorizationHomology.DiscsDiagram
import Canon.Lemmas.Links3.Proofs.InfinityCat.Quasicategory
import Canon.Lemmas.SatakeTheory.Tori.Orbit.ModuleOrbits
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Biproduct.NerveExt

/-!
# Topological chiral homology as a colimit of tensor products

An algebra over the little discs attaches a family of objects to every family of discs in a framed
manifold. The tensor products of these families form a diagram, which is determined up to
equivalence. The topological chiral homology of the proofs is the colimit of this diagram.

## Main results

* `Published3.Links.ChiralHomology.areNaturallyEquivalent_of_isTensorDiagram`: the diagram of
  tensor products is unique up to equivalence.
* `Published3.Links.ChiralHomology.isChiralHomology_iff`: chiral homology is its colimit.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat
open Canon (SegalGamma SymmetricMonoidalQuasicategory DiscAlgebra FramedSubmanifold)
open Canon.RelativeNerve (sectionEquiv)

namespace Published3.Links.ChiralHomology

open UnderlyingTensors (gammaBase)
open DiscsDiagram (chainIso underlyingIso)

/-- The relative nerve of a diagram of quasicategories is coCartesian over the finite pointed
sets. -/
theorem isCoCartesianFibration_gammaBase {F : SegalGamma ⥤ SSet.{u}}
    (hF : ∀ X, Quasicategory (F.obj X)) : IsCoCartesianFibration (gammaBase F) :=
  IsCoCartesianFibration.of_isPullback
    (p := Export.relativeNerve.proj (NerveSection.smallDiagram F))
    (IsPullback.of_horiz_isIso (g := chainIso.hom) (fst := (NerveSection.smallIso F ≪≫
      RelativeNerves.relativeNerveIso (NerveSection.smallDiagram F)).hom) ⟨rfl⟩)
    (Export.RelativeNerve.isCoCartesianFibration_proj fun _ => hF _)

/-- A transformation between diagrams of finite pointed sets is determined by its ends and its
components. -/
theorem cylinder_ext {K : SSet.{u}} {a b : K ⊗ Δ[1] ⟶ NFin.{u}} (h₀ : ι₀ ≫ a = ι₀ ≫ b)
    (h₁ : ι₁ ≫ a = ι₁ ≫ b) (hc : ∀ k : K _⦋0⦌, SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ a) =
      SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ b)) : a = b :=
  FieldTheoryResults.DefectTriple.nerve_cylinder_hom_ext (D := FinPtd.{u}) h₀ h₁ fun k => by
    have e : (stdSimplex.objMk₁ 1 : (Δ[1] : SSet.{u}) _⦋1⦌) = Rectification.unitEdge := by
      ext i
      fin_cases i <;> rfl
    rw [e]
    exact (Rectification.component_eq a k).symm.trans
      ((hc k).trans (Rectification.component_eq b k))

/-- **The diagram of tensor products** of a diagram of families is unique up to equivalence. -/
theorem areNaturallyEquivalent_of_isTensorDiagram {K V : SSet.{u}} {q : V ⟶ NFin.{u}}
    (hq : IsCoCartesianFibration q) {f : K ⟶ V} {D D' : K ⟶ (underlying q : SSet.{u})}
    (h : IsTensorDiagram q f D) (h' : IsTensorDiagram q f D') : AreNaturallyEquivalent D D' := by
  obtain ⟨a, ha₀, ha₁, ha⟩ := h
  obtain ⟨b, hb₀, hb₁, hb⟩ := h'
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have := hq.1
  have hc (k : K _⦋0⦌) : q.app _ (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ a)) =
      q.app _ (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ b)) := by
    obtain ⟨m, hm⟩ := (ha k).2
    obtain ⟨m', hm'⟩ := (hb k).2
    have e := congrArg (q.app _) ((δ_one_component a k).trans ((congrArg (fun c => c.app _ k)
      (ha₀.trans hb₀.symm)).trans (δ_one_component b k).symm))
    rw [δ_naturality_apply, δ_naturality_apply, hm, hm', (NFin.fold m).src_eq,
      (NFin.fold m').src_eq] at e
    obtain rfl : m = m' := congrArg (fun c : ComposableArrows FinPtd.{u} 0 => (c.obj 0).card) e
    exact hm.trans hm'.symm
  have hD (D : K ⟶ (underlying q : SSet.{u})) : (D ≫ (underlying q).ι) ≫ q =
      SSet.const (NFin.pt 1) := by
    rw [Category.assoc, fibre_ι_comp, comp_const]
  have hab : a ≫ q = b ≫ q := by
    refine cylinder_ext ?_ ?_ hc
    · exact congrArg (· ≫ q) (ha₀.trans hb₀.symm)
    · exact (congrArg (· ≫ q) ha₁).trans ((hD D).trans ((hD D').symm.trans
        (congrArg (· ≫ q) hb₁.symm)))
  refine SatakeTheory.areNaturallyEquivalent_of_fibre ?_
  rw [← ha₁, ← hb₁]
  refine hq.areNaturallyEquivalentOver_ends a b hab (fun k => (ha k).1) (fun k => (hb k).1) ?_
  rw [ha₀, hb₀]
  exact CatTransfer.areNaturallyEquivalentOver_rfl f

/-- The cone points of the colimit cocones of the proofs are the official ones. -/
theorem exists_isColimitCocone_iff {K C : SSet.{u}} {F : K ⟶ C} {x : C _⦋0⦌} :
    (∃ η : (coconeSpace_o F) _⦋0⦌, IsColimitCocone_o η ∧ (coconeSpace_o.apex F).app _ η = x) ↔
      ∃ h : K ⊗ Δ[1] ⟶ C, ι₀ ≫ h = F ∧ InfinityCat.IsColimitCocone h x := by
  constructor
  · rintro ⟨η, hη, rfl⟩
    obtain ⟨c, rfl⟩ : ∃ c, (Quasicategory.coconeSpaceEquiv F).hom.app _ c = η :=
      ⟨(Quasicategory.coconeSpaceEquiv F).inv.app _ η, by simp⟩
    rw [Quasicategory.apex_coconeSpaceEquiv]
    exact ⟨_, ι₀_coconeCylinder c, (Quasicategory.isColimitCocone_iff_coconeCylinder c).1 hη⟩
  · rintro ⟨h, hF, hh⟩
    obtain ⟨c, rfl, rfl⟩ := exists_coconeCylinder_eq h x hF hh.1
    exact ⟨_, (Quasicategory.isColimitCocone_iff_coconeCylinder c).2 hh,
      Quasicategory.apex_coconeSpaceEquiv F c⟩

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {S : SymmetricMonoidalQuasicategory.{u}}

/-- **Topological chiral homology.** An object is the chiral homology of a framed manifold with
coefficients in an algebra over the little discs exactly when it is the colimit of a diagram of the
tensor products of the families that the algebra attaches to the families of discs. -/
theorem isChiralHomology_iff (A : DiscAlgebra n S) (M : FramedSubmanifold n E)
    (X : S.underlying _⦋0⦌) :
    A.IsChiralHomology M X ↔
      ∃ h : SSet.uliftFunctor.{u, 0}.obj (Canon.discsOver M) ⊗ Δ[1] ⟶
          (underlying (gammaBase S.diagram) : SSet.{u}),
        IsTensorDiagram (gammaBase S.diagram)
          (SSet.uliftFunctor.{u, 0}.map (Canon.DiscCone.forgetToLittleDiscs M) ≫
            (sectionEquiv A.toSection).1) (ι₀ ≫ h) ∧
          InfinityCat.IsColimitCocone h ((underlyingIso S).hom.app _ X) := by
  have hD := DiscsDiagram.isTensorDiagram_discsDiagram A M
  refine exists_isColimitCocone_iff.trans ⟨?_, ?_⟩
  · rintro ⟨h, hF, hh⟩
    refine ⟨h ≫ (underlyingIso S).hom, ?_, hh.comp_iso _⟩
    rwa [← Category.assoc, hF]
  · rintro ⟨h, hT, hh⟩
    have hq := isCoCartesianFibration_gammaBase S.isQuasicategory
    have := hq.1
    have := quasicategory_fibre (gammaBase S.diagram) (NFin.pt 1)
    obtain ⟨h', h₀, hc⟩ := hh.exists_of_areNaturallyEquivalent_of_apex
      (areNaturallyEquivalent_of_isTensorDiagram hq hT hD)
    refine ⟨h' ≫ (underlyingIso S).inv, ?_, ?_⟩
    · rw [← Category.assoc, h₀, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    · have := hc.comp_iso (underlyingIso S).symm
      simpa using this

end Published3.Links.ChiralHomology
