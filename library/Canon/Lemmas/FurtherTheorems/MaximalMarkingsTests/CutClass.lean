/-
The cuts of isotopic markings of the one-holed torus.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkingsTests.SMove

/-!
# Cuts of isotopic markings

Isotopies keep the classes of loops in the one-holed torus.  So two markings with one cut each, of
independent classes, keep different cuts under isotopies.

## Main results

* `FurtherTheorems.MaximalMarkings.OneHoledTorus.curves_ne`: different cuts.
* `FurtherTheorems.MaximalMarkings.OneHoledTorus.isPreconnected_region`: the cuts do not separate.
-/

open scoped Manifold ContDiff
open Set Function FurtherTheory BordismPresentation.OneHoledTorus BordismPresentation.Markings
open Surface.Planar
open Surface hiding Marking

noncomputable section

namespace FurtherTheorems.MaximalMarkings.OneHoledTorus

/-- Two loops in one simple closed curve have linearly dependent classes. -/
theorem torusClass_mul_eq {γ δ η : C(Circle, Body)} (hη : Injective η) (hγ : range γ ⊆ range η)
    (hδ : range δ ⊆ range η) :
    torusClass γ 0 * torusClass δ 1 = torusClass γ 1 * torusClass δ 0 := by
  have hcomp : ∀ (f : C(Circle, Circle)) (i), torusClass (η.comp f) i =
      torusClass η i * Circle.degree f := fun f => Fin.forall_fin_two.2
    ⟨Circle.degree_comp (ContinuousMap.fst.comp (inclusion.comp η)) f,
      Circle.degree_comp (ContinuousMap.snd.comp (inclusion.comp η)) f⟩
  have key : ∀ {γ : C(Circle, Body)}, range γ ⊆ range η →
      ∃ f : C(Circle, Circle), γ = η.comp f := by
    intro γ hγ
    let e := (η.continuous.isClosedEmbedding hη).isEmbedding.toHomeomorph
    exact ⟨⟨fun z => e.symm ⟨γ z, hγ (mem_range_self z)⟩, by fun_prop⟩, ContinuousMap.ext fun z =>
      (congrArg Subtype.val (e.apply_symm_apply ⟨γ z, hγ (mem_range_self z)⟩)).symm⟩
  obtain ⟨f, rfl⟩ := key hγ
  obtain ⟨g, rfl⟩ := key hδ
  simp only [hcomp]
  ring

/-- Isotopies keep the class of a loop. -/
theorem torusClass_isotopy {h : Homeomorph.fixing ((𝓡∂ 2).boundary Body)}
    (hh : h ∈ Homeomorph.isotopicToOne (Homeomorph.fixing ((𝓡∂ 2).boundary Body)))
    (γ : C(Circle, Body)) :
    torusClass (((h : Body ≃ₜ Body) : C(Body, Body)).comp γ) = torusClass γ := by
  obtain ⟨F⟩ := Homeomorph.mem_isotopicToOne.1 hh
  exact Torus.loopClass_eq_of_homotopic ((ContinuousMap.Homotopic.refl inclusion).comp
    ((show ((h : Body ≃ₜ Body) : C(Body, Body)).Homotopic (ContinuousMap.id Body) from
      ⟨F.toHomotopy⟩).comp (ContinuousMap.Homotopic.refl γ)))

/-- Isotopies do not match cuts with independent classes. -/
theorem curves_ne {M N P Q : Marking eSurface} (hP : M ≈ P) (hQ : N ≈ Q) {γ δ : C(Circle, Body)}
    (hM : M.curves = {range γ}) (hN : N.curves = {range δ})
    (h : torusClass γ 0 * torusClass δ 1 ≠ torusClass γ 1 * torusClass δ 0) :
    P.curves ≠ Q.curves := by
  obtain ⟨g, hg, hc, -⟩ := hP
  obtain ⟨k, hk, hc', -⟩ := hQ
  intro e
  rw [hM, image_singleton, ← range_comp] at hc
  rw [hN, image_singleton, ← range_comp] at hc'
  obtain ⟨η, hη, hr⟩ := P.isSimpleClosedCurve _ (hc ▸ mem_singleton _)
  have hd := torusClass_mul_eq (η := ⟨η, hη.continuous⟩)
    (γ := ((g : Body ≃ₜ Body) : C(Body, Body)).comp γ)
    (δ := ((k : Body ≃ₜ Body) : C(Body, Body)).comp δ) hη.injective hr.superset
    ((singleton_injective (hc'.symm.trans (e.symm.trans hc))).trans hr.symm).subset
  rw [torusClass_isotopy hg, torusClass_isotopy hk] at hd
  exact h hd

/-- A marking which is isotopic to an image of the standard one has one cut, and this cut does not
separate the surface. -/
theorem isPreconnected_region {M P : Marking eSurface}
    {g : homeoGroup eSurface.orientation (∅ : Set Body)}
    (hg : Marking.IsImage (g : Body ≃ₜ Body) starMarking M) (hP : M ≈ P) :
    IsPreconnected (region (𝓡∂ 2) P.curves) ∧ P.curves.ncard = 1 := by
  obtain ⟨h, -, hP⟩ := hP
  have hk := hg.trans hP
  have hb : ∀ x ∈ (𝓡∂ 2).boundary Body, ((h : Body ≃ₜ Body) * g) x = x := fun x hx =>
    (congrArg (h : Body ≃ₜ Body) (g.2.2.1 x hx)).trans (h.2 x hx)
  generalize (h : Body ≃ₜ Body) * g = k at hk hb
  have hc := isPreconnected_image_chart_open.image _ k.continuous.continuousOn
  rw [image_chart_open, k.image_compl, image_union, image_sUnion,
    (image_congr hb).trans (image_id' _)] at hc
  have hs : starMarking.curves = {curve} := rfl
  rw [hk.1, hs]
  refine ⟨hc, ?_⟩
  rw [image_singleton, ncard_singleton]

end FurtherTheorems.MaximalMarkings.OneHoledTorus
