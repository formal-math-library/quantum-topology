import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.LinearFunctors.OperadicLinear
import Canon.Lemmas.InfinityCat.LinearFunctors.UnderlyingFunctor
import Canon.Lemmas.InfinityCat.Monadicity.InvertibleArrows
import Canon.Lemmas.InfinityCat.Transport.Equivalence

/-!
# Linear functors that preserve colimits

Let `K` be a collection of simplicial sets.  The linear functors over the operad `LM^⊗` of left
modules whose functors `M ⟶ N` preserve the colimits of the shapes in `K` form an infinity-category
equivalent to that of the linear functors over `N(Δᵒᵖ)` whose underlying functors preserve them.

## Main results

* `InfinityCat.exists_isEquivalence_linearFunctorsPreserving`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open FurtherTheory (linearFunctorsPreserving)

noncomputable section

namespace InfinityCat

open LinearFunctors

/-- Functors that correspond to each other under equivalences preserve the same colimits. -/
theorem forall_mapsToColimit_iff {X X' Y Y' : SSet.{u}} {f : X ⟶ Y} {g : X' ⟶ Y'} {a : X ⟶ X'}
    {b : Y ⟶ Y'} (ha : IsEquivalence a) (hb : IsEquivalence b) (h : f ≫ b = a ≫ g) (S : SSet.{u}) :
    (∀ (d : S ⟶ X) (c : (coconeSpace d) _⦋0⦌), SSet.IsColimitCocone c → MapsToColimit f c) ↔
      ∀ (d : S ⟶ X') (c : (coconeSpace d) _⦋0⦌), SSet.IsColimitCocone c → MapsToColimit g c := by
  have := hb.1
  have := hb.2.1
  constructor
  · intro hf d c hc
    obtain ⟨hX, hX', a', h₁, h₂⟩ := id ha
    have ha' : IsEquivalence a' := ⟨hX', hX, a, h₂.symm, h₁.symm⟩
    have e : AreNaturallyEquivalent (a' ≫ f ≫ b) g := by
      rw [h, ← Category.assoc]
      simpa using h₂.comp_right g
    have hc' := ((ha'.mapsToColimit_iff c).2 hc).comp fun c' hc' => (hf _ c' hc').comp
      fun c'' hc'' => (hb.mapsToColimit_iff c'').2 hc''
    rw [mapsToColimit_iff_isColimitCocone] at hc' ⊢
    exact (IsColimitCocone.comp_iff_of_areNaturallyEquivalent e (ι₁_coconeCylinder c)).1 hc'
  · intro hg d c hc
    have hc' := ((ha.mapsToColimit_iff c).2 hc).comp fun c' hc' => hg _ c' hc'
    rw [← h, mapsToColimit_iff_isColimitCocone, ← Category.assoc] at hc'
    exact (mapsToColimit_iff_isColimitCocone f c).2
      ((hb.isColimitCocone_comp_iff (ι₁_comp_comp_eq_const f (ι₁_coconeCylinder c))).1 hc')

/-- Equivalent linear functors have equivalent underlying functors. -/
theorem areNaturallyEquivalent_underlying {A M N : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}
    {r' : N ⟶ A} [InnerFibration r'] [InnerFibration (r' ≫ p)]
    {v w : (linearFunctors p r r' : SSet.{u}) _⦋0⦌} {g : Edge v w} (hg : IsInvertibleEdge g)
    (hv : IsLinearFunctor p r r' ((homVertexEquiv M N).symm v.1))
    (hw : IsLinearFunctor p r r' ((homVertexEquiv M N).symm w.1)) :
    AreNaturallyEquivalent hv.underlying hw.underlying := by
  have h : AreNaturallyEquivalentOver r' ((homVertexEquiv M N).symm v.1)
      ((homVertexEquiv M N).symm w.1) :=
    FurtherTheory.SetCentres.areNaturallyEquivalentOver_of_isInvertibleEdge (Subcomplex.ι _)
      (homVertexEquiv _ _ r) (by
        rw [← Subcomplex.homOfLE_ι (show linearFunctors p r r' ≤ fibre ((ihom M).map r') _ from
          inf_le_left), Category.assoc, fibre_ι_comp, comp_const]) hg
  obtain ⟨T, h₀, h₁, hT, hi⟩ := h.exists_invertibleTransformation
  exact (areNaturallyEquivalentOver_of_transformation (q := r' ≫ p) T h₀ h₁
    (by rw [reassoc_of% hT]) hi).fibreMap _

/-- **Linear functors that preserve colimits.**  The equivalence between the linear functors over
`LM^⊗` and those over `N(Δᵒᵖ)` restricts to the functors that preserve the colimits of the shapes in
`K`. -/
theorem exists_isEquivalence_linearFunctorsPreserving {M N : SSet.{u}} {q : M ⟶ lmNerve.{u}}
    {q' : N ⟶ lmNerve.{u}} (hq : SSet.IsLeftTensored q) (hq' : SSet.IsLeftTensored q')
    {φ : lmAlgebraPart q ⟶ lmAlgebraPart q'} (hφ : φ ≫ lmAlgebraProj q' = lmAlgebraProj q)
    (hφ' : ∀ e, IsCoCartesianEdge (lmAlgebraProj q) e →
      IsCoCartesianEdge (lmAlgebraProj q') (φ.app _ e)) (K : Set SSet.{u}) :
    ∃ R : ((operadicLinearFunctors q q' φ ⊓ fullSubcomplex ((ihom M).obj N)
        {x | ∃ h : IsOperadicLinearFunctor q q' φ ((homVertexEquiv M N).symm x), ∀ S ∈ K,
          ∀ (d : S ⟶ lmModuleFiber q) (c : (coconeSpace d) _⦋0⦌),
            SSet.IsColimitCocone c → MapsToColimit h.onModules c} :
        ((ihom M).obj N).Subcomplex) : SSet.{u}) ⟶
      linearFunctorsPreserving (operadicMonoidal q') (operadicTensored q ≫ operadicMonoidalMap φ hφ)
        (operadicTensored q') K, IsEquivalence R := by
  have hqc : IsCoCartesianFibration q := (ComplementaryLemmas.isCocartesianFibration_iff q).1 hq.1
  have hqc' : IsCoCartesianFibration q' := (ComplementaryLemmas.isCocartesianFibration_iff q').1 hq'.1
  have hp := (isCoCartesianFibration_operadicTensored hqc').1
  have := (isIsofibration_operadicTensored hqc').2.2.1
  obtain ⟨R, hR, hRe⟩ := exists_isEquivalence_linearFunctors hq hq' hφ hφ'
  refine hRe.exists_inf_fullSubcomplex (fun v => ?_) fun v w g hg => ?_
  · obtain ⟨F, hF, rfl⟩ : ∃ (F : M ⟶ N) (hF : IsOperadicLinearFunctor q q' φ F),
        v = ⟨homVertexEquiv M N F, vertex_mem_operadicLinearFunctors hF⟩ :=
      ⟨_, (vertex_mem_fullSubcomplex_iff _).1 v.2.2,
        Subtype.ext (Equiv.apply_symm_apply _ _).symm⟩
    have hL := (vertex_mem_linearFunctors_iff _).1
      (R.app _ ⟨homVertexEquiv M N F, vertex_mem_operadicLinearFunctors hF⟩).2
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Equiv.symm_apply_apply]
    rw [value_eq_tensored hR hF] at hL ⊢
    obtain ⟨a, b, ha, hb, hab⟩ := hF.exists_underlying_comp hqc hqc'
      (by rw [Category.assoc, operadicMonoidalMap_operadicMonoidal]) rfl hL
    exact ⟨fun ⟨_, h⟩ => ⟨hL, fun S hS => (forall_mapsToColimit_iff ha hb hab S).2 (h S hS)⟩,
      fun ⟨_, h⟩ => ⟨hF, fun S hS => (forall_mapsToColimit_iff ha hb hab S).1 (h S hS)⟩⟩
  · rintro ⟨hw, h⟩
    have hv := (vertex_mem_linearFunctors_iff _).1 v.2
    have e := areNaturallyEquivalent_underlying hg hv hw
    have := quasicategory_fibre (operadicTensored q' ≫ operadicMonoidal q')
      (NDelta.pt fun _ => ⦋0⦌)
    refine ⟨hv, fun S hS d c hc => (mapsToColimit_iff_isColimitCocone _ c).2 ?_⟩
    exact (IsColimitCocone.comp_iff_of_areNaturallyEquivalent e (ι₁_coconeCylinder c)).2
      ((mapsToColimit_iff_isColimitCocone _ c).1 (h S hS d c hc))

end InfinityCat
