/-
Linear maps from relative skein modules to link diagrams are determined on multicurves.
-/
import Canon.Lemmas.FurtherTheorems.DiagramSkein.FlatCollared
import Canon.Lemmas.FurtherTheorems.DiagramSkein.FlatMap
import Canon.Lemmas.MixedLemmas.Skein.RelMulticurve

/-!
# The diagrams of links with ends on the middle level

Let framed points on the middle level of the thickened surface `F × [0, 1]` be in standard position.
A linear map from their relative skein module to the module of link diagrams of the marked surface
`(F, B)` which sends the flat framings of multicurves to the classes of the multicurves sends every
link with collared rectangles which is immersed in the surface, crossings included, to the class of
its diagram.

## Main results

* `MixedLemmas.Skein.map_mk_eq_of_isShadowDiagramOn`: the value of the map on a link with crossings.
-/

open scoped Manifold ContDiff Topology
open Function Set _root_.Skein _root_.Skein.RelFibred _root_.Skein.SurfaceDiagram

noncomputable section

namespace MixedLemmas.Skein

universe u

/-- **The classes of diagrams are determined on multicurves.**  Let `g` be a linear map from the
relative skein module of framed points on the middle level, in standard position, to the module of
link diagrams which sends the flat framings of multicurves to the classes of the multicurves.  Then
`g` sends the class of every link with collared rectangles whose bands are immersed in the surface,
and whose centre lines have regular shadows, to the class of its diagram. -/
theorem map_mk_eq_of_isShadowDiagramOn {F : Type u} [TopologicalSpace F] [T2Space F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] {B : Set F}
    (hB : B ⊆ (𝓡∂ 2).boundary F) {k : ℕ} {ζ : Fin k → ℝ → F × unitInterval}
    {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)}
    (hst : IsStandardEnds (fun x : F => (x, unitInterval.half)) ζ χ)
    (hsrc : ∀ e, ∃ x₀, (χ e).source ⊆ (chartAt (EuclideanHalfSpace 2) x₀).source)
    {o : Manifold.Orientation (𝓡∂ 2) F}
    (hor : ∀ e, ∀ x ∈ (χ e).source, o.PreservesAt (-HalfPlaneBand.halfPlaneOrientation) (χ e) x)
    {oW : Manifold.Orientation ((𝓡∂ 2).prod (𝓡∂ 1)) (F × unitInterval)} {R : Type*} [CommRing R]
    {A : Rˣ} {g : Directed.RelSkeinModule oW univ ζ R A →ₗ[R] DiagramSkeinModule R A B}
    (hg : ∀ (n m : ℕ) (b : Fin n → ℝ × ℝ → F × unitInterval)
      (a : Fin m → ℝ × ℝ → F × unitInterval) (D : SurfaceDiagram B),
      IsRelLinkParam ((𝓡∂ 2).prod (𝓡∂ 1)) univ ζ b a →
      bandSet b ∪ arcSet a ⊆ univ ×ˢ {unitInterval.half} →
      relCoreSet b a = (fun x => (x, unitInterval.half)) '' D.carrier → D.IsMulticurve →
      g (Directed.RelSkeinModule.mk oW univ ζ R A (bandSet b ∪ arcSet a)) =
        DiagramSkeinModule.mk R A D)
    {δ : ℝ} {n m : ℕ} {b : Fin n → ℝ × ℝ → F × unitInterval}
    {a : Fin m → ℝ × ℝ → F × unitInterval}
    (h : IsRelLinkParam ((𝓡∂ 2).prod (𝓡∂ 1)) univ ζ b a)
    (hcol : IsCollared (fun x : F => (x, unitInterval.half)) χ δ a)
    (him : ∀ x σ, window (relPer n m) x ∈ 𝓝 σ →
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => (relGerm b a x q).1) (σ, 0)))
    (hreg : IsRegularOverOn oW Prod.fst (fun x σ => relGerm b a x (σ, 0)) (relPer n m) univ)
    {D : SurfaceDiagram B}
    (hD : IsShadowDiagramOn oW Prod.fst (fun x σ => relGerm b a x (σ, 0)) (relPer n m) D) :
    g (Directed.RelSkeinModule.mk oW univ ζ R A (bandSet b ∪ arcSet a)) =
      DiagramSkeinModule.mk R A D := by
  have hE := isIBundleWithZeroSection_fst (F := F)
  have hps := hE.isSectioned
  have hba := h.isRelBandGerm hst hcol
  have hζ : ∀ i, ζ i 0 = ((χ i).symm (halfPoint 0 0), unitInterval.half) := fun i =>
    hst.apply_eq i 0 (by norm_num)
  -- the ends of the diagram are the centres of the framed points
  set P : Set F := {x | ∃ i, (x, unitInterval.half) = ζ i 0} with hP
  have hDP : ∀ y ∈ D.carrier, (𝓡∂ 2).IsBoundaryPoint y → y ∈ P := fun y hy hyb => by
    rw [hD.1] at hy
    obtain ⟨x, σ, hσ, rfl⟩ := hy
    have hσn : window (relPer n m) x ∉ 𝓝 σ := fun hσn =>
      ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
        (hps.isInteriorPoint_proj (hba.isInteriorPoint_relGerm hσn)) hyb
    obtain ⟨i, hi, -⟩ := hba.exists_collar_of_window_notMem_nhds hσ hσn
    exact ⟨i, (congrArg (fun z : F × unitInterval => (z.1, unitInterval.half)) hi).trans
      (hζ i).symm⟩
  have hPD : ∀ y ∈ P, y ∈ D.carrier ∧ (𝓡∂ 2).IsBoundaryPoint y := by
    rintro y ⟨i, hi⟩
    rw [hζ] at hi
    have hy : y = (χ i).symm (halfPoint 0 0) := congrArg Prod.fst hi
    refine ⟨?_, hy ▸ (hst.isBoundaryPoint_symm_halfPoint_iff i zero_le_one (by norm_num)).2 le_rfl⟩
    have h1 : ∀ z ∈ relCoreSet b a, z.1 ∈ D.carrier := fun z hz => by
      rw [hD.1]
      obtain ⟨x, σ, hσ, rfl⟩ := mem_relCoreSet_iff.1 hz
      exact ⟨x, σ, hσ, rfl⟩
    obtain ⟨j, hj | hj⟩ := hba.surjective i
    · rw [hy.trans (congrArg Prod.fst hj).symm]
      exact h1 _ (Or.inr ⟨j, 0, le_rfl, zero_le_one, rfl⟩)
    · rw [hy.trans (congrArg Prod.fst hj).symm]
      exact h1 _ (Or.inr ⟨j, 1, zero_le_one, le_rfl, rfl⟩)
  have hend := fun y hy => D.end_mem y (hPD y hy).1 (hPD y hy).2
  have hSE : SpanEnds B ((𝓡∂ 2).boundary F \ P) :=
    ⟨fun y hy => ⟨hB hy, fun hyP => (hend y hyP).1 hy⟩, fun y hy hyM =>
      (hend y (by_contra fun h => hyM ⟨hy, h⟩)).2⟩
  let D₀ : SurfaceDiagram ((𝓡∂ 2).boundary F \ P) :=
    { carrier := D.carrier
      mark := D.mark
      isCompact_carrier := D.isCompact_carrier
      local_model := D.local_model
      mark_eq := D.mark_eq
      end_mem := fun y hy hyb => ⟨fun h => h.2 (hDP y hy hyb), (D.end_mem y hy hyb).2.imp
        fun _ h => ⟨hSE.subset h.1, h.2⟩⟩ }
  -- the diagram map agrees with `g` on multicurves
  have hsrc' : ∀ i, ∃ x₀ : F × unitInterval, (fun x => (x, unitInterval.half)) '' (χ i).source ⊆
      (chartAt (ModelProd (EuclideanHalfSpace 2) (EuclideanHalfSpace 1)) x₀).source := fun i => by
    obtain ⟨x₀, hx₀⟩ := hsrc i
    refine ⟨(x₀, unitInterval.half), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hx₀ hx, mem_chart_source _ unitInterval.half⟩
  obtain ⟨Φ, hΦ⟩ := exists_linearMap_eq_mk_of_flat (by simp) hE hst hsrc' oW R A
  have key : g = hSE.skeinMap R A ∘ₗ Φ := by
    refine LinearMap.ext_on (span_isCollared_section_eq_top (by simp) hE hst hsrc' hor oW R A) ?_
    rintro _ ⟨ε, n, m, b, a, hC, hp, hc, rfl⟩
    have hp' := isRelLinkParam_section hps (fun i t ht => (hst.apply_eq i t ht).symm) hp
    have hc' : IsCollared (fun x : F => (x, unitInterval.half)) χ ε
        fun j q => (a j q, unitInterval.half) := ⟨hc.1, hc.2.1, fun j => by
      obtain ⟨i, i', hi⟩ := hc.2.2 j
      exact ⟨i, i', fun σ hσ t ht => ⟨congrArg (·, unitInterval.half) (hi σ hσ t ht).1,
        congrArg (·, unitInterval.half) (hi σ hσ t ht).2⟩⟩⟩
    have hcore : relCoreSet (fun i q => (b i q, unitInterval.half))
        (fun j q => (a j q, unitInterval.half)) = (fun x => (x, unitInterval.half)) ''
          relCoreSet b a := relCoreSet_comp (fun x => (x, unitInterval.half)) b a
    have hba := hp'.isRelBandGerm hst hc'
    have hba₀ := hp.isRelBandGerm (s := id) (ξ := fun i t => (χ i).symm (halfPoint 0 t))
      ⟨hst.isSmoothChart, hst.ball_subset, hst.disjoint, fun _ _ _ => rfl⟩ hc
    have hsec : ∀ x ∈ relCoreSet (fun i q => (b i q, unitInterval.half))
        (fun j q => (a j q, unitInterval.half)), (x.1, unitInterval.half) = x := by
      rw [hcore]
      rintro _ ⟨x, -, rfl⟩
      rfl
    obtain ⟨D₁, hD₁, h0⟩ := exists_carrier_eq_of_isSmoothRelMulticurve hC
    have hset : (fun x => (x, unitInterval.half)) '' (bandSet b ∪ arcSet a) =
        bandSet (fun i q => (b i q, unitInterval.half)) ∪
          arcSet fun j q => (a j q, unitInterval.half) :=
      (image_union _ _ _).trans (congrArg₂ _ (bandSet_comp _ b).symm (arcSet_map _ a).symm)
    have him : ∀ x σ, window (relPer n m) x ∈ 𝓝 σ → Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2)
        (fun q => (relGerm (fun i q => (b i q, unitInterval.half))
          (fun j q => (a j q, unitInterval.half)) x q).1) (σ, 0)) := fun x σ hσ => by
      have h1 : (fun q => (relGerm (fun i q => (b i q, unitInterval.half))
          (fun j q => (a j q, unitInterval.half)) x q).1) = relGerm b a x := by
        funext q
        induction x using Fin.addCases <;> simp
      rw [h1]
      exact hba₀.injective_mfderiv_relGerm hσ
    have hflat : bandSet (fun i q => (b i q, unitInterval.half)) ∪
        arcSet (fun j q => (a j q, unitInterval.half)) ⊆ univ ×ˢ {unitInterval.half} := by
      rw [← hset]
      rintro _ ⟨x, -, rfl⟩
      exact ⟨mem_univ x, rfl⟩
    rw [hset, hg n m _ _ (hSE.diagram D₁) hp' hflat (hcore.trans (by rw [← hD₁]; rfl))
      (isMulticurve_of_isSmoothRelMulticurve o h0 (hD₁.symm ▸ hC)), LinearMap.comp_apply,
      hΦ ε n m _ _ hp' hc' him (hba.isRegularOverOn_of_section hps hst hsec) D₁
        (hba.isShadowDiagramOn_of_injOn
          (fun x hx y hy hxy => by rw [← hsec x hx, ← hsec y hy, hxy])
          (by rw [hcore, image_image, image_id', hD₁])), SpanEnds.skeinMap_mk]
  rw [key, LinearMap.comp_apply, hΦ δ n m b a h hcol him hreg D₀ hD, SpanEnds.skeinMap_mk]
  rfl

end MixedLemmas.Skein
