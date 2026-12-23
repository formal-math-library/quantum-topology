/-
The value of a graph in space with a link coloured by combinations of modules is that of its
diagrams in the cube.
-/
import Canon.Bridge.Proofs.CGP.Exists.SingleStep
import Canon.Bridge.Proofs.CGP.RecolourLoops
import Canon.Lemmas.Links3.Proofs.CGP.SpaceValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Recolour
import Canon.Published3.CGP.LinkColouring

/-!
# Links in space coloured by combinations of modules

The proofs evaluate a graph in space with a framed link off it, whose components are coloured by
formal combinations of modules, by expanding the colours linearly
(`Canon.SpaceRibbonGraph.valueWithLoops`).  The official value (`Published3.IsLinkColouredValue`) is
that of a closed ribbon diagram of the cube with ribbons over the components of the link.  Every
graph with a link has such a diagram, and there the two agree, as soon as every coloured graph of
the expansion has a value.  Where one has none, there is no official value, while the proofs count
it as zero.

## Main definitions

* `Published3.Links.SpaceGraph.IsLinkDiagram`

## Main results

* `Published3.Links.SpaceGraph.exists_isLinkDiagram`
* `Published3.Links.SpaceGraph.isLinkColouredValue_iff`
-/

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold ContDiff
open QuantumGroup UnrolledSl2
open RibbonGraphB (isEmbeddingOn_ofCoords3)
open RibbonGraphB.Diagram.Realisation (edgeIndex loopIndex)
open Canon (ClosedEmbeddedRibbonGraph FramedLink SpaceRibbonGraph substituteBox)

noncomputable section

namespace Published3.Links.SpaceGraph

attribute [local instance] CGP.Bridge.weightRibbon

variable {r : ℕ} [NeZero r] [r.AtLeastTwo]
  {Λ : RibbonGraphB.Diagram
    (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB r))
    RibbonGraphB.Boundary.empty}
  {G : SpaceRibbonGraph r} {L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
  {κ : Fin L.numComponents → Fin Λ.graph.ribbons}

/-- The ribbon diagram `Λ` of the cube, with its ribbons `κ i`, is a diagram of the graph `G` in
space with the framed link `L` added: the colours of the ribbons `κ i` are distinct and are no
colours of `G`, and if the components of `L` have these colours, `L` and `G` together are isotopic
to a graph that reads `Λ`. -/
def IsLinkDiagram (h : Disjoint L.image G.1.image)
    (Λ : RibbonGraphB.Diagram
      (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB r))
      RibbonGraphB.Boundary.empty)
    (κ : Fin L.numComponents → Fin Λ.graph.ribbons) : Prop :=
  Function.Injective (fun i => Λ.colouring.ribbon (κ i)) ∧
    (∀ i e, CGP.Bridge.toOtherObj (Λ.colouring.ribbon (κ i)) ≠ G.1.strandColour e) ∧
    ∃ G' : SpaceRibbonGraph r,
      (G.withLoops L (fun i => CGP.Bridge.toOtherObj (Λ.colouring.ribbon (κ i))) h).IsIsotopic G' ∧
        IsReading G' (drawing Λ).graph

variable {h : Disjoint L.image G.1.image}

/-- The ribbons over the components of the link are annuli, and no others have their colours. -/
theorem IsLinkDiagram.annular (hΛ : IsLinkDiagram h Λ κ) :
    (∀ i, Λ.graph.annular (κ i) = true) ∧
      ∀ i ρ, Λ.colouring.ribbon ρ = Λ.colouring.ribbon (κ i) → ρ = κ i := by
  obtain ⟨hinj, hG, G', hiso, hread⟩ := hΛ
  have hobj : Function.Injective (CGP.Bridge.toOtherObj (r := r)) :=
    (CGP.Bridge.moduleEquiv r).injective
  obtain ⟨R⟩ := Λ.exists_realisation
  have H := ClosedEmbeddedRibbonGraph.isotopyStep_of_isIsotopic
    (.trans _ _ _ hiso (hread.isIsotopic (isReading_embedded R)))
  obtain ⟨-, -, -, -, -, -, -, -, -, -, eL, eE, -, hL, hE, -⟩ := H
  have key : ∀ i ρ, Λ.colouring.ribbon ρ = Λ.colouring.ribbon (κ i) →
      ρ = (loopIndex Λ (eL (Fin.castAdd _ i))).1 := by
    intro i ρ hρ
    cases ha : Λ.graph.annular ρ
    · obtain ⟨x, hx⟩ := (edgeIndex Λ).surjective ⟨ρ, ha⟩
      obtain ⟨y, rfl⟩ := eE.surjective x
      obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective y
      · exact j.elim0
      · have hy := (hE (finSumFinEquiv (.inr j))).trans
          (congrArg (Sum.elim _ G.1.edgeColour) (finSumFinEquiv.symm_apply_apply (.inr j)))
        exact (hG i (.inr j) (((congrArg CGP.Bridge.toOtherObj (hρ.symm.trans
          (congrArg (fun x => Λ.colouring.ribbon x.1) hx.symm)))).trans hy)).elim
    · obtain ⟨x, hx⟩ := (loopIndex Λ).surjective ⟨ρ, ha⟩
      obtain ⟨y, rfl⟩ := eL.surjective x
      have hi := congrArg CGP.Bridge.toOtherObj
        (hρ.symm.trans (congrArg (fun x => Λ.colouring.ribbon x.1) hx.symm))
      obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective y
      · change Fin L.numComponents at j
        obtain rfl : i = j := hinj (hobj ((hi.trans (hL (finSumFinEquiv (.inl j)))).trans
          (Fin.append_left _ G.1.loopColour j)))
        exact congrArg Subtype.val hx.symm
      · exact (hG i (.inl j) ((hi.trans (hL (finSumFinEquiv (.inr j)))).trans
          (Fin.append_right _ G.1.loopColour j))).elim
  refine ⟨fun i => ?_, fun i ρ hρ => (key i ρ hρ).trans (key i _ rfl).symm⟩
  rw [key i _ rfl]
  exact (loopIndex Λ (eL (Fin.castAdd _ i))).2

/-- **Every graph in space with a framed link off it has a diagram in the cube.** -/
theorem exists_isLinkDiagram (h : Disjoint L.image G.1.image) :
    ∃ (Λ : RibbonGraphB.Diagram
        (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB r))
        RibbonGraphB.Boundary.empty) (κ : Fin L.numComponents → Fin Λ.graph.ribbons),
      IsLinkDiagram h Λ κ := by
  obtain ⟨c, hc, hG⟩ := G.exists_placeholders L.numComponents
  obtain ⟨Λ, G', hiso, hread⟩ := exists_isIsotopic_isReading (G.withLoops L c h)
  obtain ⟨R⟩ := Λ.exists_realisation
  have H := ClosedEmbeddedRibbonGraph.isotopyStep_of_isIsotopic
    (.trans _ _ _ hiso (hread.isIsotopic (isReading_embedded R)))
  obtain ⟨-, -, -, -, -, -, -, -, -, -, eL, -, -, hL, -⟩ := H
  let κ : Fin L.numComponents → Fin Λ.graph.ribbons := fun i =>
    (loopIndex Λ (eL (finSumFinEquiv (.inl i)))).1
  have hκ : (fun i => CGP.Bridge.toOtherObj (Λ.colouring.ribbon (κ i))) = c := funext fun i =>
    (hL (finSumFinEquiv (.inl i))).trans (Fin.append_left _ G.1.loopColour i)
  refine ⟨Λ, κ, fun i j e => hc ?_, fun i e => ?_, G', ?_, hread⟩
  · rw [← hκ]
    exact congrArg CGP.Bridge.toOtherObj e
  · rw [show CGP.Bridge.toOtherObj (Λ.colouring.ribbon (κ i)) = c i from congrFun hκ i]
    exact hG i e
  · rwa [hκ]

/-- A recolouring of a diagram along the ribbons of the link is a diagram of the graph and the link
with these colours. -/
theorem IsLinkDiagram.exists_isReading (hΛ : IsLinkDiagram h Λ κ)
    {V : Fin L.numComponents → WeightModuleB r}
    {Λ' : RibbonGraphB.Diagram
      (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB r))
      RibbonGraphB.Boundary.empty} (hV : Λ.IsRecolouring κ V Λ') :
    ∃ G', (G.withLoops L (fun i => CGP.Bridge.toOtherObj (V i)) h).IsIsotopic G' ∧
      IsReading G' (drawing Λ').graph := by
  obtain ⟨hann, huniq⟩ := hΛ.annular
  obtain ⟨hinj, hG, G', hiso, hread⟩ := hΛ
  have hobj : Function.Injective (CGP.Bridge.toOtherObj (r := r)) :=
    (CGP.Bridge.moduleEquiv r).injective
  have hκ : Function.Injective κ := fun i j e => hinj (congrArg Λ.colouring.ribbon e)
  obtain ⟨R⟩ := Λ.exists_realisation
  obtain ⟨R'⟩ := Λ'.exists_realisation
  refine ⟨_, ?_, isReading_embedded R'⟩
  set c := fun i => CGP.Bridge.toOtherObj (Λ.colouring.ribbon (κ i))
  set σ := extend c (fun i => CGP.Bridge.toOtherObj (V i)) id with hσ
  have hc : Function.Injective c := hobj.comp hinj
  have hcol : ∀ ρ, σ (CGP.Bridge.toOtherObj (Λ.colouring.ribbon ρ)) =
      CGP.Bridge.toOtherObj (Λ.annuliColours κ V ρ) := fun ρ => by
    by_cases hρ : ∃ i, κ i = ρ
    · obtain ⟨i, rfl⟩ := hρ
      rw [Λ.annuliColours_apply hκ]
      exact hc.extend_apply _ _ i
    · push Not at hρ
      rw [Λ.annuliColours_of_ne V hρ]
      exact extend_apply' _ _ _ fun ⟨i, hi⟩ => hρ i (huniq i ρ (hobj hi).symm).symm
  have s₁ := G.substitute_withLoops_isIsotopic hc hG h fun i => CGP.Bridge.toOtherObj (V i)
  have s₂ := ClosedEmbeddedRibbonGraph.IsIsotopic.substitute (f := σ) (g := substituteBox σ)
    (.trans _ _ _ hiso (hread.isIsotopic (isReading_embedded R)))
  have s₃ : ClosedEmbeddedRibbonGraph.IsIsotopic
      ((R.embedded (CGP.weightLabelling Λ.colouring) isEmbeddingOn_ofCoords3 (subset_univ _)
        Λ.not_isFree_empty).substitute σ (substituteBox σ))
      ((R.recolourAnnuli hann V).embedded (CGP.weightLabelling (Λ.recolourAnnuli hann V).colouring)
        isEmbeddingOn_ofCoords3 (subset_univ _) (Λ.recolourAnnuli hann V).not_isFree_empty) :=
    .rel _ _ (ClosedEmbeddedRibbonGraph.IsotopyStep.of_hasPieces
      ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun i => (hcol _).symm, fun i => (hcol _).symm,
        fun j => ?_, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩)
  · obtain ⟨h2, h1⟩ := Λ.figure_recolourAnnuli hκ hann V
    exact .trans _ _ _ (.symm _ _ s₁) (.trans _ _ _ s₂ (.trans _ _ _ s₃
      (RibbonGraphB.Diagram.Realisation.isIsotopic_of_figure_eq
        (Lab := fun K => CGP.weightLabelling K) (F := CGP.Bridge.toOtherObj)
        isEmbeddingOn_ofCoords3 RibbonGraphB.preserves_ofCoords3 (fun _ _ => rfl)
        (fun K K' _ _ he ha => (CGP.Bridge.transfer r).labelling_lab_eq K K' he ha)
        (R.recolourAnnuli hann V) R' (Prod.ext (h1.trans hV.2.symm) (h2.trans hV.1.symm)))))
  · refine Eq.trans ?_ (Canon.CouponLabel.mapColours_substituteBox _ fun a ha => ?_).symm
    · refine (CGP.Bridge.transfer r).labelling_lab_eq _ _ (fun top => ?_)
        (RibbonGraphB.arrowMk_eqToHom_comp _ _ _)
      refine List.map_congr_left fun b hb => Prod.ext ?_ rfl
      exact Λ.annuliColours_of_not_annular hann V _ (Bool.eq_false_iff.2 fun hb' =>
        Λ.graph.annular_not_leg b.1 b.2 j top hb' hb)
    · obtain ⟨i, hi⟩ := (R.embedded (CGP.weightLabelling Λ.colouring) isEmbeddingOn_ofCoords3
        (subset_univ _) Λ.not_isFree_empty).1.exists_edgeColour_eq j ha
      rw [← hi]
      exact (hcol _).trans (congrArg _
        (Λ.annuliColours_of_not_annular hann V _ (edgeIndex Λ i).2))

open scoped Classical in
omit [NeZero r] in
/-- The value of a graph with a link coloured by combinations of official modules, expanded over
these modules. -/
theorem valueWithLoops_eq_sum (h : Disjoint L.image G.1.image)
    (Ω : Fin L.numComponents → WeightModuleB r →₀ ℂ) :
    G.valueWithLoops L (fun i => (Ω i).mapDomain CGP.Bridge.toOtherObj) =
      ∑ V ∈ Fintype.piFinset fun i => (Ω i).support, (∏ i, Ω i (V i)) *
        (G.withLoops L (fun i => CGP.Bridge.toOtherObj (V i)) h).value := by
  have hobj : Function.Injective (CGP.Bridge.toOtherObj (r := r)) :=
    (CGP.Bridge.moduleEquiv r).injective
  rw [SpaceRibbonGraph.valueWithLoops, dif_pos h]
  symm
  refine Finset.sum_bij (fun V _ i => CGP.Bridge.toOtherObj (V i)) (fun V hV => ?_)
    (fun V _ V' _ e => funext fun i => hobj (congrFun e i)) (fun c hc => ?_) fun V _ => ?_
  · refine Fintype.mem_piFinset.2 fun i => ?_
    rw [Finsupp.mapDomain_support_of_injective hobj]
    exact Finset.mem_image_of_mem _ (Fintype.mem_piFinset.1 hV i)
  · have hc' : ∀ i, ∃ X ∈ (Ω i).support, CGP.Bridge.toOtherObj X = c i := fun i => by
      have := Fintype.mem_piFinset.1 hc i
      rwa [Finsupp.mapDomain_support_of_injective hobj, Finset.mem_image] at this
    choose V hV hVc using hc'
    exact ⟨V, Fintype.mem_piFinset.2 hV, funext hVc⟩
  · simp_rw [Finsupp.mapDomain_apply hobj]

/-- **Links coloured by combinations of modules.**  Let `Λ`, with its ribbons `κ i`, be a diagram in
the cube of the graph `G` in space with the framed link `L`, and let `Ω i` be formal combinations of
modules.  The number `x` is the official value of `Λ` with the ribbons `κ i` coloured by `Ω i`
exactly when all coloured graphs of the expansion have a value and `x` is the value of `G` with `L`
coloured by `Ω i`. -/
theorem isLinkColouredValue_iff (hΛ : IsLinkDiagram h Λ κ)
    (Ω : Fin L.numComponents → WeightModuleB r →₀ ℂ) (x : ℂ) :
    IsLinkColouredValue r Λ κ Ω x ↔
      (∀ V ∈ Fintype.piFinset fun i => (Ω i).support,
        ∃ y, (G.withLoops L (fun i => CGP.Bridge.toOtherObj (V i)) h).HasValue y) ∧
      G.valueWithLoops L (fun i => (Ω i).mapDomain CGP.Bridge.toOtherObj) = x := by
  classical
  rw [valueWithLoops_eq_sum h]
  have key : ∀ {V : Fin L.numComponents → WeightModuleB r} {Λ'}, Λ.IsRecolouring κ V Λ' → ∀ y,
      (G.withLoops L (fun i => CGP.Bridge.toOtherObj (V i)) h).HasValue y ↔
        CGP.IsRenormalizedValue r Λ' y := fun hV y => by
    obtain ⟨G', hiso, hread⟩ := hΛ.exists_isReading hV
    rw [← hasValue_iff hread, SpaceRibbonGraph.hasValue_iff_of_isIsotopic hiso]
  constructor
  · rintro ⟨-, v, hv, rfl⟩
    have hval : ∀ V ∈ Fintype.piFinset fun i => (Ω i).support,
        (G.withLoops L (fun i => CGP.Bridge.toOtherObj (V i)) h).HasValue (v V) := fun V hV => by
      obtain ⟨Λ', hV', hx⟩ := hv V hV
      exact (key hV' _).2 hx
    exact ⟨fun V hV => ⟨_, hval V hV⟩, Finset.sum_congr rfl fun V hV => by
      rw [(hval V hV).value_eq]⟩
  · rintro ⟨hval, rfl⟩
    refine ⟨Nat.AtLeastTwo.prop, fun V =>
      (G.withLoops L (fun i => CGP.Bridge.toOtherObj (V i)) h).value, fun V hV => ?_, rfl⟩
    obtain ⟨y, hy⟩ := hval V hV
    obtain ⟨Λ', hV'⟩ := Λ.exists_isRecolouring_of_annular κ
      (fun i j e => hΛ.1 (congrArg Λ.colouring.ribbon e)) hΛ.annular.1 V
    exact ⟨Λ', hV', (key hV' _).1 (by simpa only [hy.value_eq] using hy)⟩

end Published3.Links.SpaceGraph

end
