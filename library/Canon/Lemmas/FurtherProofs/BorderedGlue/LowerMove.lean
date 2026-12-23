/-
Slides of the α-curves on one chart at the puncture.
-/
import Canon.Lemmas.FloerTheory.BorderedMoves.CarriedIsotopy
import Canon.Lemmas.FloerAnalysis.CONT.Transport.Diagram
import Canon.Lemmas.FloerAnalysis.HS.SlideConfigExists
import Canon.Lemmas.FurtherProofs.BorderedGlue.CommonNode

/-!
# Slides of the α-curves

Let the α-curves of the right piece change by a slide off an open set about the closure of the
chart and let both diagrams be provincially admissible.  A property that follows the moves holds
at the diagram when it holds at a diagram matched to the slid one by the end of an isotopy that is
the identity on the closure of the chart.

## Main results

* `FurtherProofs.BorderedGlue.exists_match_of_isotopy`: the carried diagram.
* `FurtherProofs.BorderedGlue.exists_match_of_slide`: the moved diagram.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric HeegaardFloer Manifold3 FloerAnalysis BorderedFloer BorderedFloer.Gluing
open FloerAnalysis.Isotopy (IsCircleWitness AmbientIsotopy isSmoothCircleIsotopy_mono
  disjoint_of_isotopy)
open FloerTheory.BorderedMoves (AlphaCurves BetaCurves SurfaceMatch surfaceMatchOfIsotopy)

open FloerTheory.BorderedUniqueness.Glue

noncomputable section

namespace FurtherProofs.BorderedGlue

variable {k : ℕ} {W : PointedMatchedCircle k}
  {L : AnalyticBorderedDiagram W.reverse} [NeZero L.genus]
  {P : AnalyticBorderedDiagram W → Prop} {H : AnalyticBorderedDiagram W}

omit P in
/-- The upper circles of carried right circles, when the left circles are fixed. -/
theorem range_upperWith_comp (Ψ : GluedSurface L H → GluedSurface L H)
    (hfix : EqOn Ψ id (fixedSide L H)) {c d : Fin H.genus → Circle → GluedSurface L H}
    (hd : range (range ∘ d) = range fun j => Ψ '' range (c j)) :
    range (range ∘ upperWith L H d) = range fun i => Ψ '' range (upperWith L H c i) := by
  rw [range_upperWith, hd, show (fun i => Ψ '' range (upperWith L H c i)) =
    image Ψ ∘ (range ∘ upperWith L H c) from rfl, range_comp, range_upperWith, image_union,
    ← range_comp, ← range_comp]
  refine congrArg (· ∪ _) (congrArg range (funext fun j => ?_))
  exact (((hfix.mono (range_subset_iff.2 fun s =>
    left_mem_fixedSide L H (beta_notMem L j s))).image_eq).trans (image_id _)).symm

omit P in
omit [NeZero L.genus] in
/-- **An isotopy of the piece fixing the chart and some further points** as one of the glued
surface fixing the fixed side and those points. -/
theorem exists_glued_isotopy (Q : Set (GluedSurface L H))
    (Φ : AmbientIsotopy 𝓘(ℝ, ℂ) (avoidSet L H Q)) :
    ∃ Ψ : AmbientIsotopy 𝓘(ℝ, ℂ) (fixedSide L H ∪ Q),
      ∀ y ∈ (right L H).source, Ψ.map 1 (right L H y) = right L H (Φ.map 1 y) := by
  have : CompactSpace H.Surface := H.compactSpace
  obtain ⟨hr, hr'⟩ := mdifferentiableOn_right L H
  set K : Set H.Surface := H.endChart.sourceᶜ
  have hK : K ⊆ (right L H).source := fun y hy =>
    mem_piece' L H (notMem_disc H hy (ball_subset_ball (by norm_num)))
  obtain ⟨Ψ, hΨ⟩ := exists_ambientIsotopy_image (right L H)
    (StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn (right L H).open_source hr)
    (StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn (right L H).open_target hr')
    H.endChart.open_source.isClosed_compl.isCompact hK
    (Φ.restrict fun y hy => Or.inl (subset_closure (not_not.1 hy)))
  refine ⟨{ Ψ with map_eq_self := fun t x hx => ?_ }, fun y hy => (hΨ 1 y hy).2⟩
  by_cases hxK : x ∈ right L H '' K
  · obtain ⟨y, hy, rfl⟩ := hxK
    rw [(hΨ t y (hK hy)).2]
    refine congrArg (right L H) (Φ.map_eq_self t y ?_)
    by_cases hcl : y ∈ closure H.endChart.source
    · exact Or.inl hcl
    · refine Or.inr ⟨right L H y, ⟨?_, fun hf => hf ⟨y, hcl, rfl⟩⟩,
        (right L H).left_inv (hK hy)⟩
      exact hx.resolve_left fun hf => hf ⟨y, hcl, rfl⟩
  · exact Ψ.map_eq_self t x hxK

omit P in
omit [NeZero L.genus] in
/-- **Curves carried by an isotopy** that fixes the closure of the chart: the diagram with the
carried curves is matched to the first one by the end of the isotopy. -/
theorem exists_match_of_isotopy {A A' : AlphaCurves H 1} (hx : A.Crosses (BetaCurves.self H))
    (hβ : ∀ j, Disjoint (range (H.beta j)) (closure H.endChart.source))
    (Φ : AmbientIsotopy 𝓘(ℝ, ℂ) (closure H.endChart.source))
    (hΦc : ∀ i, Φ.map 1 '' range (A.arc i) = range (A'.arc i))
    (hΦα : range (range ∘ fun i => Φ.map 1 ∘ A.alpha i) = range (range ∘ A'.alpha)) :
    ∃ (B : BetaCurves H 1) (hX : A'.Crosses B)
      (g : SurfaceMatch (alphaDiagram A hx) (curvesDiagram A' B hX)),
      g.MatchesAlpha ∧ g.MatchesBeta ∧ g.MatchesArcs ∧ (∀ y, g.map y = Φ.map 1 y) ∧
        ∀ j, range (B.beta j) = Φ.map 1 '' range (H.beta j) := by
  have hgfix : EqOn (Φ.map 1) id (closure H.endChart.source) := fun y hy => Φ.map_eq_self 1 y hy
  have hN : H.endChart.source ∈ 𝓝 H.puncture :=
    H.endChart.open_source.mem_nhds H.endChart_spec.1
  set e₀ := surfaceMatchOfIsotopy H hN (Φ.restrict subset_closure)
  let e : SurfaceMatch (alphaDiagram A hx) H := ⟨e₀.map, e₀.positive, e₀.map_puncture, e₀.map_end⟩
  obtain ⟨r, hr, A₃, B₃, hx₃, -, -, -, -, hA₃, hA₃', hB₃⟩ := e.exists_carried rfl
  have hB₃' : ∀ j, range (B₃.beta j) = Φ.map 1 '' range (H.beta j) := fun j => by
    rw [hB₃, range_comp]
    rfl
  set B' := betaWiden B₃ fun j => by
    rw [hB₃']
    refine disjoint_left.2 ?_
    rintro _ ⟨y, hy, rfl⟩ hs'
    have hfix := (Φ.map 1).injective (hgfix (subset_closure hs'))
    exact disjoint_left.1 (hβ j) hy (subset_closure (hfix ▸ hs'))
  have hαr : range (range ∘ A'.alpha) = range fun i => Φ.map 1 '' range (A.alpha i) :=
    hΦα.symm.trans (congrArg range (funext fun i => range_comp (Φ.map 1) (A.alpha i)))
  have hX : A'.Crosses B' :=
    FloerTheory.BorderedMoves.AlphaCurves.crosses_of_range_eq (A' := A'.shrink hr.1 hr.2)
      (B' := B₃) hr.1 hx₃
      (hαr.trans (congrArg range (funext fun i => by
        rw [Function.comp_apply, hA₃, range_comp]; rfl)))
      (fun i => by rw [hA₃', range_comp]; exact (hΦc i).symm) rfl
  refine ⟨B', hX, ⟨e₀.map, e₀.positive, e₀.map_puncture, e₀.map_end⟩, ?_,
    ⟨Equiv.refl _, fun j => (hB₃' j).symm⟩, hΦc, fun _ => rfl, hB₃'⟩
  obtain ⟨τ, hτ⟩ := Transport.exists_equiv_of_range_eq
    (Transport.injective_range_of_disjoint A'.circle_spec.2)
    (fun i i' h => by
      by_contra hne
      obtain ⟨p, hp⟩ := (range_nonempty (A.alpha i)).image (Φ.map 1)
      exact disjoint_left.1 (disjoint_image_of_injective (Φ.map 1).injective
        (A.circle_spec.2 hne)) hp ((show Φ.map 1 '' range (A.alpha i) = _ from h) ▸ hp)) hαr
  exact ⟨τ, hτ⟩

/-- **Slides of the α-curves.** -/
theorem exists_match_of_slide (hL : L.IsAdmissible) (hm : IsRangeInvariant L P)
    (htr : IsTranslateInvariant L P) (hfi : IsFingerInvariant L P)
    (hlo : IsLowerSlideInvariant L P) {φ : ℂ → H.Surface} (hφ : IsDiscEnd H φ)
    {A : AlphaCurves H 1} (hx : A.Crosses (BetaCurves.self H)) (hH : H.IsProvinciallyAdmissible)
    (hA : (alphaDiagram A hx).IsProvinciallyAdmissible)
    (hβ : ∀ j, Disjoint (range (H.beta j)) (closure H.endChart.source))
    (harc : ∀ i, IsPreconnected (range (H.arc i) ∩ closure H.endChart.source)) {S : Set H.Surface}
    (hS : IsOpen S) (hcl : closure H.endChart.source ⊆ S)
    (hs : IsSlideOff S H.alpha H.arc A.alpha A.arc) :
    ∃ (X : AnalyticBorderedDiagram W) (g : SurfaceMatch (alphaDiagram A hx) X),
      g.MatchesAlpha ∧ g.MatchesBeta ∧ g.MatchesArcs ∧
      (∀ N : Set H.Surface, closure H.endChart.source ⊆ N →
        closure X.endChart.source ⊆ g.map '' N) ∧
      (∃ ψ, IsDiscEnd X ψ) ∧
      (∀ i, IsPreconnected (range (X.arc i) ∩ closure X.endChart.source)) ∧ (P X → P H) := by
  obtain ⟨hc, hα⟩ := hs.inter_eq
  have h1S : φ 1 ∈ S := hcl (hφ.closure_eq ▸ ⟨1, by simp, rfl⟩)
  have hφA : IsDiscEnd (alphaDiagram A hx) φ := by
    refine ⟨hφ.continuousOn, hφ.injOn, hφ.eqOn, hφ.mem_closure, fun h => hφ.notMem_alphaSet ?_⟩
    change φ 1 ∈ {H.puncture} ∪ (⋃ i, range (A.alpha i)) ∪ ⋃ i, range (A.arc i) at h
    rcases h with (h | h) | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (hα.le ⟨h, h1S⟩).1)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact Or.inr (mem_iUnion.2 ⟨i, ((hc i).le ⟨hi, h1S⟩).1⟩)
  obtain ⟨Q₀, Q₁, Q, c, u₀, hQ₀, hQ₁, hQ, hu₀, u₁, v, v', hi, hQS⟩ :=
    exists_common_node hL hφ hφA hH hA hβ hS hcl hα hc
  -- the slide at the moved β-circles
  set H₂ := v.diagram with hH₂
  let A₂ : AlphaCurves H₂ 1 :=
    ⟨A.alpha, A.arc, A.circle_spec, A.arc_spec, A.arc_rays, A.connected⟩
  have hx₂ : A₂.Crosses (BetaCurves.self H₂) := v'.system.crosses_alpha v'.crosses
  have hup : (gluedBased L H₂).upper = upperWith L H c := upper_gluedBased v.system v.crosses
  have hslide : IsLowerSlide L H₂ Q A₂ := by
    refine hs.mono (union_subset hcl ?_)
    rintro _ ⟨p, ⟨hp, hpf⟩, rfl⟩
    exact hQS ⟨p, ⟨hp, hpf⟩, rfl⟩
  obtain ⟨A', B₄, hx', Φ, hΦc, hΦα, hB₄, hiB, hiff⟩ := hlo H₂ Q A₂ hx₂ hQ (hup ▸ v.witness :
      IsCircleWitness (range (gluedBased L H₂).w) Q (gluedBased L H₂).lower
        (gluedBased L H₂).upper) (hup ▸ v'.witness :
      IsCircleWitness (range (gluedBased L H₂).w) Q (gluedBased L (alphaDiagram A₂ hx₂)).lower
        (gluedBased L H₂).upper)
    (fun j => disjoint_left.2 fun y ⟨s, hs'⟩ hy =>
      (v.system.mem_target j s).2 (mem_of_eq_of_mem hs' hy)) harc hslide
  have hΦc' : ∀ i, Φ.map 1 '' range (A.arc i) = range (A'.arc i) := hΦc
  let A'' : AlphaCurves H 1 :=
    ⟨A'.alpha, A'.arc, A'.circle_spec, A'.arc_spec, A'.arc_rays, A'.connected⟩
  let Φ₀ : AmbientIsotopy 𝓘(ℝ, ℂ) (avoidSet L H Q) := Φ
  have hgfix : EqOn (Φ₀.map 1) id (closure H.endChart.source) := fun y hy =>
    Φ₀.map_eq_self 1 y (Or.inl hy)
  -- the carried diagram
  obtain ⟨B', hX, g, hαg, hβg, hcg, hg, hB₃'⟩ :=
    exists_match_of_isotopy (A' := A'') hx hβ (Φ₀.restrict subset_union_left) hΦc' hΦα
  replace hB₃' : ∀ j, range (B'.beta j) = Φ₀.map 1 '' range (H.beta j) := hB₃'
  have hαr : range (range ∘ A''.alpha) = range fun i => Φ₀.map 1 '' range (A.alpha i) :=
    hΦα.symm.trans (congrArg range (funext fun i => range_comp (Φ₀.map 1) (A.alpha i)))
  let X := curvesDiagram A'' B' hX
  have hclX : ∀ y ∈ closure H.endChart.source, Φ₀.map 1 y = y := hgfix
  have hψ : IsDiscEnd X φ := by
    refine ⟨hφ.continuousOn, hφ.injOn, hφ.eqOn, hφ.mem_closure, fun h => hφA.notMem_alphaSet ?_⟩
    have hfix : Φ₀.map 1 (φ 1) = φ 1 := hclX _ (hφ.closure_eq ▸ ⟨1, by simp, rfl⟩)
    have hback : ∀ T : Set H.Surface, φ 1 ∈ Φ₀.map 1 '' T → φ 1 ∈ T := fun T => by
      rintro ⟨y, hy, hye⟩
      rwa [← (Φ₀.map 1).injective (hye.trans hfix.symm)]
    change φ 1 ∈ {H.puncture} ∪ (⋃ i, range (A''.alpha i)) ∪ ⋃ i, range (A''.arc i) at h
    rcases h with (h | h) | h
    · exact Or.inl (Or.inl h)
    · rw [← sUnion_range] at h
      obtain ⟨T, hT, hmem⟩ := h
      obtain ⟨i, rfl⟩ := hαr.le hT
      exact Or.inl (Or.inr (mem_iUnion.2 ⟨i, hback _ hmem⟩))
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact Or.inr (mem_iUnion.2 ⟨i, hback _ ((hΦc' i).ge hi)⟩)
  refine ⟨X, g, hαg, hβg, hcg, fun N hN' y hy => ⟨y, hN' hy, (hg y).trans (hclX y hy)⟩, ⟨φ, hψ⟩,
    fun i => ?_, ?_⟩
  · -- the isotopy and the slide change nothing in the closure of the chart
    refine (?_ : range (A'.arc i) ∩ closure H.endChart.source =
      range (H.arc i) ∩ closure H.endChart.source) ▸ harc i
    have hAH : range (A.arc i) ∩ closure H.endChart.source =
        range (H.arc i) ∩ closure H.endChart.source := by
      rw [← inter_eq_right.2 hcl, ← inter_assoc, hc i, inter_assoc]
    rw [← hΦc' i, ← hAH]
    refine (congrArg (_ ∩ ·) ((EqOn.image_eq (f₂ := id) hgfix).trans (image_id _)).symm).trans ?_
    refine (image_inter (f := Φ₀.map 1) (Φ₀.map 1).injective).symm.trans ?_
    exact ((EqOn.image_eq (f₂ := id) fun y hy => hgfix hy.2).trans (image_id _))
  -- the isotopy on the glued surface carries the first nodes to nodes of the new diagram
  obtain ⟨Ψ, hΨ⟩ := exists_glued_isotopy Q Φ₀
  set ψ := Ψ.map 1
  have hfix : EqOn ψ id (fixedSide L H) := fun x hx' => Ψ.map_eq_self 1 x (Or.inl hx')
  have hψQ : ψ '' Q = Q :=
    ((EqOn.image_eq (f₂ := id) fun x hx' => Ψ.map_eq_self 1 x (Or.inr hx'))).trans (image_id Q)
  have hw : ∀ y ∈ range (gluedBased L H).w, ψ.toHomeomorph y = y := fun y hy =>
    hfix (range_w_subset_fixedSide hy)
  have hlow : range (range ∘ (gluedBased L X).lower) =
      range fun i => ψ.toHomeomorph '' range ((gluedBased L (alphaDiagram A hx)).lower i) :=
    range_lower_eq_image (hx₁ := hx) (hx₂ := hX) ψ (Φ₀.map 1) (Φ₀.map 1).injective hΨ hfix hgfix
      hαr fun i => (hΦc' i).symm
  set b : Fin H.genus → Circle → GluedSurface L H := fun j => right L H ∘ H.beta j
  set d₀ : Fin H.genus → Circle → GluedSurface L H := fun j => right L H ∘ B'.beta j
  have hd₀ : range (range ∘ d₀) = range fun j => ψ '' range (b j) := by
    refine congrArg range (funext fun j => ?_)
    show range (right L H ∘ B'.beta j) = ψ '' range (right L H ∘ H.beta j)
    rw [range_comp, hB₃', range_comp (right L H), image_image, image_image]
    exact image_congr fun y hy => (hΨ y (mem_source_of_notMem_closure L H
      (disjoint_left.1 (hβ j) hy))).symm
  have hXcl : ∀ j, Disjoint (range (X.beta j)) (closure X.endChart.source) := fun j => by
    refine disjoint_left.2 fun z hz hs' => ?_
    obtain ⟨y, hy, rfl⟩ := (hB₃' j).le hz
    have hfix' := (Φ₀.map 1).injective (hgfix hs')
    exact disjoint_left.1 (hβ j) hy (hfix' ▸ hs')
  have uX : IsRightNode L X (ψ '' Q₁) d₀ := ⟨isRightSystem_self L X hXcl, crossesLower_self L X,
    isCircleWitness_image ψ.toHomeomorph hw u₁.witness hlow (range_upperWith_comp ψ hfix hd₀)⟩
  have hdiagX : uX.diagram = X := rightDiagram_eq_self uX.system _ fun j => rfl
  -- the carried circles in general position
  set d : Fin H.genus → Circle → GluedSurface L H := fun j => ψ ∘ c j
  have hdc : range (range ∘ d) = range fun j => ψ '' range (c j) :=
    congrArg range (funext fun j => range_comp ψ (c j))
  have hQ₁c : Disjoint Q₁ (circleSet c) :=
    (disjoint_of_isotopy hi).mono_left (subset_union_right.trans subset_union_right)
  have hQc : Disjoint (fixedSide L H ∪ Q) (circleSet c) :=
    disjoint_union_left.2 ⟨v.system.notMem, v.disjoint_witness⟩
  have hcd : circleSet d = ψ '' circleSet c := by
    rw [circleSet, circleSet, image_iUnion]
    exact iUnion_congr fun j => range_comp ψ (c j)
  have himK : ψ '' (fixedSide L H ∪ Q) = fixedSide L H ∪ Q :=
    ((EqOn.image_eq (f₂ := id) fun x hx' => Ψ.map_eq_self 1 x hx')).trans (image_id _)
  set K := fixedSide L H ∪ (Q ∪ ψ '' Q₁)
  have hK : IsClosed K := (isClosed_fixedSide L H).union (hQ.union (hQ₁.image _)).isClosed
  have hdK : Disjoint K (circleSet d) := by
    rw [show K = ψ '' ((fixedSide L H ∪ Q) ∪ Q₁) by rw [image_union, himK, union_assoc], hcd]
    exact disjoint_image_of_injective ψ.injective (disjoint_union_left.2 ⟨hQc, hQ₁c⟩)
  have : IsManifold 𝓘(ℝ, ℂ) ∞ (GluedSurface L H) :=
    HeegaardFloer.SmoothEmbedding.isManifold_real (GluedSurface L H)
  have hdemb : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (d j) := fun j =>
    (v.system.isSmoothEmbedding j).diffeomorph_comp ψ
  have hddis : Pairwise fun i j => Disjoint (range (d i)) (range (d j)) := fun i j hij => by
    simp only [d, range_comp]
    exact disjoint_image_of_injective ψ.injective (v.system.disjoint hij)
  obtain ⟨c', hemb, hdis, hi', -, hcr⟩ :=
    exists_translate_crossesLower B' hX hdemb hddis hK hdK
  -- from the diagram to the carried circles
  have hiso₁ : IsSmoothCircleIsotopy (fixedSide L H ∪ ψ '' Q₁) d₀ c' := by
    refine MOV.isSmoothCircleIsotopy_trans (MOV.isSmoothCircleIsotopy_trans
      (HS.isSmoothCircleIsotopy_of_range_eq uX.system.isSmoothEmbedding (fun j =>
        ((disjoint_union_left.2 ⟨uX.system.notMem, uX.disjoint_witness⟩).mono_right
          (subset_iUnion (fun j => range (d₀ j)) j)).symm) uX.system.disjoint
        (δ := fun j => ψ ∘ b j) ?_)
      (isSmoothCircleIsotopy_mono (MOV.isSmoothCircleIsotopy_map hi ψ) ?_))
      (isSmoothCircleIsotopy_mono hi' (union_subset_union_right _ subset_union_right))
    · exact (congrArg range (funext fun j => range_comp ψ (b j))).trans hd₀.symm
    · rw [image_union]
      refine union_subset_union ?_ (image_mono subset_union_right)
      exact (((EqOn.image_eq (f₂ := id) hfix)).trans (image_id _)).ge
  have w₁ : IsRightNode L X (ψ '' Q₁) c' := uX.move (hQ₁.image _) hiso₁ hemb hdis hcr
  -- from the node of the invariance to the carried circles
  have hiso₀ : IsSmoothCircleIsotopy (fixedSide L H ∪ Q) c d :=
    isSmoothCircleIsotopy_of_ambient Ψ v.system.isSmoothEmbedding v.system.disjoint hQc
  set c₄ : Fin H.genus → Circle → GluedSurface L H := fun j => right L H ∘ B₄.beta j
  have hi₄ : IsSmoothCircleIsotopy (fixedSide L H ∪ Q) c c₄ := by
    have h := hiB
    rwa [show (fun j => right L H₂ ∘ H₂.beta j) = c from
      funext fun j => funext fun s => (right L H).right_inv (v.system.mem_target j s).1] at h
  have v'' : IsRightNode L X Q c₄ := by
    have hs₄ := isRightSystem_self L (curvesDiagram A' B₄ hx') hB₄
    refine ⟨⟨hs₄.isSmoothEmbedding, hs₄.disjoint, hs₄.notMem, hs₄.connected⟩,
      crossesLower_self L (curvesDiagram A' B₄ hx'), ?_⟩
    have hwd : IsCircleWitness (range (gluedBased L X).w) Q (gluedBased L X).lower
        (upperWith L X d) := by
      have h := isCircleWitness_image ψ.toHomeomorph hw v'.witness hlow
        (range_upperWith_comp ψ hfix hdc)
      rwa [show ψ.toHomeomorph '' Q = Q from hψQ] at h
    exact isCircleWitness_move (isCircleWitness_move hwd hQ (MOV.isSmoothCircleIsotopy_symm hiso₀))
      hQ hi₄
  have hiso₂ : IsSmoothCircleIsotopy (fixedSide L H ∪ Q) c₄ c' :=
    MOV.isSmoothCircleIsotopy_trans (MOV.isSmoothCircleIsotopy_symm hi₄)
      (MOV.isSmoothCircleIsotopy_trans hiso₀
        (isSmoothCircleIsotopy_mono hi' (union_subset_union_right _ subset_union_left)))
  have w₂ : IsRightNode L X Q c' := v''.move hQ hiso₂ hemb hdis hcr
  have h₁ : P X ↔ P w₁.diagram := by
    have h := iff_of_isotopy (H := X) hm htr hfi (hQ₁.image _) uX w₁ hiso₁
    rwa [hdiagX] at h
  have h₂ : P w₁.diagram ↔ P (curvesDiagram A' B₄ hx') := by
    rw [← rightDiagram_eq_self (H := curvesDiagram A' B₄ hx') (c := c₄)
      (isRightSystem_self L (curvesDiagram A' B₄ hx') hB₄)
      (crossesLower_self L (curvesDiagram A' B₄ hx')) fun j => rfl]
    exact (iff_of_isotopy (H := X) hm htr hfi hQ v'' w₂ hiso₂).symm
  have h₀ : P H ↔ P H₂ := by
    have hi₀ : IsSmoothCircleIsotopy (fixedSide L H ∪ Q₀) b c :=
      isSmoothCircleIsotopy_mono hi (union_subset_union_right _ subset_union_left)
    have h := iff_of_isotopy hm htr hfi hQ₀ u₀
      (u₀.move hQ₀ hi₀ v.system.isSmoothEmbedding v.system.disjoint v.crosses) hi₀
    rwa [hu₀] at h
  exact fun hPX => h₀.2 (hiff (h₂.1 (h₁.1 hPX)))

end FurtherProofs.BorderedGlue

end
