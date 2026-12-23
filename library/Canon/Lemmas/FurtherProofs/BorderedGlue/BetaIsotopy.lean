/-
Isotopies of the β-circles of a bordered diagram on small charts at the puncture.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Transport
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Glue.PushIsotopy
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Glue.Curves
import Canon.Lemmas.FurtherProofs.BorderedGlue.Shrunk

/-!
# Isotopies of the β-circles

The β-circles of two provincially admissible diagrams on one surface, with the same α-curves, that
differ by an isotopy fixing an open set about the closure of the chart at the puncture are joined
by moves of nodes: the first circles are pushed by fingers to tips that the isotopy
fixes, carried by the isotopy, and put in general position off both witnesses.

## Main results

* `FurtherProofs.BorderedGlue.iff_of_ambientIsotopy`: on one glued surface.
* `FurtherProofs.BorderedGlue.iff_of_betaIsotopy`: on one chart.
-/

open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Filter Function Metric HeegaardFloer Manifold3 FloerAnalysis BorderedFloer
  BorderedFloer.Gluing
open FloerAnalysis.Isotopy (IsCircleWitness AmbientIsotopy CutFamily IsWitness
  exists_cutFamily_of_circles isSmoothCircleIsotopy_mono disjoint_of_isotopy)
open FloerTheory.BorderedMoves (AlphaCurves BetaCurves endDisc)

open FloerTheory.BorderedUniqueness.Glue

noncomputable section

namespace FurtherProofs.BorderedGlue

variable {k : ℕ} {W : PointedMatchedCircle k}
  {L : AnalyticBorderedDiagram W.reverse} [NeZero L.genus]
  {P : AnalyticBorderedDiagram W → Prop}

section OneSurface

variable {H : AnalyticBorderedDiagram W} {Q₀ Q₁ : Set (GluedSurface L H)}
  {c c₁ : Fin H.genus → Circle → GluedSurface L H}

/-- The circles of a node miss its witness. -/
theorem IsRightNode.disjoint_witness (u : IsRightNode L H Q₀ c) : Disjoint Q₀ (circleSet c) := by
  refine (disjoint_union_left.1 u.witness.1).2.mono_right fun x hx => Or.inr ?_
  obtain ⟨j, hj⟩ := mem_iUnion.1 hx
  exact mem_iUnion.2 ⟨(upperIndex L H).symm (.inr j), by
    show x ∈ range (Sum.elim _ _ (upperIndex L H ((upperIndex L H).symm (.inr j))))
    rwa [Equiv.apply_symm_apply]⟩

/-- **An isotopy between nodes on one glued surface.**  When an isotopy of the surface that fixes
an open set about the fixed side carries the circles of one node to those of the other, an
invariant property holds at both or at neither. -/
theorem iff_of_ambientIsotopy (hm : IsRangeInvariant L P) (htr : IsTranslateInvariant L P)
    (hfi : IsFingerInvariant L P) {φ : ℂ → H.Surface} (hφ : IsDiscEnd H φ) (hQ₀ : Q₀.Finite)
    (hQ₁ : Q₁.Finite) (u₀ : IsRightNode L H Q₀ c) (u₁ : IsRightNode L H Q₁ c₁)
    (hw : ∀ F G : CutFamily (GluedSurface L H) (Fin (gluedBased L H).d),
      range F.curve = range (range ∘ (gluedBased L H).lower) →
      range G.curve = range (range ∘ upperWith L H c) →
      IsWitness F G (range (gluedBased L H).w) Q₀)
    {U : Set (GluedSurface L H)} (hU : IsOpen U) (hUfix : fixedSide L H ⊆ U)
    (Ψ : AmbientIsotopy 𝓘(ℝ, ℂ) U)
    (hc : range (range ∘ fun j => Ψ.map 1 ∘ c j) = range (range ∘ c₁)) :
    P u₀.diagram ↔ P u₁.diagram := by
  have : CompactSpace (GluedSurface L H) := (gluedBased L H).isOfType.compactSpace
  have : IsManifold 𝓘(ℝ, ℂ) ∞ (GluedSurface L H) :=
    HeegaardFloer.SmoothEmbedding.isManifold_real (GluedSurface L H)
  set g := Ψ.map 1
  have hgU : ∀ t, ∀ x, Ψ.map t x ∈ U → Ψ.map t x = x := fun t x hx =>
    (Ψ.map t).injective (Ψ.map_eq_self t _ hx)
  set P₀ := Q₀ ∪ g ⁻¹' Q₁
  have hP₀ : P₀.Finite := hQ₀.union (hQ₁.preimage g.injective.injOn)
  have hgc : ∀ x, x ∈ circleSet c → g x ∈ circleSet c₁ := fun x hx => by
    obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨i, hi⟩ : range (g ∘ c j) ∈ range (range ∘ c₁) := hc ▸ mem_range_self j
    exact mem_iUnion.2 ⟨i, hi.ge (mem_range_self s)⟩
  have hcP : Disjoint P₀ (circleSet c) := disjoint_union_left.2 ⟨u₀.disjoint_witness,
    disjoint_left.2 fun x hx hxc => disjoint_left.1 u₁.disjoint_witness hx (hgc x hxc)⟩
  obtain ⟨c₀', T, hT, hTU, hTfix, hiso, v₀⟩ := exists_fingered_node hφ u₀.system u₀.crosses hw
    (disjoint_union_left.1 u₀.witness.1).2 hU (hUfix hφ.exitPoint_mem) hP₀ hcP
  -- the fingered circles as a node of the first witness
  have w₀ : IsRightNode L H Q₀ c₀' := u₀.move hQ₀
    (isSmoothCircleIsotopy_mono hiso (union_subset_union_right _ subset_union_left))
    v₀.system.isSmoothEmbedding v₀.system.disjoint v₀.crosses
  have h₀ : P u₀.diagram ↔ P v₀.diagram := iff_of_isotopy hm htr hfi hQ₀ u₀ w₀
    (isSmoothCircleIsotopy_mono hiso (union_subset_union_right _ subset_union_left))
  set Q := T ∪ (Q₀ ∩ fixedSide L H) with hQdef
  have hQ : Q.Finite := hT.union (hQ₀.inter_of_left _)
  have hQU : fixedSide L H ∪ Q ⊆ U :=
    union_subset hUfix (union_subset hTU (inter_subset_right.trans hUfix))
  have hd₀' : Disjoint (fixedSide L H ∪ Q) (circleSet c₀') :=
    disjoint_union_left.2 ⟨v₀.system.notMem, v₀.disjoint_witness⟩
  -- carried by the isotopy
  set d : Fin H.genus → Circle → GluedSurface L H := fun j => g ∘ c₀' j
  have hde : ∀ t, ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (Ψ.map t ∘ c₀' j) :=
    fun t j => (v₀.system.isSmoothEmbedding j).diffeomorph_comp (Ψ.map t)
  have hdd : ∀ t, Pairwise fun i j =>
      Disjoint (range (Ψ.map t ∘ c₀' i)) (range (Ψ.map t ∘ c₀' j)) := fun t i j hij => by
    simp only [range_comp]
    exact disjoint_image_of_injective (Ψ.map t).injective (v₀.system.disjoint hij)
  have hoff : ∀ t j, Disjoint (range (Ψ.map t ∘ c₀' j)) (fixedSide L H ∪ Q) := fun t j => by
    refine disjoint_left.2 ?_
    rintro _ ⟨s, rfl⟩ hs
    have he := hgU t _ (hQU hs)
    exact disjoint_left.1 hd₀' (he ▸ hs) (mem_iUnion.2 ⟨j, s, rfl⟩)
  have hiso₀ : IsSmoothCircleIsotopy (fixedSide L H ∪ Q) c₀' d := by
    refine ⟨fun j p => Ψ.map p.1 (c₀' j p.2), fun j => Ψ.contMDiff_map.comp
      (contMDiff_fst.prodMk ((v₀.system.isSmoothEmbedding j).contMDiff.comp contMDiff_snd)),
      congrArg range (funext fun j => by simp [Ψ.map_zero, Function.comp_apply]), rfl,
      fun t _ => ⟨fun j => ⟨hde t j, hoff t j⟩, hdd t⟩⟩
  have himg : fixedSide L H ∪ Q₁ ⊆ g '' (fixedSide L H ∪ P₀) := by
    rintro x (hx | hx)
    · exact ⟨x, Or.inl hx, Ψ.map_eq_self 1 x (hUfix hx)⟩
    · obtain ⟨y, rfl⟩ := g.surjective x
      exact ⟨y, Or.inr (Or.inr hx), rfl⟩
  have hisoc : IsSmoothCircleIsotopy (fixedSide L H ∪ Q₁) c₁ fun j => g ∘ c j := by
    refine ⟨fun j p => c₁ j p.2,
      fun j => (u₁.system.isSmoothEmbedding j).contMDiff.comp contMDiff_snd, rfl, hc.symm,
      fun _ _ => ⟨fun j => ⟨u₁.system.isSmoothEmbedding j,
        ((disjoint_union_left.2 ⟨u₁.system.notMem, u₁.disjoint_witness⟩).mono_right
          (subset_iUnion (fun j => range (c₁ j)) j)).symm⟩, u₁.system.disjoint⟩⟩
  have hiso₁ : IsSmoothCircleIsotopy (fixedSide L H ∪ Q₁) c₁ d :=
    MOV.isSmoothCircleIsotopy_trans hisoc
      (isSmoothCircleIsotopy_mono (MOV.isSmoothCircleIsotopy_map hiso g) himg)
  -- in general position off both witnesses
  set K := fixedSide L H ∪ (Q ∪ Q₁)
  have hK : IsClosed K := (isClosed_fixedSide L H).union (hQ.union hQ₁).isClosed
  have hdK : ∀ j, Disjoint (range (d j)) K := fun j => by
    have h1 := hoff 1 j
    have h2 := ((disjoint_of_isotopy hiso₁).mono_right
      (subset_iUnion (fun j => range (d j)) j)).symm
    rw [disjoint_union_right] at h1 h2
    exact disjoint_union_right.2 ⟨h1.1, disjoint_union_right.2 ⟨h1.2, h2.2⟩⟩
  obtain ⟨c₂, e, hemb, hdis, -, hiso₂, hcr, -, -, -, -⟩ :=
    MOV.exists_transverse_translate (hde 1) (hdd 1) hK hdK
      (b := lowerCircle L H ∘ lowerIndex L H) fun i => ((lowerCircle_spec L H).1 _).contMDiff
  have hx₂ : CrossesLower L H c₂ := fun q j s t hst => by
    rw [← (lowerIndex L H).apply_symm_apply q] at hst ⊢
    exact FarFloer.Signs.im_conj_mul_ne_zero_symm (hcr j ((lowerIndex L H).symm q) t s hst.symm)
  have hi₀ : IsSmoothCircleIsotopy (fixedSide L H ∪ Q) c₀' c₂ :=
    MOV.isSmoothCircleIsotopy_trans hiso₀
      (isSmoothCircleIsotopy_mono hiso₂ (union_subset_union_right _ subset_union_left))
  have hi₁ : IsSmoothCircleIsotopy (fixedSide L H ∪ Q₁) c₁ c₂ :=
    MOV.isSmoothCircleIsotopy_trans hiso₁
      (isSmoothCircleIsotopy_mono hiso₂ (union_subset_union_right _ subset_union_right))
  have v : IsRightNode L H Q c₂ := v₀.move hQ hi₀ hemb hdis hx₂
  have w : IsRightNode L H Q₁ c₂ := u₁.move hQ₁ hi₁ hemb hdis hx₂
  exact (h₀.trans (iff_of_isotopy hm htr hfi hQ v₀ v hi₀)).trans
    (iff_of_isotopy hm htr hfi hQ₁ u₁ w hi₁).symm

end OneSurface

/-- A provincially admissible right piece whose chart misses its β-circles is a node with a
witness that serves any cut functions. -/
theorem exists_node_self (hL : L.IsAdmissible) (D : AnalyticBorderedDiagram W)
    (hD : D.IsProvinciallyAdmissible)
    (hcl : ∀ j, Disjoint (range (D.beta j)) (closure D.endChart.source)) :
    ∃ (Q : Set (GluedSurface L D)) (u : IsRightNode L D Q fun j => right L D ∘ D.beta j),
      Q.Finite ∧ u.diagram = D ∧
      ∀ F G : CutFamily (GluedSurface L D) (Fin (gluedBased L D).d),
        range F.curve = range (range ∘ (gluedBased L D).lower) →
        range G.curve = range (range ∘ upperWith L D fun j => right L D ∘ D.beta j) →
        IsWitness F G (range (gluedBased L D).w) Q := by
  have : CompactSpace (GluedSurface L D) := (gluedBased L D).isOfType.compactSpace
  have hup : (gluedBased L D).upper = upperWith L D fun j => right L D ∘ D.beta j := rfl
  have hadm : (gluedBased L D).IsAdmissible :=
    isAdmissible_gluedDiagram L D (Nat.add_pos_left (NeZero.pos L.genus) _) hL hD
  obtain ⟨Q, hQ, hQd, hw⟩ := exists_isWitness hadm
  obtain ⟨F, hF⟩ := exists_cutFamily_of_circles (gluedBased L D).lower_isSmoothEmbedding
    (gluedBased L D).lower_disjoint
  obtain ⟨G, hG⟩ := exists_cutFamily_of_circles (gluedBased L D).upper_isSmoothEmbedding
    (gluedBased L D).upper_disjoint
  have hs := isRightSystem_self L D hcl
  refine ⟨Q, ⟨hs, crossesLower_self L D, disjoint_union_left.2 ⟨?_, hup ▸ hQd⟩, F, G,
    congrArg range (funext hF), (congrArg range (funext hG)).trans (by rw [hup]; rfl),
    hw F G (congrArg range (funext hF)) (congrArg range (funext hG))⟩, hQ,
    rightDiagram_eq_self hs _ fun j => rfl, fun F G hF hG => hw F G hF (by rw [hup]; exact hG)⟩
  rw [← hup, disjoint_left]
  rintro _ ⟨k, rfl⟩ hm
  exact (gluedBased L D).w_notMem k hm

/-- **Isotopies of the β-circles.**  When an isotopy of the surface that fixes an open set about
the closure of the chart carries other β-circles to those of a diagram and both diagrams are
provincially admissible, an invariant property holds at both or at neither. -/
theorem iff_of_betaIsotopy (hL : L.IsAdmissible) (hm : IsRangeInvariant L P)
    (htr : IsTranslateInvariant L P) (hfi : IsFingerInvariant L P) {H : AnalyticBorderedDiagram W}
    {φ : ℂ → H.Surface} (hφ : IsDiscEnd H φ) (B : BetaCurves H 1)
    (hx : (AlphaCurves.self H).Crosses B)
    (hB : (curvesDiagram (AlphaCurves.self H) B hx).IsProvinciallyAdmissible)
    (hH : H.IsProvinciallyAdmissible)
    (hB₀ : ∀ j, Disjoint (range (B.beta j)) (closure H.endChart.source))
    (hH₀ : ∀ j, Disjoint (range (H.beta j)) (closure H.endChart.source)) {V : Set H.Surface}
    (hV : IsOpen V) (hcl : closure H.endChart.source ⊆ V) (A : AmbientIsotopy 𝓘(ℝ, ℂ) V)
    (hA : range (fun j => A.map 1 '' range (B.beta j)) = range (range ∘ H.beta)) :
    P (curvesDiagram (AlphaCurves.self H) B hx) ↔ P H := by
  set D₀ := curvesDiagram (AlphaCurves.self H) B hx
  obtain ⟨Q₀, u₀, hQ₀, hu₀, hw⟩ := exists_node_self hL D₀ hB hB₀
  obtain ⟨Q₁, u₁, hQ₁, hu₁, -⟩ := exists_node_self hL H hH hH₀
  -- the isotopy on the glued surface
  have : CompactSpace H.Surface := H.compactSpace
  have hKc : IsCompact Vᶜ := hV.isClosed_compl.isCompact
  have hKout : ∀ y ∈ Vᶜ, y ∉ closure H.endChart.source := fun y hy h => hy (hcl h)
  obtain ⟨hr, hr'⟩ := mdifferentiableOn_right L H
  obtain ⟨Ψ, hΨ⟩ := exists_ambientIsotopy_image (right L H)
    (StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn (right L H).open_source hr)
    (StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn (right L H).open_target hr')
    hKc (fun y hy => mem_source_of_notMem_closure L H (hKout y hy))
    (A.restrict fun x hx => not_not.1 hx)
  have hUo : IsOpen (right L H '' Vᶜ)ᶜ := (hKc.image_of_continuousOn
    ((right L H).continuousOn.mono fun y hy =>
      mem_source_of_notMem_closure L H (hKout y hy))).isClosed.isOpen_compl
  have hUfix : fixedSide L H ⊆ (right L H '' Vᶜ)ᶜ := fun p hp ⟨y, hy, hyp⟩ =>
    hp ⟨y, hKout y hy, hyp⟩
  have hcirc : range (range ∘ fun j => Ψ.map 1 ∘ (right L H ∘ B.beta j)) =
      range (range ∘ fun j => right L H ∘ H.beta j) := by
    have key : (range ∘ fun j => Ψ.map 1 ∘ (right L H ∘ B.beta j)) =
        image (right L H) ∘ fun j => A.map 1 '' range (B.beta j) := funext fun j => by
      have he : Ψ.map 1 ∘ (right L H ∘ B.beta j) = right L H ∘ (A.map 1 ∘ B.beta j) :=
        funext fun u => (hΨ 1 _ (mem_source_of_notMem_closure L H
          (disjoint_left.1 (hB₀ j) (mem_range_self u)))).2
      show range (Ψ.map 1 ∘ (right L H ∘ B.beta j)) = _
      rw [he, range_comp, range_comp (A.map 1)]
      rfl
    rw [key, range_comp, hA, ← range_comp]
    exact congrArg range (funext fun j => (range_comp _ _).symm)
  -- the first node on the glued surface of `H`, which is that of `D₀`
  have u₀' : IsRightNode L H Q₀ fun j => right L H ∘ B.beta j :=
    ⟨⟨u₀.system.isSmoothEmbedding, u₀.system.disjoint, u₀.system.notMem, u₀.system.connected⟩,
      u₀.crosses, u₀.witness⟩
  have hd₀ : u₀'.diagram = D₀ := hu₀
  rw [← hu₁, ← hd₀]
  exact iff_of_ambientIsotopy hm htr hfi hφ hQ₀ hQ₁ u₀' u₁ hw hUo hUfix Ψ hcirc

end FurtherProofs.BorderedGlue

end
