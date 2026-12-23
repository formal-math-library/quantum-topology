/-
One node and one witness for two systems of α-curves of the right piece.
-/
import Canon.Lemmas.FurtherProofs.BorderedGlue.BetaIsotopy
import Canon.Lemmas.FurtherProofs.BorderedGlue.LowerGlued
import Canon.Lemmas.FurtherProofs.BorderedGlue.LowerSteps

/-!
# A common node for two systems of α-curves

Let other α-curves agree with those of the right piece in an open set about the closure of the
chart, and let both diagrams be provincially admissible.  Fingers beside the basepoint, made for
one diagram and then for the other, move the β-circles to circles that with one finite witness,
off the fixed side only in that open set, are a node for both.

## Main results

* `FurtherProofs.BorderedGlue.exists_common_node`: the common node.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Function Metric HeegaardFloer Manifold3 FloerAnalysis BorderedFloer BorderedFloer.Gluing
open FloerAnalysis.Isotopy (IsCircleWitness CutFamily IsWitness isSmoothCircleIsotopy_mono
  disjoint_of_isotopy)
open FloerTheory.BorderedMoves (AlphaCurves BetaCurves)

open FloerTheory.BorderedUniqueness.Glue

noncomputable section

namespace FurtherProofs.BorderedGlue

variable {k : ℕ} {W : PointedMatchedCircle k}
  {L : AnalyticBorderedDiagram W.reverse} [NeZero L.genus]
  {H : AnalyticBorderedDiagram W} {A : AlphaCurves H 1} {hx : A.Crosses (BetaCurves.self H)}

/-- A small translate, off a closed set, crosses the glued lower circles of both systems of
α-curves. -/
theorem exists_translate_crossesLower (B : BetaCurves H 1) (hA : A.Crosses B)
    {c : Fin H.genus → Circle → GluedSurface L H}
    (hc : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c j))
    (hdis : Pairwise fun i j => Disjoint (range (c i)) (range (c j)))
    {K : Set (GluedSurface L H)} (hK : IsClosed K) (hcK : Disjoint K (circleSet c)) :
    ∃ c' : Fin H.genus → Circle → GluedSurface L H,
      (∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c' j)) ∧
      (Pairwise fun i j => Disjoint (range (c' i)) (range (c' j))) ∧
      IsSmoothCircleIsotopy K c c' ∧ CrossesLower L H c' ∧
      CrossesLower L (curvesDiagram A B hA) c' := by
  have : CompactSpace (GluedSurface L H) := (gluedBased L H).isOfType.compactSpace
  obtain ⟨c', -, hemb, hdis', -, hiso, hcr, -⟩ := MOV.exists_transverse_translate hc hdis hK
    (fun k => (hcK.mono_right (subset_iUnion (fun j => range (c j)) k)).symm)
    (b := Sum.elim (lowerCircle L H) (lowerCircle L (curvesDiagram A B hA))) (by
      rintro (q | q)
      exacts [((lowerCircle_spec L H).1 q).contMDiff,
        ((lowerCircle_spec L (curvesDiagram A B hA)).1 q).contMDiff])
  exact ⟨c', hemb, hdis', hiso,
    fun q j s t hst => FarFloer.Signs.im_conj_mul_ne_zero_symm (hcr j (.inl q) t s hst.symm),
    fun q j s t hst => FarFloer.Signs.im_conj_mul_ne_zero_symm (hcr j (.inr q) t s hst.symm)⟩

/-- The upper circles with a system miss a point off the left circles and the system. -/
theorem notMem_upperWith {c : Fin H.genus → Circle → GluedSurface L H} {p : GluedSurface L H}
    (hl : ∀ j, p ∉ range (left L H ∘ L.beta j)) (hc : p ∉ circleSet c) :
    p ∉ circleSet (upperWith L H c) := fun h => by
  obtain ⟨i, hi⟩ := mem_iUnion.1 h
  revert hi
  show p ∈ range (Sum.elim (fun j => left L H ∘ L.beta j) c (upperIndex L H i)) → False
  generalize upperIndex L H i = x
  rcases x with j | j
  exacts [hl j, fun hi => hc (mem_iUnion.2 ⟨j, hi⟩)]

/-- A witness is off the left circles. -/
theorem notMem_left_of_witness {D : AnalyticBorderedDiagram W} {Q : Set (GluedSurface L D)}
    {c : Fin D.genus → Circle → GluedSurface L D}
    (h : Disjoint Q (circleSet (upperWith L D c))) {p : GluedSurface L D} (hp : p ∈ Q)
    (j : Fin L.genus) : p ∉ range (left L D ∘ L.beta j) := fun hj =>
  disjoint_left.1 h hp (mem_iUnion.2 ⟨(upperIndex L D).symm (.inl j), by
    show p ∈ range (Sum.elim _ _ (upperIndex L D ((upperIndex L D).symm (.inl j))))
    rwa [Equiv.apply_symm_apply]⟩)

/-- **A common node.** -/
theorem exists_common_node (hL : L.IsAdmissible) {φ : ℂ → H.Surface} (hφ : IsDiscEnd H φ)
    (hφA : IsDiscEnd (alphaDiagram A hx) φ) (hH : H.IsProvinciallyAdmissible)
    (hA : (alphaDiagram A hx).IsProvinciallyAdmissible)
    (hβ : ∀ j, Disjoint (range (H.beta j)) (closure H.endChart.source)) {S : Set H.Surface}
    (hS : IsOpen S) (hcl : closure H.endChart.source ⊆ S)
    (hα : circleSet A.alpha ∩ S = circleSet H.alpha ∩ S)
    (hc : ∀ i, range (A.arc i) ∩ S = range (H.arc i) ∩ S) :
    ∃ (Q₀ Q₁ Q : Set (GluedSurface L H)) (c : Fin H.genus → Circle → GluedSurface L H)
      (u₀ : IsRightNode L H Q₀ fun j => right L H ∘ H.beta j),
      Q₀.Finite ∧ Q₁.Finite ∧ Q.Finite ∧ u₀.diagram = H ∧
      IsRightNode L (alphaDiagram A hx) Q₁ (fun j => right L H ∘ H.beta j) ∧
      IsRightNode L H Q c ∧ IsRightNode L (alphaDiagram A hx) Q c ∧
      IsSmoothCircleIsotopy (fixedSide L H ∪ (Q₀ ∪ Q₁)) (fun j => right L H ∘ H.beta j) c ∧
      (right L H).symm '' (Q \ fixedSide L H) ⊆ S := by
  have : CompactSpace H.Surface := H.compactSpace
  obtain ⟨Q₀, u₀, hQ₀, hu₀, hw₀⟩ := exists_node_self hL H hH hβ
  obtain ⟨Q₁, u₁, hQ₁, -, -⟩ := exists_node_self hL (alphaDiagram A hx) hA hβ
  -- the open set for the tips
  have hSout : ∀ y ∈ Sᶜ, y ∉ closure H.endChart.source := fun y hy h => hy (hcl h)
  set U : Set (GluedSurface L H) := (right L H '' Sᶜ)ᶜ
  have hU : IsOpen U := (hS.isClosed_compl.isCompact.image_of_continuousOn
    ((right L H).continuousOn.mono fun y hy =>
      mem_source_of_notMem_closure L H (hSout y hy))).isClosed.isOpen_compl
  have hfixU : fixedSide L H ⊆ U := fun p hp ⟨y, hy, hyp⟩ => hp ⟨y, hSout y hy, hyp⟩
  have hlow : ∀ {p}, p ∈ U → (p ∈ circleSet (gluedBased L H).lower ↔
      p ∈ circleSet (gluedBased L (alphaDiagram A hx)).lower) := fun {p} hp => by
    constructor
    · exact mem_lower_of_agree (A₁ := AlphaCurves.self H) (B₁ := BetaCurves.self H)
        (hx₁ := H.transverse) (hx₂ := hx) (hα.ge.trans inter_subset_left)
        (fun i => (hc i).ge.trans inter_subset_left) hp
    · exact mem_lower_of_agree (A₂ := AlphaCurves.self H) (B₂ := BetaCurves.self H)
        (hx₁ := hx) (hx₂ := H.transverse) (hα.le.trans inter_subset_left)
        (fun i => (hc i).le.trans inter_subset_left) hp
  -- fingers for the first diagram
  set b : Fin H.genus → Circle → GluedSurface L H := fun j => right L H ∘ H.beta j
  have hb : Disjoint (Q₀ ∪ Q₁) (circleSet b) :=
    disjoint_union_left.2 ⟨u₀.disjoint_witness, u₁.disjoint_witness⟩
  obtain ⟨c₁, T₀, hT₀, hT₀U, -, hi₁, v₁⟩ := exists_fingered_node hφ u₀.system u₀.crosses hw₀
    (disjoint_union_left.1 u₀.witness.1).2 hU (hfixU hφ.exitPoint_mem) (hQ₀.union hQ₁) hb
  set R₀ := T₀ ∪ (Q₀ ∩ fixedSide L H)
  have hR₀ : R₀.Finite := hT₀.union (hQ₀.inter_of_left _)
  set K₁ := fixedSide L H ∪ ((Q₀ ∪ Q₁) ∪ R₀)
  have hK₁ : IsClosed K₁ := (isClosed_fixedSide L H).union ((hQ₀.union hQ₁).union hR₀).isClosed
  have hd₁ : Disjoint K₁ (circleSet c₁) := by
    have h := disjoint_of_isotopy hi₁
    rw [disjoint_union_left] at h
    exact disjoint_union_left.2 ⟨h.1, disjoint_union_left.2 ⟨h.2, v₁.disjoint_witness⟩⟩
  obtain ⟨c₂, hemb₂, hdis₂, hi₂, hx₂, hx₂'⟩ := exists_translate_crossesLower (BetaCurves.self H) hx
    v₁.system.isSmoothEmbedding v₁.system.disjoint hK₁ hd₁
  -- a witness for any cut functions of the second diagram
  have hi₁₂ : IsSmoothCircleIsotopy (fixedSide L H ∪ (Q₀ ∪ Q₁)) b c₂ :=
    MOV.isSmoothCircleIsotopy_trans hi₁
      (isSmoothCircleIsotopy_mono hi₂ (union_subset_union_right _ subset_union_left))
  have w₂ : IsRightNode L (alphaDiagram A hx) Q₁ c₂ := u₁.move hQ₁
    (isSmoothCircleIsotopy_mono hi₁₂ (union_subset_union_right _ subset_union_right)) hemb₂ hdis₂
    hx₂'
  have hup : (gluedBased L w₂.diagram).upper = upperWith L (alphaDiagram A hx) c₂ :=
    upper_gluedBased w₂.system w₂.crosses
  have hadm : (gluedBased L w₂.diagram).IsAdmissible :=
    FarFloer.Based.isAdmissible_of_isCircleWitness (hup.symm ▸ w₂.witness :
      IsCircleWitness (range (gluedBased L w₂.diagram).w) Q₁ (gluedBased L w₂.diagram).lower
        (gluedBased L w₂.diagram).upper)
  obtain ⟨Q₁', hQ₁', hQd, hw₁⟩ := exists_isWitness hadm
  have hw₁' : ∀ F G : CutFamily (GluedSurface L (alphaDiagram A hx))
      (Fin (gluedBased L (alphaDiagram A hx)).d),
      range F.curve = range (range ∘ (gluedBased L (alphaDiagram A hx)).lower) →
      range G.curve = range (range ∘ upperWith L (alphaDiagram A hx) c₂) →
      IsWitness F G (range (gluedBased L (alphaDiagram A hx)).w) Q₁' :=
    fun F G hF hG => hw₁ F G hF (hG.trans (by rw [hup]; rfl))
  -- fingers for the second diagram
  set P₀ := (Q₀ ∪ Q₁) ∪ R₀
  have hd₂ : Disjoint P₀ (circleSet c₂) :=
    (disjoint_of_isotopy hi₂).mono_left subset_union_right
  obtain ⟨c₃, T₁, hT₁, hT₁U, -, hi₃, v₃⟩ := exists_fingered_node hφA w₂.system w₂.crosses hw₁'
    (hup ▸ hQd) hU (hfixU hφA.exitPoint_mem) ((hQ₀.union hQ₁).union hR₀) hd₂
  set R₁ := T₁ ∪ (Q₁' ∩ fixedSide L H)
  have hR₁ : R₁.Finite := hT₁.union (hQ₁'.inter_of_left _)
  set K₃ := fixedSide L H ∪ (P₀ ∪ R₁)
  have hK₃ : IsClosed K₃ :=
    (isClosed_fixedSide L H).union (((hQ₀.union hQ₁).union hR₀).union hR₁).isClosed
  have hd₃ : Disjoint K₃ (circleSet c₃) := by
    have h := disjoint_of_isotopy hi₃
    erw [disjoint_union_left] at h
    exact disjoint_union_left.2 ⟨h.1, disjoint_union_left.2 ⟨h.2, v₃.disjoint_witness⟩⟩
  obtain ⟨c, hemb, hdis, hi₄, hcr, hcr'⟩ := exists_translate_crossesLower (BetaCurves.self H) hx
    v₃.system.isSmoothEmbedding v₃.system.disjoint hK₃ hd₃
  have hiP : IsSmoothCircleIsotopy (fixedSide L H ∪ P₀) c₂ c :=
    MOV.isSmoothCircleIsotopy_trans hi₃
      (isSmoothCircleIsotopy_mono hi₄ (union_subset_union_right _ subset_union_left))
  have hi : IsSmoothCircleIsotopy (fixedSide L H ∪ (Q₀ ∪ Q₁)) b c :=
    MOV.isSmoothCircleIsotopy_trans hi₁₂
      (isSmoothCircleIsotopy_mono hiP (union_subset_union_right _ subset_union_left))
  -- the two nodes
  have n₀ : IsRightNode L H R₀ c := v₁.move hR₀
    (MOV.isSmoothCircleIsotopy_trans
      (isSmoothCircleIsotopy_mono hi₂ (union_subset_union_right _ subset_union_right))
      (isSmoothCircleIsotopy_mono hiP (union_subset_union_right _ subset_union_right)))
    hemb hdis hcr
  have n₁ : IsRightNode L (alphaDiagram A hx) R₁ c := v₃.move hR₁
    (isSmoothCircleIsotopy_mono hi₄ (union_subset_union_right _ subset_union_right)) hemb hdis hcr'
  have hRU : R₀ ∪ R₁ ⊆ U := union_subset (union_subset hT₀U (inter_subset_right.trans hfixU))
    (union_subset hT₁U (inter_subset_right.trans hfixU))
  have h₀ := disjoint_union_right.1 (disjoint_union_left.1 n₀.witness.1).2
  have h₁ := disjoint_union_right.1 (disjoint_union_left.1 n₁.witness.1).2
  have hdu : Disjoint (R₀ ∪ R₁) (circleSet (upperWith L H c)) := disjoint_left.2 fun p hp =>
    notMem_upperWith
      (hp.elim (fun h j => notMem_left_of_witness h₀.2 h j)
        fun h j => notMem_left_of_witness h₁.2 h j)
      (hp.elim (fun h => disjoint_left.1 n₀.disjoint_witness h)
        fun h => disjoint_left.1 n₁.disjoint_witness h)
  refine ⟨Q₀, Q₁, R₀ ∪ R₁, c, u₀, hQ₀, hQ₁, hR₀.union hR₁, hu₀, u₁,
    ⟨n₀.system, hcr, isCircleWitness_mono n₀.witness subset_union_left
      (disjoint_union_right.2 ⟨disjoint_union_left.2 ⟨h₀.1, ?_⟩, hdu⟩)⟩,
    ⟨n₁.system, hcr', isCircleWitness_mono n₁.witness subset_union_right
      (disjoint_union_right.2 ⟨disjoint_union_left.2 ⟨?_, h₁.1⟩, hdu⟩)⟩, hi, ?_⟩
  · exact disjoint_left.2 fun p hp hpl => disjoint_left.1 h₁.1 hp ((hlow (hRU (Or.inr hp))).1 hpl)
  · exact disjoint_left.2 fun p hp hpl => disjoint_left.1 h₀.1 hp ((hlow (hRU (Or.inl hp))).2 hpl)
  · rintro _ ⟨p, ⟨hp, hpf⟩, rfl⟩
    by_contra hy
    exact hRU hp ⟨_, hy, (right L H).right_inv (symm_notMem_closure L H hpf).1⟩

end FurtherProofs.BorderedGlue

end
