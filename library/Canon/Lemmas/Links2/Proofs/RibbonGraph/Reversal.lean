/-
Reversing closed strands of chosen colours, for graphs by curves, and annuli of official graphs.
-/
import Canon.Bridge.Proofs.Skein.Ribbon.PictureUnique
import Canon.Lemmas.Links2.Proofs.RibbonGraph.Picture
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Reversal
import Canon.Published2.RibbonGraph.ReverseAnnuli

/-!
# Reversing closed strands

`Published2.RibbonGraph.reverseAnnuli` turns the directions of chosen annuli of a ribbon graph.
`Canon.ClosedEmbeddedRibbonGraph.reverseLoops` runs the closed strands of chosen colours of a graph
of space backwards and turns their bands over.  The second is the first for the set of all annuli of
the chosen colours.  The two differ in what can be chosen: colours cannot tell two annuli of one
colour apart.

## Main results

* `Published2.Links.RibbonGraph.mem_annuli_iff`: the annuli of a picture are the closed strands.
* `Published2.Links.RibbonGraph.isPictureOf_reverseLoops`: the reversed graphs.
* `Published2.Links.RibbonGraph.isPictureOf_reverseLoops_iff`: the sets of annuli for which the two
  reversals agree.
* `Published2.Links.RibbonGraph.exists_isPictureOf_reverseLoops_iff`: the sets of annuli that a
  choice of colours can reverse.
-/

universe v u

open CategoryTheory MonoidalCategory Set
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.RibbonGraph

open Canon (ClosedEmbeddedRibbonGraph CouponColour IsPositiveFrame)
open Published2.RibbonGraph (annuli reverseAnnuli mem_annuli_graph_iff mem_sUnion_annuli_iff
  mem_image_reverse_of_mem mem_image_reverse_of_notMem ne_of_neg_mem_strands)
open RibbonSkein.OtherBridge

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- **The annuli of a picture** are the closed strands of its graph, with their colours, for a graph
that has an upright chart. -/
theorem mem_annuli_iff {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {φ : SpaceChart o}
    {G : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M} {T : RibbonGraphB.InManifold V o}
    (hφ : IsUprightIn φ G) (hP : IsPictureOf G T) {K : Set M} {X : V} :
    K ∈ annuli T ∧ T.IsEdge K X ↔
      ∃ i, range (fun t => (G.1.loop i t).proj) = K ∧ G.1.loopColour i = X := by
  obtain ⟨L, rfl⟩ := exists_lift_graph_eq hφ hP
  have hedge : ∀ i, (L.drawing hφ).edge (ribbonIndex G (.inl i)) =
      range fun t => (G.1.loop i t).proj := fun i => by
    have h : ∀ s, (L.drawing hφ).chart ((L.drawing hφ).diagram.strand (ribbonIndex G (.inl i)) s) =
        (G.1.loop i s).proj := fun s =>
      (congrArg (fun e => φ.chart (L.strand e s)) ((ribbonIndex G).symm_apply_apply _)).trans
        (L.curve_eq_chart hφ.subset_image (.inl i) (mem_univ s))
    ext x
    constructor
    · rintro ⟨_, ⟨s, -, rfl⟩, rfl⟩
      exact ⟨s, (h s).symm⟩
    · rintro ⟨t, rfl⟩
      obtain ⟨s, hs, hst, -⟩ := L.exists_mem_Icc (.inl i) (mem_univ t)
      exact ⟨_, mem_image_of_mem _ hs, (h s).trans (congrArg Bundle.TotalSpace.proj hst).symm⟩
  have hcol : ∀ i, (L.drawing hφ).diagram.colouring.ribbon (ribbonIndex G (.inl i)) =
      G.1.loopColour i := fun i =>
    congrArg G.1.strandColour ((ribbonIndex G).symm_apply_apply _)
  constructor
  · rintro ⟨hK, hX⟩
    obtain ⟨r, hr, rfl⟩ := (mem_annuli_graph_iff _).1 hK
    obtain ⟨i | i, rfl⟩ := (ribbonIndex G).surjective r
    · exact ⟨i, (hedge i).symm, (hcol i).symm.trans (((L.drawing hφ).isEdge _).colour_eq hX)⟩
    · exact absurd ((graphOf_annular G _).symm.trans hr) Bool.false_ne_true
  · rintro ⟨i, rfl, rfl⟩
    exact ⟨⟨_, rfl, ribbonIndex G (.inl i), graphOf_annular G _, hedge i⟩,
      hedge i ▸ hcol i ▸ (L.drawing hφ).isEdge _⟩

/-- The standard orientation of space. -/
private abbrev o₃ : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  Manifold.Orientation.euclidean 3

variable {G : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
  {T : RibbonGraphB.InManifold V o₃}

/-- Positive frames with equal band vectors. -/
private theorem isPositiveFrame_congr {x a n : EuclideanSpace ℝ (Fin 3)}
    {b b' : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))} (h : b = b')
    (hb : IsPositiveFrame (o₃.toFun x) (frame3 (x := x) a b.2 n)) :
    IsPositiveFrame (o₃.toFun x) (frame3 (x := x) a b'.2 n) := by
  subst h
  exact hb

/-- A frame stays positive when two of its vectors are turned round. -/
private theorem isPositiveFrame_neg_neg {φ : SpaceChart o₃} {x a b n : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ φ.image) (h : IsPositiveFrame (o₃.toFun x) (frame3 (x := x) a b n)) :
    IsPositiveFrame (o₃.toFun x) (frame3 (x := x) (-a) (-b) n) := by
  rw [φ.isPositiveFrame_iff hx] at h ⊢
  rwa [map_neg, map_neg, RibbonGraphB.det3_neg_neg]

/-- A closed strand that is not reversed. -/
private theorem loop_reverseLoops_of_false {s : V → Bool} {i : Fin G.1.numLoops}
    (hi : s (G.1.loopColour i) = false) : (G.reverseLoops s).1.loop i = G.1.loop i := by
  funext t
  show Canon.reversedBand (s (G.1.loopColour i)) (G.1.loop i) t = _
  rw [hi]
  rfl

/-- A closed strand that is reversed. -/
private theorem loop_reverseLoops_of_true {s : V → Bool} {i : Fin G.1.numLoops}
    (hi : s (G.1.loopColour i) = true) (t : ℝ) :
    (G.reverseLoops s).1.loop i t = Canon.negVector (𝓡 3) (G.1.loop i (-t)) := by
  show Canon.reversedBand (s (G.1.loopColour i)) (G.1.loop i) t = _
  rw [hi]
  rfl

/-- The velocity of a closed strand that is not reversed. -/
private theorem velocity_reverseLoops_of_false {s : V → Bool} {i : Fin G.1.numLoops}
    (hi : s (G.1.loopColour i) = false) (t : ℝ) :
    ((G.reverseLoops s).1.velocity (.inl i) t : EuclideanSpace ℝ (Fin 3)) =
      G.1.velocity (.inl i) t :=
  congrArg (fun γ : ℝ → TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)) =>
    (mfderivWithin 𝓘(ℝ) (𝓡 3) (fun u => (γ u).proj) univ t (1 : ℝ) : EuclideanSpace ℝ (Fin 3)))
    (loop_reverseLoops_of_false hi)

/-- The velocity of a closed strand that is reversed. -/
private theorem velocity_reverseLoops_of_true {s : V → Bool} {i : Fin G.1.numLoops}
    (hi : s (G.1.loopColour i) = true) (t : ℝ) :
    ((G.reverseLoops s).1.velocity (.inl i) t : EuclideanSpace ℝ (Fin 3)) =
      -(G.1.velocity (.inl i) (-t) : EuclideanSpace ℝ (Fin 3)) := by
  have h : (fun u => ((G.reverseLoops s).1.loop i u).proj) = fun u => (G.1.loop i (-u)).proj :=
    funext fun u => by rw [loop_reverseLoops_of_true hi, Canon.proj_negVector]
  show (mfderivWithin 𝓘(ℝ) (𝓡 3) (fun u => ((G.reverseLoops s).1.loop i u).proj) univ t (1 : ℝ) :
    EuclideanSpace ℝ (Fin 3)) = -(mfderivWithin 𝓘(ℝ) (𝓡 3) (fun u => (G.1.loop i u).proj) univ (-t)
      (1 : ℝ) : EuclideanSpace ℝ (Fin 3))
  rw [h, mfderivWithin_univ, mfderivWithin_univ]
  exact Canon.mfderiv_comp_neg (fun u => (G.1.loop i u).proj) t

/-- **Reversed graphs.**  If the ribbon graph `T` of space is a picture of the closed graph `G`,
then `T` with the annuli of the colours chosen by `s` reversed is a picture of `G` with the closed
strands of these colours run backwards. -/
theorem isPictureOf_reverseLoops (s : V → Bool) (hP : IsPictureOf G T) :
    IsPictureOf (G.reverseLoops s) (reverseAnnuli {K | ∃ X, s X = true ∧ T.IsEdge K X} T) := by
  obtain ⟨φ, hφ⟩ := exists_upright_chart (o := o₃) G isOpen_univ
    (subset_univ _) (D₀ := id) contMDiff_id.contMDiffOn (injOn_id _) fun x _ => by
      rw [Manifold.Orientation.toOther_euclidean]
      exact Canon.Skein.Closure.isPositiveEmbedding_identity.preservesOrientation_differential x
  set S : Set (Set (EuclideanSpace ℝ (Fin 3))) := {K | ∃ X, s X = true ∧ T.IsEdge K X}
  have ha : ∀ {x}, x ∈ ⋃₀ (annuli T ∩ S) → ∃ i t, (G.1.loop i t).proj = x ∧
      s (G.1.loopColour i) = true := by
    rintro x ⟨K, ⟨hK, X, hX, hE⟩, hx⟩
    obtain ⟨i, rfl, rfl⟩ := (mem_annuli_iff hφ hP).1 ⟨hK, hE⟩
    obtain ⟨t, rfl⟩ := hx
    exact ⟨i, t, rfl, hX⟩
  have hloop : ∀ {i t}, (G.1.loop i t).proj ∈ ⋃₀ (annuli T ∩ S) ↔
      s (G.1.loopColour i) = true := fun {i t} => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨j, u, hj, hs⟩ := ha h
      exact (G.1.isFramedLinkBand.injective j i u t hj).1 ▸ hs
    · obtain ⟨hK, hE⟩ := (mem_annuli_iff hφ hP).2 ⟨i, rfl, rfl⟩
      exact ⟨_, ⟨hK, _, h, hE⟩, t, rfl⟩
  have hedge : ∀ {i : Fin G.1.numEdges} {t : ℝ}, t ∈ G.1.domain (.inr i) →
      G.1.curve (.inr i) t ∉ ⋃₀ (annuli T ∩ S) := fun ht h => by
    obtain ⟨j, u, hj, -⟩ := ha h
    exact G.1.loop_ne_edge j _ u _ ht hj
  refine ⟨?_, hP.coupons_eq, ?_, ?_⟩
  · refine hP.carrier_eq.trans (congrArg (· ∪ _) (iUnion_congr fun e => ?_))
    rcases e with i | i
    · show (fun t => (G.1.loop i t).proj) '' univ =
        (fun t => ((G.reverseLoops s).1.loop i t).proj) '' univ
      rcases hi : s (G.1.loopColour i) with _ | _
      · rw [loop_reverseLoops_of_false hi]
      · simp only [loop_reverseLoops_of_true hi, Canon.proj_negVector, image_univ]
        exact (neg_surjective.range_comp fun t => (G.1.loop i t).proj).symm
    · rfl
  · rintro z' ⟨z, hz, hzz⟩
    obtain ⟨e, t, ht, r, hr, h1, h2, h3, h4⟩ := hP.exists_strand z hz
    rcases e with i | i
    · rcases hi : s (G.1.loopColour i) with _ | _
      · obtain rfl : z' = z := hzz.symm.trans (if_neg fun h =>
          Bool.false_ne_true (hi.symm.trans (hloop.1 (h1 ▸ h))))
        refine ⟨.inl i, t, ht, r, hr, h1.trans ?_,
          h2.trans (congrArg (r • ·) (velocity_reverseLoops_of_false hi t).symm), h3, ?_⟩
        · exact congrArg (fun γ => (γ t).proj) (loop_reverseLoops_of_false hi).symm
        · exact isPositiveFrame_congr (congrFun (loop_reverseLoops_of_false hi).symm t) h4
      · have hz' : z.1 ∈ ⋃₀ (annuli T ∩ S) := h1 ▸ hloop.2 hi
        obtain rfl : z' = ⟨z.1, -z.2.1, z.2.2⟩ := hzz.symm.trans (if_pos hz')
        have hl : (G.reverseLoops s).1.loop i (-t) = Canon.negVector (𝓡 3) (G.1.loop i t) := by
          rw [loop_reverseLoops_of_true hi, neg_neg]
        refine ⟨.inl i, -t, ht, r, hr, h1.trans (congrArg Bundle.TotalSpace.proj hl).symm, ?_, h3,
          isPositiveFrame_congr hl.symm ?_⟩
        · rw [velocity_reverseLoops_of_true hi, neg_neg, smul_neg]
          exact congrArg Neg.neg h2
        · have hx : z.1 ∈ φ.image := by
            rw [h1]
            exact hφ.subset_image (curve_mem_image (T := G) (.inl i) ht)
          exact isPositiveFrame_neg_neg hx h4
    · obtain rfl : z' = z := hzz.symm.trans (if_neg fun h => hedge ht (h1 ▸ h))
      exact ⟨.inr i, t, ht, r, hr, h1, h2, h3, h4⟩
  · rintro (i | i) t ht r hr
    · rcases hi : s (G.1.loopColour i) with _ | _
      · obtain ⟨n, hn⟩ := hP.strand_mem (.inl i) t ht r hr
        refine ⟨n, _, hn, (if_neg fun h => Bool.false_ne_true (hi.symm.trans (hloop.1 h))).trans ?_⟩
        refine RibbonGraphB.sigma_tangent_ext (I := 𝓡 3)
          (congrArg (fun γ => (γ t).proj) (loop_reverseLoops_of_false hi).symm) ?_
        exact Prod.ext (congrArg (r • ·) (velocity_reverseLoops_of_false hi t).symm) rfl
      · obtain ⟨n, hn⟩ := hP.strand_mem (.inl i) (-t) (mem_univ _) r hr
        refine ⟨n, _, hn, (if_pos (hloop.2 hi)).trans ?_⟩
        refine RibbonGraphB.sigma_tangent_ext (I := 𝓡 3)
          (congrArg Bundle.TotalSpace.proj (loop_reverseLoops_of_true hi t)).symm ?_
        exact Prod.ext ((smul_neg r _).symm.trans
          (congrArg (r • ·) (velocity_reverseLoops_of_true hi t).symm)) rfl
    · obtain ⟨n, hn⟩ := hP.strand_mem (.inr i) t ht r hr
      exact ⟨n, _, hn, if_neg (hedge ht)⟩

/-- An annulus of a ribbon graph is an edge of it. -/
private theorem exists_isEdge {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : K ∈ annuli T) :
    ∃ X, T.IsEdge K X := by
  obtain ⟨P, rfl, r, -, rfl⟩ := hK
  exact ⟨_, P.isEdge r⟩

/-- **Where the two reversals agree.**  Let the ribbon graph `T` of space be a picture of the closed
graph `G`.  Then `T` with the annuli in `S` reversed is a picture of `G` with the closed strands of
the colours chosen by `s` run backwards exactly when `S` consists of the annuli of these colours. -/
theorem isPictureOf_reverseLoops_iff (s : V → Bool) (S : Set (Set (EuclideanSpace ℝ (Fin 3))))
    (hP : IsPictureOf G T) :
    IsPictureOf (G.reverseLoops s) (reverseAnnuli S T) ↔
      ∀ K ∈ annuli T, K ∈ S ↔ ∃ X, s X = true ∧ T.IsEdge K X := by
  have h₀ := isPictureOf_reverseLoops s hP
  set S₀ : Set (Set (EuclideanSpace ℝ (Fin 3))) := {K | ∃ X, s X = true ∧ T.IsEdge K X} with hS₀
  constructor
  · intro h K hK
    obtain ⟨φ, hφ⟩ := exists_upright_chart (o := o₃) G isOpen_univ
      (subset_univ _) (D₀ := id) contMDiff_id.contMDiffOn (injOn_id _) fun x _ => by
        rw [Manifold.Orientation.toOther_euclidean]
        exact Canon.Skein.Closure.isPositiveEmbedding_identity.preservesOrientation_differential x
    obtain ⟨X, hX⟩ := exists_isEdge hK
    obtain ⟨i, rfl, rfl⟩ := (mem_annuli_iff hφ hP).1 ⟨hK, hX⟩
    -- a point of the annulus, where both reversed graphs run in the same direction
    obtain ⟨n, hn⟩ := h.strand_mem (.inl i) 0 (mem_univ _) 1 one_pos
    obtain ⟨n', hn'⟩ := h₀.strand_mem (.inl i) 0 (mem_univ _) 1 one_pos
    have hx : (G.reverseLoops s).1.curve (.inl i) 0 ∈ range fun t => (G.1.loop i t).proj := by
      show ((G.reverseLoops s).1.loop i 0).proj ∈ _
      rcases hi : s (G.1.loopColour i) with _ | _
      · rw [loop_reverseLoops_of_false hi]
        exact ⟨0, rfl⟩
      · rw [loop_reverseLoops_of_true hi]
        exact ⟨-0, (Canon.proj_negVector _).symm⟩
    have hS := mem_sUnion_annuli_iff (S := S) hK hx
    have hS' := mem_sUnion_annuli_iff (S := S₀) hK hx
    show _ ↔ _ ∈ S₀
    rw [← hS, ← hS']
    by_cases h1 : (G.reverseLoops s).1.curve (.inl i) 0 ∈ ⋃₀ (annuli T ∩ S) <;>
      by_cases h2 : (G.reverseLoops s).1.curve (.inl i) 0 ∈ ⋃₀ (annuli T ∩ S₀)
    · exact iff_of_true h1 h2
    · exact (ne_of_neg_mem_strands ((mem_image_reverse_of_notMem h2).1 hn')
        ((mem_image_reverse_of_mem h1).1 hn) rfl).elim
    · exact (ne_of_neg_mem_strands ((mem_image_reverse_of_notMem h1).1 hn)
        ((mem_image_reverse_of_mem h2).1 hn') rfl).elim
    · exact iff_of_false h1 h2
  · intro h
    have h1 : annuli T ∩ S = annuli T ∩ S₀ := Set.ext fun K => and_congr_right (h K)
    have h2 : reverseAnnuli S T = reverseAnnuli S₀ T := by
      classical
      exact RibbonGraphB.InManifold.ext rfl
        (image_congr fun z _ => if_congr (by rw [h1]) rfl rfl) rfl
    exact h2 ▸ h₀

/-- **What a choice of colours can reverse.**  The reversal of the annuli in `S` is the reversal of
closed strands by some choice of colours exactly when `S` contains with an annulus all annuli of the
same colour.  So every reversal is one by colours when different closed strands have different
colours, and of two closed strands of one colour none is reversed alone. -/
theorem exists_isPictureOf_reverseLoops_iff (S : Set (Set (EuclideanSpace ℝ (Fin 3))))
    (hP : IsPictureOf G T) :
    (∃ s, IsPictureOf (G.reverseLoops s) (reverseAnnuli S T)) ↔
      ∀ K ∈ annuli T, ∀ K' ∈ annuli T, ∀ X, T.IsEdge K X → T.IsEdge K' X → K ∈ S → K' ∈ S := by
  classical
  simp only [isPictureOf_reverseLoops_iff _ S hP]
  constructor
  · rintro ⟨s, hs⟩ K hK K' hK' X hX hX' hKS
    obtain ⟨Y, hY, hYK⟩ := (hs K hK).1 hKS
    exact (hs K' hK').2 ⟨X, hYK.colour_eq hX ▸ hY, hX'⟩
  · intro h
    refine ⟨fun X => decide (∃ K ∈ annuli T, K ∈ S ∧ T.IsEdge K X), fun K hK => ?_⟩
    simp only [decide_eq_true_eq]
    constructor
    · intro hKS
      obtain ⟨X, hX⟩ := exists_isEdge hK
      exact ⟨X, ⟨K, hK, hKS, hX⟩, hX⟩
    · rintro ⟨X, ⟨K', hK', hKS, hX'⟩, hX⟩
      exact h K' hK' K hK X hX' hX hKS

end Published2.Links.RibbonGraph

end
