/-
Traces of unions are unions of traces.
-/
import Canon.Lemmas.FloerLinks.TraceMatching.Ends
import Canon.Lemmas.FurtherProofs.SplitProduct.Drawings.ClosedPieces

/-!
# Traces of unions

A trace foam over a web in two parts that its isotopy carries to the parts of the top web is the
placed union of the traces over the two parts, on whichever sides of the axis these lie.

* `FurtherProofs.SplitProduct.WebParts`: a web in two parts that do not meet.
* `FurtherProofs.SplitProduct.exists_split_trace`: **the trace is a union of two traces.**
-/

namespace FurtherProofs.SplitProduct

open GlFoam GlFoam.Triangulation FoamCat Set

set_option maxSynthPendingDepth 3

/-- The web `Θ` consists of `Γ` and `Δ`, which do not meet. -/
structure WebParts (Γ Δ Θ : PlaneWeb) where
  /-- The segments of the two as those of the whole. -/
  edge : Fin Γ.numEdges ⊕ Fin Δ.numEdges ≃ Fin Θ.numEdges
  /-- They start where they started. -/
  tail_eq : ∀ x, Θ.tail (edge x) = Sum.elim Γ.tail Δ.tail x
  /-- They end where they ended. -/
  head_eq : ∀ x, Θ.head (edge x) = Sum.elim Γ.head Δ.head x
  /-- They are as thick as they were. -/
  thickness_eq : ∀ x, Θ.thickness (edge x) = Sum.elim Γ.thickness Δ.thickness x
  /-- They do not meet. -/
  disjoint : Disjoint (webSupport Γ) (webSupport Δ)

variable {Γ Δ Θ Γ' Δ' Θ' : PlaneWeb}

namespace WebParts

variable (P : WebParts Γ Δ Θ)

/-- The parts the other way round. -/
def symm : WebParts Δ Γ Θ where
  edge := (Equiv.sumComm _ _).trans P.edge
  tail_eq x := by rcases x with x | x <;> exact P.tail_eq _
  head_eq x := by rcases x with x | x <;> exact P.head_eq _
  thickness_eq x := by rcases x with x | x <;> exact P.thickness_eq _
  disjoint := P.disjoint.symm

include P in
theorem support_eq : webSupport Θ = webSupport Γ ∪ webSupport Δ := by
  refine Subset.antisymm (iUnion_subset fun e => ?_)
    (union_subset (iUnion_subset fun e => ?_) (iUnion_subset fun e => ?_))
  · obtain ⟨a | b, rfl⟩ := P.edge.surjective e <;> rw [P.tail_eq, P.head_eq]
    · exact subset_union_of_subset_left
        (subset_iUnion (fun e => segment ℝ (Γ.tail e) (Γ.head e)) a) _
    · exact subset_union_of_subset_right
        (subset_iUnion (fun e => segment ℝ (Δ.tail e) (Δ.head e)) b) _
  · refine subset_iUnion_of_subset (P.edge (.inl e)) ?_
    rw [P.tail_eq, P.head_eq]; rfl
  · refine subset_iUnion_of_subset (P.edge (.inr e)) ?_
    rw [P.tail_eq, P.head_eq]; rfl

include P in
/-- A segment that starts at a point of the first part is one of it. -/
theorem mem_range_of_tail {e : Fin Θ.numEdges} (he : Θ.tail e ∈ webSupport Γ) :
    ∃ a, P.edge (.inl a) = e := by
  obtain ⟨a | b, rfl⟩ := P.edge.surjective e
  · exact ⟨a, rfl⟩
  · rw [P.tail_eq] at he
    exact (Set.disjoint_left.1 P.disjoint he (mem_iUnion.2 ⟨b, left_mem_segment ℝ _ _⟩)).elim

end WebParts

/-- The parts of a split web. -/
def WebUnion.parts (V : WebUnion Γ Δ Θ) : WebParts Γ Δ Θ where
  edge := V.edge
  tail_eq := V.tail_eq
  head_eq := V.head_eq
  thickness_eq := V.thickness_eq
  disjoint := Set.disjoint_left.2 fun p hp hp' => by
    obtain ⟨a, ha⟩ := mem_iUnion.1 hp
    obtain ⟨b, hb⟩ := mem_iUnion.1 hp'
    have h1 : p.1 < 0 := (convex_halfSpace_lt (LinearMap.fst ℝ ℝ ℝ).isLinear 0).segment_subset
      (V.left a).1 (V.left a).2 ha
    have h2 : 0 < p.1 := (convex_halfSpace_gt (LinearMap.fst ℝ ℝ ℝ).isLinear 0).segment_subset
      (V.right b).1 (V.right b).2 hb
    exact lt_asymm h1 h2

/-- The trace of a plane set under an isotopy. -/
def traceSet (ψ : PlaneIsotopy) (S : Set (ℝ × ℝ)) : Set Space :=
  {v | v.2 ∈ Icc (0 : ℝ) 1 ∧ v.1 ∈ ψ.toFun v.2 '' S}

theorem isClosed_traceSet (ψ : PlaneIsotopy) (Γ : PlaneWeb) :
    IsClosed (traceSet ψ (webSupport Γ)) := by
  have hc : IsCompact (webSupport Γ) := isCompact_iUnion fun e => by
    rw [segment_eq_image_lineMap]; exact isCompact_Icc.image (by fun_prop)
  have : traceSet ψ (webSupport Γ) = (fun q : (ℝ × ℝ) × ℝ => (ψ.toFun q.2 q.1, q.2)) ''
      (webSupport Γ ×ˢ Icc (0 : ℝ) 1) := by
    ext ⟨x, z⟩
    constructor
    · rintro ⟨hz, y, hy, e⟩
      exact ⟨(y, z), ⟨hy, hz⟩, Prod.ext e rfl⟩
    · rintro ⟨⟨y, t⟩, ⟨hy, ht⟩, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact ⟨ht, y, hy, rfl⟩
  rw [this]
  exact ((hc.prod isCompact_Icc).image
    (((ψ.2.1.comp (continuous_snd.prodMk continuous_fst)).prodMk continuous_snd))).isClosed

/-- The part of the bottom web in its trace. -/
def bottomPiece (P : WebParts Γ Δ Θ) (ψ : PlaneIsotopy) :
    SetPiece (traceSet ψ (webSupport Γ)) 0 Γ Θ where
  edge e := P.edge (.inl e)
  tail_eq _ := P.tail_eq _
  head_eq _ := P.head_eq _
  thickness_eq _ := P.thickness_eq _
  inside e x hx := ⟨⟨le_rfl, zero_le_one⟩, x, mem_iUnion.2 ⟨e, hx⟩, ψ.2.2 x⟩
  cover e' := by
    rintro ⟨-, y, hy, e⟩
    obtain ⟨a, ha⟩ := P.mem_range_of_tail (e := e') (by
      have e' : ψ.toFun 0 y = Θ.tail _ := e
      rw [show ψ.toFun 0 y = y from ψ.2.2 y] at e'
      exact e' ▸ hy)
    exact ⟨a, ha⟩

/-- The part of the top web in the trace of the part that is carried onto it. -/
def topPiece (P' : WebParts Γ' Δ' Θ') (ψ : PlaneIsotopy) {S : Set (ℝ × ℝ)}
    (hS : ψ.toFun 1 '' S = webSupport Γ') : SetPiece (traceSet ψ S) 1 Γ' Θ' where
  edge e := P'.edge (.inl e)
  tail_eq _ := P'.tail_eq _
  head_eq _ := P'.head_eq _
  thickness_eq _ := P'.thickness_eq _
  inside e x hx := ⟨⟨zero_le_one, le_rfl⟩, hS.symm ▸ mem_iUnion.2 ⟨e, hx⟩⟩
  cover e' := by
    rintro ⟨-, h⟩
    obtain ⟨a, ha⟩ := P'.mem_range_of_tail (e := e') (hS ▸ h)
    exact ⟨a, ha⟩

/-- **A trace over two parts is the union of the traces over them.** -/
theorem exists_split_trace {ψ : PlaneIsotopy} {W : FoamBetween Θ Θ'} (hW : IsTraceFoam ψ W)
    (P : WebParts Γ Δ Θ) (P' : WebParts Γ' Δ' Θ')
    (hL : ψ.toFun 1 '' webSupport Γ ⊆ webSupport Γ')
    (hR : ψ.toFun 1 '' webSupport Δ ⊆ webSupport Δ') :
    ∃ (A : FoamBetween Γ Γ') (B : FoamBetween Δ Δ') (U : Union W.toFoam A.toFoam B.toFoam),
      U.IsPlaced ∧ U.Multiplies ∧ IsTraceFoam ψ A ∧ IsTraceFoam ψ B := by
  have him := FloerLinks.TraceMatching.image_webSupport hW
  rw [P.support_eq, P'.support_eq, image_union] at him
  have hd' := P'.disjoint
  have hL' : ψ.toFun 1 '' webSupport Γ = webSupport Γ' := hL.antisymm fun y hy =>
    (him.symm.subset (.inl hy)).resolve_right fun h => Set.disjoint_left.1 hd' hy (hR h)
  have hR' : ψ.toFun 1 '' webSupport Δ = webSupport Δ' := hR.antisymm fun y hy =>
    (him.symm.subset (.inr hy)).resolve_left fun h => Set.disjoint_left.1 hd' (hL h) hy
  have h : LiesIn W (traceSet ψ (webSupport Γ)) (traceSet ψ (webSupport Δ)) := by
    refine ⟨isClosed_traceSet ψ Γ, isClosed_traceSet ψ Δ, Set.disjoint_left.2 ?_, ?_⟩
    · rintro ⟨x, z⟩ ⟨-, y, hy, e⟩ ⟨-, y', hy', e'⟩
      obtain rfl := (ψ.toFun z).injective (e'.trans e.symm)
      exact Set.disjoint_left.1 P.disjoint hy hy'
    · rintro ⟨x, z⟩ hx
      obtain ⟨hz, y, hy, e⟩ := hW.2.subset hx
      rcases P.support_eq.subset hy with hy | hy
      exacts [.inl ⟨hz, y, hy, e⟩, .inr ⟨hz, y, hy, e⟩]
  obtain ⟨A, B, U, hU, hUm, hA, hB, hu⟩ := exists_split_of_isClosed h (bottomPiece P ψ)
    (topPiece P' ψ hL') (bottomPiece P.symm ψ) (topPiece P'.symm ψ hR')
  have hsub : ∀ {S : Set (ℝ × ℝ)}, S ⊆ webSupport Θ →
      foamSupport W ∩ traceSet ψ S = traceSet ψ S := fun {S} hS => by
    refine inter_eq_right.2 fun v hv => ?_
    rw [hW.2]
    exact ⟨hv.1, image_mono hS hv.2⟩
  refine ⟨A, B, U, hU, hUm, ⟨(hu hW.1).1, ?_⟩, (hu hW.1).2, ?_⟩
  · rw [hA, hsub (P.support_eq.symm ▸ subset_union_left)]
    rfl
  · rw [hB, hsub (P.support_eq.symm ▸ subset_union_right)]
    rfl

end FurtherProofs.SplitProduct
