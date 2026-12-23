/-
Compact orientable surfaces by genus and number of boundary circles: the notion of the proofs and
the official one.
-/
import Canon.Bridge.Proofs.Export.Waldhausen.CollarOrientation
import Canon.Bridge.Proofs.Surface.OrientableType
import Canon.Lemmas.BordismPresentation.Markings.Proofs.CollaredType
import Canon.Lemmas.Knot.SpanBordismLink
import Canon.Lemmas.Skein.AnnulusStandard
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Lemmas.Surface.FirstHomology
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.Smoothing
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Capped
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.SideModel

/-!
# The types of compact orientable surfaces

`Canon.IsSurfaceOfType g b S` says that `S` is a compact connected orientable topological surface
with `b` boundary components whose first homology is that of genus `g`.  The official
`Surface.IsOfType S g b 0` says that `S` is homeomorphic to the standard closed surface of genus `g`
with `b` open discs removed.  By the classification of compact surfaces the two agree, for every
topological space.

## Main results

* `Published2.Links.Surface.exists_isOfType`: every compact connected orientable topological
  surface, with or without boundary, is of some type in the official sense.
* `Published2.Links.Surface.isSurfaceOfType_iff_isOfType`: the two notions agree.
-/

open Set Topology
open Canon (OpenCollarExtension)

namespace Published2.Links.Surface

/-- A compact connected orientable topological surface, with or without boundary, is the standard
surface of some genus with some open discs removed. -/
theorem exists_isOfType {S : Type} [TopologicalSpace S] [CompactSpace S] [ConnectedSpace S]
    (h : Canon.IsOrientableManifold 2 S) : ∃ g n, Surface.IsOfType S g n 0 := by
  have := h.1.t2Space
  have := h.1.secondCountable
  obtain ⟨κ, _, ⟨B⟩⟩ := h.1.nonempty_circleBoundary
  have : SecondCountableTopology (OpenCollarExtension 2 S) :=
    IsEmbedding.subtypeVal.isInducing.secondCountableTopology
  let _ := OpenCollarExtension.chartedSpace h.1
  have hY : Canon.HasPlaneCharts (OpenCollarExtension 2 S) := fun y =>
    ⟨(chartAt (EuclideanSpace ℝ (Fin 2)) y).trans
      Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.toOpenPartialHomeomorph, by simp⟩
  -- the collars of the circles in which the attached collar reaches height one
  have hb : ∀ {x : S}, x ∈ Canon.manifoldBoundary 2 S ↔ ∃ i z, B.circle i z = x := by
    simp [← B.iUnion_circle]
  let c : κ → Circle × ℝ → OpenCollarExtension 2 S := fun i p =>
    ⟨(B.circle i p.1, Real.exp (-p.2)), .inr ⟨hb.2 ⟨i, p.1, rfl⟩, (Real.exp_pos _).le⟩⟩
  have hc : ∀ i z, 0 < z.1.2 → z.1.1 ∈ range (B.circle i) → z ∈ range (c i) := by
    rintro i ⟨⟨x, t⟩, hz⟩ ht ⟨w, hw⟩
    exact ⟨(w, -Real.log t), Subtype.ext (Prod.ext hw (by simp [c, Real.exp_log ht]))⟩
  have hcd : Pairwise fun i j => Disjoint (range (c i)) (range (c j)) := fun i j hij =>
    disjoint_left.2 <| by
      rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
      exact disjoint_left.1 (B.disjoint_circle hij) (mem_range_self p.1)
        ⟨q.1, congrArg (fun z => z.1.1) hq⟩
  have hrange : ∀ i, range (c i) =
      {z | 0 < z.1.2} ∩ ⋂ j ∈ ({i}ᶜ : Set κ), {z | z.1.1 ∈ range (B.circle j)}ᶜ := by
    refine fun i => Subset.antisymm ?_ fun z hz => ?_
    · rintro _ ⟨p, rfl⟩
      refine ⟨Real.exp_pos _, mem_iInter₂.2 fun j hj hp => ?_⟩
      exact disjoint_left.1 (B.disjoint_circle (Ne.symm hj)) (mem_range_self p.1) hp
    · obtain ⟨j, w, hw⟩ := hb.1 (z.2.resolve_left hz.1.ne').1
      obtain rfl : j = i := by_contra fun hj => mem_iInter₂.1 hz.2 j hj ⟨w, hw⟩
      exact hc j z hz.1 ⟨w, hw⟩
  have hco : ∀ i, IsOpenEmbedding (c i) := fun i => by
    refine ⟨.of_comp ?_ continuous_subtype_val ?_, ?_⟩
    · fun_prop
    · exact ((B.circle i).continuous.isClosedEmbedding (B.circle_injective i)).isEmbedding.prodMap
        (Real.isOpenEmbedding_exp.isEmbedding.comp (Homeomorph.neg ℝ).isEmbedding)
    · rw [hrange]
      exact (isOpen_lt continuous_const (by fun_prop)).inter
        ((toFinite _).isOpen_biInter fun j _ => ((isCompact_range
          (B.circle j).continuous).isClosed.preimage (by fun_prop)).isOpen_compl)
  obtain ⟨e, -⟩ := OpenCollarExtension.exists_homeomorph_below h.1 one_pos
  obtain ⟨g, n, hgn, -⟩ := BordismPresentation.Markings.exists_isOfType_of_collars hY
    (Export.isOrientableManifold_openCollarExtension le_rfl h) hco hcd
    (isCompact_iff_compactSpace.2 e.compactSpace)
    (isConnected_iff_connectedSpace.2 (e.surjective.connectedSpace e.continuous))
    (fun i p => by simp [c]) fun z hz => by
      rcases lt_or_eq_of_le (mem_ofPred.1 hz) with h1 | h1
      · exact .inl (mem_interior.2 ⟨{z | z.1.2 < 1}, fun z hz => mem_ofPred.2 hz.le,
          isOpen_lt (by fun_prop) continuous_const, h1⟩)
      · obtain ⟨i, w, hw⟩ := hb.1 (z.2.resolve_left (h1 ▸ one_ne_zero)).1
        exact .inr ⟨i, w, Subtype.ext (Prod.ext hw (by simp [c, h1]))⟩
  exact ⟨g, n, hgn.of_homeomorph e.symm⟩

/-- A surface of genus `g` with `n` boundary circles has `n` boundary components. -/
theorem card_connectedComponents_manifoldBoundary {S : Type*} [TopologicalSpace S] {g n p : ℕ}
    (h : Surface.IsOfType S g n p) :
    Nat.card (ConnectedComponents (Canon.manifoldBoundary 2 S)) = n := by
  obtain ⟨D, P, hD, hdisj, hP, -, ⟨e⟩⟩ := h
  exact Surface.card_connectedComponents_not_isPlanarAt_of_homeomorph D
    (P : Set (Surface.standard g)) (Surface.StandardModel.exists_chart g)
    (fun j => (hD j).continuous) (fun j => (hD j).injective) hdisj P.finite_toSet hP e

/-- **The types of compact orientable surfaces agree.**  A topological space is a surface of type
`(g, b)` in the sense of the proofs, a compact connected orientable surface with `b` boundary
components and the first homology of genus `g`, if and only if it is one in the official sense,
homeomorphic to the standard closed surface of genus `g` with `b` open discs removed. -/
theorem isSurfaceOfType_iff_isOfType {S : Type*} [TopologicalSpace S] {g b : ℕ} :
    Canon.IsSurfaceOfType g b S ↔ Surface.IsOfType S g b 0 := by
  constructor
  · intro hS
    obtain ⟨T, _, ⟨η⟩⟩ := hS.orientable.1.exists_homeomorph_type
    have h : Canon.IsSurfaceOfType g b T := hS.of_homeomorph η
    have := h.compactSpace
    have := h.connectedSpace
    obtain ⟨g', n, hT⟩ := exists_isOfType h.orientable
    obtain ⟨σ⟩ := h.boundaryComponents
    obtain rfl : n = b := by
      rw [← card_connectedComponents_manifoldBoundary hT, Nat.card_congr σ, Nat.card_fin]
    obtain ⟨x⟩ : Nonempty T := inferInstance
    obtain ⟨a⟩ := h.firstHomology x
    obtain ⟨r, ⟨d⟩, hpos, hzero⟩ := hT.exists_addEquiv_abelianization x
    obtain rfl : g' = g := by
      have := (a.symm.trans d).toIntLinearEquiv.finrank_eq
      simp only [Module.finrank_fin_fun] at this
      omega
    exact hT.of_homeomorph η.symm
  · intro h
    have := h.compactSpace
    have hor := h.isOrientableManifold_other
    have := hor.1.boundary_circles.1
    refine ⟨hor, inferInstance, h.connectedSpace,
      ⟨Finite.equivFinOfCardEq (card_connectedComponents_manifoldBoundary h)⟩, fun x => ?_⟩
    obtain ⟨r, hr, hpos, hzero⟩ := h.exists_addEquiv_abelianization x
    obtain rfl : r = 2 * g + (b - 1) := by omega
    exact hr

end Published2.Links.Surface
