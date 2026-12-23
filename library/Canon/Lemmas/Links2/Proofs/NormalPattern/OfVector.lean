import Canon.Lemmas.Combinatorics.ThreeBlockPairing
import Canon.Lemmas.Links2.Proofs.NormalPattern.Coordinates
import Canon.Lemmas.Links2.Proofs.NormalPattern.Pattern
import Canon.Published2.NormalSurface.PatternOfVector

/-!
# The pattern of an admissible vector

The proofs draw for each admissible vector of normal coordinates a pattern of arcs on the triangles,
with the points of an edge at the places from zero up. It is the trace of the normal surface with
these coordinates, and the only one with its points at these places.

## Main results

* `Published2.Links.NormalPattern.isPatternOf_ofVector`
* `Published2.Links.NormalPattern.toArcPattern_ofVector_eq_iff`
-/

open Finset Canon.TetraComplex

namespace Published2.Links.NormalPattern

variable {V : Type*} [LinearOrder V] {K : Canon.TetraComplex V}

/-- Each arc of a reduced pattern joins two different sides of its triangle. -/
theorem isNormal_of_isReduced {P : K.Pattern} (hP : P.IsReduced) : (toArcPattern P).IsNormal := by
  intro F x hr he
  have hx := isRimPoint_iff.1 hr
  rw [partner_toArcPattern hx] at he
  obtain ⟨s, hs, hFs, -⟩ := K.mem_triangles.1 hx.1
  have hxs : x ∈ P.ptsIn s := mem_filter.2 ⟨hx.2.1, hx.2.2.trans hFs⟩
  obtain ⟨y, hy, hxy⟩ := Pattern.onSameCurve_partner hs ⟨x, hxs⟩
    (mem_filter.2 ⟨hx.1, hx.2.2⟩) hFs
  have := hP s hs ⟨x, hxs⟩ y hxy (by rw [hy, he])
  exact hx.partner_ne (by rw [← hy, ← this])

/-- **Patterns of normal coordinates agree.** For every admissible vector the pattern that the
proofs draw is the trace of the normal surface with these coordinates. -/
theorem isPatternOf_ofVector {v : Finset V → Finset V → ℕ} (hK : K.IsPseudoManifold)
    (hv : K.IsAdmissible v) : NormalSurface.IsPatternOf (toArcPattern (ofVector hK hv))
      fun s U => (v s U : ℤ) where
  satisfiesConditions := (isAdmissible_iff K v).1 hv
  isNormal := isNormal_of_isReduced (isReduced_ofVector hK hv)
  count_eq s hs hs4 e hes he := by
    rw [← count_eq, count_ofVector hK hv (K.mem_edges.2 ⟨s, mem_tets_iff.2 ⟨hs, hs4⟩, hes, he⟩),
      edgeWeight_eq hK hv hs hs4 hes he]

/-- In a triangle a normal pattern divides its points into pairs that do not interleave, the two
points of a pair on different sides. -/
theorem isThreeBlockPairing {L : PreAbstractSimplicialComplex V} {P : Export.ArcPattern L}
    (hP : P.IsNormal) {F : Finset V} (hF : F ∈ L.faces) (h3 : F.card = 3) :
    IsThreeBlockPairing {x ∈ P.points | x.1 ⊆ F} (rimKey F) (fun x => (ofLex (rimKey F x)).1)
      (P.partner F) := by
  have hr : ∀ x ∈ {x ∈ P.points | x.1 ⊆ F}, Export.IsRimPoint L P.points F x := fun x hx =>
    ⟨hF, h3, (mem_filter.1 hx).1, (mem_filter.1 hx).2⟩
  have h2 : ∀ {x}, Export.IsRimPoint L P.points F x → x.1.card = 2 := fun hx =>
    (P.edge_mem _ hx.2.2.1).2
  have key : ∀ {x}, Export.IsRimPoint L P.points F x → rimKey F x = Export.rimPlace F x :=
    fun hx => (Export.rimPlace_eq_rimKey h3 hx.2.2.2 (h2 hx)).symm
  refine ⟨fun x hx => mem_filter.2 (P.partner_mem F x (hr x hx)).2.2,
    fun x hx => P.partner_partner F x (hr x hx), fun x hx h => ?_, fun x hx z hz => ?_⟩
  · have hp := P.partner_mem F x (hr x hx)
    exact hP F x (hr x hx)
      (eq_of_rimKey_fst_eq h3 hp.2.2.2 (h2 hp) (hr x hx).2.2.2 (h2 (hr x hx)) h)
  · rw [key (hr x hx), key (hr z hz), key (P.partner_mem F x (hr x hx)),
      key (P.partner_mem F z (hr z hz))]
    exact P.not_crossing F x z (hr x hx) (hr z hz)

/-- **A normal pattern is determined by its points.** -/
theorem eq_of_isNormal {L : PreAbstractSimplicialComplex V} {P Q : Export.ArcPattern L}
    (hP : P.IsNormal) (hQ : Q.IsNormal) (h : P.points = Q.points) : P = Q := by
  have hpart : P.partner = Q.partner := by
    funext F x
    by_cases hx : Export.IsRimPoint L P.points F x
    swap
    · rw [P.partner_eq_self F x hx, Q.partner_eq_self F x (h ▸ hx)]
    refine (isThreeBlockPairing hP hx.1 hx.2.1).eqOn (h ▸ isThreeBlockPairing hQ hx.1 hx.2.1)
      (fun y hy z hz => ?_) (fun y _ => ?_) (fun y _ z _ hyz => ?_) (mem_filter.2 hx.2.2)
    · obtain ⟨hy, hyF⟩ := mem_filter.1 hy
      obtain ⟨hz, hzF⟩ := mem_filter.1 hz
      exact rimKey_inj hx.2.1 hyF (P.edge_mem y hy).2 hzF (P.edge_mem z hz).2
    · rw [rimKey]
      split_ifs <;> simp
    · exact Prod.Lex.lt_iff.2 (.inl hyz)
  cases P
  cases Q
  cases h
  cases hpart
  rfl

/-- **The pattern of the proofs among the patterns with given coordinates.** For every admissible
vector the pattern that the proofs draw is the one trace of the normal surface with these
coordinates whose points on each edge are at the places from zero up. -/
theorem toArcPattern_ofVector_eq_iff {v : Finset V → Finset V → ℕ} (hK : K.IsPseudoManifold)
    (hv : K.IsAdmissible v) {Q : Export.ArcPattern (toComplex K)} :
    toArcPattern (ofVector hK hv) = Q ↔ NormalSurface.IsPatternOf Q (fun s U => (v s U : ℤ)) ∧
      ∀ x ∈ Q.points, 0 ≤ x.2 ∧ x.2 < Q.count x.1 := by
  have hP := isPatternOf_ofVector hK hv
  constructor
  · rintro rfl
    refine ⟨hP, fun x hx => ?_⟩
    obtain ⟨he, h⟩ := mem_edgePoints.1 hx
    rwa [← count_eq, count_ofVector hK hv he]
  · rintro ⟨hQ, h⟩
    have hcount : ∀ x : Finset V × ℤ, x.1 ∈ K.edges →
        Q.count x.1 = (toArcPattern (ofVector hK hv)).count x.1 := fun x hx => by
      obtain ⟨s, hs, hxs, h2⟩ := K.mem_edges.1 hx
      obtain ⟨hs, h4⟩ := mem_tets_iff.1 hs
      exact_mod_cast (hQ.count_eq s hs h4 _ hxs h2).trans (hP.count_eq s hs h4 _ hxs h2).symm
    have hsub : Q.points ⊆ (toArcPattern (ofVector hK hv)).points := fun x hx => by
      have he := (mem_edges_iff K).2 (Q.edge_mem x hx)
      refine mem_edgePoints.2 ⟨he, ?_⟩
      rw [← count_ofVector hK hv he, count_eq, ← hcount x he]
      exact h x hx
    refine eq_of_isNormal hP.isNormal hQ.isNormal (hsub.antisymm' fun x hx => ?_)
    have hx' : x ∈ {y ∈ (toArcPattern (ofVector hK hv)).points | y.1 = x.1} :=
      mem_filter.2 ⟨hx, rfl⟩
    rw [← eq_of_subset_of_card_le (filter_subset_filter (fun y : Finset V × ℤ => y.1 = x.1) hsub)
      (hcount x (mem_edgePoints.1 hx).1).ge] at hx'
    exact (mem_filter.1 hx').1

end Published2.Links.NormalPattern
