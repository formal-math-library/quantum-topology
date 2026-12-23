/-
States that increase with the height: tangles given by framed curves and by bands.
-/
import Canon.Lemmas.Links2.Proofs.StatedTangle.HeightOrder
import Canon.Lemmas.Checks.Skein.Proofs.PositiveOrder
import Canon.Skein.HeightOrderState
import Canon.Skein.IncreasingState

/-!
# States that increase with the height

The state of a tangle is increasing when on every boundary edge the signs increase with the height
of the ends.  We show that this means the same for a tangle given by framed curves and for the
tangle given by bands along these curves.  When the heights increase along the boundary edges, an
increasing state is one that increases along the edges.

## Main results

* `Published2.Links.StatedTangle.IsBandsOf.isIncreasing_iff`
* `Published2.Links.StatedTangle.IsBandsOf.isIncreasing_iff_isIncreasinglyStated`
-/

open Set Canon.Skein Skein Skein.HalfPlaneBoundary
open scoped Manifold ContDiff

namespace Published2.Links.StatedTangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {α : Canon.Skein.StatedTangle F} {T : StatedSurfaceTangle (𝓡∂ 2) F}

/-- The end point of an end of a framed curve lies on the end of the band with the same state. -/
theorem IsBandsOf.endPoint_mem (h : IsBandsOf α T) (p : α.End) :
    (α.endPoint p).proj ∈ T.1.2 (α.state p) := by
  obtain ⟨c, a, hp, hT, -, ha⟩ := h
  rw [hT]
  obtain ⟨j, b⟩ := p
  have ht : endTime b ∈ Icc (0 : ℝ) 1 := by cases b <;> simp [endTime]
  refine ⟨j, 0, by norm_num, ?_⟩
  cases b
  exacts [.inl ⟨rfl, (ha j _ ht).1.symm⟩, .inr ⟨rfl, (ha j _ ht).1.symm⟩]

/-- **Increasing states agree.** Let the bands of the tangle `T` run along the framed curves of `α`.
Then the state of `α` increases with the height on every boundary edge exactly when the state of `T`
does. -/
theorem IsBandsOf.isIncreasing_iff [T2Space F] (h : IsBandsOf α T) :
    α.IsIncreasing ↔ T.HasIncreasingState := by
  obtain ⟨e, he, hab⟩ := h.exists_endEquiv
  have hb : ∀ {l p}, p ∈ T.1.2 l → p ∈ T.1.1 ∩ Prod.fst ⁻¹' (𝓡∂ 2).boundary F := fun hp =>
    ⟨(T.ends_subset_inter_boundary _ hp).1, TangleStack.mem_boundary_prod_real_iff.1
      (T.ends_subset_inter_boundary _ hp).2⟩
  have hs : ∀ {P l p} (hp : p ∈ T.1.2 l), e P = ConnectedComponents.mk ⟨p, hb hp⟩ →
      α.state P = l := by
    intro P l p hp hP
    obtain ⟨hx, hx'⟩ := he P
    obtain ⟨l₀, -, hl₀⟩ := T.existsUnique_mem_ends hx.1
      (TangleStack.mem_boundary_prod_real_iff.2 hx.2)
    rw [hl₀ _ (h.endPoint_mem P),
      hl₀ l ((SurfaceTangle.mem_ends_iff_of_mk_eq (hx'.symm.trans hP) l).2 hp)]
  refine ⟨fun hα l l' p hp q hq hc hle => ?_, fun hT p q hpq =>
    hT _ _ _ (h.endPoint_mem p) _ (h.endPoint_mem q) (connectedComponentIn_eq hpq.1) hpq.2.le⟩
  obtain ⟨P, hP⟩ := e.surjective (ConnectedComponents.mk ⟨p, hb hp⟩)
  obtain ⟨Q, hQ⟩ := e.surjective (ConnectedComponents.mk ⟨q, hb hq⟩)
  rw [← hs hp hP, ← hs hq hQ]
  by_cases hPQ : P = Q
  · rw [hPQ]
  have hp' : p.1 ∈ connectedComponentIn ((𝓡∂ 2).boundary F) q.1 :=
    hc ▸ mem_connectedComponentIn (hb hp).2
  refine hα P Q ((hab P Q).2 ?_)
  rw [hP, hQ, SurfaceTangle.isAbove_mk_iff]
  refine ⟨fun h' => hPQ (e.injective (hP.trans (h'.symm.trans hQ.symm))), hp',
    hle.lt_of_ne fun h' => hPQ (e.injective ?_)⟩
  rw [hP, hQ]
  exact congrArg _ (Subtype.ext (SurfaceTangle.eq_of_snd_eq T (hb hq).1 (hb hp).1 (hb hq).2 hp'
    h'.symm).symm)

/-- **Increasing along the edges.** Let the surface have no compact boundary component. Suppose that
different ends of the tangle `T` lie over different boundary points and that along every boundary
edge, in the direction of the boundary, the heights of the ends increase. Let the bands of `T` run
along the framed curves of `α`. Then the state of `α` increases with the height exactly when the
state of `T` increases along every boundary edge. -/
theorem IsBandsOf.isIncreasing_iff_isIncreasinglyStated [T2Space F] [SecondCountableTopology F]
    {o : Manifold.Orientation (𝓡∂ 2) F}
    (hF : ∀ x ∈ (𝓡∂ 2).boundary F, ¬ IsCompact (connectedComponentIn ((𝓡∂ 2).boundary F) x))
    (h : IsBandsOf α T) (hi : Function.Injective fun p : α.End => (α.endPoint p).proj.1)
    (ho : T.IsPositivelyOrdered o) : α.IsIncreasing ↔ T.IsIncreasinglyStated o := by
  constructor
  · intro hα l l' p hp q hq hpq
    refine h.isIncreasing_iff.1 hα l l' p hp q hq ?_ (ho p (T.ends_subset_inter_boundary l hp).1 q
      (T.ends_subset_inter_boundary l' hq).1 hpq).le
    obtain ⟨ψ, hψ, x, -, y, -, hx, hy, -, hxp, hyq⟩ := hpq
    rw [← hxp, ← hyq, eq_bpt hx, eq_bpt hy]
    refine connectedComponentIn_eq ((isPreconnected_range
      (hψ.1.continuous.comp continuous_bpt)).subset_connectedComponentIn (mem_range_self _) ?_
      (mem_range_self _))
    rintro _ ⟨s, rfl⟩
    exact (hψ.2.2.2 _).2 (bpt_val_zero s)
  · intro hT p q hpq
    have hb : (α.endPoint p).proj.1 ∈ (𝓡∂ 2).boundary F :=
      connectedComponentIn_nonempty_iff.1 ⟨_, hpq.1⟩
    obtain ⟨β, -, hβ, hlt⟩ := Checks.PositiveOrder.exists_parametrisation o hb (hF _ hb)
    obtain ⟨s, hs⟩ := hβ.ge (mem_connectedComponentIn hb)
    obtain ⟨t, ht⟩ := hβ.ge hpq.1
    rcases lt_trichotomy s t with hst | rfl | hst
    · exact hT _ _ _ (h.endPoint_mem p) _ (h.endPoint_mem q) (hs ▸ ht ▸ (hlt s t).2 hst)
    · rw [hi (hs.symm.trans ht)]
    · exact absurd (ho _ (T.ends_subset_inter_boundary _ (h.endPoint_mem q)).1 _
        (T.ends_subset_inter_boundary _ (h.endPoint_mem p)).1 (hs ▸ ht ▸ (hlt t s).2 hst))
        hpq.2.not_gt

end Published2.Links.StatedTangle
