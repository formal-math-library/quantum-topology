/-
Steps of isotopy of stated tangles with the ends over chosen points.
-/
import Canon.Bridge.Proofs.Skein.Marked.Pinning
import Canon.Lemmas.Links2.Proofs.StatedTangle.ClassEquiv
import Canon.Published2.SurfaceTangle

/-!
# Isotopies with the ends over chosen points

Let `B` be a set of points on the boundary of a marked surface, one on each boundary edge of a
circle with marked points.  A pinned step is a smooth family of stated tangles whose ends stay over
`B`.  Two stated tangles with their ends over `B` are joined by a pinned step exactly when a smooth
isotopy of tangles joins the bands along them.

## Main results

* `Published2.Links.StatedTangle.endMap_unique`: two isotopies between the same tangles take an end
  to the same end.
* `Published2.Links.StatedTangle.endsOver_iff`: the ends of framed curves and those of the bands
  along them lie over the same points.
* `Published2.Links.StatedTangle.isPinnedStep_iff`: pinned steps and isotopies of bands agree.
-/

noncomputable section

open Set Canon Canon.Skein Skein Skein.MarkedBridge
open scoped Manifold ContDiff

namespace Published2.Links.StatedTangle

section Ends

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {T T' : Canon.Skein.Tangle F} {e e' : Fin T.numArcs ≃ Fin T'.numArcs}
  {r r' : Fin T.numArcs → Bool}

/-- An isotopy takes an end to an end with as many ends above it. -/
theorem rank_endMap (h : T.IsotopicVia T' e r) (p : T.End) :
    T'.rank (e p.1, xor (r p.1) p.2) = T.rank p := by
  classical
  let f : T.End ≃ T'.End :=
    { toFun := fun p => (e p.1, xor (r p.1) p.2)
      invFun := fun q => (e.symm q.1, xor (r (e.symm q.1)) q.2)
      left_inv := fun p => by simp
      right_inv := fun q => by simp }
  refine (Finset.card_equiv f fun q => ?_).symm
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact h.endEquiv_spec.2 p q

/-- **Two isotopies between the same tangles take an end to the same end**, as the ends over one
boundary edge never meet. -/
theorem endMap_unique (h : T.IsotopicVia T' e r) (h' : T.IsotopicVia T' e' r') (p : T.End) :
    ((e p.1, xor (r p.1) p.2) : T'.End) = (e' p.1, xor (r' p.1) p.2) := by
  by_contra hne
  have hs := (h.endEquiv_spec.1 p).symm.trans (h'.endEquiv_spec.1 p)
  have hr := (rank_endMap h p).trans (rank_endMap h' p).symm
  rcases lt_or_gt_of_ne (T'.isTangleBand.heights_ne _ _ hne hs) with hlt | hlt
  · exact (Tangle.rank_lt ⟨hs, hlt⟩).ne' hr
  · exact (Tangle.rank_lt ⟨hs.symm, hlt⟩).ne hr

end Ends

variable {S : Canon.MarkedSurface} {B : Set S.carrier} {α β : Canon.Skein.StatedTangle S.punctured}
  {T T' : StatedSurfaceTangle (𝓡∂ 2) S.punctured}

/-- The ends of framed curves lie over `B` exactly when the ends of the bands along them do. -/
theorem endsOver_iff (h : IsBandsOf α T) : EndsOver S B α ↔
    ∀ p ∈ T.1.1, p.1 ∈ (𝓡∂ 2).boundary S.punctured → (p.1 : S.carrier) ∈ B := by
  obtain ⟨c, a, hp, hT, -, ha⟩ := h
  have hend (e : α.End) : (α.endPoint e).proj = a e.1 (endTime e.2, 0) :=
    (ha e.1 _ (endTime_mem_Icc e.2)).1
  have hT' : T.1.1 = bandSystemSet c a := congrArg Prod.fst hT
  constructor
  · intro hB p hpT hpb
    obtain ⟨e, he⟩ := hp.exists_mem_endSegment (hT'.le hpT)
      (TangleStack.mem_boundary_prod_real_iff.2 hpb)
    rw [hp.fst_eq_of_mem_endSegment he]
    exact hend e ▸ hB e
  · intro hB e
    have he : a e.1 (endTime e.2, 0) ∈ endSegment a e := ⟨0, ⟨by norm_num, zero_le_one⟩, rfl⟩
    rw [hend]
    exact hB _ (hT' ▸ (hp.endSegment_subset e he).1)
      (TangleStack.mem_boundary_prod_real_iff.1 (hp.endSegment_subset e he).2)

/-- Isotopic tangles with their ends over `B` are joined by a pinned step. -/
theorem isPinnedStep_of_endsOver (hB : IsDual S B) (hα : EndsOver S B α) (hβ : EndsOver S B β)
    (h : α.IsIsotopic β) : IsPinnedStep S B α β := by
  obtain ⟨e₀, r₀, hv, hs⟩ := isotopyStep_of_isIsotopic h
  obtain ⟨e, r, e', r', Φ, Ψ, hΦ, hΨ, hb, hend, h0, h0', h1, h1', -⟩ :=
    isPinnedStep_of_isIsotopic hB (α := ⟨α.toTangle, fun _ => 1⟩) (β := ⟨β.toTangle, fun _ => 1⟩)
      ⟨fun _ => rfl, fun p => hB.exists_marked _ (hα p)⟩ hα hβ
      (.rel _ _ ⟨e₀, r₀, hv, fun _ _ => rfl⟩)
  refine ⟨e, r, e', r', Φ, Ψ, hΦ, hΨ, hb, hend, h0, h0', h1, h1', fun i b => ?_⟩
  rw [← hs i b]
  exact congrArg β.state
    (endMap_unique ⟨e', r', Φ, Ψ, hΦ, hΨ, hb, h0, h0', h1, h1'⟩ hv (i, b))

/-- **Pinned steps are isotopies of bands.**  Let `B` hold one point on each boundary edge of a
circle with marked points, and let the bands of `T` and `T'` run along the framed curves of `α` and
`β`.  Then `Skein.MarkedBridge.IsPinnedStep` joins `α` to `β` exactly when all ends of the bands lie
over `B` and `Published2.SurfaceTangle.IsotopyStep` joins `T` to `T'`. -/
theorem isPinnedStep_iff (hB : IsDual S B) (h : IsBandsOf α T) (h' : IsBandsOf β T') :
    IsPinnedStep S B α β ↔
      (∀ p ∈ T.1.1 ∪ T'.1.1, p.1 ∈ (𝓡∂ 2).boundary S.punctured → (p.1 : S.carrier) ∈ B) ∧
        SurfaceTangle.IsotopyStep T T' := by
  have hi := h.represents.isIsotopic_iff S.puncturedOrientation h'.represents
  simp only [mem_union, or_imp, forall_and, ← endsOver_iff h, ← endsOver_iff h']
  refine ⟨fun hs => ?_, fun hs => isPinnedStep_of_endsOver hB hs.1.1 hs.1.2 (hi.2 hs.2)⟩
  obtain ⟨e, r, e', r', Φ, Ψ, hΦ, hΨ, hb, hend, h0, h0', h1, h1', hσ⟩ := hs
  refine ⟨⟨fun p => ?_, fun p => ?_⟩,
    hi.1 (.rel _ _ ⟨e, r, ⟨e', r', Φ, Ψ, hΦ, hΨ, hb, h0, h0', h1, h1'⟩, hσ⟩)⟩
  · have := hend 0 p.1 p.2
    rwa [h0' _ _ (endTime_mem p.2)] at this
  · have := hend 1 (e.symm p.1) (xor (r (e.symm p.1)) p.2)
    have ht : (if r (e.symm p.1) then 1 - endTime (xor (r (e.symm p.1)) p.2) else
        endTime (xor (r (e.symm p.1)) p.2)) = endTime p.2 := by
      cases r (e.symm p.1) <;> cases p.2 <;> simp [endTime]
    rwa [h1' _ _ (endTime_mem _), e.apply_symm_apply, ht] at this

end Published2.Links.StatedTangle
