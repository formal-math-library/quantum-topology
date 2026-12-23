import Canon.Lemmas.FurtherProofs.RationalSurgery.Manifold.SpunDomain.Basic
import Canon.Published3.Analysis.DomainDefiningFunction
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Defining functions of a planar domain: two versions that agree

A proof in the library considers smooth functions `f` on the plane with non-vanishing differential
at the zeros and compact domain `f ≤ 0`.  They are the official defining functions, on the whole
plane, of the domains with compact closure.
-/

open FurtherProofs.RationalSurgery.Manifold.SpunDomain Set

open scoped Topology

namespace Published3.Links.DomainDefiningFunction

/-- The two versions of a defining function of a compact planar domain agree: the domain is the set
where the function is negative. -/
theorem isDefining_iff (f : Plane → ℝ) :
    IsDefining f ↔ ∃ Ω, IsDomainDefiningFunction Ω univ f ∧ IsCompact (closure Ω) := by
  constructor
  · intro h
    have hc := h.contDiff.continuous
    have h0 (x : Plane) : f x = 0 ↔ x ∈ frontier {p | f p < 0} := by
      refine ⟨fun hx => ?_, fun hx => frontier_lt_subset_eq hc continuous_const hx⟩
      rw [(isOpen_lt hc continuous_const).frontier_eq]
      refine ⟨by_contra fun hn => h.fderiv_ne_zero x hx (IsLocalMin.fderiv_eq_zero ?_), hx.not_lt⟩
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn] with y hy
      exact hx.le.trans (not_lt.1 fun hy' => hy (subset_closure hy'))
    exact ⟨_, ⟨isOpen_univ, subset_univ _, h.contDiff.contDiffOn, fun _ _ => Iff.rfl,
      fun x _ => h0 x, fun x hx => h.fderiv_ne_zero x ((h0 x).2 hx)⟩,
      h.isCompact.of_isClosed_subset isClosed_closure (closure_lt_subset_le hc continuous_const)⟩
  · rintro ⟨Ω, h, hΩ⟩
    refine ⟨contDiffOn_univ.1 h.contDiffOn,
      fun p hp => h.fderiv_ne_zero p ((h.zero_iff p (mem_univ p)).1 hp), ?_⟩
    have e : {p | f p ≤ 0} = closure Ω := by
      ext p
      rw [closure_eq_self_union_frontier, mem_union, ← h.neg_iff p (mem_univ p),
        ← h.zero_iff p (mem_univ p), ← le_iff_lt_or_eq]
      rfl
    exact e ▸ hΩ

end Published3.Links.DomainDefiningFunction
