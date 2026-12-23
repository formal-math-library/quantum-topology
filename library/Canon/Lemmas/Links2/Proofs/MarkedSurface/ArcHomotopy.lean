/-
Homotopies of paths between marked points, in the proofs and in the library.
-/
import Canon.Other.Proofs.Lemmas.Manifold.ArcHomotopy
import Canon.Published2.MarkedSurface.IdealArc

/-!
# Homotopy of paths relative to the marked points

The proofs take paths as maps of the real line of which only the values on `[0, 1]` matter; the
library takes continuous maps of the unit interval.

## Main results

* `Published2.Links.MarkedSurface.isArcHomotopic_iff`: the two notions of homotopy relative to the
  marked points agree.
-/

open Set

namespace Published2.Links.MarkedSurface

variable {S : Canon.MarkedSurface}

/-- **Homotopy relative to the marked points agrees**: two maps `γ` and `γ'` of the real line into a
marked surface are homotopic relative to the marked points in the sense of the proofs exactly when
they are given on `[0, 1]` by paths that are so in the official sense. -/
theorem isArcHomotopic_iff {γ γ' : ℝ → S.carrier} : Canon.MarkedSurface.IsArcHomotopic γ γ' ↔
    ∃ c c' : C(unitInterval, S.carrier), (∀ t, c t = γ t) ∧ (∀ t, c' t = γ' t) ∧
      Published2.MarkedSurface.ArcHomotopic (S.marked : Set S.carrier) c c' := by
  constructor
  · rintro ⟨H, hc, h₀, h₁, he, hm⟩
    have hH : Continuous fun q : unitInterval × unitInterval => H (q.1, q.2) :=
      hc.comp_continuous (by fun_prop) fun q => ⟨q.1.2, q.2.2⟩
    refine ⟨⟨fun t => H (0, t), hH.comp (Continuous.prodMk_right 0)⟩,
      ⟨fun t => H (1, t), hH.comp (Continuous.prodMk_right 1)⟩, fun t => h₀ t t.2,
      fun t => h₁ t t.2, ⟨⟨⟨⟨_, hH⟩, fun t => rfl, fun t => rfl⟩, fun s => ⟨?_, ?_, ?_⟩⟩⟩⟩
    · exact (he s s.2).1.trans (he 0 (left_mem_Icc.2 zero_le_one)).1.symm
    · exact (he s s.2).2.trans (he 0 (left_mem_Icc.2 zero_le_one)).2.symm
    · exact fun t ht => hm s s.2 t ht
  · rintro ⟨c, c', hc, hc', ⟨H⟩⟩
    let p : ℝ → unitInterval := projIcc 0 1 zero_le_one
    have hp (t : unitInterval) : p t = t := projIcc_val zero_le_one t
    have hP (s : unitInterval) := H.prop s
    refine ⟨fun q => H (p q.1, p q.2), ?_, fun t ht => ?_, fun t ht => ?_, fun s hs => ⟨?_, ?_⟩,
      fun s hs t ht => ?_⟩
    · exact (H.continuous.comp ((continuous_projIcc.comp continuous_fst).prodMk
        (continuous_projIcc.comp continuous_snd))).continuousOn
    · exact (congrArg H (congrArg₂ Prod.mk (hp 0) (hp ⟨t, ht⟩))).trans
        ((H.apply_zero _).trans (hc ⟨t, ht⟩))
    · exact (congrArg H (congrArg₂ Prod.mk (hp 1) (hp ⟨t, ht⟩))).trans
        ((H.apply_one _).trans (hc' ⟨t, ht⟩))
    · exact (congrArg H (congrArg₂ Prod.mk (hp ⟨s, hs⟩) (hp 0))).trans
        ((hP ⟨s, hs⟩).1.trans (hc 0))
    · exact (congrArg H (congrArg₂ Prod.mk (hp ⟨s, hs⟩) (hp 1))).trans
        ((hP ⟨s, hs⟩).2.1.trans (hc 1))
    · have := (hP ⟨s, hs⟩).2.2 ⟨t, Ioo_subset_Icc_self ht⟩ ht
      exact fun h => this (congrArg H
        (congrArg₂ Prod.mk (hp ⟨s, hs⟩) (hp ⟨t, Ioo_subset_Icc_self ht⟩)) ▸ h)

end Published2.Links.MarkedSurface
