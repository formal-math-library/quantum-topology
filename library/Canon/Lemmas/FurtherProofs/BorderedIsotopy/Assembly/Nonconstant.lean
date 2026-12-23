/-
Tautological maps of twisted curves of non-zero index are not constant.
-/
import Canon.Lemmas.BorderedFloer.Crossings
import Canon.Lemmas.BorderedFloer.SectorPoint
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Generic.Translate

/-!
# Tautological maps of non-zero index

A twisted curve with a constant tautological map has no chords and its domain is zero, so its index
is zero.

## Main results

* `BorderedFloer.Isotopy.exists_ne_of_mem_tautMaps`.
-/

open Set Metric FloerAnalysis HeegaardFloer

noncomputable section

namespace BorderedFloer.Isotopy

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z} {J : H.StructureFamily}
  {x y : H.Generator} {n : H.Surface → ℤ} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}

/-- **No tautological map is constant** where the index is not zero. -/
theorem exists_ne_of_mem_tautMaps (hindex : H.embeddedIndex x y n ρs ≠ 0)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (h : w ∈ tautMaps H J x y n ρs) : ∃ z z', w z ≠ w z' := by
  by_contra! hconst
  obtain ⟨hn, X, _, _, Pm, Pp, E, u, v, hc, hw⟩ := h
  have : T2Space H.Surface := RiemannSurface.toT2Space
  have hs := isSimpleCurve_of_isCurve hc
  obtain rfl : ρs = [] := List.eq_nil_iff_forall_not_mem.2 fun ρ hρ => by
    obtain ⟨c, hcρ⟩ := hc.nonempty_chords ρ hρ
    obtain ⟨t, lab, -, hlab, -⟩ := hc.chords
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hρ
    obtain ⟨q, -, -⟩ := hlab.surjOn (show ((⟨i, hi⟩ : Fin ρs.length), c) ∈ _ from hcρ)
    exact puncture_notMem_betaSet H.1 ((hc.eq_puncture_iff q).2 q.2 ▸
      (x.2.1 (hs.mem_of_tautological_const hw hconst q)).2)
  refine hindex ((H.embeddedIndex_eq_of_eq_zero (fun a ha => ?_) x y []).trans (by
    simp [show twiceIotaSequence (n := 4 * k) [] = 0 from rfl]))
  refine (hn a ha).unique (hasDiscWinding_zero_of_forall_ne SymmetricProductSpace.isQuotientMap_mk
    mk_fibres (MultiplicityUnique.continuousOn_diskExtension w) fun z hz p hp i hi => ha (.inl ?_))
  obtain ⟨w', hw', -, -, ⟨-, hx⟩, -⟩ := hs.exists_isTautological
  obtain rfl := hw.unique hw'
  refine (x.2.1 ((hx a).1 ?_)).1.1
  rw [show diskExtension w (-Complex.I) = diskExtension w z by
    rw [diskExtension, dif_pos (by simp), diskExtension, dif_pos hz]
    exact hconst _ _, ← hp]
  exact SymmetricProductSpace.mem_points_mk.2 ⟨i, hi⟩

end BorderedFloer.Isotopy
