/-
The arcs that a twisted curve meets far up.
-/
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Curves.CurveOccupancy

/-!
# The arcs of the second generator

Far up a twisted curve meets the arcs of its second generator, so the chords lead from the pairs of
the first generator to those of the second.

## Main results

* `BorderedFloer.Isotopy.CurveArcs.eventually_arcsAt_atTop`: the arcs met far up.
* `BorderedFloer.Isotopy.CurveOccupancy.occupiedAfter_eq`: the chords lead to the second generator.
-/

open scoped Manifold Topology
open Set Filter HeegaardFloer

noncomputable section

namespace BorderedFloer.Isotopy

open BorderedFloer.CurveArcs

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [CompactSpace X] [BorderedRiemannSurface X]
  {J : H.StructureFamily} {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  {Pm Pp E : Set X} {u : X → H.Surface} {v : X → ℂ}

/-- Far up the arcs met are those of the second generator. -/
theorem CurveArcs.eventually_arcsAt_atTop (h : H.IsCurve J x y ρs Pm Pp E u v) :
    ∀ᶠ t in atTop, arcsAt (Z := Z) H Pm Pp E u v t = ↑(H.occupied y) := by
  obtain ⟨R, hR⟩ := exists_height_bound h
  have hsub : ∀ i : ↥(↑(H.occupied y) : Set (Fin (2 * k))), ∀ᶠ t in atTop,
      (i : Fin (2 * k)) ∈ arcsAt (Z := Z) H Pm Pp E u v t := by
    rintro ⟨i, hi⟩
    obtain ⟨a, hay, hai⟩ : (y.1 ∩ range (H.arc i)).Nonempty := by
      simpa [AnalyticBorderedDiagram.occupied] using hi
    obtain ⟨q, hq, rfl⟩ := h.asymptotic.2.2.symm.subset hay
    obtain ⟨N, hN, hN'⟩ := exists_mem_arc_near_end h (.inr hq) hai
    obtain ⟨U, hU, -, -, -, r, hr⟩ := (CurveProjection.isStripMap h).exists_injOn_top hq hN
    filter_upwards [eventually_gt_atTop r] with t ht
    obtain ⟨p, hp, hpP, hpv⟩ := hr (1 + t * Complex.I) (by simp) (by simpa using ht)
    exact hN' p ⟨hU hp.1, hp.2⟩ t hpP hpv
  filter_upwards [eventually_all.2 hsub, eventually_ge_atTop R] with t ht htR
  refine (eq_of_subset_of_ncard_le (fun i hi => ht ⟨i, hi⟩) ?_ (toFinite _)).symm
  rw [ncard_coe_finset, card_occupied, ncard_arcsAt_of_noPuncture h fun q hq hvq =>
    htR.not_gt (abs_lt.1 (hR q hq t hvq)).2]

/-- **The chords lead to the second generator.** -/
theorem CurveOccupancy.occupiedAfter_eq {V : Set H.Surface} (h : H.IsCurve J x y ρs Pm Pp E u v)
    (hV : V ∈ 𝓝 H.puncture)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ V, ∀ w : ℂ, (J s a w : ℂ) = Complex.I * w) :
    AnalyticBorderedDiagram.occupiedAfter Z (H.occupied x) ρs = H.occupied y := by
  obtain ⟨τ, -, -, key⟩ := exists_heights h hV hJ
  obtain ⟨s, hs, hsτ⟩ := ((CurveArcs.eventually_arcsAt_atTop h).and
    (eventually_all.2 fun l : Fin ρs.length => eventually_gt_atTop (τ l))).exists
  have := key _ le_rfl s (fun l _ => hsτ l) fun l hl => absurd hl (not_le.2 l.2)
  rw [hs, List.take_length] at this
  exact_mod_cast this.symm

end BorderedFloer.Isotopy
