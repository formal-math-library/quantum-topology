/-
What tells the darts and free loops of one frame apart.
-/
import Canon.Knot.Movie
import Canon.Lemmas.Diagram.DoublePoints
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Diagram.PresentsCurls

/-!
# Darts and free loops of one frame

The curve of a free loop avoids the components and the strands of the darts, and a family of
links over a diagram that does not move keeps every dart.

## Main results

* `Knot.Frame.strand_subset_range`, `Knot.Frame.disjoint_loop_strand`: strands and free loops.
* `Knot.Frame.dart_ext_sameRay`, `Knot.Frame.loop_ext_range`: a dart is determined by its point
  and direction, a free loop by its curve.
* `Knot.carriesDart_still_iff`: over a still diagram every dart is carried to itself only.
-/

open scoped Manifold Topology
open Set Diagram

noncomputable section

namespace Knot

variable {X : Σ P : PD, P.Orientation} (F : Frame X)

/-- The component of a free loop carries no dart. -/
theorem Frame.comp_ne_loopComponent (d : X.1.Dart) (j : Fin X.1.loops) :
    F.comp d ≠ F.loop j := by
  intro h
  have := F.isMarking.mem_crossings d
  rw [h] at this
  exact (F.loop j).2 _ this

/-- The strand along a dart runs on the component of the dart. -/
theorem Frame.strand_subset_range (d : X.1.Dart) :
    F.strand d ⊆ range (F.diagram (F.comp d)) :=
  fun _ ⟨_, _, hx, _⟩ => hx ▸ mem_range_self _

/-- A free loop meets no strand. -/
theorem Frame.disjoint_loop_strand (j : Fin X.1.loops) (d : X.1.Dart) :
    Disjoint (range (F.diagram (F.loop j))) (F.strand d) := by
  refine disjoint_left.2 fun _ ⟨r, hr⟩ hx => (F.loop j).2 r ?_
  obtain ⟨s, hs⟩ := F.strand_subset_range d hx
  exact ⟨F.loop j, F.comp d, r, s, rfl, hs.trans hr.symm,
    fun h => F.comp_ne_loopComponent d j h.1.symm⟩

/-- Free loops with one curve are equal. -/
theorem Frame.loop_ext_range {j j' : Fin X.1.loops}
    (h : range (F.diagram (F.loop j)) = range (F.diagram (F.loop j'))) : j = j' := by
  refine F.loop.injective (Subtype.ext (by_contra fun hne => ?_))
  obtain ⟨r, hr⟩ := h.subset (mem_range_self (0 : ℝ))
  exact (F.loop j).2 0 ⟨F.loop j, F.loop j', 0, r, rfl, hr, fun hs => hne hs.1⟩

/-- Darts with one point and one direction are equal. -/
theorem Frame.dart_ext_sameRay {d d' : X.1.Dart} (hp : F.dartPoint d = F.dartPoint d')
    (hr : SameRay ℝ (F.dartDir d) (F.dartDir d')) : d = d' := by
  have hne : F.dartDir d ≠ 0 := by
    have := F.diagram.deriv_ne_zero (F.comp d) (F.par d)
    rw [Frame.dartDir]
    split_ifs <;> simpa using this
  obtain ⟨c, hc, hcd⟩ := hr.exists_nonneg_left hne
  by_cases hs : SameParam (F.comp d) (F.comp d') (F.par d) (F.par d')
  · refine ((F.isMarking.eq_or_eq_opp hs).resolve_right ?_).symm
    rintro rfl
    have hopp : F.dartDir (X.1.opp d) = -F.dartDir d := by
      rw [Frame.dartDir, Frame.dartDir, X.2.out_opp, (F.isMarking.1 d).1, (F.isMarking.1 d).2]
      cases X.2.out d <;> simp
    have : (c + 1) • F.dartDir d = 0 := by rw [add_smul, hcd, hopp, one_smul, neg_add_cancel]
    exact (smul_ne_zero (by linarith) hne) this
  · exfalso
    have hli := (LinearIndependent.pair_iff' (F.diagram.deriv_ne_zero _ _)).1
      (F.diagram.transversal hp hs)
    simp only [Frame.dartDir] at hcd
    split_ifs at hcd
    · exact hli c hcd
    · exact hli (-c) (by rw [neg_smul, hcd, neg_neg])
    · exact hli (-c) (by rw [neg_smul, ← smul_neg, hcd])
    · exact hli c (by rwa [smul_neg, neg_inj] at hcd)

/-- A family of links all of which project to the diagram of a frame carries each dart to
itself only, whatever numbering the components get at the end. -/
theorem carriesDart_still_iff (G : Frame X)
    {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.n}
    {e : Fin F.n ≃ Fin G.n}
    (hΦ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i r, vertProj (Φ t i r) = F.diagram i r)
    (hcomp : ∀ d, G.comp d = e (F.comp d)) (hpar : ∀ d, G.par d = F.par d)
    (d d' : X.1.Dart) : CarriesDart F G Φ e d d' ↔ d' = d := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hc, -, hout, u, v, hu, hv, hu₀, -, hu₁, -, huv⟩
    set i := F.comp d
    set j := F.comp (X.1.rot d)
    -- the double points of two branches are isolated pairs of parameters
    have hT : IsDiscrete {p : ℝ × ℝ | F.diagram i p.1 = F.diagram j p.2 ∧
        ¬ SameParam i j p.1 p.2} := by
      refine isDiscrete_iff_forall_mem_exists_isOpen.2 fun p hp => ?_
      obtain ⟨U, hU, hU₁⟩ := exists_nhds_subsingleton_of_linearIndependent
        ((F.diagram.contDiff i).contDiffAt.hasStrictDerivAt (by simp))
        ((F.diagram.contDiff j).contDiffAt.hasStrictDerivAt (by simp))
        (F.diagram.transversal hp.1 hp.2)
      refine ⟨interior U, isOpen_interior, Subset.antisymm (fun q hq =>
        hU₁ q (interior_subset hq.1) p (mem_of_mem_nhds hU) hq.2.1 hp.1) ?_⟩
      exact singleton_subset_iff.2 ⟨mem_interior_iff_mem_nhds.2 hU, hp⟩
    have hmem : MapsTo (fun t => (u t, v t)) (Icc 0 1) {p : ℝ × ℝ |
        F.diagram i p.1 = F.diagram j p.2 ∧ ¬ SameParam i j p.1 p.2} :=
      fun t ht => ⟨by rw [← hΦ t ht, ← hΦ t ht]; exact (huv t ht).1, (huv t ht).2⟩
    have h10 : (u 1, v 1) = (u 0, v 0) := isPreconnected_Icc.constant_of_mapsTo hT
      (hu.prodMk hv) hmem (right_mem_Icc.2 zero_le_one) (left_mem_Icc.2 zero_le_one)
    rw [show u 1 = u 0 from congrArg Prod.fst h10, hu₀, hpar] at hu₁
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hu₁
    have hs : SameParam i (F.comp d') (F.par d) (F.par d') :=
      ⟨e.injective (hc.symm.trans (hcomp d')), k, by linarith⟩
    refine (F.isMarking.eq_or_eq_opp hs).resolve_right fun h => ?_
    rw [h, X.2.out_opp] at hout
    cases hd : X.2.out d <;> simp [hd] at hout
  · rintro rfl
    exact ⟨hcomp _, hcomp _, rfl, fun _ => F.par d', fun _ => F.par (X.1.rot d'),
      continuousOn_const, continuousOn_const, rfl, rfl, by rw [hpar], by rw [hpar],
      fun t ht => ⟨by rw [hΦ t ht, hΦ t ht]; exact F.isMarking.apply_eq_of_fst_eq rfl,
        F.isMarking.not_sameParam_rot d'⟩⟩

end Knot

end
