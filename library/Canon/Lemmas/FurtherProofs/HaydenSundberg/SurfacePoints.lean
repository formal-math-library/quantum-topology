/-
Cobordisms with the same points.
-/
import Canon.Lemmas.Knot.Cobordism.SurfaceColour

/-!
# Cobordisms with the same points

Two cobordisms between the same links with the same points between the times `0` and `1` have the
same points at all times.  If every component reaches the lower link, then their orientations agree
as well, as they agree along the links.

## Main results

* `FurtherProofs.HaydenSundberg.carrier_eq_of_surface_eq`.
* `FurtherProofs.HaydenSundberg.isotopicB_of_carrier_eq`.
-/

noncomputable section

open Set Knot
open scoped Manifold

namespace FurtherProofs.HaydenSundberg

variable {n m : ℕ} {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {M : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
  {S S' : LinkCobordism L M}

/-- The points between the times `0` and `1` determine all points of a cobordism. -/
theorem carrier_eq_of_surface_eq (h : S.surface = S'.surface) : S.carrier = S'.carrier := by
  obtain ⟨ε, hε, hb⟩ := S.bottom'
  obtain ⟨ε', hε', hb'⟩ := S'.bottom'
  obtain ⟨δ, hδ, ht⟩ := S.top'
  obtain ⟨δ', hδ', ht'⟩ := S'.top'
  ext ⟨x, t⟩
  by_cases h0 : t < 0
  · rw [(hb t (h0.trans hε)).1, (hb' t (h0.trans hε')).1]
  by_cases h1 : 1 < t
  · rw [(ht t (by linarith)).1, (ht' t (by linarith)).1]
  have hx := Set.ext_iff.1 h (x, t)
  exact ⟨fun hp => (hx.1 ⟨hp, not_lt.1 h0, not_lt.1 h1⟩).1,
    fun hp => (hx.2 ⟨hp, not_lt.1 h0, not_lt.1 h1⟩).1⟩

/-- **One surface, one orientation**: cobordisms with the same points are isotopic if every
component of the surface reaches the lower link. -/
theorem isotopicB_of_carrier_eq (h : S'.carrier = S.carrier)
    (hS : ∀ p : S.surface, ∃ q ∈ connectedComponent p, q.1.2 = 0) : S.IsotopicB S' := by
  have hturn : ∀ T : LinkCobordism L M, T.carrier = S.carrier → ∀ p ∈ S.carrier,
      orientationTurn S.carrier S.coframe T.coframe p = false := by
    intro T hT
    have hcont : ContinuousOn (orientationTurn S.carrier S.coframe T.coframe) S.carrier :=
      S.continuousOn_turn (a := fun _ => false) (b := fun _ => false) (S' := T) hT
    have hbot : ∀ i s, orientationTurn S.carrier S.coframe T.coframe (L i s, 0) = false :=
      fun i s => S.orientationTurn_bottom (a := fun _ => false) (b := fun _ => false) T i s
    have htop : ∀ j s, orientationTurn S.carrier S.coframe T.coframe (M j s, 1) = false :=
      fun j s => S.orientationTurn_top (a := fun _ => false) (b := fun _ => false) T j s
    obtain ⟨ε, hε, hb⟩ := S.bottom'
    obtain ⟨δ, hδ, ht⟩ := S.top'
    rintro ⟨x, t⟩ hp
    by_cases h0 : t < 0
    · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 (((hb t (h0.trans hε)).1 x).1 hp)
      rw [← hbot i s]
      refine (isPreconnected_Iio.image (fun u => (L i s, u)) (by fun_prop)).constant
        (hcont.mono ?_) ⟨t, h0.trans hε, rfl⟩ ⟨0, hε, rfl⟩
      rintro _ ⟨u, hu, rfl⟩
      exact ((hb u hu).1 _).2 (mem_iUnion.2 ⟨i, s, rfl⟩)
    by_cases h1 : 1 < t
    · obtain ⟨j, s, rfl⟩ := mem_iUnion.1 (((ht t (by linarith)).1 x).1 hp)
      rw [← htop j s]
      refine (isPreconnected_Ioi.image (fun u => (M j s, u)) (by fun_prop)).constant
        (hcont.mono ?_) ⟨t, (sub_lt_self 1 hδ).trans h1, rfl⟩ ⟨1, sub_lt_self 1 hδ, rfl⟩
      rintro _ ⟨u, hu, rfl⟩
      exact ((ht u hu).1 _).2 (mem_iUnion.2 ⟨j, s, rfl⟩)
    obtain ⟨q, hq, hq0⟩ := hS ⟨(x, t), hp, not_lt.1 h0, not_lt.1 h1⟩
    have hqL : q.1.1 ∈ L.carrier := by
      have hmem := q.2.1
      rwa [← Prod.mk.eta (p := q.1), hq0, (hb 0 hε).1] at hmem
    obtain ⟨i, s, hs⟩ := mem_iUnion.1 hqL
    rw [← hbot i s, show (L i s, (0 : ℝ)) = q.1 from Prod.ext hs hq0.symm]
    exact (isPreconnected_connectedComponent.image Subtype.val
      continuous_subtype_val.continuousOn).constant
        (hcont.mono fun _ ⟨r, _, hr⟩ => hr ▸ r.2.1) ⟨_, mem_connectedComponent, rfl⟩ ⟨q, hq, rfl⟩
  exact S.isotopicB_of_turn_eq (a := fun _ => false) (b := fun _ => false) (S' := S) (S'' := S')
    rfl h fun p hp => (hturn S rfl p hp).trans (hturn S' h p hp).symm

end FurtherProofs.HaydenSundberg

end
